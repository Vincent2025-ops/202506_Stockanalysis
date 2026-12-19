// 本程式作用為：爬取台股全市場收盤資料(前500大成交量)，找出前 10 名技術指標潛力股。
// 並匯出成兩種 CSV 檔案：
// 1. 保留歷史紀錄的檔案 (例如: Stock_TOP10_1140328_1.csv)
// 2. 供桌面端 / GitHub Actions 讀取的固定檔名 (Stock_TOP10.csv)
// 核心特色：
// - 基礎清單採用 TWSE 官方 OpenAPI (開放資料平台，已嚴格對齊主系統 4 碼普通股正則 ^[1-9][0-9]{3}$ 與成交量 >= 500,000 股門檻，自動排除 ETF/ETN/權證)
// - 三大法人日報採用 TWSE 官方最新日結資料 (支援盤中/假日自動回溯最近交易日，鎖定台灣時區 Asia/Taipei)
// - 歷史指標 (RSI, KD, MACD, SMA, Momentum, Volume Ratio, 布林通道) 統一採用 Yahoo Finance 1 年期 (range=1y) 還原權息日K (adjclose)，至少需 35 根熱身 K 線
// - 🎯 KD 正統修復與發動評分：納入還原後真實盤中最高價 (High) 與最低價 (Low)，超跌金叉 (K<=35) 給予額外加分但不無條件置頂，同級改比金叉張口與上衝斜率
// - 🎯 Volume Ratio 微結構防禦：10日均量比 > 1.5 且收紅/收平站上 10MA，並以 CLV (<0.5 避雷針長上影線) 與三大法人賣超進行強制降級，同級優先呈現法人買超股
// - 🎯 順勢指標精準排序：嚴格區分「首日發動」與「次日發動」，MACD 比零軸上紅柱點火力道、SMA 區分回測月線站回並優先呈現 20MA 上彎、Momentum 降級收黑扣抵雜訊
// - 🎯 防禦機制：KD > 80 與 MACD% > 3.0% 強制標註「高檔鈍化過熱」並降級處理，杜絕追高風險
// - 🎯 嚴格超賣與反彈分層：RSI / 布林通道將「超跌 1~2 日且已止跌反彈」升格至最高優先權，並還原布林次日站回之真實連破天數以防接刀
package main

import (
	"encoding/csv"
	"encoding/json"
	"fmt"
	"io"
	"math"
	"net/http"
	"os"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"time"
)

var (
	// 鎖定台灣時區 (UTC+8)，避免 GitHub Actions (UTC) 跨日造成資料日期與檔名偏差
	taipeiLoc = time.FixedZone("Asia/Taipei", 8*3600)
	// 對齊主系統 signal_fetcher.py：嚴格 4 碼非 0 開頭普通股正則 (自動排除 ETF/ETN/權證)
	validSymbolRe = regexp.MustCompile(`^[1-9][0-9]{3}$`)
)

const (
	// 對齊主系統 signal_fetcher.py fetch_top1_signals 最低成交量門檻 (500,000 股)
	minLiquidityVolume = 500000
	// 對齊主系統 strategy_engine.py 最低熱身 K 線根數 (35 根)
	minWarmupBars = 35
)

// =====================================================================
// 1. 資料結構定義
// =====================================================================

// StockData 定義單一檔股票的資料與其計算出的各項技術指標
type StockData struct {
	StockID   string  // 股票代號 (如: 2330)
	StockName string  // 股票名稱 (如: 台積電)
	Price     float64 // 今日收盤價 (由 Yahoo 日K最新未還原真實報價覆蓋校正)
	PrevPrice float64 // 昨收價
	Volume    int     // 今日總成交量 (由 Yahoo 日K最新資料覆蓋校正)

	// 各指標數值、連續天數與買點狀態
	RSI           float64 // 14日相對強弱指標 (0~100)
	RSIDays       int     // RSI 連續處於嚴格超賣區 (<= 35.0) 天數
	IsRSIBuyPoint bool    // 是否符合 RSI 買點 ((價格低於 5 日均價 且 RSI <= 35.0) 或 RSI < 30.0)
	IsRSIRebound  bool    // 是否出現超跌反彈訊號 (RSI 低檔拐頭向上 或 價格止跌收紅)

	KD                float64 // 9日隨機指標 K值 (0~100，採還原後真實最高最低價計算)
	KDDays            int     // KD 連續維持多頭排列 (K >= D) 天數
	KDScore           float64 // KD 發動綜合評分 ((K-D) + 0.5*(K-prevK)，超跌金叉額外加 +5.0 分)
	IsKDBuyPoint      bool    // 是否符合 KD 買點 (順勢站上5MA且近2日金叉 K<=80，或低檔超跌金叉 K<=35)
	IsKDOversoldCross bool    // 是否為低檔超跌金叉 (K > D 且 昨K <= 昨D 且 K <= 35.0)

	MACD           float64 // 正規化 MACD% 強度 (DIF 對股價之乖離率 %)
	MACDHistPct    float64 // 正規化 MACD 紅柱強度 ((DIF - Signal) / 股價 * 100%)
	MACDDays       int     // MACD 連續多頭紅柱 (DIF >= Signal) 天數
	IsMACDBuyPoint bool    // 是否符合 MACD 買點 (價格高於 20 日均價 且 DIF >= Signal 且近 2 日翻紅 且 MACD% <= 3.0%)

	SMA                  float64 // 均線多頭排列強度 (5MA 對 20MA 之乖離率 %)
	SMADays              int     // 5MA 連續大於 20MA 之多頭排列天數
	IsSMABuyPoint        bool    // 是否符合 SMA 買點 (價格高於 20 日均價 且 5MA > 20MA 且近 2 日內剛金叉或昨收 <= 昨20MA)
	IsMA20Rising         bool    // 20MA 是否走平或上彎 (ma20 >= prevMA20)
	IsSMAPullbackRebound bool    // 是否為多頭排列中途回測 20MA 站回 (非近 2 日新金叉)

	Momentum           float64 // 10日動能漲幅 (%)
	MomentumDays       int     // 10日動能連續為正之天數
	IsMomentumBuyPoint bool    // 是否符合動能買點 (價格高於 10 日均價 且 動能 > 0 且近 2 日內翻正)
	IsMomentumUpDay    bool    // 當日是否收平或收紅 (Close >= PrevClose，用於辨識純扣抵翻正雜訊)

	VolumeRatio           float64 // 10日均量比值 (今日成交量 / 前10日均量基準)
	VolumeRatioDays       int     // 10日均量比值連續大於 1.5 的天數 (帶量突破發動)
	IsVolumeRatioBuyPoint bool    // 是否符合成交量均量比買點 (10日均量比值 > 1.5 且實體收平/收紅 且 站上 10MA)
	CloseLocationValue    float64 // 當日收盤位階 CLV = (Close - Low) / (High - Low)，< 0.5 視為長上影線避雷針

	Bollinger           float64 // 布林通道下軌乖離率 (負值代表跌破下軌)
	BollingerDays       int     // 連續跌破布林通道下軌天數 (次日止跌站回則還原至昨日真實連破天數)
	IsBollingerBuyPoint bool    // 是否符合布林買點 (價格低於布林下軌 或 次日止跌反彈且低於20MA)
	IsBollingerRebound  bool    // 是否出現超跌反彈訊號 (跌破下軌後收腳止跌收紅 或 次日止跌反彈)

	MA5                 float64 // 最近 5 日收盤均價
	MA10                float64 // 最近 10 日收盤均價
	MA20                float64 // 最近 20 日收盤均價
	BollingerDn         float64 // 最新布林下軌價格
	InstitutionalNetBuy int64   // 三大法人合計買賣超股數 (正為買超，負為賣超)
	CompanyInfo         string  // 公司資訊 (備用欄位)
}

// TWSET86Response 定義證交所官方三大法人日報 API 回傳之 JSON 結構
type TWSET86Response struct {
	Stat   string     `json:"stat"`
	Date   string     `json:"date"`
	Title  string     `json:"title"`
	Fields []string   `json:"fields"`
	Data   [][]string `json:"data"`
}

// =====================================================================
// 2. 核心爬蟲與單日計算邏輯 (TWSE OpenAPI & 官網)
// =====================================================================

// fetchStockData 透過 TWSE OpenAPI 抓取全市場股票名單與基礎量價 (嚴格對齊主系統 4 碼普通股與 50 萬股流動性門檻)
func fetchStockData() ([]StockData, error) {
	req, err := http.NewRequest("GET", "https://openapi.twse.com.tw/v1/exchangeReport/STOCK_DAY_ALL", nil)
	if err != nil {
		return nil, err
	}

	client := &http.Client{Timeout: 15 * time.Second}
	resp, err := client.Do(req)
	if err != nil {
		return nil, err
	}
	defer resp.Body.Close()

	if resp.StatusCode != http.StatusOK {
		return nil, fmt.Errorf("OpenAPI 拒絕連線，HTTP 狀態碼: %d", resp.StatusCode)
	}

	var dataList []map[string]string
	if err := json.NewDecoder(resp.Body).Decode(&dataList); err != nil {
		return nil, fmt.Errorf("JSON 解析錯誤: %v", err)
	}

	var tempStocks []StockData
	for _, row := range dataList {
		stockID := strings.TrimSpace(row["Code"])
		stockName := strings.TrimSpace(row["Name"])

		// 嚴格套用主系統普通股正則 ^[1-9][0-9]{3}$ (自動排除開頭 00/01/02 之 ETF/ETN 與 6 碼權證)
		if !validSymbolRe.MatchString(stockID) {
			continue
		}

		volStr := strings.ReplaceAll(row["TradeVolume"], ",", "")
		priceStr := strings.ReplaceAll(row["ClosingPrice"], ",", "")
		changeStr := row["Change"]

		volume, _ := strconv.Atoi(volStr)
		price, _ := strconv.ParseFloat(priceStr, 64)

		change, _ := strconv.ParseFloat(changeStr, 64)
		prevPrice := price
		if price > 0 {
			prevPrice = price - change
		}

		tempStocks = append(tempStocks, StockData{
			StockID:               stockID,
			StockName:             stockName,
			Price:                 price,
			PrevPrice:             prevPrice,
			Volume:                volume,
			RSI:                   -1.0,
			RSIDays:               0,
			IsRSIBuyPoint:         false,
			IsRSIRebound:          false,
			KD:                    -1.0,
			KDDays:                0,
			KDScore:               -9999.0,
			IsKDBuyPoint:          false,
			IsKDOversoldCross:     false,
			MACD:                  -9999.0,
			MACDHistPct:           -9999.0,
			MACDDays:              0,
			IsMACDBuyPoint:        false,
			SMA:                   -9999.0,
			SMADays:               0,
			IsSMABuyPoint:         false,
			IsMA20Rising:          false,
			IsSMAPullbackRebound:  false,
			Momentum:              -9999.0,
			MomentumDays:          0,
			IsMomentumBuyPoint:    false,
			IsMomentumUpDay:       false,
			VolumeRatio:           -1.0,
			VolumeRatioDays:       0,
			IsVolumeRatioBuyPoint: false,
			CloseLocationValue:    0.0,
			Bollinger:             9999.0,
			BollingerDays:         0,
			IsBollingerBuyPoint:   false,
			IsBollingerRebound:    false,
			MA5:                   0.0,
			MA10:                  0.0,
			MA20:                  0.0,
			BollingerDn:           0.0,
			InstitutionalNetBuy:   0,
		})
	}

	var stocks []StockData
	for _, stock := range tempStocks {
		// 排除暫停交易、無效價格與未達主系統 50 萬股流動性門檻者
		if stock.Price <= 0 || math.IsNaN(stock.Price) || math.IsInf(stock.Price, 0) || stock.Volume < minLiquidityVolume {
			continue
		}
		stocks = append(stocks, stock)
	}

	return stocks, nil
}

// fetchInstitutionalData 抓取證交所三大法人買賣超 (具備盤中與假日自動回溯功能)
func fetchInstitutionalData() map[string]int64 {
	instMap := make(map[string]int64)
	client := &http.Client{Timeout: 15 * time.Second}
	now := time.Now().In(taipeiLoc)

	for daysBack := 0; daysBack < 7; daysBack++ {
		targetDate := now.AddDate(0, 0, -daysBack).Format("20060102")
		url := fmt.Sprintf("https://www.twse.com.tw/rwd/zh/fund/T86?date=%s&selectType=ALLBUT0999&response=json", targetDate)

		req, err := http.NewRequest("GET", url, nil)
		if err != nil {
			continue
		}
		req.Header.Set("User-Agent", "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36")
		req.Header.Set("Accept", "application/json, text/javascript, */*; q=0.01")
		req.Header.Set("Referer", "https://www.twse.com.tw/zh/trading/foreign/t86.html")

		resp, err := client.Do(req)
		if err != nil {
			continue
		}

		bodyBytes, err := io.ReadAll(resp.Body)
		resp.Body.Close()
		if err != nil || len(bodyBytes) == 0 {
			continue
		}

		trimmed := strings.TrimSpace(string(bodyBytes))
		if strings.HasPrefix(trimmed, "<") {
			continue
		}

		var tResp TWSET86Response
		if err := json.Unmarshal(bodyBytes, &tResp); err != nil {
			continue
		}

		if tResp.Stat != "OK" || len(tResp.Data) == 0 {
			continue
		}

		colIdx := -1
		for idx, field := range tResp.Fields {
			if strings.Contains(field, "三大法人買賣超股數") || strings.Contains(field, "三大法人合計買賣超") {
				colIdx = idx
				break
			}
		}
		if colIdx == -1 {
			colIdx = len(tResp.Fields) - 1
		}

		for _, row := range tResp.Data {
			if len(row) <= colIdx {
				continue
			}
			code := strings.TrimSpace(row[0])
			if code == "" {
				continue
			}
			cleaned := strings.ReplaceAll(strings.ReplaceAll(row[colIdx], ",", ""), " ", "")
			if val, err := strconv.ParseInt(cleaned, 10, 64); err == nil {
				instMap[code] = val
			}
		}

		fmt.Printf("🏢 成功抓取三大法人買賣超資料 (最新日期: %s): %d 檔\n", targetDate, len(instMap))
		return instMap
	}

	fmt.Println("⚠️ 近期無三大法人日報資料")
	return instMap
}

// =====================================================================
// 3. Yahoo Finance 歷史技術指標深度計算邏輯
// =====================================================================

type YahooResponse struct {
	Chart struct {
		Result []struct {
			Indicators struct {
				Quote []struct {
					Open   []float64 `json:"open"`   // 歷史開盤價陣列 (供 Volume Ratio 判斷收紅/收平實體 K)
					Close  []float64 `json:"close"`  // 歷史收盤價陣列
					High   []float64 `json:"high"`   // 歷史最高價陣列 (供 KD 指標計算 9 日最高點與 CLV 避雷針判定)
					Low    []float64 `json:"low"`    // 歷史最低價陣列 (供 KD 指標計算 9 日最低點與 CLV 避雷針判定)
					Volume []float64 `json:"volume"` // 歷史成交股數陣列
				} `json:"quote"`
				AdjClose []struct {
					AdjClose []float64 `json:"adjclose"` // 歷史還原權息收盤價陣列 (對齊主系統 allow_unadjusted_fallback=false)
				} `json:"adjclose"`
			} `json:"indicators"`
		} `json:"result"`
	} `json:"chart"`
}

// scanBollingerBands 針對成交量前 500 大熱門股，呼叫 Yahoo API (1 年期還原權息日K) 計算所有真實歷史技術指標
func scanBollingerBands(stocks []StockData) {
	fmt.Println("📊 啟動歷史指標深度掃描：開始計算市場前 500 大個股之真實還原權息技術指標與專屬買點判定...")

	sortedByVol := make([]StockData, len(stocks))
	copy(sortedByVol, stocks)
	sort.Slice(sortedByVol, func(i, j int) bool {
		return sortedByVol[i].Volume > sortedByVol[j].Volume
	})

	topCount := 500
	if len(sortedByVol) < 500 {
		topCount = len(sortedByVol)
	}

	// 建立股票代號索引表加速回寫
	stockIdxMap := make(map[string]int, len(stocks))
	for j := range stocks {
		stockIdxMap[stocks[j].StockID] = j
	}

	countCalculated := 0
	client := &http.Client{Timeout: 10 * time.Second}

	for i := 0; i < topCount; i++ {
		sid := sortedByVol[i].StockID
		// 對齊主系統：使用 range=1y 確保 EMA / Wilder RSI 長期平滑收斂一致
		url := fmt.Sprintf("https://query2.finance.yahoo.com/v8/finance/chart/%s.TW?range=1y&interval=1d", sid)

		req, err := http.NewRequest("GET", url, nil)
		if err != nil {
			continue
		}
		req.Header.Set("User-Agent", "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36")

		resp, err := client.Do(req)
		if err != nil || resp.StatusCode != http.StatusOK {
			if resp != nil {
				resp.Body.Close()
			}
			time.Sleep(100 * time.Millisecond)
			continue
		}

		var yResp YahooResponse
		err = json.NewDecoder(resp.Body).Decode(&yResp)
		resp.Body.Close()

		if err == nil && len(yResp.Chart.Result) > 0 && len(yResp.Chart.Result[0].Indicators.Quote) > 0 {
			res := yResp.Chart.Result[0]
			// 對齊主系統 allow_unadjusted_fallback = false：缺少還原權息 adjclose 時直接略過
			if len(res.Indicators.AdjClose) == 0 || len(res.Indicators.AdjClose[0].AdjClose) == 0 {
				time.Sleep(100 * time.Millisecond)
				continue
			}

			quote := res.Indicators.Quote[0]
			opens := quote.Open
			closes := quote.Close
			highs := quote.High
			lows := quote.Low
			vols := quote.Volume
			adjCloses := res.Indicators.AdjClose[0].AdjClose

			// 價格(開、收、高、低、還原收盤)與成交量同步過濾：確保天數與時間點 100% 精準對齊，並依 adjRatio 還原權息
			var validOpens []float64
			var validPrices []float64
			var validHighs []float64
			var validLows []float64
			var validVols []float64
			rawLatestClose := 0.0

			minLen := len(closes)
			if len(opens) < minLen {
				minLen = len(opens)
			}
			if len(highs) < minLen {
				minLen = len(highs)
			}
			if len(lows) < minLen {
				minLen = len(lows)
			}
			if len(vols) < minLen {
				minLen = len(vols)
			}
			if len(adjCloses) < minLen {
				minLen = len(adjCloses)
			}

			for k := 0; k < minLen; k++ {
				if opens[k] > 0 && closes[k] > 0 && highs[k] > 0 && lows[k] > 0 && adjCloses[k] > 0 && vols[k] > 0 {
					adjRatio := adjCloses[k] / closes[k]
					validOpens = append(validOpens, opens[k]*adjRatio)
					validPrices = append(validPrices, adjCloses[k])
					validHighs = append(validHighs, highs[k]*adjRatio)
					validLows = append(validLows, lows[k]*adjRatio)
					validVols = append(validVols, vols[k])
					rawLatestClose = closes[k]
				}
			}

			// 對齊主系統 strategy_engine.py：至少累積滿 35 根日K才納入運算
			if len(validPrices) >= minWarmupBars {
				if j, ok := stockIdxMap[sid]; ok {
					n := len(validPrices)
					latestOpen := validOpens[n-1]
					latestP := validPrices[n-1]
					prevP := validPrices[n-2]
					latestHigh := validHighs[n-1]
					latestLow := validLows[n-1]
					latestVol := validVols[n-1]

					// Yahoo 校正後最新成交量若低於主系統 50 萬股門檻，排除不進榜
					if int(latestVol) < minLiquidityVolume {
						time.Sleep(100 * time.Millisecond)
						continue
					}

					// CSV 顯示維持未還原真實收盤價與成交量，指標計算則全程採用還原權息序列
					stocks[j].Price = rawLatestClose
					stocks[j].Volume = int(latestVol)

					// 計算當日收盤位階 CLV (0~1)：用於 Volume Ratio 偵測爆量長上影線避雷針
					dayRange := latestHigh - latestLow
					clv := 1.0
					if dayRange > 1e-9 {
						clv = (latestP - latestLow) / dayRange
					}
					stocks[j].CloseLocationValue = clv

					// 計算當日與前兩日 5MA, 10MA, 20MA
					ma5 := calculateSMAFromPrices(validPrices, 5)
					ma10 := calculateSMAFromPrices(validPrices, 10)
					ma20 := calculateSMAFromPrices(validPrices, 20)
					prevMA5 := calculateSMAFromPrices(validPrices[:n-1], 5)
					prevMA20 := calculateSMAFromPrices(validPrices[:n-1], 20)
					prev2MA5 := calculateSMAFromPrices(validPrices[:n-2], 5)
					prev2MA20 := calculateSMAFromPrices(validPrices[:n-2], 20)
					stocks[j].MA5 = ma5
					stocks[j].MA10 = ma10
					stocks[j].MA20 = ma20
					stocks[j].IsMA20Rising = ma20 >= prevMA20

					// 1. 布林通道 (20MA, 2SD)
					pricesForBB := validPrices[n-20:]
					_, _, dn := calculateBollinger(pricesForBB)
					_, _, prevDn := calculateBollinger(validPrices[n-21 : n-1])
					stocks[j].BollingerDn = dn
					if dn > 1e-9 {
						stocks[j].Bollinger = ((latestP - dn) / dn) * 100.0

						// 統計連續跌破布林下軌天數
						bbDays := 0
						for t := n - 1; t >= 19; t-- {
							w := validPrices[t-19 : t+1]
							_, _, wDn := calculateBollinger(w)
							if validPrices[t] < wDn {
								bbDays++
							} else {
								break
							}
						}

						// 買點價格條件（對齊主系統）：當日跌破下軌 Close[-1] < dn，或次日止跌反彈 (Close[-2] < prev_dn 且 Close[-1] >= Close[-2] 且 Close[-1] < SMA20)
						isBelowDn := latestP < dn
						isNextDayRebound := prevP < prevDn && latestP >= prevP && latestP < ma20
						if isNextDayRebound && bbDays == 0 {
							// 往前還原至昨日為止的真實連續跌破下軌天數，修補連崩多日後次日站回被誤洗成 1 日黃金買點的破口
							prevBBDays := 0
							for t := n - 2; t >= 19; t-- {
								w := validPrices[t-19 : t+1]
								_, _, wDn := calculateBollinger(w)
								if validPrices[t] < wDn {
									prevBBDays++
								} else {
									break
								}
							}
							bbDays = prevBBDays
						}
						stocks[j].BollingerDays = bbDays
						if isBelowDn || isNextDayRebound {
							stocks[j].IsBollingerBuyPoint = true
							// 超跌即將反彈訊號：跌破下軌後今日止跌收平/收紅，或次日止跌反彈
							if isNextDayRebound || latestP >= prevP {
								stocks[j].IsBollingerRebound = true
							}
						}
					}

					// 2. 🎯 真實 14 日 RSI (對齊主系統：(RSI <= 35.0 且 Close < MA5) 或 RSI < 30.0)
					rsiSeries := calculateAllRSI(validPrices, 14)
					latestRSI := rsiSeries[n-1]
					stocks[j].RSI = latestRSI

					// 固定以 35.0 作為超賣天數統計標準
					rsiDays := 0
					for t := n - 1; t >= 14; t-- {
						if rsiSeries[t] <= 35.0 {
							rsiDays++
						} else {
							break
						}
					}
					stocks[j].RSIDays = rsiDays
					// 買點條件：(價格低於 5 日均價 且 RSI <= 35.0) 或 RSI < 30.0
					if (latestP < ma5 && latestRSI <= 35.0) || latestRSI < 30.0 {
						stocks[j].IsRSIBuyPoint = true
						// 超跌即將反彈訊號：RSI 止跌向上拐頭 (今日 RSI > 昨 RSI) 或 股價止跌收紅
						prevRSI := rsiSeries[n-2]
						if latestRSI > prevRSI || latestP >= prevP {
							stocks[j].IsRSIRebound = true
						}
					}

					// 3. 🎯 真實 9 日 KD (傳入還原後真實 High 與 Low，對齊主系統順勢金叉與超跌金叉雙路徑)
					kSeries, dSeries := calculateAllKD(validPrices, validHighs, validLows, 9)
					latestK := kSeries[n-1]
					latestD := dSeries[n-1]
					prevK := kSeries[n-2]
					prevD := dSeries[n-2]
					prev2K := kSeries[n-3]
					prev2D := dSeries[n-3]
					stocks[j].KD = latestK

					kdDays := 0
					for t := n - 1; t >= 8; t-- {
						if kSeries[t] >= dSeries[t] {
							kdDays++
						} else {
							break
						}
					}
					stocks[j].KDDays = kdDays
					// 買點條件：順勢型 (Close > MA5 且 K >= D 且 K <= 80 且近 2 日金叉) 或 超跌型 (K > D 且 昨K <= 昨D 且 K <= 35)
					isKDTrendBuy := latestP > ma5 && latestK >= latestD && latestK <= 80.0 && (prevK <= prevD || prev2K <= prev2D)
					isKDOversoldBuy := latestK > latestD && prevK <= prevD && latestK <= 35.0
					stocks[j].IsKDOversoldCross = isKDOversoldBuy
					if isKDTrendBuy || isKDOversoldBuy {
						stocks[j].IsKDBuyPoint = true
					}

					// KD 同級發動綜合評分：金叉張口 (K-D) + 0.5*當日上衝斜率 (K-prevK)，超跌金叉額外加 +5.0 分（提升優勢但不無條件置頂）
					kdScore := (latestK - latestD) + 0.5*(latestK-prevK)
					if isKDOversoldBuy {
						kdScore += 5.0
					}
					stocks[j].KDScore = kdScore

					// 4. 🎯 真實 MACD (12, 26, 9) (正規化 MACD% 與紅柱點火力道)
					difSeries, sigSeries := calculateAllMACD(validPrices, 12, 26, 9)
					latestDIF := difSeries[n-1]
					latestSig := sigSeries[n-1]
					prevDIF := difSeries[n-2]
					prevSig := sigSeries[n-2]
					prev2DIF := difSeries[n-3]
					prev2Sig := sigSeries[n-3]

					// 正規化百分比：(DIF / 今日股價) * 100% 與 紅柱強度 ((DIF - Signal) / 股價) * 100%
					macdPct := 0.0
					macdHistPct := 0.0
					if latestP > 1e-9 {
						macdPct = (latestDIF / latestP) * 100.0
						macdHistPct = ((latestDIF - latestSig) / latestP) * 100.0
					}
					stocks[j].MACD = macdPct
					stocks[j].MACDHistPct = macdHistPct

					macdDays := 0
					for t := n - 1; t >= 0; t-- {
						if difSeries[t] >= sigSeries[t] {
							macdDays++
						} else {
							break
						}
					}
					stocks[j].MACDDays = macdDays
					// 買點條件（對齊主系統）：Close > MA20 且 DIF >= Signal 且近 2 日內翻紅 且 MACD% <= 3.0%
					if latestP > ma20 && latestDIF >= latestSig && (prevDIF <= prevSig || prev2DIF <= prev2Sig) && macdPct <= 3.0 {
						stocks[j].IsMACDBuyPoint = true
					}

					// 5. 🎯 均線多頭強度：5MA 站上 20MA
					if ma20 > 1e-9 {
						stocks[j].SMA = ((ma5 - ma20) / ma20) * 100.0
					}
					smaDays := 0
					for t := n - 1; t >= 19; t-- {
						m5 := calculateSMAFromPrices(validPrices[:t+1], 5)
						m20 := calculateSMAFromPrices(validPrices[:t+1], 20)
						if m5 > m20 {
							smaDays++
						} else {
							break
						}
					}
					stocks[j].SMADays = smaDays
					// 買點條件（對齊主系統）：Close > MA20 且 5MA > 20MA 且近 2 日內剛發生黃金交叉或昨收 <= 昨20MA
					isFreshSMACross := prevMA5 <= prevMA20 || prev2MA5 <= prev2MA20
					isSMAPullbackRebound := !isFreshSMACross && prevP <= prevMA20
					if latestP > ma20 && ma5 > ma20 && (isFreshSMACross || prevP <= prevMA20) {
						stocks[j].IsSMABuyPoint = true
						stocks[j].IsSMAPullbackRebound = isSMAPullbackRebound
					}

					// 6. 🎯 10 日真實價格動能 (%)
					stocks[j].Momentum = calculateRealMomentum(validPrices, 10)
					currMom := validPrices[n-1] - validPrices[n-11]
					prevMom := validPrices[n-2] - validPrices[n-12]
					prev2Mom := validPrices[n-3] - validPrices[n-13]

					momDays := 0
					for t := n - 1; t >= 10; t-- {
						if validPrices[t] > validPrices[t-10] {
							momDays++
						} else {
							break
						}
					}
					stocks[j].MomentumDays = momDays
					stocks[j].IsMomentumUpDay = latestP >= prevP
					// 買點條件（對齊主系統）：Close > MA10 且 10 日動能 > 0 且近 2 日內翻正
					if latestP > ma10 && currMom > 0 && (prevMom <= 0 || prev2Mom <= 0) {
						stocks[j].IsMomentumBuyPoint = true
					}

					// 7. 🎯 Volume Ratio 計算與買點判定 (對齊主系統：>1.5 倍、收紅/收平且站上 10MA，排序層再行濾除避雷針與法人賣超)
					if len(validVols) >= 11 {
						vrSeries := calculateVolumeRatio(validVols, 10)
						latestVR := vrSeries[n-1]
						stocks[j].VolumeRatio = latestVR

						// 統計連續 10 日均量比 > 1.5 的天數 (帶量突破發動持續天數)
						vrDays := 0
						for t := n - 1; t >= 10; t-- {
							if vrSeries[t] > 1.5 {
								vrDays++
							} else {
								break
							}
						}
						stocks[j].VolumeRatioDays = vrDays

						// 買點條件：10 日均量比值 > 1.5 且實體收平/收紅 (Close >= Open 且 Close >= PrevClose) 且 Close > MA10
						if latestVR > 1.5 && latestP >= latestOpen && latestP >= prevP && latestP > ma10 {
							stocks[j].IsVolumeRatioBuyPoint = true
						} else {
							stocks[j].IsVolumeRatioBuyPoint = false
						}
					}

					countCalculated++
				}
			}
		}
		time.Sleep(100 * time.Millisecond)
	}

	fmt.Printf("✅ 分析完成！成功深度運算各項技術指標: %d 檔個股。\n", countCalculated)
}

// calculateVolumeRatio 計算 Volume Ratio（10日均量比值：當日成交量 / 過去10日均量基準，不含當日）
func calculateVolumeRatio(volumes []float64, period int) []float64 {
	volRatio := make([]float64, len(volumes))
	for i := period; i < len(volumes); i++ {
		sum := 0.0
		// 計算過去 10 個交易日的成交量總和（不含當日）
		for j := i - period; j < i; j++ {
			sum += volumes[j]
		}
		avgVolume := sum / float64(period)
		if avgVolume > 1e-9 {
			volRatio[i] = volumes[i] / avgVolume
		} else {
			volRatio[i] = 0.0
		}
	}
	return volRatio
}

// calculateBollinger 依據收盤價序列計算布林通道 (中軌、上軌、下軌)
func calculateBollinger(prices []float64) (mb, up, dn float64) {
	n := float64(len(prices))
	if n == 0 {
		return 0, 0, 0
	}
	var sum float64
	for _, p := range prices {
		sum += p
	}
	mb = sum / n

	var variance float64
	for _, p := range prices {
		variance += math.Pow(p-mb, 2)
	}
	sd := math.Sqrt(variance / n)

	up = mb + (2 * sd)
	dn = mb - (2 * sd)
	return mb, up, dn
}

// calculateAllRSI 計算整段時間序列的 Wilder's 14 日 RSI (對齊主系統 <= 1e-9 全平盤防呆)
func calculateAllRSI(prices []float64, period int) []float64 {
	n := len(prices)
	rsis := make([]float64, n)
	for i := range rsis {
		rsis[i] = 50.0
	}
	if n <= period {
		return rsis
	}

	gain, loss := 0.0, 0.0
	for i := 1; i <= period; i++ {
		chg := prices[i] - prices[i-1]
		if chg > 0 {
			gain += chg
		} else {
			loss -= chg
		}
	}
	avgGain := gain / float64(period)
	avgLoss := loss / float64(period)

	if avgGain <= 1e-9 && avgLoss <= 1e-9 {
		rsis[period] = 50.0
	} else if avgLoss <= 1e-9 {
		rsis[period] = 100.0
	} else {
		rsis[period] = 100.0 - (100.0 / (1.0 + avgGain/avgLoss))
	}

	for i := period + 1; i < n; i++ {
		chg := prices[i] - prices[i-1]
		g := 0.0
		l := 0.0
		if chg > 0 {
			g = chg
		} else {
			l = -chg
		}
		avgGain = (avgGain*float64(period-1) + g) / float64(period)
		avgLoss = (avgLoss*float64(period-1) + l) / float64(period)

		if avgGain <= 1e-9 && avgLoss <= 1e-9 {
			rsis[i] = 50.0
		} else if avgLoss <= 1e-9 {
			rsis[i] = 100.0
		} else {
			rs := avgGain / avgLoss
			rsis[i] = 100.0 - (100.0 / (1.0 + rs))
		}
	}
	return rsis
}

// calculateAllKD 計算整段時間序列的正統 9 日 K 與 D (採用還原後真實 High 與 Low)
func calculateAllKD(closes, highs, lows []float64, period int) ([]float64, []float64) {
	n := len(closes)
	ks := make([]float64, n)
	ds := make([]float64, n)
	for i := range ks {
		ks[i] = 50.0
		ds[i] = 50.0
	}
	if n < period {
		return ks, ds
	}

	k, d := 50.0, 50.0
	for i := period - 1; i < n; i++ {
		windowLow := lows[i-period+1 : i+1]
		windowHigh := highs[i-period+1 : i+1]

		lowestLow := windowLow[0]
		highestHigh := windowHigh[0]

		for _, l := range windowLow {
			if l < lowestLow {
				lowestLow = l
			}
		}
		for _, h := range windowHigh {
			if h > highestHigh {
				highestHigh = h
			}
		}

		rsv := 50.0
		if math.Abs(highestHigh-lowestLow) > 1e-9 {
			rsv = (closes[i] - lowestLow) / (highestHigh - lowestLow) * 100.0
		}
		k = (2.0*k + rsv) / 3.0
		d = (2.0*d + k) / 3.0
		ks[i] = k
		ds[i] = d
	}
	return ks, ds
}

// calculateAllMACD 計算整段時間序列的 MACD DIF 與 Signal (起始種子維持與 pandas ewm(adjust=False) 一致)
func calculateAllMACD(prices []float64, shortP, longP, sigP int) ([]float64, []float64) {
	n := len(prices)
	difs := make([]float64, n)
	sigs := make([]float64, n)
	if n < longP {
		return difs, sigs
	}

	kShort := 2.0 / float64(shortP+1)
	kLong := 2.0 / float64(longP+1)
	kSig := 2.0 / float64(sigP+1)

	emaShort := prices[0]
	emaLong := prices[0]
	var rawDIFs []float64

	for _, p := range prices {
		emaShort = p*kShort + emaShort*(1.0-kShort)
		emaLong = p*kLong + emaLong*(1.0-kLong)
		rawDIFs = append(rawDIFs, emaShort-emaLong)
	}

	signal := rawDIFs[0]
	for i, d := range rawDIFs {
		signal = d*kSig + signal*(1.0-kSig)
		difs[i] = d
		sigs[i] = signal
	}
	return difs, sigs
}

// calculateSMAFromPrices 計算 N 日收盤均價
func calculateSMAFromPrices(prices []float64, period int) float64 {
	if len(prices) < period {
		return 0.0
	}
	window := prices[len(prices)-period:]
	sum := 0.0
	for _, p := range window {
		sum += p
	}
	return sum / float64(period)
}

// calculateRealMomentum 10 日動能漲跌幅 (%)
func calculateRealMomentum(prices []float64, period int) float64 {
	if len(prices) <= period {
		return 0.0
	}
	n := len(prices)
	prev := prices[n-1-period]
	current := prices[n-1]
	if prev > 1e-9 {
		return ((current - prev) / prev) * 100.0
	}
	return 0.0
}

// =====================================================================
// 4. 排序與匯出邏輯 (7 策略正交分工排序 + 微結構排雷降級)
// =====================================================================

// getKDBuyPointTier KD 指標專屬買點分級 (超跌金叉與首日順勢同列 Tier 4，同級依 KDScore 決勝負)
func getKDBuyPointTier(isBuy bool, isOversold bool, days int, kVal float64) int {
	if isBuy {
		if isOversold {
			return 4 // 🎯 低檔超跌金叉 (K<=35) 與首日順勢買點同台競爭，靠 KDScore 加分取得優勢但不無條件固定排前
		}
		if kVal > 80.0 {
			return 1 // 降級為過熱觀察，不得列為黃金買點
		}
		if days <= 1 {
			return 4 // 🎯 首日黃金買點 (最高優先權)
		} else if days == 2 {
			return 3 // 🎯 次日黃金買點
		}
		return 2 // 近期買點：連續符合 3 日以上但未過熱
	}
	return 0 // 非買點
}

// getMACDBuyPointTier MACD 指標專屬買點分級 (防範高檔正乖離鈍化/過熱)
func getMACDBuyPointTier(isBuy bool, days int, macdVal float64) int {
	if isBuy {
		if macdVal > 3.0 {
			return 1 // 降級為高檔鈍化過熱，不得列為黃金買點
		}
		if days <= 1 {
			return 4 // 🎯 首日黃金買點 (最高優先權)
		} else if days == 2 {
			return 3 // 🎯 次日黃金買點
		}
		return 2 // 近期買點：連續符合 3 日以上但未過熱
	}
	return 0 // 非買點
}

// getSMABuyPointTier SMA 指標專屬買點分級 (拆分新金叉與多頭回測 20MA 站回)
// 4: 首日黃金交叉, 3: 次日黃金交叉, 2: 多頭排列中途回測 20MA 站回, 1: 連續多頭 >= 3 日, 0: 非買點
func getSMABuyPointTier(isBuy bool, isPullback bool, days int) int {
	if isBuy {
		if isPullback {
			return 2 // 🎯 多頭回測月線站回買點，獨立於次日金叉之後、舊多頭之前
		}
		if days <= 1 {
			return 4 // 🎯 首日黃金買點 (最高優先權)
		} else if days == 2 {
			return 3 // 🎯 次日黃金買點
		}
		return 1 // 近期買點：連續符合 3 日以上
	}
	return 0 // 非買點
}

// getMomentumBuyPointTier Momentum 指標專屬買點分級 (降級當日收黑僅靠 10 日前低基期扣抵翻正者)
// 3: 首日真實發動(收平/收紅), 2: 次日真實發動(收平/收紅), 1: 連續 >= 3 日或收黑扣抵雜訊, 0: 非買點
func getMomentumBuyPointTier(isBuy bool, isUpDay bool, days int) int {
	if isBuy {
		if !isUpDay {
			return 1 // 當日收黑純靠扣抵翻正，降級觀察
		}
		if days <= 1 {
			return 3 // 🎯 首日黃金買點
		} else if days == 2 {
			return 2 // 🎯 次日黃金買點
		}
		return 1
	}
	return 0 // 非買點
}

// getVolumeRatioBuyPointTier Volume Ratio 專屬買點分級 (避雷針長上影線與三大法人賣超強制降級)
// 5: 首日健康帶量發動, 4: 次日健康帶量發動, 3: 連續 >= 3 日健康帶量
// 2: 單一警訊降級 (長上影線 CLV < 0.5 或 三大法人賣超 < 0)
// 1: 雙重警訊降級 (同時出現長上影線避雷針 且 三大法人賣超)
// 0: 非買點
func getVolumeRatioBuyPointTier(isBuy bool, days int, clv float64, instNetBuy int64) int {
	if !isBuy {
		return 0
	}
	isLongUpperShadow := clv < 0.5
	isInstSell := instNetBuy < 0
	if isLongUpperShadow && isInstSell {
		return 1
	}
	if isLongUpperShadow || isInstSell {
		return 2
	}
	if days <= 1 {
		return 5
	} else if days == 2 {
		return 4
	}
	return 3
}

// getContrarianBuyPointTier 🎯 逆勢指標超賣買點分級 (1~2 日且已止跌反彈為最高優先權，控管接刀風險)
// 3: 🎯 超跌反彈黃金買點 (連續超跌 1~2 日且已出現止跌/拐頭訊號)
// 2: 🎯 超跌買點 (連續超跌 1~2 日，尚未止跌，依超賣深度排序)
// 1: 超跌觀察點 (連續超跌 >= 3 日，慣性下跌中)
// 0: 非買點 (未達超賣標準 / 貼近軌道觀察)
func getContrarianBuyPointTier(isBuy bool, isRebound bool, days int) int {
	if isBuy {
		if days >= 1 && days <= 2 {
			if isRebound {
				return 3
			}
			return 2
		}
		return 1 // 3 日以上歸為 Tier 1
	}
	return 0 // 非買點 (Tier 0)
}

// formatInstNetBuy 格式化三大法人買賣超張數供 CSV 說明欄尾端附註
func formatInstNetBuy(shares int64) string {
	if shares == 0 {
		return ""
	}
	lots := float64(shares) / 1000.0
	if math.Abs(lots) >= 1.0 {
		return fmt.Sprintf("｜三大法人: %+.0f張", lots)
	}
	return fmt.Sprintf("｜三大法人: %+d股", shares)
}

// getTop10 依指定指標對股票進行過濾與排名，回傳前 10 名
func getTop10(stocks []StockData, indicator string) []StockData {
	var candidates []StockData
	for _, s := range stocks {
		if indicator == "RSI" && s.RSI < 0 {
			continue
		}
		if indicator == "KD" && s.KD < 0 {
			continue
		}
		if indicator == "MACD" && s.MACD < -9000 {
			continue
		}
		if indicator == "SMA" && s.SMA < -9000 {
			continue
		}
		if indicator == "Momentum" && s.Momentum < -9000 {
			continue
		}
		if (indicator == "Volume Ratio" || indicator == "成交量均量比策略（Volume Ratio）" || indicator == "ChipRatio") && s.VolumeRatio < 0 {
			continue
		}
		// 前置布林非買點且乖離 > 5% 的過濾，確保 Top 10 名額與空結果提示精準一致
		if indicator == "Bollinger" && (s.Bollinger > 9000 || (!s.IsBollingerBuyPoint && s.Bollinger > 5.0)) {
			continue
		}
		candidates = append(candidates, s)
	}

	sort.Slice(candidates, func(i, j int) bool {
		switch indicator {
		case "RSI":
			// 🎯 逆勢超跌排序：Tier 3 (1~2日+已拐頭) > Tier 2 (1~2日未止跌) > Tier 1 (>=3日) > Tier 0 (非買點)
			tierI := getContrarianBuyPointTier(candidates[i].IsRSIBuyPoint, candidates[i].IsRSIRebound, candidates[i].RSIDays)
			tierJ := getContrarianBuyPointTier(candidates[j].IsRSIBuyPoint, candidates[j].IsRSIRebound, candidates[j].RSIDays)
			if tierI != tierJ {
				return tierI > tierJ
			}
			// 🎯 同一等級內，純粹依 RSI 指標值由小到大 (超賣深度越深越優先) 排序
			return candidates[i].RSI < candidates[j].RSI
		case "KD":
			tierI := getKDBuyPointTier(candidates[i].IsKDBuyPoint, candidates[i].IsKDOversoldCross, candidates[i].KDDays, candidates[i].KD)
			tierJ := getKDBuyPointTier(candidates[j].IsKDBuyPoint, candidates[j].IsKDOversoldCross, candidates[j].KDDays, candidates[j].KD)
			if tierI != tierJ {
				return tierI > tierJ
			}
			// 🎯 買點層級內依發動評分 KDScore (張口 + 斜率 + 超跌加分) 由大到小排序；非買點維持 K 值由大到小
			if tierI > 0 {
				return candidates[i].KDScore > candidates[j].KDScore
			}
			return candidates[i].KD > candidates[j].KD
		case "MACD":
			tierI := getMACDBuyPointTier(candidates[i].IsMACDBuyPoint, candidates[i].MACDDays, candidates[i].MACD)
			tierJ := getMACDBuyPointTier(candidates[j].IsMACDBuyPoint, candidates[j].MACDDays, candidates[j].MACD)
			if tierI != tierJ {
				return tierI > tierJ
			}
			// 🎯 有效買點層級內：零軸上方 (DIF > 0) 優先，同側再比當日正規化紅柱點火力道
			if tierI >= 2 {
				aboveZeroI := candidates[i].MACD > 0
				aboveZeroJ := candidates[j].MACD > 0
				if aboveZeroI != aboveZeroJ {
					return aboveZeroI
				}
				return candidates[i].MACDHistPct > candidates[j].MACDHistPct
			}
			return candidates[i].MACD > candidates[j].MACD
		case "SMA":
			tierI := getSMABuyPointTier(candidates[i].IsSMABuyPoint, candidates[i].IsSMAPullbackRebound, candidates[i].SMADays)
			tierJ := getSMABuyPointTier(candidates[j].IsSMABuyPoint, candidates[j].IsSMAPullbackRebound, candidates[j].SMADays)
			if tierI != tierJ {
				return tierI > tierJ
			}
			// 🎯 買點層級內：20MA 走平/上彎優先於下彎（保留 V 轉候選但不搶前排），再比 5MA/20MA 強度
			if tierI > 0 && candidates[i].IsMA20Rising != candidates[j].IsMA20Rising {
				return candidates[i].IsMA20Rising
			}
			return candidates[i].SMA > candidates[j].SMA
		case "Momentum":
			tierI := getMomentumBuyPointTier(candidates[i].IsMomentumBuyPoint, candidates[i].IsMomentumUpDay, candidates[i].MomentumDays)
			tierJ := getMomentumBuyPointTier(candidates[j].IsMomentumBuyPoint, candidates[j].IsMomentumUpDay, candidates[j].MomentumDays)
			if tierI != tierJ {
				return tierI > tierJ
			}
			return candidates[i].Momentum > candidates[j].Momentum
		case "Volume Ratio", "成交量均量比策略（Volume Ratio）", "ChipRatio":
			tierI := getVolumeRatioBuyPointTier(candidates[i].IsVolumeRatioBuyPoint, candidates[i].VolumeRatioDays, candidates[i].CloseLocationValue, candidates[i].InstitutionalNetBuy)
			tierJ := getVolumeRatioBuyPointTier(candidates[j].IsVolumeRatioBuyPoint, candidates[j].VolumeRatioDays, candidates[j].CloseLocationValue, candidates[j].InstitutionalNetBuy)
			if tierI != tierJ {
				return tierI > tierJ
			}
			// 🎯 健康買點層級內 (Tier 3~5)：三大法人明確買超優先於籌碼持平，再比均量倍數
			if tierI >= 3 {
				instBuyI := candidates[i].InstitutionalNetBuy > 0
				instBuyJ := candidates[j].InstitutionalNetBuy > 0
				if instBuyI != instBuyJ {
					return instBuyI
				}
			}
			return candidates[i].VolumeRatio > candidates[j].VolumeRatio
		case "Bollinger":
			// 🎯 逆勢超跌排序：Tier 3 (1~2日+已止跌) > Tier 2 (1~2日未止跌) > Tier 1 (>=3日) > Tier 0 (非買點)
			tierI := getContrarianBuyPointTier(candidates[i].IsBollingerBuyPoint, candidates[i].IsBollingerRebound, candidates[i].BollingerDays)
			tierJ := getContrarianBuyPointTier(candidates[j].IsBollingerBuyPoint, candidates[j].IsBollingerRebound, candidates[j].BollingerDays)
			if tierI != tierJ {
				return tierI > tierJ
			}
			// 🎯 同一等級內，純粹依布林下軌乖離率由小到大 (負乖離越深越優先) 排序
			return candidates[i].Bollinger < candidates[j].Bollinger
		}
		return false
	})

	if len(candidates) > 10 {
		return candidates[:10]
	}
	return candidates
}

// exportToCSV 將 7 大指標計算結果依格式輸出成 CSV 檔案 (第 8 欄為資料日期)
func exportToCSV(fileName string, allTop10 map[string][]StockData) error {
	file, err := os.Create(fileName)
	if err != nil {
		return fmt.Errorf("❌ 無法建立 CSV: %v", err)
	}
	defer file.Close()

	file.WriteString("\xEF\xBB\xBF") // 寫入 UTF-8 BOM
	writer := csv.NewWriter(file)
	defer writer.Flush()

	// 1. 標題列 (維持原有 8 欄結構不變)
	writer.Write([]string{"技術指標", "股票代號", "名稱", "價格", "成交量", "指標值", "說明", "資料日期"})
	order := []string{"RSI", "KD", "MACD", "SMA", "Momentum", "Volume Ratio", "Bollinger"}

	// 2. 取得今日產出檔案的確切日期 (台灣時區 YYYY-MM-DD)
	todayStr := time.Now().In(taipeiLoc).Format("2006-01-02")

	for _, indicator := range order {
		stocks, ok := allTop10[indicator]
		if !ok || len(stocks) == 0 {
			writer.Write([]string{indicator, "-", "-", "-", "-", "-", "今日無符合條件個股", todayStr})
			continue
		}

		for _, stock := range stocks {
			var valueStr string
			var desc string
			instSuffix := formatInstNetBuy(stock.InstitutionalNetBuy)

			switch indicator {
			case "RSI":
				valueStr = fmt.Sprintf("%.2f", stock.RSI)
				if stock.IsRSIBuyPoint {
					if stock.RSIDays >= 1 && stock.RSIDays <= 2 {
						if stock.IsRSIRebound {
							desc = fmt.Sprintf("RSI 處於超賣低檔，目前指標數值：%.2f (已連續符合 %d 日)，目前價格低於 5 日均價:🌟 此為超跌反彈黃金買點（超跌 1~2 日且指標止跌拐頭，即將展開技術反彈）", stock.RSI, stock.RSIDays)
						} else {
							desc = fmt.Sprintf("RSI 處於超賣低檔，目前指標數值：%.2f (已連續符合 %d 日)，目前價格低於 5 日均價:🌟 此為超跌買點（超跌 1~2 日，醞釀技術性反彈，宜分批布局）", stock.RSI, stock.RSIDays)
						}
					} else {
						desc = fmt.Sprintf("RSI 處於超賣低檔，目前指標數值：%.2f (已連續符合 %d 日)，目前價格低於 5 日均價:此為超跌觀察點（已連續超跌多日，注意慣性下跌與破底接刀風險）", stock.RSI, stock.RSIDays)
					}
				} else {
					desc = fmt.Sprintf("RSI 目前指標數值：%.2f (已連續符合 %d 日)，目前價格未低於 5 日均價或未達超賣標準(<=35):非近期買點", stock.RSI, stock.RSIDays)
				}
			case "KD":
				valueStr = fmt.Sprintf("%.2f", stock.KD)
				rulePrefix := "買賣規則: KD呈現多頭攻擊且站上5MA買進，KD>80過熱注意風險。"
				if stock.IsKDBuyPoint {
					if stock.KD > 80.0 {
						desc = fmt.Sprintf("%s ⚠️ KD 高檔鈍化過熱（目前指標數值：%.2f，已連續發動 %d 日，追高風險極高）", rulePrefix, stock.KD, stock.KDDays)
					} else if stock.IsKDOversoldCross {
						desc = fmt.Sprintf("%s 🌟 此為首日黃金買點（低檔超跌金叉 K<=35，目前指標數值：%.2f，發動評分：%.1f）", rulePrefix, stock.KD, stock.KDScore)
					} else if stock.KDDays <= 1 {
						desc = fmt.Sprintf("%s 🌟 此為首日黃金買點（剛發動第 1 日，目前指標數值：%.2f，發動評分：%.1f）", rulePrefix, stock.KD, stock.KDScore)
					} else if stock.KDDays == 2 {
						desc = fmt.Sprintf("%s 🌟 此為次日黃金買點（剛發動第 2 日，目前指標數值：%.2f，發動評分：%.1f）", rulePrefix, stock.KD, stock.KDScore)
					} else {
						desc = fmt.Sprintf("%s 此為近期買點（已連續發動 %d 日，注意追高風險，目前指標數值：%.2f，發動評分：%.1f）", rulePrefix, stock.KDDays, stock.KD, stock.KDScore)
					}
				} else if stock.KD > 80.0 {
					desc = fmt.Sprintf("%s ⚠️ KD 高檔鈍化過熱（目前指標數值：%.2f，已連續發動 %d 日，追高風險極高）", rulePrefix, stock.KD, stock.KDDays)
				} else {
					desc = fmt.Sprintf("%s 非近期買點（目前指標數值：%.2f，未符合短多買點標準）", rulePrefix, stock.KD)
				}
			case "MACD":
				valueStr = fmt.Sprintf("%+.2f%%", stock.MACD)
				if stock.IsMACDBuyPoint {
					zoneText := "零軸下反彈"
					if stock.MACD > 0 {
						zoneText = "零軸上主升"
					}
					if stock.MACD > 3.0 {
						desc = fmt.Sprintf("MACD 處於多頭但正乖離過大，目前指標數值：%+.2f%% (已連續符合 %d 日)，目前價格高於 20 日均價:⚠️ MACD 高檔背離/鈍化過熱（目前指標數值：%+.2f%%，已發動多日，追高風險極高）", stock.MACD, stock.MACDDays, stock.MACD)
					} else if stock.MACDDays <= 1 {
						desc = fmt.Sprintf("MACD 處於多頭上升波段，目前指標數值：%+.2f%% (已連續符合 %d 日，%s，紅柱強度 %+.2f%%)，目前價格高於 20 日均價:🌟 此為首日黃金買點（剛發動第 1 日）", stock.MACD, stock.MACDDays, zoneText, stock.MACDHistPct)
					} else if stock.MACDDays == 2 {
						desc = fmt.Sprintf("MACD 處於多頭上升波段，目前指標數值：%+.2f%% (已連續符合 %d 日，%s，紅柱強度 %+.2f%%)，目前價格高於 20 日均價:🌟 此為次日黃金買點（剛發動第 2 日）", stock.MACD, stock.MACDDays, zoneText, stock.MACDHistPct)
					} else {
						desc = fmt.Sprintf("MACD 處於多頭上升波段，目前指標數值：%+.2f%% (已連續符合 %d 日，%s，紅柱強度 %+.2f%%)，目前價格高於 20 日均價:此為近期買點（已連續發動多日，注意追高風險）", stock.MACD, stock.MACDDays, zoneText, stock.MACDHistPct)
					}
				} else if stock.MACD > 3.0 && stock.MACDDays > 0 {
					desc = fmt.Sprintf("MACD 處於多頭但正乖離過大，目前指標數值：%+.2f%% (已連續符合 %d 日)，目前價格高於 20 日均價:⚠️ MACD 高檔背離/鈍化過熱（目前指標數值：%+.2f%%，已發動多日，追高風險極高）", stock.MACD, stock.MACDDays, stock.MACD)
				} else {
					desc = fmt.Sprintf("MACD 目前指標數值：%+.2f%% (已連續符合 %d 日)，目前價格未高於 20 日均價或非多頭紅柱:非近期買點", stock.MACD, stock.MACDDays)
				}
			case "SMA":
				valueStr = fmt.Sprintf("%.2f%%", stock.SMA)
				ma20Text := "20MA走平/上彎"
				if !stock.IsMA20Rising {
					ma20Text = "20MA仍下彎留意反壓"
				}
				if stock.IsSMABuyPoint {
					if stock.IsSMAPullbackRebound {
						desc = fmt.Sprintf("5MA 站上 20MA 多頭排列 (乖離率 %+.2f%%，%s)，目前指標數值：%+.2f%% (已連續符合 %d 日)，目前價格高於 20 日均價:🌟 此為多頭回測月線站回買點（多頭排列中途回測 20MA 守穩反彈）", stock.SMA, ma20Text, stock.SMA, stock.SMADays)
					} else if stock.SMADays <= 1 {
						desc = fmt.Sprintf("5MA 站上 20MA 多頭排列 (乖離率 %+.2f%%，%s)，目前指標數值：%+.2f%% (已連續符合 %d 日)，目前價格高於 20 日均價:🌟 此為首日黃金買點（剛發動第 1 日）", stock.SMA, ma20Text, stock.SMA, stock.SMADays)
					} else if stock.SMADays == 2 {
						desc = fmt.Sprintf("5MA 站上 20MA 多頭排列 (乖離率 %+.2f%%，%s)，目前指標數值：%+.2f%% (已連續符合 %d 日)，目前價格高於 20 日均價:🌟 此為次日黃金買點（剛發動第 2 日）", stock.SMA, ma20Text, stock.SMA, stock.SMADays)
					} else {
						desc = fmt.Sprintf("5MA 站上 20MA 多頭排列 (乖離率 %+.2f%%，%s)，目前指標數值：%+.2f%% (已連續符合 %d 日)，目前價格高於 20 日均價:此為近期買點（已連續發動多日，注意追高風險）", stock.SMA, ma20Text, stock.SMA, stock.SMADays)
					}
				} else {
					desc = fmt.Sprintf("5MA 與 20MA 均線強度：%+.2f%% (已連續符合 %d 日)，目前價格未高於 20 日均價或非多頭排列:非近期買點", stock.SMA, stock.SMADays)
				}
			case "Momentum":
				valueStr = fmt.Sprintf("%+.2f%%", stock.Momentum)
				if stock.IsMomentumBuyPoint {
					if !stock.IsMomentumUpDay {
						desc = fmt.Sprintf("近 10 日動能翻正 (漲幅 %+.2f%%)，目前指標數值：%+.2f%% (已連續符合 %d 日)，目前價格高於 10 日均價:⚠️ 扣抵翻正降級觀察（當日收黑，僅因 10 日前低基期移出翻正，留意假訊號）", stock.Momentum, stock.Momentum, stock.MomentumDays)
					} else if stock.MomentumDays <= 1 {
						desc = fmt.Sprintf("近 10 日動能強勁 (漲幅 %+.2f%%)，目前指標數值：%+.2f%% (已連續符合 %d 日)，目前價格高於 10 日均價:🌟 此為首日黃金買點（剛發動第 1 日）", stock.Momentum, stock.Momentum, stock.MomentumDays)
					} else if stock.MomentumDays == 2 {
						desc = fmt.Sprintf("近 10 日動能強勁 (漲幅 %+.2f%%)，目前指標數值：%+.2f%% (已連續符合 %d 日)，目前價格高於 10 日均價:🌟 此為次日黃金買點（剛發動第 2 日）", stock.Momentum, stock.Momentum, stock.MomentumDays)
					} else {
						desc = fmt.Sprintf("近 10 日動能向上 (漲幅 %+.2f%%)，目前指標數值：%+.2f%% (已連續符合 %d 日)，目前價格高於 10 日均價:此為近期買點（已連續發動多日，注意追高風險）", stock.Momentum, stock.Momentum, stock.MomentumDays)
					}
				} else {
					desc = fmt.Sprintf("近 10 日動能向上 (漲幅 %+.2f%%)，目前指標數值：%+.2f%% (已連續符合 %d 日)，目前價格未高於 10 日均價或動能未為正:非近期買點", stock.Momentum, stock.Momentum, stock.MomentumDays)
				}
			case "Volume Ratio", "成交量均量比策略（Volume Ratio）", "ChipRatio":
				valueStr = fmt.Sprintf("%.2f 倍", stock.VolumeRatio)
				if stock.IsVolumeRatioBuyPoint {
					isLongUpperShadow := stock.CloseLocationValue < 0.5
					isInstSell := stock.InstitutionalNetBuy < 0
					if isLongUpperShadow && isInstSell {
						desc = fmt.Sprintf("成交量帶量突破 (10 日均量比值 > 1.5 倍，CLV=%.2f)，目前指標數值：%.2f 倍 (已連續符合 %d 日):⚠️ 雙重降級觀察（爆量留長上影線避雷針且三大法人賣超，提防拉高出貨）", stock.CloseLocationValue, stock.VolumeRatio, stock.VolumeRatioDays)
					} else if isLongUpperShadow {
						desc = fmt.Sprintf("成交量帶量突破 (10 日均量比值 > 1.5 倍，CLV=%.2f)，目前指標數值：%.2f 倍 (已連續符合 %d 日):⚠️ 避雷針降級觀察（爆量留長上影線，留意隔日沖與上檔賣壓）", stock.CloseLocationValue, stock.VolumeRatio, stock.VolumeRatioDays)
					} else if isInstSell {
						desc = fmt.Sprintf("成交量帶量突破 (10 日均量比值 > 1.5 倍，CLV=%.2f)，目前指標數值：%.2f 倍 (已連續符合 %d 日):⚠️ 法人賣超降級觀察（三大法人逆勢賣超，籌碼分歧降級處理）", stock.CloseLocationValue, stock.VolumeRatio, stock.VolumeRatioDays)
					} else if stock.VolumeRatioDays <= 1 {
						desc = fmt.Sprintf("成交量帶量突破 (10 日均量比值 > 1.5 倍，跌破 10MA 或爆量長黑平倉，CLV=%.2f)，目前指標數值：%.2f 倍 (已連續符合 %d 日)，10 日均量比值大於 1.5 倍且收平/收紅:🌟 此為首日黃金買點（剛發動第 1 日）", stock.CloseLocationValue, stock.VolumeRatio, stock.VolumeRatioDays)
					} else if stock.VolumeRatioDays == 2 {
						desc = fmt.Sprintf("成交量帶量突破 (10 日均量比值 > 1.5 倍，跌破 10MA 或爆量長黑平倉，CLV=%.2f)，目前指標數值：%.2f 倍 (已連續符合 %d 日)，10 日均量比值大於 1.5 倍且收平/收紅:🌟 此為次日黃金買點（剛發動第 2 日）", stock.CloseLocationValue, stock.VolumeRatio, stock.VolumeRatioDays)
					} else {
						desc = fmt.Sprintf("成交量帶量突破 (10 日均量比值 > 1.5 倍，跌破 10MA 或爆量長黑平倉，CLV=%.2f)，目前指標數值：%.2f 倍 (已連續符合 %d 日)，10 日均量比值大於 1.5 倍且收平/收紅:此為近期買點（已連續發動多日，注意追高風險）", stock.CloseLocationValue, stock.VolumeRatio, stock.VolumeRatioDays)
					}
				} else {
					desc = fmt.Sprintf("成交量均量比值未達發動標準 (需 > 1.5 倍且當日收平/收紅)，目前指標數值：%.2f 倍 (已連續符合 %d 日)，10 日均量比未大於 1.5 倍或當日收黑:非近期買點", stock.VolumeRatio, stock.VolumeRatioDays)
				}
			case "Bollinger":
				valueStr = fmt.Sprintf("%.2f%%", stock.Bollinger)
				if stock.IsBollingerBuyPoint {
					posText := "目前價格低於布林下軌"
					if stock.Bollinger >= 0 {
						posText = "昨日跌破下軌、今日止跌站回下軌上方"
					}
					if stock.BollingerDays >= 1 && stock.BollingerDays <= 2 {
						if stock.IsBollingerRebound {
							desc = fmt.Sprintf("💥 跌破布林下軌 (乖離率 %.2f%%)，目前指標數值：%.2f%% (累計破軌 %d 日)，%s:🌟 此為超跌反彈黃金買點（跌破下軌 1~2 日且收腳止跌，即將展開均值回歸反彈）", stock.Bollinger, stock.Bollinger, stock.BollingerDays, posText)
						} else {
							desc = fmt.Sprintf("💥 跌破布林下軌 (乖離率 %.2f%%)，目前指標數值：%.2f%% (累計破軌 %d 日)，%s:🌟 此為超跌買點（跌破下軌 1~2 日，負乖離過大醞釀反彈，宜分批布局）", stock.Bollinger, stock.Bollinger, stock.BollingerDays, posText)
						}
					} else {
						desc = fmt.Sprintf("💥 跌破布林下軌 (乖離率 %.2f%%)，目前指標數值：%.2f%% (累計破軌 %d 日)，%s:此為超跌觀察點（已連續跌破下軌多日，注意慣性破底與接刀風險）", stock.Bollinger, stock.Bollinger, stock.BollingerDays, posText)
					}
				} else {
					desc = fmt.Sprintf("貼近布林下軌 (乖離率 %.2f%%)，目前指標數值：%.2f%%，目前價格未低於布林下軌:非近期買點", stock.Bollinger, stock.Bollinger)
				}
			}

			// 於說明欄尾端附註三大法人張數，不更動原有 8 欄結構
			desc += instSuffix

			// 每一列固定帶入 todayStr 作為確切日期標記
			writer.Write([]string{
				indicator,
				stock.StockID,
				stock.StockName,
				fmt.Sprintf("%.2f", stock.Price),
				strconv.Itoa(stock.Volume),
				valueStr,
				desc,
				todayStr,
			})
		}
	}

	fmt.Println("✅ CSV 匯出成功！檔名:", fileName)
	return nil
}

// =====================================================================
// 5. 主執行函式
// =====================================================================

func main() {
	fmt.Println("=== 🚀 開始執行台股 7 大策略掃描器 (已對齊主系統 4 碼普通股、50 萬股門檻、1 年期還原權息與 7 大買點公式) ===")

	// 步驟 1：取得全市場當日基礎清單 (已套用嚴格 4 碼普通股正則與 >= 500,000 股門檻)
	stocks, err := fetchStockData()
	if err != nil {
		fmt.Println("❌ 抓取資料失敗:", err)
		return
	}

	// 步驟 1-1：取得全市場三大法人最新買賣超資料並配對
	instMap := fetchInstitutionalData()
	for i := range stocks {
		if netBuy, ok := instMap[stocks[i].StockID]; ok {
			stocks[i].InstitutionalNetBuy = netBuy
		}
	}

	// 步驟 2：針對前 500 大個股進行歷史 K 線深度掃描 (全面運算各指標、連續天數與買點判定)
	scanBollingerBands(stocks)

	// 步驟 3：依各真實指標排序取 Top 10 (過熱防禦、籌碼降級與黃金買點優先排序)
	indicators := []string{"RSI", "KD", "MACD", "SMA", "Momentum", "Volume Ratio", "Bollinger"}
	allTop10 := make(map[string][]StockData)

	for _, ind := range indicators {
		stocksCopy := make([]StockData, len(stocks))
		copy(stocksCopy, stocks)

		top10 := getTop10(stocksCopy, ind)
		allTop10[ind] = top10
	}

	// 步驟 4：建立民國年日期檔名並匯出備份與固定檔名 (鎖定台灣時區)
	now := time.Now().In(taipeiLoc)
	minguoYear := now.Year() - 1911
	dateStr := fmt.Sprintf("%d%02d%02d", minguoYear, now.Month(), now.Day())

	fileName := fmt.Sprintf("Stock_TOP10_%s.csv", dateStr)
	counter := 1
	for {
		if _, err := os.Stat(fileName); os.IsNotExist(err) {
			break
		}
		fileName = fmt.Sprintf("Stock_TOP10_%s_%d.csv", dateStr, counter)
		counter++
	}

	exportToCSV(fileName, allTop10)
	exportToCSV("Stock_TOP10.csv", allTop10)

	fmt.Println("🎉 全市場真實技術指標掃描任務完成！")
}