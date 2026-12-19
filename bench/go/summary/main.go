// Reads the JSON lines run.sh writes, one per run, and the machine's description, and writes
// a Markdown report and a JSON file: one row per server and connection count, with medians
// over the runs and their spread.
package main

import (
	"bufio"
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"sort"
	"strings"
)

type load struct {
	Conns             int     `json:"conns"`
	Seconds           float64 `json:"seconds"`
	Requests          int     `json:"requests"`
	RPS               float64 `json:"rps"`
	P50us             float64 `json:"p50_us"`
	P90us             float64 `json:"p90_us"`
	P99us             float64 `json:"p99_us"`
	MaxUs             float64 `json:"max_us"`
	Errors            int64   `json:"errors"`
	Reconnects        int64   `json:"reconnects"`
	Non2xx            int64   `json:"non2xx"`
	ServerCPUs        float64 `json:"server_cpu_s"`
	ServerCtxSwitches int64   `json:"server_ctx_switches"`
	ServerRSSkB       int64   `json:"server_rss_peak_kb"`
	Threads           int64   `json:"server_threads"`
	LoadCPUs          float64 `json:"load_cpu_s"`
	DbCPUs            float64 `json:"db_cpu_s"`
	DbCtxSwitches     int64   `json:"db_ctx_switches"`
	Responses         int64   `json:"responses"`
	OtherCPUs         float64 `json:"other_cpu_s"`
	KernelCPUs        float64 `json:"kernel_threads_cpu_s"`
	SoftirqCPUs       float64 `json:"softirq_s"`
	ConnsPerAddr      []int   `json:"conns_per_addr"`
	RequestsPerAddr   []int   `json:"requests_per_addr"`
}

// The statements PostgreSQL ran over a whole run of a database server, the warm-up included.
type dbCounts struct {
	Statements float64 `json:"statements"`
	Begin      float64 `json:"begin"`
	Commit     float64 `json:"commit"`
	Rollback   float64 `json:"rollback"`
	// Transactions of the database that committed and that rolled back, implicit ones included.
	XactCommit   float64 `json:"xact_commit"`
	XactRollback float64 `json:"xact_rollback"`
}

type run struct {
	Server    string    `json:"server"`
	Run       int       `json:"run"`
	Load1     float64   `json:"load1"`
	OtherJobs int       `json:"other_jobs"`
	Alive     bool      `json:"alive"`
	DB        *dbCounts `json:"db"`
	Load      load      `json:"load"`
}

type row struct {
	Server      string  `json:"server"`
	Conns       int     `json:"conns"`
	Runs        int     `json:"runs"`
	RPS         float64 `json:"rps_median"`
	RPSMin      float64 `json:"rps_min"`
	RPSMax      float64 `json:"rps_max"`
	SpreadPct   float64 `json:"rps_spread_pct"`
	P50us       float64 `json:"p50_us_median"`
	P99us       float64 `json:"p99_us_median"`
	MaxUs       float64 `json:"max_us_median"`
	ServerCores float64 `json:"server_cpu_cores_median"`
	CPUPerReqUs float64 `json:"server_cpu_us_per_request_median"`
	CtxPerReq   float64 `json:"server_ctx_switches_per_request_median"`
	RSSMB       float64 `json:"server_rss_peak_mb_max"`
	Threads     int64   `json:"server_threads_max"`
	Reconnects  float64 `json:"reconnects_median"`
	Errors      int64   `json:"errors_total"`
	OtherCores  float64 `json:"other_cpu_cores_max"`
	Disturbed   int     `json:"disturbed_runs"`
	Crashed     int     `json:"crashed_runs"`
	// Of a database server: PostgreSQL's CPU and context switches a request, and a request's
	// statements, attempts (BEGIN) and attempts that did not commit.
	DbCPUPerReqUs    float64 `json:"db_cpu_us_per_request_median"`
	DbCtxPerReq      float64 `json:"db_ctx_switches_per_request_median"`
	StatementsPerReq float64 `json:"statements_per_request_median"`
	AttemptsPerReq   float64 `json:"attempts_per_request_median"`
	ConflictsPerReq  float64 `json:"conflicts_per_request_median"`
	DbCores          float64 `json:"db_cpu_cores_median"`
	// Of a hot-row server: requests answered 2xx a second, the share of requests answered
	// otherwise, transactions committed a second, and transactions a request and rolled back a
	// request, by pg_stat_database.
	OkRPS           float64 `json:"ok_rps_median"`
	FailedPct       float64 `json:"failed_pct_median"`
	CommitsPerSec   float64 `json:"commits_per_second_median"`
	XactsPerReq     float64 `json:"xacts_per_request_median"`
	RollbacksPerReq float64 `json:"rollbacks_per_request_median"`
	LoadCores       float64 `json:"load_cpu_cores_median"`
	// The server's processes, and the fewest and the most connections and requests a second that
	// one of them had, over every run.
	Processes  int     `json:"processes"`
	ConnsMin   int     `json:"conns_per_process_min"`
	ConnsMax   int     `json:"conns_per_process_max"`
	ProcRPSMin float64 `json:"rps_per_process_min"`
	ProcRPSMax float64 `json:"rps_per_process_max"`
}

func median(xs []float64) float64 {
	s := append([]float64(nil), xs...)
	sort.Float64s(s)
	if len(s) == 0 {
		return 0
	}
	if len(s)%2 == 1 {
		return s[len(s)/2]
	}
	return (s[len(s)/2-1] + s[len(s)/2]) / 2
}

func minMax(xs []float64) (float64, float64) {
	if len(xs) == 0 {
		return 0, 0
	}
	lo, hi := xs[0], xs[0]
	for _, x := range xs {
		lo, hi = min(lo, x), max(hi, x)
	}
	return lo, hi
}

func main() {
	machinePath := flag.String("machine", "", "a JSON file describing the machine and the settings")
	mdPath := flag.String("md", "", "where to write the Markdown report (default: standard output)")
	jsonPath := flag.String("json", "", "where to write the JSON report")
	idleCores := flag.Float64("idle-cores", 1.0, "other CPU, in cores, above which a run is disturbed")
	flag.Parse()

	machine := map[string]any{}
	if *machinePath != "" {
		data, err := os.ReadFile(*machinePath)
		if err == nil {
			err = json.Unmarshal(data, &machine)
		}
		if err != nil {
			fmt.Fprintln(os.Stderr, "machine:", err)
			os.Exit(1)
		}
	}

	type key struct {
		server string
		conns  int
	}
	var order []key
	var runs []run
	groups := map[key][]run{}
	for _, path := range flag.Args() {
		f, err := os.Open(path)
		if err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(1)
		}
		scanner := bufio.NewScanner(f)
		scanner.Buffer(make([]byte, 1<<16), 1<<20)
		for scanner.Scan() {
			var r run
			if err := json.Unmarshal(scanner.Bytes(), &r); err != nil {
				continue
			}
			k := key{r.Server, r.Load.Conns}
			if _, ok := groups[k]; !ok {
				order = append(order, k)
			}
			groups[k] = append(groups[k], r)
			runs = append(runs, r)
		}
		f.Close()
	}

	disturbed := func(r run) bool {
		return r.OtherJobs > 0 || (r.Load.Seconds > 0 && r.Load.OtherCPUs/r.Load.Seconds > *idleCores)
	}
	var rows []row
	totalDisturbed := 0
	for _, k := range order {
		rs := groups[k]
		var rps, p50, p99, mx, cores, perReq, rss, rec, other []float64
		var ctx, dbCPU, dbCtx, statements, attempts, conflicts, dbCores, loadCores []float64
		var procConns, procRPS, okRPS, failedPct, commitsPerSec, xactsPerReq, rollbacksPerReq []float64
		out := row{Server: k.server, Conns: k.conns, Runs: len(rs)}
		for _, r := range rs {
			l := r.Load
			rps = append(rps, l.RPS)
			p50 = append(p50, l.P50us)
			p99 = append(p99, l.P99us)
			mx = append(mx, l.MaxUs)
			if l.Seconds > 0 {
				cores = append(cores, l.ServerCPUs/l.Seconds)
				other = append(other, l.OtherCPUs/l.Seconds)
				dbCores = append(dbCores, l.DbCPUs/l.Seconds)
				loadCores = append(loadCores, l.LoadCPUs/l.Seconds)
				for i, n := range l.RequestsPerAddr {
					procConns = append(procConns, float64(l.ConnsPerAddr[i]))
					procRPS = append(procRPS, float64(n)/l.Seconds)
				}
			}
			if l.Requests > 0 {
				perReq = append(perReq, 1e6*l.ServerCPUs/float64(l.Requests))
				ctx = append(ctx, float64(l.ServerCtxSwitches)/float64(l.Requests))
				dbCPU = append(dbCPU, 1e6*l.DbCPUs/float64(l.Requests))
				dbCtx = append(dbCtx, float64(l.DbCtxSwitches)/float64(l.Requests))
			}
			if r.DB != nil && l.Responses > 0 {
				statements = append(statements, r.DB.Statements/float64(l.Responses))
				attempts = append(attempts, r.DB.Begin/float64(l.Responses))
				// A COMMIT of a transaction an error aborted answers ROLLBACK, and is counted as a
				// COMMIT statement: the attempts that did not commit are counted from the database's
				// committed transactions, which also count a few of other sessions (these counts',
				// autovacuum's), so at least none.
				conflicts = append(conflicts, max(0, r.DB.Begin-r.DB.XactCommit)/float64(l.Responses))
			}
			if l.Requests > 0 {
				failed := float64(l.Non2xx) / float64(l.Requests)
				failedPct = append(failedPct, 100*failed)
				okRPS = append(okRPS, l.RPS*(1-failed))
			}
			if r.DB != nil && l.Responses > 0 {
				commitsPerSec = append(commitsPerSec, r.DB.XactCommit/float64(l.Responses)*l.RPS)
				xactsPerReq = append(xactsPerReq, (r.DB.XactCommit+r.DB.XactRollback)/float64(l.Responses))
				rollbacksPerReq = append(rollbacksPerReq, r.DB.XactRollback/float64(l.Responses))
			}
			rss = append(rss, float64(l.ServerRSSkB)/1024)
			rec = append(rec, float64(l.Reconnects))
			out.Threads = max(out.Threads, l.Threads)
			out.Processes = max(out.Processes, len(l.RequestsPerAddr))
			out.Errors += l.Errors + l.Non2xx
			if disturbed(r) {
				out.Disturbed++
			}
			if !r.Alive {
				out.Crashed++
			}
		}
		totalDisturbed += out.Disturbed
		out.RPS = median(rps)
		out.RPSMin, out.RPSMax = minMax(rps)
		if out.RPS > 0 {
			out.SpreadPct = 100 * (out.RPSMax - out.RPSMin) / out.RPS
		}
		out.P50us, out.P99us, out.MaxUs = median(p50), median(p99), median(mx)
		out.ServerCores, out.CPUPerReqUs, out.CtxPerReq = median(cores), median(perReq), median(ctx)
		out.DbCPUPerReqUs, out.DbCtxPerReq = median(dbCPU), median(dbCtx)
		out.StatementsPerReq, out.AttemptsPerReq = median(statements), median(attempts)
		out.ConflictsPerReq = median(conflicts)
		out.DbCores, out.LoadCores = median(dbCores), median(loadCores)
		out.OkRPS, out.FailedPct, out.CommitsPerSec = median(okRPS), median(failedPct), median(commitsPerSec)
		out.XactsPerReq, out.RollbacksPerReq = median(xactsPerReq), median(rollbacksPerReq)
		connsMin, connsMax := minMax(procConns)
		out.ConnsMin, out.ConnsMax = int(connsMin), int(connsMax)
		out.ProcRPSMin, out.ProcRPSMax = minMax(procRPS)
		_, out.RSSMB = minMax(rss)
		out.Reconnects = median(rec)
		_, out.OtherCores = minMax(other)
		rows = append(rows, out)
	}

	var md strings.Builder
	fmt.Fprintf(&md, "# HTTP benchmark\n\n")
	keys := make([]string, 0, len(machine))
	for k := range machine {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	for _, k := range keys {
		fmt.Fprintf(&md, "- %s: %v\n", k, machine[k])
	}
	fmt.Fprintf(&md, "\n")
	if totalDisturbed > 0 {
		fmt.Fprintf(&md, "**%d of %d runs were disturbed** (another job on the machine, or more than %.1f cores of other CPU): their numbers are not results.\n\n",
			totalDisturbed, len(runs), *idleCores)
	}
	fmt.Fprintln(&md, "| server | conns | runs | req/s (median) | req/s (min–max) | spread % | p50 µs | p99 µs | max µs | server CPU (cores) | CPU µs/req | ctx switches/req | peak RSS MB | threads | reconnects | errors | load generator CPU (cores) | other CPU (cores, max) | disturbed | crashed |")
	fmt.Fprintln(&md, "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
	databases, several := false, false
	for _, r := range rows {
		fmt.Fprintf(&md, "| %s | %d | %d | %.0f | %.0f–%.0f | %.1f | %.0f | %.0f | %.0f | %.2f | %.1f | %.1f | %.1f | %d | %.0f | %d | %.2f | %.2f | %d | %d |\n",
			r.Server, r.Conns, r.Runs, r.RPS, r.RPSMin, r.RPSMax, r.SpreadPct, r.P50us, r.P99us, r.MaxUs,
			r.ServerCores, r.CPUPerReqUs, r.CtxPerReq, r.RSSMB, r.Threads, r.Reconnects, r.Errors, r.LoadCores, r.OtherCores,
			r.Disturbed, r.Crashed)
		databases = databases || r.StatementsPerReq > 0
		several = several || r.Processes > 1
	}
	if several {
		fmt.Fprintf(&md, "\nThe servers of several processes. Peak RSS and threads above are summed over the processes. The fewest and the most connections and requests a second that one process had are over every run.\n\n")
		fmt.Fprintln(&md, "| server | conns | processes | conns a process (min–max) | req/s a process (min–max) | peak RSS MB a process |")
		fmt.Fprintln(&md, "| --- | ---: | ---: | ---: | ---: | ---: |")
		for _, r := range rows {
			if r.Processes > 1 {
				fmt.Fprintf(&md, "| %s | %d | %d | %d–%d | %.0f–%.0f | %.1f |\n",
					r.Server, r.Conns, r.Processes, r.ConnsMin, r.ConnsMax, r.ProcRPSMin, r.ProcRPSMax,
					r.RSSMB/float64(r.Processes))
			}
		}
	}
	if databases {
		fmt.Fprintf(&md, "\nThe database servers. Statements, attempts (`BEGIN`) and conflicts (attempts that did not commit) are PostgreSQL's counts over a whole run, a request.\n\n")
		fmt.Fprintln(&md, "| server | conns | req/s | server CPU µs/req | PostgreSQL CPU µs/req | PostgreSQL CPU (cores) | server ctx switches/req | PostgreSQL ctx switches/req | statements/req | attempts/req | conflicts/req |")
		fmt.Fprintln(&md, "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
		for _, r := range rows {
			if r.StatementsPerReq > 0 {
				fmt.Fprintf(&md, "| %s | %d | %.0f | %.1f | %.1f | %.2f | %.1f | %.1f | %.2f | %.3f | %.3f |\n",
					r.Server, r.Conns, r.RPS, r.CPUPerReqUs, r.DbCPUPerReqUs, r.DbCores, r.CtxPerReq, r.DbCtxPerReq,
					r.StatementsPerReq, r.AttemptsPerReq, r.ConflictsPerReq)
			}
		}
	}
	hot := false
	for _, r := range rows {
		hot = hot || strings.HasPrefix(r.Server, "hot-")
	}
	if hot {
		fmt.Fprintf(&md, "\nThe hot-row servers. ok req/s is the requests answered 2xx a second; failed is the share answered otherwise; commits/s, transactions and rollbacks a request are pg_stat_database's, implicit transactions included.\n\n")
		fmt.Fprintln(&md, "| server | conns | ok req/s | failed % | commits/s | xacts/req | rollbacks/req | p50 ms | p99 ms |")
		fmt.Fprintln(&md, "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
		for _, r := range rows {
			if strings.HasPrefix(r.Server, "hot-") {
				fmt.Fprintf(&md, "| %s | %d | %.0f | %.1f | %.0f | %.2f | %.2f | %.2f | %.1f |\n",
					r.Server, r.Conns, r.OkRPS, r.FailedPct, r.CommitsPerSec, r.XactsPerReq, r.RollbacksPerReq,
					r.P50us/1000, r.P99us/1000)
			}
		}
	}
	if *mdPath == "" {
		fmt.Print(md.String())
	} else if err := os.WriteFile(*mdPath, []byte(md.String()), 0o644); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}

	if *jsonPath != "" {
		data, err := json.MarshalIndent(map[string]any{
			"machine": machine, "disturbed_runs": totalDisturbed, "rows": rows, "runs": runs,
		}, "", "  ")
		if err == nil {
			err = os.WriteFile(*jsonPath, append(data, '\n'), 0o644)
		}
		if err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(1)
		}
	}
}
