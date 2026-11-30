// A minimal keep-alive HTTP/1.1 load generator: N connections, each sending one GET at a
// time for a fixed duration. Connection n goes to address n modulo the number of addresses. A server that closes a connection (Connection: close, or EOF
// between responses) is dialed again, and the reconnect is counted.
package main

import (
	"bufio"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"math/rand/v2"
	"net"
	"os"
	"sort"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"time"
)

type result struct {
	Conns      int     `json:"conns"`
	Seconds    float64 `json:"seconds"`
	Requests   int     `json:"requests"`
	RPS        float64 `json:"rps"`
	P50us      float64 `json:"p50_us"`
	P90us      float64 `json:"p90_us"`
	P99us      float64 `json:"p99_us"`
	MaxUs      float64 `json:"max_us"`
	Errors     int64   `json:"errors"`
	Reconnects int64   `json:"reconnects"`
	Non2xx     int64   `json:"non2xx"`
	// One entry an address: the connections that were answered in the window, and their requests.
	ConnsPerAddr    []int `json:"conns_per_addr"`
	RequestsPerAddr []int `json:"requests_per_addr"`
	// Measured over the same window as the requests, when -pid is given, and summed over its
	// processes.
	ServerCPUs        float64 `json:"server_cpu_s"`
	ServerCtxSwitches int64   `json:"server_ctx_switches"`
	ServerRSSkB       int64   `json:"server_rss_peak_kb"`
	Threads           int64   `json:"server_threads"`
	LoadCPUs          float64 `json:"load_cpu_s"`
	// The process -db-pid names and its children, over the same window: PostgreSQL.
	DbCPUs        float64 `json:"db_cpu_s"`
	DbCtxSwitches int64   `json:"db_ctx_switches"`
	// Every response read, the warm-up's included: what PostgreSQL's counts over the whole run
	// are divided by.
	Responses int64 `json:"responses"`
	// CPU time spent on the -cpus set by anything but the server, the database, this process and the
	// kernel's threads: other jobs on the machine. Kernel threads are counted on every CPU, so
	// this is exact when -cpus covers the machine. Softirq time is apart from all of these.
	OtherCPUs         float64 `json:"other_cpu_s"`
	KernelThreadsCPUs float64 `json:"kernel_threads_cpu_s"`
	SoftirqCPUs       float64 `json:"softirq_s"`
}

// procStat is what the operating system counts for one process since it began.
type procStat struct {
	cpu         float64 // seconds, user and system
	ctxSwitches int64
	rssPeakKB   int64
	threads     int64
}

// treeStats is the counters of the processes and of their children, by pid.
func treeStats(pids []int) map[int]procStat {
	out := map[int]procStat{}
	for _, pid := range pids {
		for _, p := range append(childPids(pid), pid) {
			out[p] = processStat(p)
		}
	}
	return out
}

// pidList parses "12,34"; a pid of 0 names no process.
func pidList(s string) ([]int, error) {
	var out []int
	for _, part := range strings.Split(s, ",") {
		pid, err := strconv.Atoi(part)
		if err != nil {
			return nil, err
		}
		if pid != 0 {
			out = append(out, pid)
		}
	}
	return out, nil
}

// since sums what the processes of after did since before. One that began in between counts
// from its start, and one that ended in between is not counted.
func since(before, after map[int]procStat) (cpu float64, ctxSwitches int64) {
	for pid, a := range after {
		cpu += a.cpu - before[pid].cpu
		ctxSwitches += a.ctxSwitches - before[pid].ctxSwitches
	}
	return cpu, ctxSwitches
}

// The largest response body the load generator reads; a benchmark server answers a few bytes.
const maxBodyBytes = 16 << 20

// cpuList parses a list such as "0-3,8,10-11" into a set; empty means every CPU.
func cpuList(s string) (map[int]bool, error) {
	if s == "" {
		return nil, nil
	}
	set := map[int]bool{}
	for _, part := range strings.Split(s, ",") {
		lo, hi, isRange := strings.Cut(part, "-")
		a, err := strconv.Atoi(lo)
		if err != nil {
			return nil, err
		}
		b := a
		if isRange {
			if b, err = strconv.Atoi(hi); err != nil {
				return nil, err
			}
		}
		for c := a; c <= b; c++ {
			set[c] = true
		}
	}
	return set, nil
}

func selfCPU() time.Duration {
	var ru syscall.Rusage
	syscall.Getrusage(syscall.RUSAGE_SELF, &ru)
	return time.Duration(ru.Utime.Nano() + ru.Stime.Nano())
}

// readResponse reads one response and says whether the connection stays open.
func readResponse(r *bufio.Reader) (status int, keep bool, err error) {
	line, err := r.ReadSlice('\n')
	if err != nil {
		return 0, false, err
	}
	fields := strings.Fields(string(line))
	if len(fields) < 2 {
		return 0, false, fmt.Errorf("bad status line %q", line)
	}
	status, err = strconv.Atoi(fields[1])
	if err != nil {
		return 0, false, err
	}
	keep = true
	length := -1
	chunked := false
	for {
		h, err := r.ReadSlice('\n')
		if err != nil {
			return 0, false, err
		}
		if len(h) <= 2 {
			break
		}
		colon := strings.IndexByte(string(h), ':')
		if colon < 0 {
			continue
		}
		name := strings.ToLower(string(h[:colon]))
		value := strings.TrimSpace(string(h[colon+1:]))
		switch name {
		case "content-length":
			n, err := strconv.ParseUint(value, 10, 32)
			if err != nil || n > maxBodyBytes {
				return 0, false, fmt.Errorf("bad or oversized Content-Length %q", value)
			}
			length = int(n)
		case "connection":
			if strings.EqualFold(value, "close") {
				keep = false
			}
		case "transfer-encoding":
			chunked = strings.Contains(strings.ToLower(value), "chunked")
		}
	}
	switch {
	case chunked:
		for {
			sizeLine, err := r.ReadString('\n')
			if err != nil {
				return 0, false, err
			}
			size, err := strconv.ParseUint(strings.TrimSpace(strings.SplitN(sizeLine, ";", 2)[0]), 16, 32)
			if err != nil {
				return 0, false, err
			}
			if size > maxBodyBytes {
				return 0, false, fmt.Errorf("chunk of %d bytes is over the limit of %d", size, maxBodyBytes)
			}
			if _, err := r.Discard(int(size) + 2); err != nil {
				return 0, false, err
			}
			if size == 0 {
				break
			}
		}
	case length >= 0:
		if _, err := r.Discard(length); err != nil {
			return 0, false, err
		}
	default:
		io.Copy(io.Discard, r)
		keep = false
	}
	return status, keep, nil
}

func main() {
	addr := flag.String("addr", "127.0.0.1:8090", "server addresses, separated by commas")
	conns := flag.Int("c", 16, "connections")
	duration := flag.Duration("d", 10*time.Second, "measured duration")
	warmup := flag.Duration("warmup", time.Second, "unmeasured time before the measurement")
	path := flag.String("path", "/", "request path; {conn} is the connection's number, from 0, and {key} a key drawn for each request")
	keys := flag.Int("keys", 1, "the keys {key} is drawn from: 0 to keys - 1")
	zipf := flag.Float64("zipf", 0, "draw {key} with Zipf's law of this exponent, above 1; 0 draws it uniformly")
	asJSON := flag.Bool("json", false, "print one JSON line")
	pid := flag.String("pid", "0", "the server's processes, separated by commas, whose CPU time, context switches and peak RSS to measure")
	dbPid := flag.String("db-pid", "0", "a database's first process, whose CPU time and context switches, with its children's, to measure")
	cpus := flag.String("cpus", "", "the CPUs to measure other work on, as 0-3,8 (default all)")
	closeEach := flag.Bool("close", false, "ask the server to close after each response: a connection a request")
	flag.Parse()
	cpuSet, err := cpuList(*cpus)
	if err != nil {
		fmt.Fprintln(os.Stderr, "bad -cpus:", err)
		os.Exit(2)
	}
	serverPids, err := pidList(*pid)
	if err != nil {
		fmt.Fprintln(os.Stderr, "bad -pid:", err)
		os.Exit(2)
	}
	dbPids, err := pidList(*dbPid)
	if err != nil {
		fmt.Fprintln(os.Stderr, "bad -db-pid:", err)
		os.Exit(2)
	}
	addrs := strings.Split(*addr, ",")

	var errorCount, reconnects, non2xx, responses atomic.Int64
	var measuring atomic.Bool
	var stop atomic.Bool
	latencies := make([][]time.Duration, *conns)
	var wg sync.WaitGroup
	for w := 0; w < *conns; w++ {
		wg.Add(1)
		go func(w int) {
			defer wg.Done()
			own := make([]time.Duration, 0, 1<<16)
			connection := ""
			if *closeEach {
				connection = "Connection: close\r\n"
			}
			target := strings.ReplaceAll(*path, "{conn}", strconv.Itoa(w))
			rest := " HTTP/1.1\r\nHost: 127.0.0.1\r\nUser-Agent: lanesbench\r\n" + connection + "\r\n"
			request := []byte("GET " + target + rest)
			drawn := strings.Contains(target, "{key}")
			rng := rand.New(rand.NewPCG(uint64(w), 0x9e3779b97f4a7c15))
			var z *rand.Zipf
			if *zipf > 1 {
				z = rand.NewZipf(rng, *zipf, 1, uint64(max(*keys, 1)-1))
			}
			draw := func() int {
				if z != nil {
					return int(z.Uint64())
				}
				return rng.IntN(max(*keys, 1))
			}
			var conn net.Conn
			var reader *bufio.Reader
			dial := func() bool {
				if conn != nil {
					conn.Close()
				}
				c, err := net.Dial("tcp", addrs[w%len(addrs)])
				if err != nil {
					errorCount.Add(1)
					time.Sleep(10 * time.Millisecond)
					conn = nil
					return false
				}
				c.(*net.TCPConn).SetNoDelay(true)
				conn, reader = c, bufio.NewReaderSize(c, 16384)
				return true
			}
			for !stop.Load() {
				if conn == nil && !dial() {
					continue
				}
				if drawn {
					request = []byte("GET " + strings.ReplaceAll(target, "{key}", strconv.Itoa(draw())) + rest)
				}
				start := time.Now()
				if _, err := conn.Write(request); err != nil {
					if measuring.Load() {
						reconnects.Add(1)
					}
					conn.Close()
					conn = nil
					continue
				}
				status, keep, err := readResponse(reader)
				elapsed := time.Since(start)
				if err != nil {
					if measuring.Load() && !stop.Load() {
						if errors.Is(err, io.EOF) {
							reconnects.Add(1)
						} else {
							errorCount.Add(1)
						}
					}
					conn.Close()
					conn = nil
					continue
				}
				responses.Add(1)
				if measuring.Load() && !stop.Load() {
					own = append(own, elapsed)
					if status < 200 || status >= 300 {
						non2xx.Add(1)
					}
					if !keep {
						reconnects.Add(1)
					}
				}
				if !keep {
					conn.Close()
					conn = nil
				}
			}
			if conn != nil {
				conn.Close()
			}
			latencies[w] = own
		}(w)
	}
	time.Sleep(*warmup)
	serverBefore, dbBefore, selfBefore := treeStats(serverPids), treeStats(dbPids), selfCPU()
	kernelBefore := kernelThreadsCPU()
	busyBefore, softBefore := machineCPU(cpuSet)
	measuring.Store(true)
	began := time.Now()
	time.Sleep(*duration)
	stop.Store(true)
	seconds := time.Since(began).Seconds()
	busyAfter, softAfter := machineCPU(cpuSet)
	kernelAfter := kernelThreadsCPU()
	serverAfter, dbAfter, selfAfter := treeStats(serverPids), treeStats(dbPids), selfCPU()
	wg.Wait()
	loadCPU := (selfAfter - selfBefore).Seconds()

	var all []time.Duration
	connsPerAddr, requestsPerAddr := make([]int, len(addrs)), make([]int, len(addrs))
	for w, l := range latencies {
		all = append(all, l...)
		requestsPerAddr[w%len(addrs)] += len(l)
		if len(l) > 0 {
			connsPerAddr[w%len(addrs)]++
		}
	}
	sort.Slice(all, func(i, j int) bool { return all[i] < all[j] })
	pct := func(p float64) float64 {
		if len(all) == 0 {
			return 0
		}
		i := int(p * float64(len(all)-1))
		return float64(all[i].Nanoseconds()) / 1000
	}
	res := result{
		Conns: *conns, Seconds: seconds, Requests: len(all), RPS: float64(len(all)) / seconds,
		P50us: pct(0.50), P90us: pct(0.90), P99us: pct(0.99), MaxUs: pct(1),
		Errors: errorCount.Load(), Reconnects: reconnects.Load(), Non2xx: non2xx.Load(),
		LoadCPUs:          loadCPU,
		KernelThreadsCPUs: kernelAfter - kernelBefore,
		SoftirqCPUs:       softAfter - softBefore,
		Responses:         responses.Load(),
		ConnsPerAddr:      connsPerAddr,
		RequestsPerAddr:   requestsPerAddr,
	}
	res.ServerCPUs, res.ServerCtxSwitches = since(serverBefore, serverAfter)
	res.DbCPUs, res.DbCtxSwitches = since(dbBefore, dbAfter)
	for _, p := range serverPids {
		res.ServerRSSkB += serverAfter[p].rssPeakKB
		res.Threads += serverAfter[p].threads
	}
	res.OtherCPUs = busyAfter - busyBefore - loadCPU - res.KernelThreadsCPUs - res.ServerCPUs - res.DbCPUs
	if *asJSON {
		json.NewEncoder(os.Stdout).Encode(res)
		return
	}
	fmt.Printf("%d connections, %.1f s: %d requests, %.0f req/s\n", res.Conns, res.Seconds, res.Requests, res.RPS)
	fmt.Printf("latency p50 %.0f us, p90 %.0f us, p99 %.0f us, max %.0f us\n", res.P50us, res.P90us, res.P99us, res.MaxUs)
	fmt.Printf("errors %d, reconnects %d, non-2xx %d\n", res.Errors, res.Reconnects, res.Non2xx)
	fmt.Printf("CPU s: server %.2f, database %.2f, load generator %.2f, kernel threads %.2f, other %.2f, softirq %.2f\n",
		res.ServerCPUs, res.DbCPUs, res.LoadCPUs, res.KernelThreadsCPUs, res.OtherCPUs, res.SoftirqCPUs)
	fmt.Printf("context switches: server %d, database %d\n", res.ServerCtxSwitches, res.DbCtxSwitches)
}
