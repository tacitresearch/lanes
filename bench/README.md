# HTTP benchmark

How fast Lean's IO stack and Lanes serve HTTP next to Go's `net/http`, and where the time goes.
A hello-world server answers `GET /` with `hello\n`, and a database server answers each request
with one transaction on PostgreSQL. A keep-alive load generator holds N connections, each
sending one request at a time, for a fixed time, and measures requests a second and latency.

Numbers from a shared or small machine are no results: run it on the warm runner machine
through the workflow.

## The servers

`servers.sh` holds the commands. `run.sh` with no argument runs the hello-world servers.

- `go1`: Go `net/http` with `GOMAXPROCS=1` (`go/hello/main.go`).
- `go`: Go `net/http` with `GOMAXPROCS` the server's CPUs, Go's default.
- `tcp`: `Std.Net` TCP on libuv, a task per connection and a fixed response per request head,
  with no HTTP parsing (`TcpHello.lean`). It is the floor under `Std.Http`.
- `tcp-park`: `tcp` with its main thread asleep rather than waiting on a task.
- `std`: `Std.Http.Server` with its default configuration, which closes a connection after 100
  requests (`StdHello.lean`).
- `std-unlimited`: `std` with no limit of requests per connection.
- `lanes`: `Lanes.Http.App.respond` answering each request with `hello\n`, on one loop (`LanesHello.lean`).
- `lanes-handler`: `Http.App.serve` on `Postgres.Database.store` with an empty
  `DbM` transaction (`LanesDb.lean`). It is the path of the database servers with nothing sent to
  PostgreSQL, on loops (`Http.serveDispatch`), `CORES` of them.
- `lanes-handler-arrive`: `lanes-handler` with an `arrive` that does nothing, run off the core's
  thread for every request, on `OFFLOAD` threads (1, the default, or as many as the cores when 0): the
  cost of work in IO before a request. On the bench machine (64 CPUs, 32 cores for the server),
  3 runs of 10 s each, in requests a second:

  | connections | a thread per call | 32 threads | 1 thread | no `arrive` |
  | ---: | ---: | ---: | ---: | ---: |
  | 16 | 12,081 | 19,930 | 164,594 | 298,342 |
  | 64 | 13,567 | 73,540 | 156,594 | 757,196 |
  | 256 | refused | 111,383 | 164,345 | 1,232,194 |

  - A thread per call is the earlier offload, whose bound of 64 calls refused most requests at
    256 connections.
  - 32 threads cost 420 µs of CPU and 48 context switches a request at 16 connections: idle
    threads contend for the queue. 1 thread costs 50 µs and 2.5 switches.
- `lanes-par`: `lanes` on `CORES` loops.

The database servers answer each request with one transaction on PostgreSQL at `SERIALIZABLE`.
`run.sh` runs them when they are named, and starts a PostgreSQL for them.

- `lanes-db-read`: `Http.App.serve`, on loops (`CORES` of them), and one `DbM` `QueryM`
  `get` of the connection's own row (`LanesDb.lean`).
- `lanes-db-write`: a `DbM` `TxnM` `get` and `upsert` of the connection's own row.
- `lanes-db-contend`: `lanes-db-write` with one row for every connection.
- `lanes-db-read-live`: `lanes-db-read` as a live route (`docs/LIVE.md`): each read also reads
  its snapshot and encrypts a watch token, on the core's loop.
- `lanes-db-write-live`: `lanes-db-write` on a live table: each write also inserts a row of its
  changes before `COMMIT` (`Live.announcement`), and the instance reads them every 50 ms. Run at
  several connection counts, it is the cost of announcing at those write rates.
- `go-db-read`, `go-db-write`, `go-db-contend`: the same routes on `net/http` and a pgx pool
  (`go/db/main.go`).
- `go-db-read-exec`, `go-db-write-exec`: Go parsing each statement at each use.
- `go-db-read-pipe`, `go-db-write-pipe`: `-exec` with fewer round trips.
- `go-db-read-begin`, `go-db-write-begin`: `go-db-*` with `BEGIN` sent with the first statement.
  These match Lanes' driver round trips and prepared statements (2 round trips a read and 3 a
  write), except that `go/db/main.go` runs `BEGIN ISOLATION LEVEL SERIALIZABLE` (read-write) for
  both reads and writes, whereas `lanes-db-read` uses read-only `QueryM` and runs
  `BEGIN ISOLATION LEVEL SERIALIZABLE READ ONLY`. `pg_stat_statements` does not count a `BEGIN`
  that pgx runs as a prepared statement in a batch, so these rows show 2.00 and 3.00 statements
  and no attempts; the transaction is open and serializable all the same.

What the database servers share:

- The table has 1,100,000 rows of two `bigint` columns, and connection `k`'s row is row
  `1000 * k`. `SERIALIZABLE` locks what a transaction read by page, so rows of one page conflict
  as one row does.
- Both pools hold at most `POOL` (64) connections. A Lanes process keeps up to `WAITING` (1,024)
  requests waiting for one, where `Pool.Config.waiting_max` is 100 by default and a request
  past it is answered `503`. pgx's pool has no such bound.
- pgx prepares a statement once per connection by default, and so does Lanes' driver
  (`Statement.prepare`). `-exec` makes pgx send `Parse` with each use.
- `-pipe` sends `BEGIN` with the first statement and `COMMIT` with the last statement whose
  answer nothing later needs: 1 round trip for the read and 2 for the write.
- Lanes' driver sends `BEGIN` with the first statement (`Request.beginThen`): 2 round trips for
  the read and 3 for the write. `go-db-*` and `-exec` send each statement alone: 3 and 4.
- Both retry a serialization failure as `Lanes/Db/Retry.lean` says: 5 attempts, a backoff from
  10 ms doubled up to 200 ms.

What the Lanes servers are given:

- `CORES` is 0 by default, as many loops as the process has CPUs. `servers.sh` reads it from the
  environment.
- The database application uses `QueryM` for `.read` (`LanesDb.lean`), so `lanes-db-read` and
  `lanes-db-read-live` run `BEGIN ISOLATION LEVEL SERIALIZABLE READ ONLY` (whereas `go/db/main.go`
  uses read-write `SERIALIZABLE` transactions for both reads and writes). It has no `counts` and
  no access log.
- `lanes*` run whatever `Lanes.Http.serve` is on the commit
  measured.

`<server>-x<N>` is N processes of a server, for any server: `lanes-x4`, `lanes-db-read-x16`.

- Each process listens on its own port. The load generator sends connection `n` to process
  `n mod N`, so no balancer is in the path.
- Each process is pinned to its own CPUs, an Nth of the server's, and has as many Lean threads.
- The N pools share `POOL`: each holds at most `POOL / N` connections.
- The report sums CPU, context switches, peak RSS and threads over the processes. A second table
  gives the connections and the requests a second of the process that had the fewest and of the
  one that had the most.

### Hot rows

The servers `hot-<impl>-<workload>` measure ways of serving writes to a few rows (issue #533).
Each request adds one to a key's counter and answers its new value, at `SERIALIZABLE`
(`/hot/` in `go/db/main.go`). `HOT_IMPLS` and `HOT_WORKLOADS` of `servers.sh` list the active Go
targets; the earlier Lean hot-row prototypes (`benchHot`) were removed when hot-row lanes were
pruned, while their historical results remain in the Results section below.

- `go`, `golaneN`, `goinc`, `goincbatchN`: Go implementations on `net/http` + pgx, with optional
  per-key lane batching (`golaneN`) and single-statement `UPDATE … RETURNING` (`goinc`, `goincbatchN`).
- Workloads: `one` key; `eight`, drawn uniformly for each request; `zipf`, 1,024 keys drawn by
  Zipf's law of exponent 1.1; `apart`, each connection its own key. The load generator draws
  `{key}` (`-keys`, `-zipf`).
- The report's last table gives the requests answered 2xx a second, the share answered
  otherwise, and transactions committed and rolled back by `pg_stat_database`.

## What is measured

For each server, at 1, 16 and 64 connections, three runs of 10 s after a 1 s warm-up, each run
a fresh server process on a fresh port. The table gives medians over the runs and the spread of
the rate (lowest, highest, and (highest − lowest) / median):

- requests a second; latency p50, p99 and max, from the load generator's clock around each
  request; reconnects (a server that closes a kept-alive connection) and errors;
- the server's CPU time over the measured window, as cores and as µs a request
  (`/proc/<pid>/stat`), its context switches a request, its peak RSS (`VmHWM`) and its threads;
- the load generator's own CPU time, as cores: near the number of its CPUs, it is the limit;
- for a database server, the CPU time and the context switches of PostgreSQL's processes over
  the same window, and what PostgreSQL's `pg_stat_statements` counted over the whole run: the
  statements, the attempts (`BEGIN`) and the conflicts (attempts that did not commit), each a
  request;
- other CPU: the CPU time spent on the server's and the load generator's CPUs by anything but
  the two and the kernel's threads, and how many other GitHub Actions jobs were on the machine.
  A run with another job, or with more than `IDLE_CORES` (1) cores of other CPU, is marked
  disturbed and the report says so above the table.

How the processes are placed:

- The server and the load generator are pinned with `taskset` to disjoint CPUs: by default the
  first and the second half of the CPUs the script may use (32 and 32 on a c7a.16xlarge).
- For a database server PostgreSQL takes the second half of the load generator's CPUs
  (`DB_CPUS`) and the load generator keeps the first half.
- Go sizes `GOMAXPROCS` from its affinity mask. Lean's runtime sizes its thread pool from the
  machine's CPU count, so `run.sh` sets `LEAN_NUM_THREADS` to the number of a server process's
  CPUs unless it is set.
- `run.sh` raises its limit of open files to the hard limit, which the servers inherit.

`run.sh` writes `results/<date>-<commit>.md` (the table, under the machine and the settings),
`results/<date>-<commit>.json` (the same, and every run) and `.jsonl` (one line a run, as the
load generator gave it). `results/` is not committed.

## Running it

Locally (Lean's toolchain, Go 1.24 or later, `taskset`; for the database servers PostgreSQL's
binaries on `PATH` or in `/usr/lib/postgresql/<version>/bin`, with `pg_stat_statements`, and a
user other than root):

```bash
mkdir -p bench/.lake && ln -sfn ../../.lake/packages bench/.lake/packages   # once: the repository's packages
bench/run.sh                                          # the hello-world servers, about 20 minutes
RUNS=1 SECONDS_EACH=2 bench/run.sh go std lanes       # a quick look at some servers
SERVER_CPUS=0-7 LOAD_CPUS=8-15 CONNS="16" bench/run.sh lanes-par
bench/run.sh go lanes go-db-write lanes-db-write      # database servers run when named
```

On macOS `run.sh` runs without `taskset`: nothing is pinned, the CPU lists only size
`LEAN_NUM_THREADS`, and other CPU is everything else on the machine. The load generator reads
CPU time and context switches from `proc_pidinfo` there. Such numbers are no results: only
ratios and counts a request mean something.

The settings are in the head of `run.sh`: `RUNS`, `SECONDS_EACH`, `WARMUP_SECONDS`, `CONNS`,
`CLOSE` (a connection a request),
`SERVER_CPUS`, `LOAD_CPUS`, `DB_CPUS`, `POOL`, `WAITING`, `IDLE_CORES`, `IDLE_WAIT_MINUTES`,
`REQUIRE_IDLE`, `BUILD` and `LEAN_NUM_THREADS`. It builds the Go programs into `.build/` and
the Lean ones with Lake. `bench/` is a Lake package of its own that requires Lanes at `..` and
uses the repository's `.lake/packages`, so its `lake-manifest.json` must pin what the
repository's pins (`run.sh` checks; after a dependency bump, copy the pins).

`profile.sh` looks inside one server under load: `threads` (CPU seconds of each thread),
`syscalls` (system calls a request, from `strace`), `callgrind` (instructions a request by
function), `perf` (context switches a request and the hottest functions; `PERF` names the
binary) and, on macOS, `sample` (shares of the CPU by owner, from `sample`'s call stacks and
`sample_shares.py`). For example `bench/profile.sh syscalls lanes 16 5`.

Through GitHub: **Actions → Bench → Run workflow** (`.github/workflows/bench.yml`), or
`gh workflow run bench.yml -f seconds=10 -f runs=3`. Inputs: `seconds`, `runs`, `servers` (all
when empty), `conns` (1, 16 and 64 when empty), `settings` (others of `run.sh`, as
`POOL=96 DB_CPUS=40-63`), `require-idle` (on), `idle-wait-minutes` (30), `lean-threads` (a
process's CPUs when empty) and `hosted`. It runs where the mutation gate runs
(`.github/runners/README.md`): with the AWS variables set, on the warm machine, which it starts and, when
no other run needs it, stops. The report is in the run's summary and in the artifact
`bench-<run>-<attempt>`.

The warm machine has 16 runners, and the others may take jobs while the benchmark runs. With
`require-idle`, `run.sh` waits for the machine to have no other job and at most a core of
other CPU, fails if it does not within `idle-wait-minutes`, and fails at the end if any run was
disturbed; the report is uploaded either way. Two runs of the benchmark never overlap (one
concurrency group). A machine launched for the run (`LANES_AWS_INSTANCE_TYPE`) has no other
jobs. On `ubuntu-latest` (4 vCPUs) the workflow runs, but its numbers are no results.

## Results

The warm machine is a c7a.16xlarge (64 vCPUs). Each result is three runs of 10 s after a 1 s
warm-up, medians.

### One process is 4.7 times behind Go on hello-world at 64 connections

2026-11-29, commit 0f061d5efcf0, the warm machine, idle.

- The server is pinned to 32 CPUs, the load generator to 16 and PostgreSQL 16.15 to 16.
- `POOL` is 64 and `LEAN_NUM_THREADS` 32.

Requests a second at 1 / 16 / 64 connections:

| server | req/s | server CPU µs/req at 64 | server cores at 64 |
| --- | --- | ---: | ---: |
| `go` | 29,439 / 126,007 / 139,989 | 92 | 12.9 |
| `lanes` | 10,405 / 34,432 / 29,861 | 117 | 3.5 |
| `go-db-read` | 6,950 / 39,482 / 122,916 | 188 | 23.2 |
| `lanes-db-read` | 2,759 / 6,215 / 6,590 | 734 | 4.8 |
| `lanes-db-read-runtime` | 2,387 / 5,628 / 6,279 | 1,002 | 6.3 |
| `go-db-write` | 832 / 8,464 / 31,867 | 249 | 7.9 |
| `lanes-db-write` | 644 / 4,133 / 5,226 | 790 | 4.1 |
| `lanes-db-write-runtime` | 620 / 3,899 / 5,316 | 953 | 5.0 |

- At one connection Lanes is 1.3 to 2.8 times behind Go. At 64 it is 4.7 times behind on
  hello-world, 18.7 on reads and 6.1 on writes.
- Lanes does not use the cores it is given: under 5 of 32 on the database routes, where Go uses
  23 on reads.
- With no runtime a read costs 27% less server CPU than behind the relay on a runtime, and is 5%
  faster at 64 connections.

### Eight Lean threads serve 56% more reads than 32

The same run and servers, at 64 connections:

| `LEAN_NUM_THREADS` | `lanes` req/s | read req/s | read CPU µs/req | read switches/req | write req/s |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 32 | 29,861 | 6,590 | 734 | 48.5 | 5,226 |
| 8 | 28,280 | 10,285 | 404 | 13.9 | 8,000 |
| 4 | 36,973 | 10,263 | 332 | 8.5 | 6,837 |

- More threads than the work needs cost throughput: every task goes through one lock of Lean's
  task manager, and 32 threads contend on it. Eight threads serve 56% more reads than 32.
- Reads stop near 10,300 a second at 4 threads and at 8, on under 4.2 cores. Every socket is on
  Lean's one event-loop thread, which more workers do not relieve.

### Sixteen processes of 2 threads serve the most on 32 cores

2026-11-29, commit 5730de2a230f, the warm machine, idle. No run was disturbed and no request
failed.

- N processes share the server's 32 CPUs: each is pinned to 32/N of them, has as many Lean
  threads, and listens on its own port.
- The load generator sends each process the same number of connections, with no balancer in
  the path.
- On the database routes the N pools share 64 connections to PostgreSQL 16.15, which has 16
  CPUs, and the load generator has 16. On hello-world the load generator has 32.

Database reads, requests a second at 64, 256 and 1,024 connections. The other columns are at
256 connections.

| processes | 64 | 256 | 1,024 | server CPU µs/req | server cores | PostgreSQL cores |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Go | 124,685 | 133,402 | 134,283 | 190 | 25.3 | 9.6 |
| 1 | 6,696 | 7,690 | 3,172 | 1,226 | 9.4 | 0.8 |
| 1, 8 threads | 10,392 | 5,814 | 3,303 | 716 | 4.2 | 0.6 |
| 2 | 16,882 | 18,307 | 11,058 | 625 | 11.4 | 1.7 |
| 4 | 51,799 | 54,901 | 54,011 | 252 | 13.8 | 4.9 |
| 8 | 102,177 | 100,892 | 94,628 | 199 | 20.0 | 8.9 |
| 16 | 117,239 | 120,047 | 113,378 | 189 | 22.7 | 11.1 |

Database writes:

| processes | 64 | 256 | 1,024 | server CPU µs/req | server cores | PostgreSQL cores |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Go | 31,231 | 31,468 | 32,374 | 251 | 7.9 | 4.5 |
| 1 | 5,265 | 5,790 | 3,119 | 1,490 | 8.6 | 1.3 |
| 1, 8 threads | 8,032 | 5,246 | 2,843 | 821 | 4.3 | 1.2 |
| 2 | 12,926 | 13,375 | 11,926 | 782 | 10.5 | 2.9 |
| 4 | 20,225 | 21,081 | 21,432 | 354 | 7.5 | 4.2 |
| 8 | 30,744 | 32,053 | 31,601 | 327 | 10.5 | 6.5 |
| 16 | 31,421 | 31,859 | 31,838 | 289 | 9.2 | 6.5 |

Hello-world:

| processes | 64 | 256 | 1,024 | server CPU µs/req | server cores | load generator cores |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Go | 138,068 | 420,821 | 656,778 | 51 | 21.3 | 11.6 |
| 1 | 30,132 | 12,007 | 2,986 | 189 | 2.3 | 0.3 |
| 1, 8 threads | 27,427 | 11,765 | 4,338 | 183 | 2.2 | 0.3 |
| 2 | 79,220 | 53,903 | 14,379 | 113 | 6.1 | 1.2 |
| 4 | 209,969 | 211,499 | 99,212 | 54 | 11.4 | 5.7 |
| 8 | 327,055 | 381,323 | 339,754 | 51 | 19.4 | 13.9 |
| 16 | 378,301 | 472,938 | 466,409 | 60 | 28.3 | 15.9 |

Throughput grows with processes on all three routes.

- Sixteen processes serve 113,378 to 120,047 reads a second. One process serves 3,172 to 7,690
  with 32 threads and 3,303 to 10,392 with 8.
- Sixteen processes serve 6% to 16% fewer reads than Go, as many writes as Go (31,421 to 31,859
  against 31,231 to 32,374), and on hello-world 2.7 times Go's requests at 64 connections, 12%
  more at 256 and 29% fewer at 1,024.
- A read costs the server 189 µs of CPU at 16 processes and 190 µs in Go. One process spends
  716 to 1,226 µs.
- Sixteen processes of 2 threads is the best of these on 32 cores, on every route. Eight
  processes of 4 threads serve as many writes, 13% to 17% fewer reads and 14% to 27% fewer
  hello-world requests.

What limits each configuration:

- **One process to eight: the process.** A process with 4 or 8 CPUs serves at most 13,849
  reads a second and 53,253 hello-world requests, on 2.3 to 4.1 of its cores.
  More CPUs for PostgreSQL (24) or a larger pool (96) leave 8 processes at 100,883 and 106,007
  reads.
- **Writes at 8 and 16 processes, and in Go: the pool.** With 64 connections all three stop near
  32,000 writes a second, with PostgreSQL on 4.5 to 6.5 of its 16 cores. With a pool of 96 at
  256 connections, Go serves 44,515, 16 processes 40,411 and 8 processes 39,297.
- **Hello-world at 16 processes: the server's cores.** At 256 and 1,024 connections the
  processes use 28.3 and 28.5 of 32. The load generator uses 15.9 of its 32.
- **Reads at 16 processes: each process, on its 2 CPUs.** A process serves 7,020 to 7,600 reads
  a second on 1.3 to 1.4 of its 2 cores, whether it has 4, 16 or 64 connections and 4 or 6
  connections to PostgreSQL. The pool is not the limit: with 96 the 16 serve 113,231 at 256
  connections. PostgreSQL's CPU is not: with 24 CPUs they serve 125,170, and Go 142,391. The
  load generator uses 2.7 of its 16 cores. What holds a process of 2 CPUs there is not
  measured.

A process serves fewer requests as its connections grow.

- One process serves 30,132 hello-world requests a second at 64 connections, 12,007 at 256 and
  2,986 at 1,024, where its p99 is 363 ms.
- A process of 8 CPUs serves 52,492 at 16 connections, 52,875 at 64 and 24,803 at 256.
- One process serves 7,690 reads at 256 connections and 3,172 at 1,024, where its p99 is 2.0 s.
- Sixteen processes have 64 connections each at 1,024 in all, and serve 3% fewer reads there
  than at 64 in all.

Peak RSS of one process, in MB, at 64, 256 and 1,024 connections in all:

| processes | reads | writes | hello-world |
| --- | --- | --- | --- |
| Go | 31 / 39 / 71 | 32 / 40 / 73 | 20 / 35 / 74 |
| 1 | 83 / 159 / 189 | 98 / 119 / 187 | 77 / 91 / 170 |
| 1, 8 threads | 43 / 96 / 142 | 43 / 100 / 155 | 32 / 68 / 137 |
| 2 | 55 / 125 / 146 | 60 / 116 / 150 | 44 / 61 / 98 |
| 4 | 33 / 156 / 168 | 35 / 77 / 95 | 28 / 34 / 65 |
| 8 | 26 / 129 / 133 | 26 / 62 / 74 | 22 / 24 / 32 |
| 16 | 21 / 84 / 85 | 22 / 38 / 42 | 18 / 20 / 24 |

- A process of 2 threads takes 18 to 22 MB with 4 connections and at most 85 MB with 64.
- Sixteen processes take 341 MB to 1,365 MB together on reads, where Go takes 31 to 71 MB.

The runs with a pool of 96 and with 24 CPUs for PostgreSQL are at 256 connections, the second
with the load generator on 8 CPUs (commit 87e598ed894b). `Pool.Config.waiting_max` is 100 by
default: at 1,024 connections one process with that default answered 46% of its reads `503`, so
these runs set it to 1,024.

### Prepared statements cost PostgreSQL 40% less a read and 38% less a write

The server has 32 CPUs, PostgreSQL 16.15 has 16 and the load generator 16. 256 connections,
`POOL` 64, three runs of 10 s, medians. No run was disturbed and no request failed. Every
transaction is `SERIALIZABLE`, one attempt a request.

Before and after on Lanes, 16 processes. "Before" sent `Parse` with each statement (commit
4d6c9542e0ea); "after" keeps each statement parsed (`Statement.prepare`, commit 97f8d1db9e2d).

| route | driver | req/s | PostgreSQL CPU µs/req | PostgreSQL cores | server CPU µs/req |
| --- | --- | ---: | ---: | ---: | ---: |
| read | before | 112,122 | 92.7 | 10.4 | 195 |
| read | after | 134,582 | 55.7 | 7.5 | 177 |
| write | before | 32,174 | 205.0 | 6.6 | 290 |
| write | after | 32,906 | 126.5 | 4.2 | 274 |

- A read costs PostgreSQL 40% less and a write 38% less.
- Sixteen processes serve 20% more reads. Writes stay near 32,000 a second, where the pool of
  64 is the limit.
- A read costs the Lanes server 9% less CPU and a write 6% less.

Against Go in the run of the "after" rows, by what each sends:

| server | prepared | round trips | req/s | PostgreSQL CPU µs/req | server CPU µs/req |
| --- | --- | ---: | ---: | ---: | ---: |
| `go-db-read` | yes | 3 | 131,074 | 73.4 | 193 |
| `go-db-read-begin` | yes | 2 | 139,938 | 56.2 | 172 |
| `lanes-db-read-x16` | yes | 2 | 134,582 | 55.7 | 177 |
| `go-db-write` | yes | 4 | 32,196 | 144.2 | 248 |
| `go-db-write-begin` | yes | 3 | 32,979 | 128.0 | 218 |
| `lanes-db-write-x16` | yes | 3 | 32,906 | 126.5 | 274 |

- `go-db-*-begin` sends what Lanes sends. For that work PostgreSQL's cost is the same: 56.2
  against 55.7 µs a read, 128.0 against 126.5 µs a write.
- On equal work Go serves 4% more reads than 16 Lanes processes (139,938 against 134,582) and
  as many writes.
- Lanes serves 3% more reads than `go-db-read`, which sends `BEGIN` alone. That is the round
  trip, not the server.

What `Parse` at each use costs, in the run of the "before" rows (commit 4d6c9542e0ea):

| server | prepared | round trips | req/s | PostgreSQL CPU µs/req |
| --- | --- | ---: | ---: | ---: |
| `go-db-read` | yes | 3 | 128,386 | 73.6 |
| `go-db-read-exec` | no | 3 | 102,830 | 104.2 |
| `go-db-read-pipe` | no | 1 | 136,038 | 70.2 |
| `go-db-write` | yes | 4 | 32,215 | 144.5 |
| `go-db-write-exec` | no | 4 | 31,562 | 212.5 |
| `go-db-write-pipe` | no | 2 | 31,816 | 185.2 |

- `-exec` and `go-db-*` differ only in the `Parse`: it costs PostgreSQL 31 µs a read and 68 µs
  a write.
- The isolation level and the statement's text are not a cost. Replayed by hand on PostgreSQL
  17.11 on an M1 Pro, 8 connections, a Lanes read costs PostgreSQL 74.6 µs at `SERIALIZABLE`,
  76.3 µs read only, 73.2 µs at `READ COMMITTED` and 75.1 µs with Go's text. Those four are
  within the noise of that machine.

### IO threads serve 21 to 30% more hello-world requests for a quarter less CPU

2026-11-27, commit baec29b81c11, the warm machine, the server on 32 CPUs and the load generator
on 32. `IO_THREADS` is 8. Requests a second at 1 / 16 / 64 connections, and CPU µs a request at
64:

| server | req/s | CPU µs/req |
| --- | --- | ---: |
| `go` | 29,926 / 125,774 / 139,730 | 93 |
| `lanes` | 10,518 / 34,223 / 37,177 | 85 |
| `lanes-io` | 13,719 / 42,482 / 45,088 | 60 |

- The run is of the earlier wave scheduler on the task-based server, which is
  deleted. `lanes-io` was its connections on threads of the server's own.
- `lanes` on loops, `lanes-par`, `lanes-many*` and `lanes-heavy*` have no run.

### In Go, two round trips fewer double the reads a second

2026-11-29 (UTC), commit b6f06fa07688, one Mac with nothing pinned and other work on it. Its
requests a second and its microseconds are no results. Ratios between rows are what it shows.

- Machine: Apple M1 Pro, 10 cores (8 performance, 2 efficiency), 16 GB, macOS 26.6.2. The
  server, the load generator and PostgreSQL share the cores.
- PostgreSQL 17.11 (Homebrew) over TCP on loopback, as `scripts/postgres-test-server` makes it.
  `fsync` and `synchronous_commit` are on, and macOS's `fsync` does not wait for the disk.
- Go 1.24.0, pgx 5.8.0, `POOL` 64.

At 16 connections, where the three runs of every row agree within 10%:

| server | round trips | req/s | server CPU µs/req | PostgreSQL CPU µs/req |
| --- | ---: | ---: | ---: | ---: |
| `go-db-read` | 3 | 20,042 | 209 | 86 |
| `go-db-read-exec` | 3 | 20,855 | 121 | 107 |
| `go-db-read-pipe` | 1 | 42,294 | 78 | 65 |
| `go-db-write` | 4 | 15,562 | 244 | 177 |
| `go-db-write-exec` | 4 | 15,970 | 170 | 215 |
| `go-db-write-pipe` | 2 | 19,445 | 127 | 176 |

- Two round trips fewer, `-pipe` against `-exec`, double the reads a second and add 22% to the
  writes.
- A statement prepared once per connection takes 18 to 20% off PostgreSQL's CPU (86 against
  107, 177 against 215) and changes nothing in requests a second.

### A round trip costs the Lanes server 79 to 152 µs of CPU, and the Go server 22 to 71

2026-11-29 (UTC), the same Mac and settings, `LEAN_NUM_THREADS=5`, at 1 / 16 / 64 connections.
The build is commit a7cd5215940c with the driver's round trip as one task and `BEGIN` sent with
the first statement. The application is on a runtime, as `lanes-db-read-runtime` and
`lanes-db-write-runtime` are. 101 of the 108 runs had more than 1 core of other CPU, 9.3 cores
at most, so counts a request and ratios are what it shows.

- A round trip costs the Lanes server 79 to 152 µs of CPU and 4.5 to 13.4 context switches: a
  database request's cost less `lanes`', over its round trips.
- It costs the Go server 22 to 71 µs and 0.2 to 7.7 switches.
- `pg_stat_statements` counted 3.00 statements a read and 4.00 a write for both servers,
  `BEGIN` among them.

Shares of the server's CPU from `bench/profile.sh sample lanes-db-write 16 10`, on that build
with `BEGIN` still sent alone:

- 28.5% is allocating and freeing. The connection writes a request's messages as lists of
  bytes, twice: once to check that they fit (`Conn.valid`, 8% of the time tasks run) and once
  to send them (`Request.encode`, 5%). Reading the reply (`Conn.drain`) is 7%.
- 26% is the kernel putting threads to sleep and waking them: 11.2% on the task manager's lock
  and conditions, 3.8% on the event loop's lock, 10.8% not split.
- A task worker waits for the event loop's lock in the send for 31% of its time, and 1.6
  threads wait for that lock on average.

### On loops one process serves what Go serves, on fewer cores

c7a.16xlarge, idle, 2026-11-29, commit 65114ebf1134. The server is pinned to CPUs 0 to 31.
For hello-world the load generator has 32 to 63. For the database routes it has 32 to 47 and
PostgreSQL 16.15 has 48 to 63. Three runs of 10 s, medians, `POOL` 64, `WAITING` 8,192.
`lanes-handler` and `lanes-db-*` run the PostgreSQL store on 32 loops, each with 2
connections to PostgreSQL. No run was disturbed and no request failed.

Requests a second at 64 / 256 / 1,024 connections. The other columns are at 256.

| server | req/s | server CPU µs/req | server cores | PostgreSQL cores |
| --- | --- | ---: | ---: | ---: |
| `go` | 137,469 / 418,808 / 653,281 | 50.8 | 21.3 | |
| `lanes` | 29,916 / 11,661 / 2,851 | 190.4 | 2.2 | |
| `lanes-handler` | 662,435 / 1,330,566 / 1,350,905 | 23.8 | 31.7 | |
| `go-db-read` | 122,583 / 130,396 / 130,950 | 192.3 | 25.1 | 9.5 |
| `lanes-db-read` | 127,164 / 122,933 / 121,175 | 89.3 | 11.0 | 11.3 |
| `go-db-write` | 32,273 / 32,552 / 32,546 | 249.9 | 8.1 | 4.5 |
| `lanes-db-write` | 25,576 / 32,024 / 31,996 | 132.5 | 4.2 | 6.8 |

- Hello-world: at 256 and 1,024 connections the load generator uses 31.8 and 32.0 of its 32
  CPUs, so 1,350,905 is its limit as much as the server's.
- Reads stop where Go's stop, with the server on 11 of its 32 cores. In the prototype's runs
  (pull request #408) 34 to 37 of PostgreSQL's 64 backends waited there for
  `LWLock:SerializableFinishedList`.
- Writes stop at PostgreSQL's commits, 32,000 a second with 64 connections, for both. At 64
  connections the loops serve 25,576: 64 connections do not give each of 32 cores work for its
  2 connections to PostgreSQL.
- A read costs PostgreSQL 92 µs under Lanes and 73 µs under Go, and a write 213 µs and 139 µs.
  Lanes' driver has each statement parsed at each use. Go doing the same (`go-db-read-exec`,
  `go-db-write-exec`, commit 4d6c9542) costs PostgreSQL 105 µs a read and 213 µs a write, where
  Go with prepared statements costs it 74 µs and 144 µs.
- `lanes` ran on the earlier task-based server (since deleted).

### A lane a key that merges its queue serves 15 times as many writes to one row

Bench runs 46330939243 and 46337952747, at commit 4c7deb749, on the warm machine, idle; three
runs of 10 s, medians, `POOL` 64, `WAITING` 8,192. Requests answered 2xx a second at 64 / 256
connections, and the share failed at 256. `tasks`, `lane`, `batchN`, `mergeN` and `inc*` ran
then on the server on tasks, which is gone: `offload` and the lanes now run on loops, each call on
an offload thread, and are not measured again here.

| server | one key | eight keys | Zipf | apart |
| --- | --- | --- | --- | --- |
| `loops` | 915 / 809, 69% | 2,879 / 3,826, 26% | 4,174 / 7,693, 16% | 32,759 / 32,057 |
| `tune` | 829 / 838, 3% | 2,547 / 3,338 | 2,522 / 3,103, 1% | 31,833 / 32,026 |
| `tasks` | 474 / 144, 88% | 1,645 / 983, 42% | 2,374 / 2,251, 19% | 5,321 / 5,422 |
| `lane` | 690 / 695 | 2,467 / 2,513 | 2,330 / 2,368 | 5,023 / 5,001 |
| `batch64` | 3,170 / 3,365 | 5,523 / 6,300 | 4,036 / 4,231 | 5,060 / 5,018 |
| `merge64` | 9,733 / 12,394 | 8,099 / 13,151 | 5,671 / 8,212 | 5,075 / 4,969 |
| `inc` | 748 / 453, 79% | 2,628 / 2,514, 27% | 3,652 / 4,846, 13% | 7,472 / 8,807 |
| `incbatch64` | 11,901 / 12,579 | 11,336 / 11,136 | 8,934 / 11,775 | 7,194 / 7,089 |
| `go` | 870 / 783, 54% | 2,800 / 3,546, 17% | 3,429 / 6,060, 12% | 31,046 / 31,455 |
| `golane64` | 25,562 / 52,911 | 19,177 / 71,977 | 23,678 / 59,882 | 30,626 / 31,133 |
| `goincbatch64` | 30,688 / 61,094 | 18,238 / 72,152 | 24,513 / 64,753 | 32,407 / 32,369 |

- No request of a lane failed. A lane alone runs one transaction at a time a key: 690 a second
  for one key.
- Merging is what gains: `batchN` runs each request's statements in turn, a round trip each,
  and gains a third as much as `mergeN`. Caps of 64 and 256 serve the same; 16 serves less.
- Retrying longer (`tune`, `tunewide`) turns failures into waits of 0.5 to 7.7 s at p99, at the
  same commits a second.
- The one statement alone fails as often as the transaction: a `SERIALIZABLE` update of a row
  another transaction changed is a serialization failure.
- The lane prototypes run on tasks, and tasks serve 5,000 a second on separate rows where loops
  serve 32,000: the Lanes rows past 5,000 are bounded by the server's path, at about 650 µs of
  its CPU a request. Go's lane costs it 80 µs and serves 53,000 to 72,000.
- Four processes, each with its own lane (`merge64-one-x4`, `incbatch64-one-x4`), serve 15,788
  and 23,579 a second for one key at 256 connections, with 1.4% and 1.8% failed: the processes'
  batches conflict, about 0.01 rollbacks a request.

### Hot rows of the library on loops serve 42,000 writes a second to one row

Bench run 46405770874, at commit c9b8193, on the warm machine, idle; three runs of 10 s, medians,
`POOL` 64, `WAITING` 8,192. Requests answered 2xx a second at 64 / 256 connections, the share
failed at 256, and p99 at 256. Run 46401527432, at commit 83ee55fc5, gave the same within 3%.

| server | one key | eight keys | Zipf | apart |
| --- | --- | --- | --- | --- |
| `loops` | 898 / 813, 69%, 150 ms | 2,905 / 3,861, 26% | 4,105 / 7,640, 16% | 32,128 / 33,458 |
| `hot` | 886 / 876, 295 ms | | | 32,722 / 32,064 |
| `hotbatch64` | 7,846 / 8,646, 31 ms | | | |
| `hotmerge64` | 25,196 / 42,769, 6.4 ms | 18,439 / 77,922 | 22,436 / 54,912 | 31,829 / 32,075 |

- No request through hot rows failed, and PostgreSQL rolled back none of their transactions.
- Merged on loops, one key serves 3.5 times as many a second as the prototype on tasks
  (`merge64` above, 12,394), at 49 µs of the server's CPU a request. Go's lane served 52,911 in
  runs 46330939243 and 46337952747.
- On separate rows hot rows serve 1% fewer a second than the handler at 64 connections and 4%
  fewer at 256, where the three runs of each do not overlap, at about 20% more of the server's
  CPU a request: 163 µs against 135 at 64, 160 against 132 at 256.
- One call at a time a key (`hot`) is bounded by one transaction's round trips at a time, about
  880 a second, and queues the rest: p99 295 ms at 256 connections.

### v0.1 unified `Loop` + prepared `DbM` + `Router` apples-to-apples (1 server CPU devbox)

2026-12-06, commit `19d92b2e98a1` (clean-slate v0.1 stack: unified `Loop` PostgreSQL `Postgres.Wire`,
prepared statements with `BEGIN` pipelined on the first statement, `DbM`, and `Router` via
`App.serve`), on a 2-vCPU KVM VM (`Intel(R) Xeon(R) CPU @ 2.30GHz`, Linux 6.18.65,
PostgreSQL 16.15, Go 1.24.3 with `pgxpool` v5.8.0, Lean `v4.37.0-rc1`). The server is pinned to
CPU 0 (1 loop), while the load generator and PostgreSQL share CPU 1; `POOL=64`, 3 runs of 3 s
after a 1 s warm-up, medians, zero errors, zero reconnects, zero rollbacks, and zero disturbed
runs across all 99 runs. Because this is a 2-vCPU machine rather than the 64-vCPU runner, treat
ratios, context switches/req, and PostgreSQL CPU/req as the apples-to-apples signal and re-run
`.github/workflows/bench.yml` on the warm 64-vCPU machine for multi-core ceilings.

Requests a second at 1 / 16 / 64 connections, and per-request costs at 64 connections:

| server | req/s (1 / 16 / 64 conns) | server CPU µs/req (64) | server ctx switches/req (64) | PostgreSQL CPU µs/req (64) | PostgreSQL ctx switches/req (64) | statements/req |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `go` | 2,093 / 16,020 / 25,447 | 28.6 | 0.2 | | | |
| `lanes` | 2,306 / 13,101 / 20,640 | 39.7 | 0.0 | | | |
| `lanes-handler` | 1,714 / 5,076 / 5,113 | 176.8 | 0.2 | | | |
| `go-db-read` | 552 / 2,866 / 4,152 | 149.0 | 1.3 | 163.3 | 3.3 | 3.00 |
| `go-db-read-begin` | 691 / 4,517 / 5,366 | 125.4 | 1.2 | 120.5 | 2.1 | 2.00 |
| `lanes-db-read` | 676 / 3,121 / 3,680 | 242.7 | 0.3 | 146.7 | 2.1 | 3.00 |
| `lanes-db-read-live` | 496 / 2,119 / 2,570 | 344.2 | 1.0 | 233.7 | 3.2 | 4.01 |
| `go-db-write` | 219 / 1,560 / 2,472 | 202.2 | 2.0 | 320.9 | 6.8 | 4.00 |
| `go-db-write-begin` | 237 / 1,747 / 2,578 | 188.5 | 1.9 | 307.4 | 5.8 | 3.01 |
| `lanes-db-write` | 229 / 1,365 / 1,694 | 297.0 | 0.4 | 329.2 | 6.1 | 4.00 |
| `lanes-db-write-live` | 195 / 1,066 / 1,289 | 385.1 | 1.6 | 593.4 | 7.4 | 5.02 |

- **Server context switches:** Running HTTP and PostgreSQL on the same per-core `Loop` cuts
  server context switches by **4× on reads** (`0.3` vs `1.3` switches/req) and **5× on writes**
  (`0.4` vs `2.0` switches/req) compared to Go `net/http` + `pgxpool`, and drops pure HTTP
  (`lanes`) to `0.0` switches/req at 64 connections.
- **Prepared + `BEGIN`-pipelined PostgreSQL cost:** `lanes-db-read` beats standard `go-db-read`
  at 1 and 16 connections (`676` vs `552`, `3,121` vs `2,866` req/s) and uses **10% less
  PostgreSQL CPU** (`146.7` vs `163.3 µs/req`) and **36% fewer PostgreSQL context switches**
  (`2.1` vs `3.3` switches/req) at 64 connections.
- **Live routes overhead:** Adding live snapshot reads + AEAD watch-token encryption
  (`lanes-db-read-live`) retains 70% of non-live read throughput (`2,570` vs `3,680` req/s at 64
  connections), and adding `lanes_announced` commit rows + 50 ms reader polling
  (`lanes-db-write-live`) retains 76% of non-live write throughput (`1,289` vs `1,694` req/s) with
  zero conflicts.
- **Single-core CPU floor:** On 1 core at 64 connections, `lanes-handler` (`Router.decide`
  + empty `DbM` txn dispatch) spends `176.8 µs/req` compared to `39.7 µs/req` for raw `lanes`
  (`App.respond`), pointing directly to where future single-core `Router` / `DbM` dispatch
  optimization pays off.

### v0.1 post-Wave-5 baseline & `SERIALIZABLE` contention (1 server CPU devbox)

2026-12-08, commit `58ef9cd1c765` (after Wave 3A unified `DbMCore`, Wave 4A route-effect lowering +
single `inFlight` dispatch, Wave 4B's single run entry point, and Wave 5C), on the same 2-vCPU KVM VM
(`Intel(R) Xeon(R) CPU @ 2.30GHz`, Linux 6.18.65, PostgreSQL 16.16, Go 1.24.3, Lean
`v4.37.0-rc1`). Same pinning (`SERVER_CPUS=0`, `LOAD_CPUS=1`, `DB_CPUS=1`, `POOL=64`, 3 runs of
3 s after 1 s warm-up, medians, zero disturbed runs):

| server | req/s (1 / 16 / 64 conns) | p99 ms (64) | server CPU µs/req (64) | server ctx switches/req (64) | PG CPU µs/req (64) | attempts/req (64) | conflicts/req (64) | 503s over 3 runs (16 / 64) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `lanes` | 7,555 / 21,773 / 22,246 | 4.0 | 43.8 | 0.0 | | | | 0 / 0 |
| `lanes-handler` | 4,540 / 5,586 / 5,693 | 14.7 | 172.1 | 0.1 | | | | 0 / 0 |
| `lanes-db-read` | 2,021 / 3,776 / 3,821 | 27.1 | 263.4 | 0.1 | 151.8 | 1.000 | 0.000 | 0 / 0 |
| `lanes-db-write` | 352 / 2,312 / 2,795 | 53.3 | 289.1 | 0.7 | 302.0 | 1.000 | 0.000 | 0 / 0 |
| `lanes-db-contend` | 343 / 395 / 485 | 237.6 | 1,067.8 | 7.5 | 1,572.0 | 4.263 | 3.872 | 628 / 2,698 |
| `go-db-contend` | 352 / 380 / 418 | 324.4 | 1,494.3 | 37.4 | 1,857.8 | 3.723 | 3.225 | 427 / 1,891 |

- **Post-Wave-5 vs. Wave 1 baseline:** `lanes` (+8%), `lanes-handler` (+11%), `lanes-db-read`
  (+4%, server ctx switches dropped from `0.3` to `0.1`/req), and `lanes-db-write` (+65%, `2,795`
  vs `1,694` req/s at 64 conns) all improved on the same hardware.
- **Single-row `SERIALIZABLE` contention (`lanes-db-contend` vs `go-db-contend`):** Under
  identical retry policy (`Lanes/Db/Retry.lean`: 5 attempts, 10–200 ms backoff, then `503`),
  `lanes-db-contend` delivers higher throughput (`485` vs `418` req/s at 64 conns), lower tail
  latency (`238` vs `324` ms p99), lower server CPU (`1,068` vs `1,494` µs/req), and **5× fewer
  server context switches** (`7.5` vs `37.4`/req) than `go-db-contend`. Both hit PostgreSQL's
  `SERIALIZABLE` single-row conflict ceiling (~3.2–3.9 conflicts/req at 64 conns, exhausting 5
  retries on ~50–62% of requests).

### What has no result

- Multi-core 64-vCPU runner numbers on the v0.1 `Router` + `DbM` stack (re-run
  `.github/workflows/bench.yml` on the warm machine before tagging `v0.1.0`).

## Why a request wakes more threads in Lean than in Go

An idle server uses no CPU. Under load the time goes to waking threads, for three reasons, two
of them in Lean's runtime. The numbers are from a 4-core container shared with other work, the
server on 2 cores. Its date and commit were not recorded, so only runs side by side count.

1. **A thread waiting on a task wakes whenever any task ends.** The task manager ends each task
   with `notify_all` on one condition (`task_manager::resolve_core`), on which every thread in
   `IO.wait`, `Task.get` or `Async.block` sleeps. `tcp` against
   `tcp-park` measures it alone: 97 against 75 µs a request at one connection, and 2.9 against
   1.7 context switches at 16.
2. **A libuv call from a worker is a handshake with the loop thread** (`event_loop::lock`). The
   loop thread holds the loop's lock in `epoll_wait`, so the caller writes its eventfd and
   waits for the lock, and the loop thread wakes, lets go and waits for the caller: about four
   context switches a call.
3. **A task hop wakes a worker**, under the task manager's one lock. With 32 workers on 2 cores
   the one woken is cold: `tcp` costs 114 µs a request at 16 connections with 32 workers and 23
   with 2.

The PostgreSQL driver runs directly on the unified `Loop` engine (`Lanes/Services/Postgres/IO/Engine.lean`),
with direct core-loop execution on HTTP cores and a single background `Loop` thread bridged by `IO.Promise` for `Async` callers.
