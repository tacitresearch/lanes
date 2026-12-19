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
- `lanes`: `Lanes.Http.Site.respond` answering each request with `hello\n`, on one loop (`LanesHello.lean`).
- `lanes-handler`: `Http.Site.serve` on `Postgres.Database.store` with an empty
  `DbM` transaction (`LanesDb.lean`). It is the path of the database servers with nothing sent to
  PostgreSQL, on loops (`Http.serve`), `CORES` of them.
- `lanes-par`: `lanes` on `CORES` loops.

The database servers answer each request with one transaction on PostgreSQL at `SERIALIZABLE`.
`run.sh` runs them when they are named, and starts a PostgreSQL for them.

- `lanes-db-read`: `Http.Site.serve`, on loops (`CORES` of them), and one `DbM` `QueryM`
  `get` of the connection's own row (`LanesDb.lean`).
- `lanes-db-write`: a `DbM` `TxnM` `get` and `upsert` of the connection's own row.
- `lanes-db-contend`: `lanes-db-write` with one row for every connection.
- `lanes-db-contend-append`: one counter for every connection, kept as rows (issue #1334): a
  request inserts one row of `+1` under a fresh id (`TableRef.insertFresh`) and reads none.
- `lanes-db-contend-sharded`: one counter for every connection, kept as 16 rows: a request adds
  one to the row its transaction's `Moment` draws.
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
  write). Both run reads as `BEGIN ISOLATION LEVEL SERIALIZABLE READ ONLY` and writes as
  `BEGIN ISOLATION LEVEL SERIALIZABLE`. `pg_stat_statements` does not count a `BEGIN`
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
  `lanes-db-read-live` run `BEGIN ISOLATION LEVEL SERIALIZABLE READ ONLY`, as `go/db/main.go`
  does for its reads. It has no `counts` and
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
  the same window, and what PostgreSQL counted over the whole run: the statements and the
  attempts (`BEGIN`) of `pg_stat_statements`, and the conflicts, the attempts less the
  transactions `pg_stat_database` committed (a `COMMIT` of an aborted transaction is a
  statement that commits nothing), each a request;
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
`REQUIRE_IDLE`, `BUILD`, `LEAN_NUM_THREADS` and `DIAG`. It builds the Go programs into `.build/` and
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

The warm machine is a c7a.16xlarge (64 vCPUs); unless noted otherwise (as in the 2-vCPU devbox
runs below), each result is three runs of 10 s after a 1 s warm-up, medians.

### One hot counter: appended rows serve 5.8 times as many as one row

2026-12-19, commit `69a547eb5be1` with the two servers added, on a 4-vCPU KVM container (`Intel(R)
Xeon(R) Processor @ 2.30GHz`, Linux 6.18.44, PostgreSQL 16.15, Lean `v4.37.0-rc1`), idle.
`SERVER_CPUS=0`, `LOAD_CPUS=1-2`, `DB_CPUS=3`, `POOL` 64, three runs of 10 s after a 1 s
warm-up, medians, no run disturbed. One run on one machine: read the ratios. Requests a second at
1 / 16 / 64 connections; the rest at 64, but for requests answered `503` over the three runs, at
16 / 64.

| server | req/s (1 / 16 / 64) | p99 ms | attempts/req | conflicts/req | PostgreSQL CPU µs/req | `503`s (16 / 64) |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `lanes-db-write` (own rows) | 2,426 / 7,274 / 7,280 | 15.7 | 1.000 | 0.000 | 133.8 | 0 / 0 |
| `lanes-db-contend` (one row) | 2,509 / 2,227 / 2,010 | 140.6 | 2.255 | 1.428 | 311.0 | 1,897 / 10,592 |
| `lanes-db-contend-sharded` (16 rows) | 2,775 / 5,578 / 4,596 | 133.8 | 1.693 | 0.712 | 212.8 | 39 / 2,627 |
| `lanes-db-contend-append` (a row a request) | 3,345 / 12,122 / 11,682 | 24.8 | 1.092 | 0.091 | 79.7 | 1 / 89 |

- Appending serves 5.8 times as many as one row at 64 connections, and more than separate rows
  do: it sends three statements a request where a get and an upsert send four, and reads no row.
  Its inserts still conflict at times: an insert reads that its key is free, and the fresh ids
  of requests at once share pages of the key's index, by which `SERIALIZABLE` tracks reads. 9%
  of requests ran again, and 89 of 361,258 were answered `503`.
- 16 rows serve 2.3 times as many as one at 64 connections. Two requests of 64 draw the same
  row often: 0.7 conflicts a request, and 2,627 `503`s over the three runs against 10,592.
- What these do not measure: reading the count. A sharded counter reads 16 rows. An appended one
  sums every row appended to it, so its read grows with its writes until a worker folds them
  into one.

### v0.1 on 32 cores, with Go's reads `READ ONLY`

c7a.16xlarge (AMD EPYC 9R14, 64 vCPUs), idle, 2026-12-14, run 49307028914 (commit
`7a9cb0fb861c`, `main` and Go's reads begun `READ ONLY`). The server is pinned to CPUs 0 to 31,
the load generator to 32 to 47 and PostgreSQL 16.15 to 48 to 63. Go 1.24.0. Three runs of 10 s,
medians, `POOL` 64, `WAITING` 8,192. No run was disturbed.

Requests a second at 64 / 256 / 1,024 connections. The other columns are at 256.

| server | requests a second | server CPU µs/req | PostgreSQL CPU µs/req | peak RSS MB |
| --- | --- | ---: | ---: | ---: |
| `go` | 136,821 / 414,423 / 639,015 | 51.2 | | 36 |
| `std` | 6,960 / 7,059 / 6,833 | 2,384.7 | | 51 |
| `std-unlimited` | 6,910 / 7,014 / 6,707 | 2,408.3 | | 49 |
| `lanes-par` | 752,286 / 1,202,323 / 1,194,777 | 26.5 | | 61 |
| `lanes-handler` | 428,540 / 500,905 / 496,639 | 63.8 | | 68 |
| `go-db-read-begin` | 116,241 / 156,430 / 186,805 | 162.6 | 48.8 | 37 |
| `lanes-db-read` | 220,474 / 249,754 / 246,938 | 125.4 | 53.2 | 74 |
| `go-db-write-begin` | 31,989 / 32,632 / 32,277 | 223.1 | 125.3 | 39 |
| `lanes-db-write` | 31,354 / 32,515 / 31,904 | 168.2 | 133.7 | 74 |

- Read-only reads raised `go-db-read-begin` from 141,420 to 156,430 a second at 256 connections.
- `lanes-handler` and `lanes-par` hold their rate from 256 to 1,024 connections with the
  server's 32 cores busy (31.9 and 32.0 cores). `go` uses 21.2 cores at 256 and 26.2 at 1,024,
  and passes `lanes-handler` at 1,024.
- `std`'s limit of 100 requests a connection costs nothing measurable: `std-unlimited` serves
  the same rate with no reconnects.

### v0.1 on 32 cores, before and after the deadline heap stopped copying

c7a.16xlarge (AMD EPYC 9R14, 64 vCPUs), idle, 2026-12-12, runs 48927285780 (`main`, commit
`7b103dbbdc47`) and 48929050941 (the fix, commit `d96d55c738c9`). The server is pinned to CPUs 0
to 31, the load generator to 32 to 47 and PostgreSQL 16.15 to 48 to 63. Three runs of 10 s, medians,
`POOL` 64, `WAITING` 8,192. No run was disturbed.

Each core pushes a deadline for every request into its `TimerQueue` and keeps it until it is due
(`requestTimeout_ms`, 30 s). On `main`, `TimerQueue.push` read the array after pushing to it and
`popDue` held it across `pop?`, so every push and every tick copied the whole heap: about a
request rate times 30 s of entries. `lanesCheck` now times the heaps at 8,192 and 65,536 entries
(`LanesTests/HeapScale.lean`).

Requests a second at 64 / 256 / 1,024 connections. The other columns are the fix at 256.

| server | `main` | fix | server CPU µs/req | PostgreSQL CPU µs/req | peak RSS MB |
| --- | --- | --- | ---: | ---: | ---: |
| `go` | 138,034 / 416,415 / 656,457 | 137,895 / 418,714 / 657,990 | 50.8 | | 30 |
| `std` | 7,012 / 7,137 / 6,951 | 7,049 / 7,133 / 6,920 | 2,351.2 | | 51 |
| `lanes-par` | 85,506 / 83,305 / 83,765 | 824,367 / 1,305,637 / 1,304,183 | 24.4 | | 521 |
| `lanes-handler` | 85,836 / 82,927 / 83,043 | 467,992 / 520,087 / 512,912 | 61.3 | | 268 |
| `go-db-read` | 123,739 / 131,612 / 131,957 | 123,419 / 131,684 / 132,260 | 192.7 | | 38 |
| `go-db-read-begin` | 115,370 / 140,496 / 147,123 | 114,965 / 141,420 / 147,473 | 170.9 | 56.0 | 38 |
| `lanes-db-read` | 85,460 / 83,865 / 84,035 | 237,789 / 272,292 / 266,710 | 115.4 | 50.4 | 184 |
| `lanes-db-read-live` | 81,756 / 81,966 / 81,730 | 152,968 / 170,063 / 167,551 | 177.8 | 85.2 | 187 |
| `go-db-write-begin` | 32,890 / 33,416 / 32,507 | 32,121 / 32,642 / 32,953 | 221.0 | 125.3 | 39 |
| `lanes-db-write` | 31,405 / 31,628 / 31,624 | 31,459 / 31,579 / 31,599 | 166.3 | 138.6 | 138 |
| `lanes-db-write-live` | 28,018 / 7,913 / 10,682 | 26,169 / 21,851 / 5,114 | 207.5 | 451.3 | 110 |
| `go-db-contend` | 1,006 / 1,697 / 4,693 | 1,018 / 1,703 / 4,698 | 1,019.9 | | 35 |
| `lanes-db-contend` | 1,215 / 2,603 / 5,173 | 1,222 / 2,608 / 5,134 | 591.8 | | 75 |

- On `main` every Lanes route that PostgreSQL does not cap stopped near 84,000 a second with the
  server's 32 cores busy, about 380 µs a request: the copies, not the route.
- With the fix, a read serves 272,292 a second against Go's 141,420 for the same round trips, at
  115 µs of the server's CPU a request against 171. PostgreSQL ran one attempt and 3 statements a
  request, at 50 µs a read, on 13.7 of its 16 CPUs.
- Writes stop at PostgreSQL's commits, near 32,000 a second, for both.
- `lanes-handler` (`Router.decide` and an empty `DbM` transaction) costs 61 µs a request against
  24 for `lanes-par` (`Site.respond`), and serves 520,087 a second where the server of commit
  65114ebf1134 served 1,330,566.
- Peak RSS grew with requests a second: a request's deadline stayed in its core's heap after the
  request ended, until it was due, so a heap held about a core's rate times 30 s of entries. Since
  #1054 a heap is rebuilt from its live deadlines once it holds more than twice as many plus 64
  (`TimerQueue.prune`); see below.
- `lanes-db-write-live` fails at 256 and 1,024 connections on both commits: at 1,024, 1.24
  conflicts and 7,926 errors a run, and PostgreSQL at 730 µs a request. Its excess prunes were
  the cause ("Writes to a live table no longer collapse at 256 and 1,024 connections").

With ended deadlines pruned (#1054), run 48944965625 (commit `ac0d70cd1d8d`), same machine and
settings, requests a second at 64 / 256 / 1,024 connections and peak RSS at 256 (above, before):

| server | requests a second | server CPU µs/req | peak RSS MB |
| --- | --- | ---: | ---: |
| `lanes-par` | 735,115 / 1,237,753 / 1,236,636 | 25.7 | 61 (521) |
| `lanes-handler` | 468,100 / 513,079 / 510,844 | 62.2 | 69 (268) |
| `lanes-db-read` | 229,723 / 261,292 / 259,227 | 120.5 | 73 (184) |

Peak RSS no longer grows with the rate: at 1,024 connections it is 80, 90 and 91 MB. Rates are
within 5% of the run above, about the spread between runs. On a 4-vCPU container (2 server CPUs,
one 30 s run at 256 connections), `lanes-par` peaked at 20 MB against 107 before and
`lanes-db-read` at 25 against 43, at 89,165 and 16,027 requests a second against 90,782 and
17,209.

On one server CPU (a shared 4-vCPU container, Intel Xeon @ 2.10GHz; `SERVER_CPUS=0`,
`LOAD_CPUS=1-2`, `DB_CPUS=3`, three runs of 5 s; ratios only), at 64 connections, with the fix:
`go1` 55,694, `std` 5,645, `lanes` 33,140, `lanes-handler` 24,493; reads `go-db-read-begin`
14,830 and `lanes-db-read` 10,339 (61 against 95 µs of the server's CPU a request); writes
`go-db-write-begin` 5,882 and `lanes-db-write` 5,595. On `main`, `lanes` served 7,159 there.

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

### v0.1 unified `Loop` + prepared `DbM` + `Router` apples-to-apples (1 server CPU devbox)

2026-12-06, commit `19d92b2e98a1` (clean-slate v0.1 stack: unified `Loop` PostgreSQL `Postgres.Wire`,
prepared statements with `BEGIN` pipelined on the first statement, `DbM`, and `Router` via
`Site.serve`), on a 2-vCPU KVM VM (`Intel(R) Xeon(R) CPU @ 2.30GHz`, Linux 6.18.65,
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
  (`Site.respond`), pointing directly to where future single-core `Router` / `DbM` dispatch
  optimization pays off.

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
  (`merge64`, 12,394), at 49 µs of the server's CPU a request. Go's lane served 52,911 in
  runs 46330939243 and 46337952747.
- On separate rows hot rows serve 1% fewer a second than the handler at 64 connections and 4%
  fewer at 256, where the three runs of each do not overlap, at about 20% more of the server's
  CPU a request: 163 µs against 135 at 64, 160 against 132 at 256.
- One call at a time a key (`hot`) is bounded by one transaction's round trips at a time, about
  880 a second, and queues the rest: p99 295 ms at 256 connections.

### Writes to a live table no longer collapse at 256 and 1,024 connections

Bench runs 48929050941 (before, at d96d55c, the branch of #1053) and 48945933333 (after, at
ca2af5b, `DIAG=1`), on the warm machine, idle; three runs of 10 s, medians, `POOL` 64,
`WAITING` 8,192.
`lanes-db-write-live` at 64 / 256 / 1,024 connections:

| | req/s | non-2xx a run | PostgreSQL CPU µs/req | conflicts/req |
| --- | --- | --- | --- | --- |
| before | 26,169 / 21,851 / 5,114 | 0 / 4,705 / 7,926 | 320 / 451 / 731 | 0 / 0 / 1.24 |
| after | 29,558 / 28,575 / 28,531 | 0 / 0 / 0 | 213 / 253 / 264 | 0 / 0 / 0 |

- Before, a run collapsed once `lanes_announced` had bloated, whatever its connection count:
  run 48944684012 (`DIAG=1`) collapsed in its third run at 64. Every core ran its own excess
  prune every 256 of its writes, 614 prunes in 10 s at 35 ms each, and the prunes deadlocked
  and queued on each other's rows (`deadlock detected ... while deleting tuple in relation
  "lanes_announced"`, 23 connections of 64 waiting on a row lock), so the writes behind them
  ran out of time and the serializable ones failed as `conflict out to old pivot`.
  No writer held a predicate lock on `lanes_announced`.
- After, an instance has one excess prune in flight, every 4,096 of its writes (17 in 10 s), and
  prunes skip the rows another holds: PostgreSQL logged no deadlock and no serialization failure.
- `lanes-db-write` on the same machine: 33,331 / 32,502 / 32,332; announcing costs 11% / 12% / 12%
  of it. `lanes-db-read-live`: 80,555 / 80,774 / 80,399.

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
