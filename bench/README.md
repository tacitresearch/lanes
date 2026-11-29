# HTTP benchmark

How fast Lean's IO stack and Lanes serve HTTP next to Go's `net/http`, and where the time goes.
A hello-world server answers `GET /` with `hello\n`, and a database server answers each request
with one transaction on PostgreSQL. A keep-alive load generator holds N connections, each
sending one request at a time, for a fixed time, and measures requests a second and latency. Numbers from a shared or small machine are no results: run it on the warm runner
machine through the workflow.

## The servers

| Name | What | Source |
| --- | --- | --- |
| `go1` | Go `net/http`, `GOMAXPROCS=1` | `go/hello/main.go` |
| `go` | Go `net/http`, `GOMAXPROCS` the server's CPUs (Go's default) | `go/hello/main.go` |
| `tcp` | `Std.Net` TCP on libuv, a task per connection, a fixed response per request head; no HTTP parsing. The floor under `Std.Http` | `TcpHello.lean` |
| `tcp-park` | `tcp` with its main thread asleep rather than waiting on a task (below) | `TcpHello.lean` |
| `std` | `Std.Http.Server` with its default configuration, which Lanes ran before its own server; it closes a connection after 100 requests | `StdHello.lean` |
| `std-unlimited` | `std` with no limit of requests per connection | `StdHello.lean` |
| `lanes` | `Lanes.Http.serve` with one actor (`Server.system`) that answers each request, on one worker | `LanesHello.lean` |
| `lanes-io` | `lanes` with its connections on `IO_THREADS` threads of the server's own (`ServerConfig.ioThreads`) | `LanesHello.lean` |
| `lanes-par` | `lanes` on `WORKERS` workers (`Runtime.Config.workers`): one actor, so this measures what running on several threads costs | `LanesHello.lean` |
| `lanes-io-par` | both | `LanesHello.lean` |
| `lanes-many` | `K` (64) counters, request `n` to counter `n % K` | `LanesMany.lean` |
| `lanes-many-par` | `lanes-many` on `WORKERS` workers | `LanesMany.lean` |
| `lanes-heavy` | `lanes-many` with `SPIN` (20,000) rounds of hashing in each step, about 20 µs | `LanesMany.lean` |
| `lanes-heavy-par` | `lanes-heavy` on `WORKERS` workers | `LanesMany.lean` |

The database servers answer each request with one transaction on PostgreSQL at `SERIALIZABLE`.
`run.sh` runs them when they are named, and starts a PostgreSQL for them.

| Name | What | Source |
| --- | --- | --- |
| `lanes-db-read` | `Postgres.Typed.serve`, one `get` of the connection's own row | `LanesDb.lean` |
| `lanes-db-write` | a `get` and an `upsert` of the connection's own row | `LanesDb.lean` |
| `lanes-db-contend` | `lanes-db-write` with one row for every connection | `LanesDb.lean` |
| `lanes-db-read-runtime`, `lanes-db-write-runtime` | the same application on a runtime, the relay an actor (`Http.serveStore`) | `LanesDb.lean` |
| `go-db-read`, `go-db-write`, `go-db-contend` | the same routes on `net/http` and a pgx pool | `go/db/main.go` |
| `go-db-read-exec`, `go-db-write-exec` | Go parsing each statement at each use, as Lanes' driver does | `go/db/main.go` |
| `go-db-read-pipe`, `go-db-write-pipe` | `-exec` with fewer round trips | `go/db/main.go` |

- The table has 1,100,000 rows of two `bigint` columns, and connection `k`'s row is row
  `1000 * k`. `SERIALIZABLE` locks what a transaction read by page, so rows of one page conflict
  as one row does.
- Both pools hold at most `POOL` (64) connections. A Lanes process keeps up to `WAITING` (1,024)
  requests waiting for one, where `Pool.Config.waiting_max` is 100 by default and a request
  past it is answered `503`. pgx's pool has no such bound.
- pgx prepares a statement once per connection by default. Lanes' driver sends `Parse` with each
  use, and `-exec` makes pgx do the same.
- `-pipe` sends `BEGIN` with the first statement and `COMMIT` with the last statement whose
  answer nothing later needs: 1 round trip for the read and 2 for the write.
- Lanes' driver sends `BEGIN` with the first statement (`Request.beginThen`): 2 round trips for
  the read and 3 for the write. `go-db-*` and `-exec` send each statement alone: 3 and 4.
- Both retry a serialization failure as `Lanes/Db/Retry.lean` says: 5 attempts, a backoff from
  10 ms doubled up to 200 ms.

The servers of the per-core loop experiment (issue #403, below) run when they are named.

| Name | What | Source |
| --- | --- | --- |
| `core-N` | hello-world on `N` threads, each on a CPU of its own with a loop of its own | `CoreMain.lean` |
| `core-db-read-N`, `core-db-write-N` | the database routes on the same, each thread with `POOL / N` connections to PostgreSQL | `CoreMain.lean` |

`IO_THREADS` and `WORKERS` are a quarter of the server's CPUs each by default (8 and 8 on the warm machine), `K` and `SPIN` as above; all four are read from the environment by `servers.sh`. `benchMixed` (`Mixed.lean`) is the runtime without IO on mixed step costs, below.

`<server>-x<N>` is N processes of a server, for any server: `lanes-x4`, `lanes-db-read-x16`.

- Each process listens on its own port. The load generator sends connection `n` to process
  `n mod N`, so no balancer is in the path.
- Each process is pinned to its own CPUs, an Nth of the server's, and has as many Lean threads.
- The N pools share `POOL`: each holds at most `POOL / N` connections.
- The report sums CPU, context switches, peak RSS and threads over the processes. A second table
  gives the connections and the requests a second of the process that had the fewest and of the
  one that had the most.

`lanes*` run whatever `Lanes.Http.serve` is on the commit measured: a new HTTP server under
that name is measured by the same rows. `servers.sh` holds the commands.

## What is measured

For each server, at 1, 16 and 64 connections, three runs of 10 s after a 1 s warm-up, each run
a fresh server process on a fresh port. The table gives medians over the
runs and the spread of the rate (lowest, highest, and (highest − lowest) / median):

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

The server and the load generator are pinned with `taskset` to disjoint CPUs: by default the
first and the second half of the CPUs the script may use (32 and 32 on a c7a.16xlarge).
For a database server PostgreSQL takes the second half of the load generator's CPUs (`DB_CPUS`)
and the load generator keeps the first half. Go sizes `GOMAXPROCS` from its affinity mask, but Lean's runtime sizes its thread pool from the
machine's CPU count, so `run.sh` sets `LEAN_NUM_THREADS` to the number of a server process's
CPUs unless it is set. It raises its limit of open files to the hard limit, which the servers
inherit.

`run.sh` writes `results/<date>-<commit>.md` (the table, under the machine and the settings),
`results/<date>-<commit>.json` (the same, and every run) and `.jsonl` (one line a run, as the
load generator gave it). `results/` is not committed.

## Running it

Locally (Lean's toolchain, Go 1.24 or later, `taskset`; for the database servers PostgreSQL's
binaries on `PATH` or in `/usr/lib/postgresql/<version>/bin`, with `pg_stat_statements`, and a
user other than root):

```bash
mkdir -p bench/.lake && ln -sfn ../../.lake/packages bench/.lake/packages   # once: the repository's packages
bench/run.sh                                          # everything, about 20 minutes
RUNS=1 SECONDS_EACH=2 bench/run.sh go std lanes       # a quick look at some servers
SERVER_CPUS=0-7 LOAD_CPUS=8-15 CONNS="16" bench/run.sh lanes-io
bench/run.sh go lanes go-db-write lanes-db-write      # database servers run when named
```

On macOS `run.sh` runs without `taskset`: nothing is pinned, the CPU lists only size
`LEAN_NUM_THREADS`, and other CPU is everything else on the machine. The load generator reads
CPU time and context switches from `proc_pidinfo` there. Such numbers are no results: only
ratios and counts a request mean something.

The settings are in the head of `run.sh`: `RUNS`, `SECONDS_EACH`, `WARMUP_SECONDS`, `CONNS`,
`SERVER_CPUS`, `LOAD_CPUS`, `DB_CPUS`, `POOL`, `WAITING`, `IDLE_CORES`, `IDLE_WAIT_MINUTES`, `REQUIRE_IDLE` and `BUILD`. It
builds the Go programs into `.build/` and the Lean ones with Lake; `bench/` is a Lake package
of its own that requires Lanes at `..` and uses the repository's `.lake/packages`, so its
`lake-manifest.json` must pin what the repository's pins (`run.sh` checks; after a dependency
bump, copy the pins).

`profile.sh` looks inside one server under load: `threads` (CPU seconds of each thread, user
and system), `waits` (what PostgreSQL's backends for the server are doing and waiting for),
`syscalls` (system calls a request, from `strace`), `callgrind` (instructions a request by
function), `perf` (context switches a request and the hottest functions; `PERF` names the
binary) and, on macOS, `sample` (shares of the CPU by owner, from `sample`'s call stacks and
`sample_shares.py`). For example `bench/profile.sh syscalls lanes 16 5`.

Through GitHub: **Actions → Bench → Run workflow** (`.github/workflows/bench.yml`), or
`gh workflow run bench.yml -f seconds=10 -f runs=3`. Inputs: `seconds`, `runs`, `servers` (all
when empty), `conns` (1, 16 and 64 when empty), `settings` (others of `run.sh`, as `POOL=96 DB_CPUS=40-63`), `profile` (arguments of `profile.sh`, run after the servers, several separated by `;`), `require-idle` (on), `idle-wait-minutes` (30),
`lean-threads` (a process's CPUs when empty) and `hosted`. GitHub keeps one waiting run of the
workflow: starting another while one waits cancels the one that waits. It runs where the
mutation gate runs (`infra/README.md`): with the AWS variables set, on the warm machine, which
it starts and, when no other run needs it, stops. The report is in the run's summary and in the
artifact `bench-<run>-<attempt>`.

The warm machine has 16 runners, and the others may take jobs while the benchmark runs. With
`require-idle`, `run.sh` waits for the machine to have no other job and at most a core of
other CPU, fails if it does not within `idle-wait-minutes`, and fails at the end if any run was
disturbed; the report is uploaded either way. Two runs of the benchmark never overlap (one
concurrency group). A machine launched for the run (`LANES_AWS_INSTANCE_TYPE`) has no other
jobs. On `ubuntu-latest` (4 vCPUs) the workflow runs, but its numbers are no results.

## Where the time goes

Measured in a 4-core container shared with other work, the server on 2 cores and the load on
the other 2, so only CPU a request, context switches a request and runs side by side count.
Before is the first server that ran its own connections, as
it was merged; after is this one.

| workers | conns | req/s before → after | CPU µs/req before → after | context switches/req before → after |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 1 | 2,734 → 6,028 | 535 → 150 | 88 → 7.0 |
| 2 | 16 | 4,798 → 22,847 | 328 → 60 | 44 → 2.5 |
| 2 | 64 | 4,929 → 22,214 | 321 → 60 | |
| 32 | 1 | 1,780 → 8,668 | 751 → 94 | 160 → 6.8 |
| 32 | 16 | 3,748 → 18,079 | 339 → 85 | 110 → 5.5 |
| 32 | 64 | 6,455 → 23,623 | 231 → 61 | |

There was no spinning: an idle server uses no CPU. The time went to waking threads, for three
reasons, two of them in Lean's runtime.

1. **A thread waiting on a task wakes whenever any task ends.** The task manager ends each task
   with `notify_all` on one condition (`task_manager::resolve_core`), on which every thread in
   `IO.wait`, `Task.get` or `Async.block` sleeps. A `main` in `server.wait.block`, the runtime
   waiting for input, and the runtime handing outputs over (`.block`, which also starts a task)
   were such threads, and so was the runtime waiting for its workers to end. They now park on a
   condition of their own (`Lanes/Runtime/IO/Park.lean`, `Lanes.block` for a `main`). Alone it is `tcp` against `tcp-park`: 97 → 75 µs a request at
   one connection, 2.9 → 1.7 context switches at 16; for `lanes` at 64 connections it took 321
   → 140 µs.
2. **A libuv call from a worker is a handshake with the loop thread** (`event_loop::lock`): the
   loop thread holds the loop's lock in `epoll_wait`, so the caller writes its eventfd and waits
   for the lock, and the loop thread wakes, lets go and waits for the caller: about four context
   switches a call. The old connection loop selected over the socket, its inbox and a timer on
   every turn, about eight such calls and five task hops a turn, two turns a request: 368 system
   calls a request at one connection, 319 of them `futex`. The loop now reads once at a time,
   does not wait for its writes and leaves deadlines to one ticker thread: two libuv calls and
   two hops a request, 36 system calls.
3. **A task hop wakes a worker**, under the task manager's one lock. With 32 workers on 2 cores
   the one woken is cold, which is why `tcp` costs 114 µs a request at 16 connections with 32
   workers and 23 with 2.

After, at 16 connections, `perf` puts about 40% of the server's CPU in the kernel (a third of
it switching threads, the rest the loopback TCP), 20% in allocating and freeing, 20% in the
runtime (`Batch.run` and the kernel, about 11 µs a request), 11% in reading the request
(`Request.read`) and the rest in libuv's calls. `lanes` is now where `tcp` is at 32 workers;
causes 2 and 3 cannot be removed from our side.

A loop of our own in C would: epoll on each core, non-blocking sockets, `Conn.step` called
through `@[export]`, answers from the runtime through an eventfd. That is about 500 lines of
trusted C and 60 of bindings in place of `Lanes/Web/IO/Server.lean`'s 470, and it would take away the
handshakes and the hop on each read, leaving a read, a write and a wakeup of the runtime a
request. What it can save here is the scheduling and libuv's share, perhaps half the CPU; the
allocation, the parsing and the runtime stay. It is not written: the evidence is that Lean's own
work is now as large as the cost of crossing threads.

## Parallel actors and IO threads

Connections on threads of the server's own
(`lanes-io`) and actors stepping in parallel (`lanes-par`, `lanes-many-par`,
`lanes-heavy-par`). Measured in the shared 4-core container, the server on 2 CPUs and the load on
the other 2, `IO_THREADS=2 WORKERS=2`, three runs of 5 s, other agents building on the machine
(10 of 72 runs disturbed), so only the direction counts:

| server | conns | req/s | CPU µs/req |
| --- | ---: | ---: | ---: |
| `lanes` | 1 / 16 / 64 | 8,486 / 29,022 / 26,068 | 100 / 46 / 49 |
| `lanes-io` | 1 / 16 / 64 | 8,375 / 23,397 / 30,712 | 102 / 61 / 50 |
| `lanes-par` | 1 / 16 / 64 | 6,666 / 27,172 / 26,679 | 145 / 52 / 59 |
| `lanes-io-par` | 1 / 16 / 64 | 6,093 / 26,354 / 29,027 | 147 / 57 / 55 |
| `lanes-many` | 1 / 16 / 64 | 7,640 / 22,892 / 28,328 | 114 / 66 / 55 |
| `lanes-many-par` | 1 / 16 / 64 | 7,212 / 22,227 / 22,605 | 123 / 70 / 67 |
| `lanes-heavy` | 1 / 16 / 64 | 5,449 / 21,159 / 23,734 | 167 / 75 / 66 |
| `lanes-heavy-par` | 1 / 16 / 64 | 5,466 / 15,509 / 18,150 | 170 / 102 / 88 |

On two server CPUs both switches cost CPU and gain nothing: libuv's thread, the runtime's and the
connections already fill the two cores (1.3 to 1.6 cores used), so there is no idle core for a
lane or a worker, and the load generator on two cores is the limit. With the server on three
CPUs and the load on one, the load generator is the limit (about 1.6 cores of the server used).
What the warm machine has to show is whether, with cores to spare, `lanes-io` lowers the CPU a
request and `lanes-heavy-par` raises the rate past `lanes-heavy`, whose runtime thread is then the
limit (about 20 µs of step and 11 of kernel and gate a request, so about 30,000 a second).

Those rows measured waves, which the free-running scheduler replaced;
the `-par` servers now run their actors free on `WORKERS`
workers.

## Mixed step costs

`bench/mixed.sh` runs `benchMixed` (`Mixed.lean`): 64 clients each keep one request outstanding
to one of 64 counters, closed loop, each step costing what the workload draws (all 2 µs; 1 in 50
at 500 µs; 1 in 5 at 50 µs; all 50 µs). It compares the runtime on one worker (`serial`) with it
on `WORKERS` (`free`), and two prototypes with no runtime around them as bounds, taking turns,
`RUNS` times, and prints the median p50, p99, p99 of the cheap steps and answers a second, each
with its spread. It writes `results/<date>-<commit>-mixed.md`.

```bash
cd bench && RUNS=5 REQUESTS=32000 CPUS=0-3 WORKERS=4 ./mixed.sh
```

The warm runner is the machine to quote.

## A database request spends its CPU switching threads in the Lanes process

One Mac measured this, with nothing pinned and other work on the machine. Its requests a
second and its microseconds are no results. Ratios between rows and counts a request are what
it shows.

The tables and the four answers below are of the driver of commit b6f06fa07688. That driver
sent `BEGIN` alone and ran each round trip under a timer and a race, and the runtime's main
thread waited in `IO.wait`. "The driver now", after them, has the same routes on the driver as
it is, and says which of the answers it acted on.

- Date: 2026-11-29 (UTC). Commit: b6f06fa07688.
- Machine: Apple M1 Pro, 10 cores (8 performance, 2 efficiency), 16 GB, macOS 26.6.2. The
  server, the load generator and PostgreSQL share the cores.
- PostgreSQL 17.11 (Homebrew) over TCP on loopback, as `scripts/postgres-test-server` makes it,
  with `pg_stat_statements`. `fsync` and `synchronous_commit` are on, and macOS's `fsync` does
  not wait for the disk.
- Lean `v4.37.0-rc1`, `LEAN_NUM_THREADS=5`. Go 1.24.0, pgx 5.8.0. `POOL` 64.
- Three runs of 10 s after a 1 s warm-up, medians, at 1 / 16 / 64 connections.
- 89 of the 108 runs had more than 1 core of other CPU, 9.2 cores at most.

| server | req/s | server CPU µs/req | PostgreSQL CPU µs/req | server switches/req | statements/req |
| --- | --- | --- | --- | --- | --- |
| `go` | 28,412 / 85,271 / 101,686 | 34 / 49 / 42 | | 5.6 / 2.3 / 1.3 | |
| `lanes` | 12,368 / 30,718 / 26,892 | 83 / 112 / 123 | | 12.0 / 5.0 / 5.8 | |
| `go-db-read` | 5,870 / 20,042 / 23,485 | 162 / 209 / 164 | 54 / 86 / 96 | 27.8 / 11.1 / 6.5 | 3.00 |
| `lanes-db-read` | 1,326 / 2,312 / 2,280 | 1,548 / 1,879 / 1,963 | 95 / 119 / 122 | 185.1 / 109.1 / 113.6 | 3.00 |
| `go-db-write` | 4,518 / 15,562 / 20,051 | 192 / 244 / 161 | 87 / 177 / 194 | 36.6 / 11.6 / 4.3 | 4.00 |
| `lanes-db-write` | 978 / 1,773 / 1,905 | 2,480 / 2,514 / 2,470 | 168 / 239 / 223 | 316.9 / 142.6 / 140.7 | 4.00 |

- A read is `BEGIN`, a `SELECT` and `COMMIT`. A write is `BEGIN`, a `SELECT`, an `INSERT … ON
  CONFLICT` and `COMMIT`. The driver of that commit waited for the answer to each before it
  sent the next, so a read was 3 round trips and a write 4. `pg_stat_statements` counted 3.00
  and 4.00 statements a request for both servers.
- At 64 connections Go answers 3.8 times the hello-world requests Lanes does, 10.3 times the
  reads and 10.5 times the writes.
- A round trip costs the Lanes server 490 to 610 µs of CPU and 34 to 76 context switches: a
  database request's cost less hello-world's, over its round trips. It costs the Go server 30 to
  53 µs and 1 to 8 switches.
- At one connection the Lanes server keeps 2.1 cores busy on reads and 2.4 on writes, for one
  request at a time.
- The p50 of a request at one connection is 78 µs for `lanes`, 705 µs for `lanes-db-read` and
  969 µs for `lanes-db-write`. Go's are 32, 158 and 204 µs.

### Where the server's CPU goes on the write route

`bench/profile.sh sample lanes-db-write <connections> 12`, and `lanes` for hello-world. Shares
of the server's CPU, in percent. These runs had 15 to 31 s of other CPU on the machine in 12 s,
so only the shares count.

| owner | write, 1 | write, 16 | write, 64 | hello-world, 16 |
| --- | ---: | ---: | ---: | ---: |
| kernel: putting threads to sleep and switching to them | 59.0 | 44.8 | 44.5 | 15.3 |
| kernel: waking a thread on the task manager's lock and conditions | 21.8 | 23.8 | 22.3 | 7.9 |
| kernel: waking a thread on the event loop's lock | 1.9 | 2.4 | 2.5 | 5.5 |
| kernel: waking a thread on the runtime's parks | 0.2 | 0.2 | 0.2 | 0.5 |
| kernel: sockets | 2.0 | 3.4 | 3.1 | 11.0 |
| allocating and freeing | 5.5 | 10.8 | 12.2 | 25.0 |
| locks, in user code | 2.4 | 3.7 | 3.9 | 2.4 |
| Lean's task manager, in user code | 1.4 | 3.5 | 3.3 | 1.5 |
| the PostgreSQL client, driver and pool | 1.8 | 3.6 | 3.7 | 0.0 |
| HTTP: reading, writing, the connection | 1.9 | 1.5 | 2.2 | 20.4 |
| libuv and Lean's event loop, in user code | 0.8 | 0.8 | 0.7 | 1.5 |
| `Std.Async` | 0.6 | 0.8 | 0.9 | 4.4 |
| the runtime: scheduler, gate, actors | 0.6 | 0.7 | 0.6 | 4.6 |

Where the threads are, as a share of their time, in percent:

| threads | running | queued for a lock | asleep |
| --- | ---: | ---: | ---: |
| 5 task workers, write, 1 connection | 14.2 | 18.9 | 66.9 |
| 5 task workers, write, 16 connections | 35.8 | 62.9 | 1.3 |
| 5 task workers, write, 64 connections | 36.4 | 62.8 | 0.8 |
| 5 task workers, hello-world, 16 connections | 35.8 | 45.8 | 18.4 |
| the thread in `IO.wait`, write, 16 connections | 2.4 | 20.0 | 77.6 |
| the event loop, write, 16 connections | 19.9 | 15.4 | 64.6 |

- `sample` records every thread's stack at each tick, running or not. A stack that ends in
  user code, or in a system call that never sleeps, is CPU of its owner. A stack that ends in a
  system call that sleeps is a thread asleep or a thread in the kernel on its way there or back,
  and `sample` cannot tell which. The first row is the server's measured CPU less every tick
  counted: it is what is left, and its causes are not split.
- 73 to 85% of the server's CPU on the write route is the kernel's, and 2 to 3% is the
  kernel's for sockets. The rest of the kernel's share is threads going to sleep and being
  woken, nearly all of it on the task manager's one lock and its conditions.
- On the write route 2.9 threads wait for the task manager's lock on average at 16 connections,
  and 0.7 for the event loop's. On hello-world 1.0 and 1.7 do.
- At 16 and 64 connections the task workers never sleep and are queued for a lock 63% of the
  time: the task manager's lock is what limits the write route at about 1,900 requests a second.
- The thread in `IO.wait` was `Runtime.run` waiting for its workers
  (`Lanes/Runtime/IO/Shell.lean`). It is cause 1 of "Where the time goes": it woke whenever
  any task ended and queued for the lock.
- The Lean code of the driver, the pool, HTTP and the runtime together is 4 to 7% of the CPU.
- What made a round trip many tasks: `Session.exec` ran under `Async.within`
  (`Lanes/Lib/Net/IO/Deadline.lean`), which starts two tasks and a libuv timer of `timeout_ms`
  and leaves the timer running to its end; the send and the receive were each a libuv call from
  a worker; and each `await` ended one task and started the next under the lock. The profile
  does not split the round trip's cost among these.

### One row for every connection

`go-db-contend` and `lanes-db-contend`: every connection writes row 0. Conflicts are attempts
that did not commit. A request fails when its fifth attempt conflicts.

| server | connections | req/s | attempts/req | conflicts/req | failed % |
| --- | ---: | ---: | ---: | ---: | ---: |
| `go-db-contend` | 16 | 4,526 | 1.13 | 0.14 | 0.75 |
| `go-db-contend` | 64 | 3,368 | 1.66 | 0.71 | 4.58 |
| `lanes-db-contend` | 16 | 709 | 1.95 | 1.01 | 6.19 |
| `lanes-db-contend` | 64 | 445 | 4.13 | 3.74 | 62.26 |

- Every conflict was a statement that failed and a `ROLLBACK`; none was a `COMMIT` that failed.
- A Lanes request at 64 connections is 12.8 statements, 9,692 µs of server CPU and 1,092 µs of
  PostgreSQL's.
- Both servers retry by the same rule. A Lanes transaction is open about five times as long as
  Go's (969 against 204 µs for the whole request at one connection), so more transactions on
  the row overlap.

### Fewer round trips, measured in Go

At 16 connections, where the three runs of every row agree within 10%:

| server | round trips | req/s | server CPU µs/req | PostgreSQL CPU µs/req |
| --- | ---: | ---: | ---: | ---: |
| `go-db-read` | 3 | 20,042 | 209 | 86 |
| `go-db-read-exec` | 3 | 20,855 | 121 | 107 |
| `go-db-read-pipe` | 1 | 42,294 | 78 | 65 |
| `go-db-write` | 4 | 15,562 | 244 | 177 |
| `go-db-write-exec` | 4 | 15,970 | 170 | 215 |
| `go-db-write-pipe` | 2 | 19,445 | 127 | 176 |

- Two round trips fewer double the reads a second and add 22% to the writes.
- A statement prepared once per connection takes 18 to 20% off PostgreSQL's CPU (86 against
  107, 177 against 215) and changes nothing in requests a second.

### The four answers

**What share of a database request is outside the Lanes process?**

- CPU: PostgreSQL's processes use 6% of the CPU of a read and 6 to 9% of the CPU of a write.
  The Lanes server uses the rest. With the Go server PostgreSQL's share is 25 to 55%.
- Time, at one connection: between 13 and 27% of a read's 705 µs and between 17 and 23% of a
  write's 969 µs. The lower end is PostgreSQL's CPU a request (95 and 168 µs). The upper end is
  the whole request of the Go server that sends the same statements (p50 188 µs for
  `go-db-read-exec` and 227 µs for `go-db-write-exec`), which holds PostgreSQL's work and the
  wait for it.

**What would a per-core HTTP loop remove, at most?**

- At most what hello-world costs: 83 to 123 µs of the server's 1,548 to 2,514 µs of CPU, 3 to
  6%, and 78 µs of the 705 and 969 µs at one connection, 8 to 11%.
- "Where the time goes" puts its saving at about half of hello-world's CPU, so 2 to 3% of a
  database request's.
- The PostgreSQL client's sockets are on the same libuv loop. A loop that carried them too
  would replace the path that costs 490 to 610 µs a round trip. That is the driver's IO in C,
  beside HTTP's.

**What would driver work remove?**

- `BEGIN` sent with the first statement takes one round trip from every attempt: a read goes
  from 3 to 2 and a write from 4 to 3. At about 600 µs a round trip that is 31% of the server's
  CPU on a read and 24% on a write, and as much of the time at one connection.
- `COMMIT` sent with the last statement needs the driver to know the statement is the last. A
  transaction is a program that answers each reply with the next operation (`Txn`), so the
  driver knows only after the reply. A handler that is one `get` could say so: its read would go
  from 3 round trips to 1, 63% of the server's CPU.
- Go measured the same change with a cheap client: 3 to 1 round trips doubled the reads a
  second, and 4 to 2 added 22% to the writes.
- Prepared statements would take about a fifth off PostgreSQL's CPU, which is 6 to 9% of the
  request's.
- The larger part is what one round trip costs the server: 490 to 610 µs against Go's 30 to
  53 µs. Fewer tasks a round trip (one deadline for a transaction in place of a timer a
  request, a receive that does not hop tasks) and no thread in `IO.wait` would lower it. This
  run does not say by how much.

**Which first, and what would confirm it?**

1. The cost of a round trip in the Lanes process: the task manager's lock under the driver's
   IO, and the runtime's thread in `IO.wait`. It is 94 to 97% of a database request's server
   CPU, and it is what limits requests a second.
2. One round trip fewer a transaction (`BEGIN` with the first statement): 24 to 31%.
3. The per-core HTTP loop: 6% at most, unless it also carries the PostgreSQL client's sockets,
   which makes it the first item done in C.

On the warm runner, with the owner's go-ahead:

```bash
bench/run.sh go lanes go-db-read lanes-db-read go-db-write lanes-db-write go-db-contend lanes-db-contend
bench/profile.sh perf lanes-db-write 16 10
bench/profile.sh syscalls lanes-db-write 16 10
```

- The order holds if `lanes-db-write` costs the server several times hello-world's CPU a
  request and PostgreSQL's CPU is a small share of the request's, with the server, the load
  generator and PostgreSQL pinned to CPUs of their own.
- `perf` gives the kernel's CPU by call stack, which `sample` cannot: how much of the switching
  is the task manager's lock, how much the event loop's and how much the thread in `IO.wait`.
  `syscalls` gives the `futex` calls a request.
- Round trips come first instead if PostgreSQL's processes and the wait for them are more than
  half of the request there. A disk that `fsync` waits for moves the write route that way.

Not measured here:

- The kernel's CPU by cause. macOS gives call stacks of running and sleeping threads alike, and
  no system call counts without lifting its protections.
- Pinned CPUs and an idle machine.
- The new code of the load generator on Linux (`go/load/proc_linux.go`): it is built for Linux
  and has not run there.
- What a timer of 10 s left behind by every round trip costs when it ends: runs with a 12 s
  warm-up were within the spread of runs with 1 s.

### With no runtime behind the gate, a database request costs the server 39 to 46% less CPU

`Postgres.Typed.serve` runs no runtime for an application whose logic is a handler: the task
that put a request before the gate starts its transaction (`Lanes/Web/Http/Direct.lean`).
`lanes-db-read` and `lanes-db-write` are that path. The `-runtime` servers are the same binary
and the same application on a runtime of one worker, with the relay as an actor: the request
enters the scheduler, the call runs on a task of its own, and its result enters the scheduler
again. That was the path of `lanes-db-read` and `lanes-db-write` in the table above.

One Mac measured this, with nothing pinned and other work on the machine. Its requests a
second and its microseconds are no results. Ratios between rows and counts a request are what
it shows.

- Date: 2026-11-29 (UTC). Commit: eb1f98c18dc4. The machine, PostgreSQL and the settings are
  those of the table above: three runs of 10 s after a 1 s warm-up, medians, at 1 / 16 / 64
  connections.
- All 48 runs had more than 1 core of other CPU. The 64-connection column is from a second run
  of the four servers, made at once after the first. In the first, other work took 8 cores
  during 4 of the 12 runs at 64 connections and left the server 1.2.

| server | req/s | server CPU µs/req | server switches/req | p50 µs | threads |
| --- | --- | --- | --- | --- | --- |
| `lanes-db-read-runtime` | 1,225 / 2,444 / 2,345 | 1,604 / 1,670 / 1,434 | 181.4 / 95.2 / 79.4 | 775 / 6,433 / 26,231 | 13 |
| `lanes-db-read` | 1,532 / 3,762 / 3,580 | 987 / 921 / 881 | 113.3 / 48.9 / 44.8 | 582 / 4,109 / 17,320 | 9 |
| `lanes-db-write-runtime` | 889 / 1,927 / 1,903 | 2,592 / 2,194 / 1,988 | 306.6 / 126.6 / 112.2 | 1,067 / 8,295 / 33,110 | 13 |
| `lanes-db-write` | 1,306 / 3,006 / 2,709 | 1,511 / 1,192 / 1,214 | 188.2 / 61.8 / 56.8 | 713 / 5,184 / 22,166 | 9 |

- Requests a second: 1.25 / 1.54 / 1.53 times the runtime's for reads and 1.47 / 1.56 / 1.42
  times for writes.
- Server CPU a request: 38 / 45 / 39% less for reads and 42 / 46 / 39% less for writes.
- Context switches a request: 38 / 49 / 44% fewer for reads and 39 / 51 / 49% fewer for writes.
- PostgreSQL's CPU a request is the same on both paths: 100 to 284 µs on the runtime and 105 to
  276 µs without it. Both send 3.00 statements a read and 4.00 a write.
- The saving grows with a request's round trips. At 16 connections a read, 3 round trips, saves
  749 µs and 46 switches, and a write, 4 round trips, saves 1,002 µs and 65 switches. Two
  crossings of the scheduler and one task would cost a read and a write the same. So most of
  the saving is what the runtime's threads cost while the driver's tasks end, which the profile
  above put on the thread that waits in `IO.wait`. This run did not profile it.
- A system that is more than a relay still pays that cost for each call to the store
  (`Http.serveStore`).
- A read still costs the server 881 to 987 µs of CPU, where the Go server's costs 162 to 209 µs
  in the table above. The cost of a round trip in the driver is the larger part of what is
  left.

### The driver now

The driver acts on items 1 and 2 of "Which first" above: a round trip is one task and one call
into libuv, and `BEGIN` goes with the first statement.

The same Mac, the same settings and the same commands, on 2026-11-29 (UTC): commit a7cd5215940c
for the driver before, and that commit with the two changes below. 101 of the 108 runs had more
than 1 core of other CPU, 9.3 cores at most, and the requests a second of one build differ by
a factor of two between runs in the worst row. Counts a request and ratios are what the table
shows.

Both builds are from before `Postgres.Typed.serve` ran with no runtime, so every Lanes row
below is of the application on a runtime, as `lanes-db-read-runtime` and
`lanes-db-write-runtime` are now. The section above measured the path with no runtime on the
driver before. The two changes have not been measured together.

```bash
bench/run.sh go lanes go-db-read lanes-db-read go-db-write lanes-db-write
```

At 1 / 16 / 64 connections:

| route | server | req/s | server CPU µs/req | server switches/req | round trips/req |
| --- | --- | --- | --- | --- | ---: |
| read | Lanes, the driver before | 642 / 2,054 / 1,884 | 3,659 / 1,554 / 2,173 | 223.6 / 65.8 / 95.9 | 3 |
| read | Lanes, one task a round trip | 2,632 / 7,534 / 7,426 | 354 / 464 / 473 | 47.7 / 19.4 / 17.8 | 3 |
| read | Lanes, and `BEGIN` with the first statement | 3,583 / 9,067 / 9,233 | 241 / 410 / 409 | 34.8 / 17.4 / 15.2 | 2 |
| read | Go, in the first run | 3,552 / 22,123 / 27,570 | 317 / 99 / 91 | 28.1 / 2.1 / 1.3 | 3 |
| read | Go, in the last run | 6,318 / 19,314 / 22,455 | 153 / 246 / 191 | 27.0 / 12.8 / 8.0 | 3 |
| write | Lanes, the driver before | 922 / 1,649 / 1,729 | 2,653 / 1,888 / 1,784 | 313.5 / 79.9 / 73.0 | 4 |
| write | Lanes, one task a round trip | 2,108 / 5,864 / 6,318 | 398 / 531 / 571 | 58.3 / 24.2 / 20.5 | 4 |
| write | Lanes, and `BEGIN` with the first statement | 2,716 / 4,481 / 6,725 | 322 / 345 / 516 | 50.1 / 20.5 / 18.5 | 3 |
| write | Go, in the first run | 2,382 / 15,415 / 19,583 | 421 / 157 / 174 | 37.5 / 4.3 / 5.1 | 4 |
| write | Go, in the last run | 3,881 / 17,319 / 20,672 | 198 / 165 / 125 | 36.1 / 4.9 / 1.5 | 4 |
| hello-world | `lanes`, in the last run | 13,121 / 32,702 / 27,041 | 71 / 107 / 118 | 9.9 / 4.3 / 5.0 | |
| hello-world | `go`, in the last run | 11,463 / 85,703 / 109,020 | 39 / 32 / 36 | 5.4 / 1.0 / 0.9 | |

- The first run is the driver before, beside `go-db-read` and `go-db-write`. The last run is
  the last driver, beside the four Go and hello-world rows. Go's own rows differ between the
  two by up to a factor of two.
- Round trips a request are the driver's. `pg_stat_statements` counted 3.00 and 4.00
  statements a request in every row, `BEGIN` among them.
- The write at 16 connections of the last run had 8.1 cores of other CPU. An earlier run of the
  same build gave 6,427 requests a second, 467 µs and 20.1 switches there.
- A round trip now costs the Lanes server 79 to 152 µs of CPU and 4.5 to 13.4 context
  switches: a database request's cost less `lanes`', over its round trips, in the last run. It
  costs the Go server 22 to 71 µs and 0.2 to 7.7 switches.
- At 64 connections Go answers 2.4 times the reads Lanes does and 3.1 times the writes, in the
  last run. In the first run it answered 14.6 and 11.3 times as many.
- The server's CPU a request is 3.5 to 15 times lower: 3,659 to 241 µs for a read at one
  connection, 1,784 to 516 µs for a write at 64.

**One task a round trip.** What a round trip of `Session.exec` did before, read from the code
and from `Std.Async`, where a `←` on a pending task is one task run twice:

- Four calls into libuv from tasks, each a handshake with the loop's thread: the send, a
  timer made, the timer started, the read.
- About 19 task runs: 7 for the send and its `try`, `for` and `←`; 12 for the race of
  `Async.within`, the read inside it and their `←`s. Three more ran when the timer ended,
  `timeout_ms` (10 s) later.
- A pool's checkout raced a second timer the same way, once an attempt.
- Each task that ended woke the thread that runs the runtime, which waited for its workers in
  `IO.wait`.

What it does now (`Lanes/Services/Postgres/IO/Client.lean`):

- One call into libuv from a task, the send. The read is started where the send ends, on the
  loop's thread, which holds the loop's lock already.
- One task run, woken by the read: it tells the connection the bytes and resolves the reply.
  The caller's `←` on the reply is one task more, run twice.
- No timer. A session has one watcher for all its requests, which sleeps to the deadline of
  the request in flight and closes the socket if it is late (`Lanes/Lib/Net/Deadline.lean`):
  one timer for each `timeout_ms` a session is in use.
- A checkout the pool answers at once starts no timer and waits on no task.
- The runtime waits for its workers on a parker (`Lanes/Runtime/IO/Shell.lean`), and no thread
  sits in `IO.wait`. Measured alone on the write route at 16 connections, in one run of 6 s
  each way, this took the switches a request from 51.7 to 23.3 and the CPU from 913 to 554 µs.
- Starting the read on the loop's thread, measured alone on the write route in two runs of 6 s
  each way: 26.4 to 23.1 switches a request at 16 connections, and no change at one.

**One round trip fewer.** `BEGIN` goes with the transaction's first statement in one request
(`Request.beginThen`, `Lanes/Services/Postgres/Conn.lean`): `BEGIN`'s `Parse`, `Bind` and
`Execute`, the statement's messages, one `Sync`. A transaction with no operation sends nothing.
The predicted 24 to 31% of the server's CPU was for a round trip of 600 µs. With a round trip
of 79 to 152 µs the change took 12 to 32% off the CPU of a read and 10 to 35% off a write's
(35% is the row with other CPU; the earlier run gave 12%).

**What is left of a round trip**, from `bench/profile.sh sample lanes-db-write 16 10` with one
task a round trip, before `BEGIN` moved. That run had other work on the machine, so only the
shares count:

- 28.5% of the server's CPU is allocating and freeing. The connection writes a request's
  messages as lists of bytes, twice: once to check that they fit (`Conn.valid`, 8% of the time
  tasks run) and once to send them (`Request.encode`, 5%). Reading the reply (`Conn.drain`) is
  7%.
- 26% is the kernel putting threads to sleep and waking them, where it was 73 to 85%: 11.2%
  on the task manager's lock and conditions, 3.8% on the event loop's lock, 10.8% not split.
- A task worker waits for the event loop's lock in the send for 31% of its time, and 1.6
  threads wait for that lock on average. This is cause 2 of "Where the time goes", once a
  round trip. It goes only if the transaction's next step runs on the loop's thread, where
  the reply is read, or if the driver's sockets leave libuv.
- The caller's `←` after each reply is a task run twice. A driver that hands the next step to
  `Session.exec` as a function would run it on the task the read woke.
- `COMMIT` with the last statement, and statements prepared once a connection, are as "The
  four answers" says.

## Results

The latest run on the warm machine.

- Date: 2026-11-27. Commit: 70d61f52d0aa.
- Machine: c7a.16xlarge (64 vCPUs), the server and the load generator pinned to disjoint
  halves of its CPUs.
- Settings: `GET /` answered with `hello\n`, keep-alive, 1, 16 and 64 connections; the
  workflow's defaults (three runs of 10 s after a 1 s warm-up, medians; `LEAN_NUM_THREADS` the
  server's CPUs).

Requests a second:

| Server | 1 | 16 | 64 | Server CPU |
| --- | ---: | ---: | ---: | --- |
| `go` (Go `net/http`) | 29,870 | 125,809 | 137,938 | up to 12.8 cores |
| `lanes` | 11,395 | 34,516 | 37,098 | 3.2 cores, 85–101 µs a request |

At 64 connections Lanes answers about a quarter of what Go does (3.7×). `lanes` is one actor,
and an actor runs on one thread at a time, so the application's logic uses one core whatever the
number of connections. The run is from before the free-running scheduler.

### Parallel actors and IO threads on the warm machine (2026-11-27, commit baec29b81c11)

Same machine and settings as above; `IO_THREADS` and `WORKERS` 8 (a quarter of the server's 32
CPUs). Requests a second at 1 / 16 / 64 connections, CPU µs a request at 64.

| server | req/s | CPU µs/req |
| --- | --- | ---: |
| `go` | 29,926 / 125,774 / 139,730 | 93 |
| `lanes` | 10,518 / 34,223 / 37,177 | 85 |
| `lanes-io` | 13,719 / 42,482 / 45,088 | 60 |
| `lanes-par` | 10,671 / 33,975 / 36,790 | 89 |
| `lanes-io-par` | 11,529 / 40,600 / 44,335 | 62 |
| `lanes-many` | 10,992 / 34,715 / 37,474 | 89 |
| `lanes-many-par` | 10,451 / 29,755 / 33,798 | 114 |
| `lanes-heavy` | 7,530 / 20,524 / 20,453 | 142 |
| `lanes-heavy-par` | 7,351 / 28,670 / 31,921 | 147 |

IO threads gain 21–30% and cut CPU a request by a quarter. Parallel actors gain 40–56% when each
step does real work (`heavy`) and cost about 10% when steps are trivial (`many`). These were waves too; the free-running scheduler
runs on the machine's hardware threads by default (`Runtime.Config.workers`).

### Database routes on the warm machine (2026-11-29, commit 0f061d5efcf0)

c7a.16xlarge, idle. The server is pinned to 32 CPUs, the load generator to 16 and PostgreSQL
16.15 to 16. Three runs of 10 s, medians, `POOL` 64. A read is one `get` and a write a `get`
and an upsert, each one transaction at `SERIALIZABLE`. `lanes-db-*` is served with no runtime
behind the gate.

Requests a second at 1 / 16 / 64 connections, with `LEAN_NUM_THREADS` 32:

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

The same servers with fewer Lean threads, at 64 connections:

| `LEAN_NUM_THREADS` | `lanes` req/s | read req/s | read CPU µs/req | read switches/req | write req/s |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 32 | 29,861 | 6,590 | 734 | 48.5 | 5,226 |
| 8 | 28,280 | 10,285 | 404 | 13.9 | 8,000 |
| 4 | 36,973 | 10,263 | 332 | 8.5 | 6,837 |

- More threads than the work needs cost throughput: every task goes through one lock of Lean's
  task manager, and 32 threads contend on it. Eight threads serve 56% more reads than 32.
- Reads stop near 10,300 a second at 4 threads and at 8, on under 4.2 cores. Every socket is on
  Lean's one event-loop thread, which more workers do not relieve.


### Several processes on the warm machine (2026-11-29, commit 5730de2a230f)

c7a.16xlarge, idle. N processes share the server's 32 CPUs: each is pinned to 32/N of them, has
as many Lean threads, and listens on its own port. The load generator sends each process the
same number of connections, with no balancer in the path. On the database routes the N pools
share 64 connections to PostgreSQL 16.15, which has 16 CPUs, and the load generator has 16. On
hello-world the load generator has 32. Three runs of 10 s, medians. No run was disturbed and no
request failed.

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

### An event loop a core, an experiment (2026-11-29, commits be1926b5d1c5 to 89107f50ef56)

An experiment for issue #403. `core-N` is `benchCore` (`bench/CoreMain.lean`) on `N` threads.

- Each thread is pinned to a CPU and runs one readiness loop (`bench/PerCore/Loop.lean` over
  `native/loop.c`: epoll, edge-triggered).
- Each thread listens on a socket of its own on the shared port (`SO_REUSEPORT`) and opens its
  own connections to PostgreSQL, 64 over all threads.
- The loop calls `Http.Conn.step`, `Gate.admit`, `Gate.receive`, `Direct.admitted`,
  `Direct.replied`, `Postgres.Conn.step`, `Sql.start`, `Sql.reply`, `Sql.committed` and
  `Retry.next`. It uses no task, promise, lock or `Std.Async`.
- A transaction's continuation between two round trips is a value kept with the connection
  (`PerCore.Stage`, `bench/PerCore/Attempt.lean`).
- `GET /` is a transaction with no operation. It takes the path of the database routes and
  sends PostgreSQL nothing. `lanes` answers `GET /` from an actor on a runtime.

c7a.16xlarge, idle. The server is pinned to CPUs 0 to 31. For hello-world the load generator
has CPUs 32 to 63. For the database routes it has 32 to 47 and PostgreSQL 16.15 has 48 to 63.
Three runs of 10 s, medians, `POOL` 64.

#### Hello-world grows with the cores, to 1,315,804 requests a second on 32

Requests a second at 64 / 256 / 1,024 connections. CPU and cores are the server's at 1,024.

| server | req/s | CPU µs/req | cores |
| --- | --- | ---: | ---: |
| `go` | 137,315 / 419,506 / 650,853 | 40.7 | 26.5 |
| `lanes` | 29,889 / 11,961 / 2,921 | 482.4 | 1.4 |
| `core-1` | 48,514 / 48,176 / 46,535 | 21.6 | 1.0 |
| `core-2` | 96,679 / 95,643 / 96,053 | 20.9 | 2.0 |
| `core-4` | 193,271 / 193,693 / 193,344 | 20.7 | 4.0 |
| `core-8` | 374,820 / 389,397 / 388,650 | 20.6 | 8.0 |
| `core-16` | 553,421 / 730,598 / 731,865 | 21.9 | 16.0 |
| `core-32` | 668,673 / 1,278,362 / 1,315,804 | 24.3 | 32.0 |

- At 256 connections 2, 4, 8, 16 and 32 cores serve 2.0, 4.0, 8.1, 15.2 and 26.5 times what one
  core serves.
- At 32 cores the load generator uses 31.9 of its 32 CPUs. The server and the load generator
  are both at their limit there.
- At 64 connections `core-16` and `core-32` use 12.8 and 16.7 cores: 64 connections, each with
  one request at a time, do not keep 32 threads busy.
- A request costs one core 20.6 µs: 12.1 µs in user code and 8.5 µs in the kernel
  (`profile.sh threads core-1 64 5`). At 32 cores it costs 24.3 µs.
- Go's request costs 93.7 µs at 64 connections and 40.7 µs at 1,024, of which 25.2 µs is user
  code (`profile.sh threads go 1024 5`).
- `lanes` serves fewer requests as connections grow: 2,921 a second at 1,024.

#### Reads grow with the cores up to 8, then stop at a lock inside PostgreSQL

Requests a second at 64 / 256 / 1,024 connections. The other columns are at 256.

| server | req/s | server CPU µs/req | server cores | PostgreSQL cores |
| --- | --- | ---: | ---: | ---: |
| `go-db-read` | 123,521 / 133,342 / 134,116 | 189.1 | 25.2 | 9.5 |
| `lanes-db-read` | 6,542 / 7,543 / 3,899 | 1,280.2 | 9.7 | 0.7 |
| `core-db-read-1` | 14,960 / 14,348 / 10,862 | 70.0 | 1.0 | 1.3 |
| `core-db-read-2` | 30,061 / 30,235 / 26,554 | 66.4 | 2.0 | 2.6 |
| `core-db-read-4` | 60,607 / 62,016 / 58,568 | 64.8 | 4.0 | 5.1 |
| `core-db-read-8` | 117,203 / 120,979 / 118,260 | 65.8 | 8.0 | 10.5 |
| `core-db-read-16` | 127,693 / 126,128 / 121,957 | 79.6 | 10.1 | 11.2 |
| `core-db-read-32` | 128,624 / 125,117 / 122,108 | 86.2 | 10.8 | 11.3 |

- At 64 connections 2, 4 and 8 cores serve 2.0, 4.1 and 7.8 times what one core serves, each
  thread busy all the time.
- At 16 and 32 cores reads stop between 122,000 and 129,000 a second, and the server uses 10 to
  11 of its cores. Go stops at 134,116.
- What limits them there is PostgreSQL's lock on its list of finished serializable
  transactions. Of the 64 backends, 34 on average wait for `LWLock:SerializableFinishedList`
  under `core-db-read-16`, and 37 under `core-db-read-32` at 1,024 connections
  (`profile.sh waits`). Under Go 12 do, and 33 wait for Go.
- More connections do not help: with `POOL` 96, `core-db-read-16` serves 116,108 and Go 125,939.
- More CPUs for PostgreSQL help a little: with 24 in place of 16, `core-db-read-16` serves
  139,048 and Go 143,172, and PostgreSQL uses 12.6 of them.
- A read costs the server 65 to 70 µs on up to 8 cores, and Go 189 µs. In the profile run it is
  63.9 µs, 37.5 µs of it user code, against Go's 151.5 µs and 66.1 µs.
- At 16 and 32 cores a read costs the server 80 and 86 µs. A thread with spare time sleeps and
  wakes for each event, where a busy thread takes many events from one wait.
- A read costs PostgreSQL 89 µs under the loop and 72 µs under Go. Lanes' driver has each
  statement parsed at each use, and pgx prepares it once a connection.
- `core-db-read-1` costs 92.6 µs a request at 1,024 connections. The gate's waiting requests
  are a `List`, searched at each arrival and each answer, and 1,024 wait there.
- At 256 and 1,024 connections `lanes-db-read` answered 3,592 and 79,055 requests of its three
  runs with an error status.

#### Writes stop at PostgreSQL's commits, for Go and the loop alike

Requests a second at 64 / 256 / 1,024 connections. The other columns are at 256.

| server | req/s | server CPU µs/req | server cores | PostgreSQL cores |
| --- | --- | ---: | ---: | ---: |
| `go-db-write` | 31,989 / 32,395 / 32,606 | 253.0 | 8.2 | 4.5 |
| `lanes-db-write` | 5,177 / 5,643 / 3,790 | 1,482.2 | 8.4 | 1.2 |
| `core-db-write-1` | 10,827 / 10,001 / 7,975 | 100.6 | 1.0 | 2.2 |
| `core-db-write-2` | 20,670 / 19,112 / 17,620 | 96.8 | 1.9 | 4.0 |
| `core-db-write-4` | 22,243 / 22,356 / 21,188 | 97.5 | 2.2 | 4.5 |
| `core-db-write-8` | 26,819 / 31,980 / 31,955 | 107.5 | 3.4 | 6.5 |
| `core-db-write-16` | 27,250 / 31,999 / 32,011 | 122.0 | 3.9 | 6.6 |
| `core-db-write-32` | 24,774 / 31,997 / 31,981 | 131.7 | 4.2 | 6.7 |

- Writes stop at 32,000 a second for both. Of the 64 backends, 46 wait for `LWLock:WALWrite`
  under `core-db-write-16` and 47 under Go: a commit waits for the log to reach the disk.
- More connections raise it: with `POOL` 96, Go serves 44,118 and `core-db-write-16` 41,466.
- The loop reaches 32,000 on 8 threads with 3.4 cores. Go uses 8.2.
- On 4 threads the loop serves 22,356 with 2.2 of its 4 cores. Why it is short of 32,000 there
  was not looked into.

#### A request costs the loop less server CPU than it costs Go

| route, 256 connections | loop µs/req | Go µs/req |
| --- | ---: | ---: |
| hello-world, 8 threads | 20.6 | 50.9 |
| read, 8 threads | 65.8 | 189.1 |
| write, 8 threads | 107.5 | 253.0 |

- User code alone is 12.1 µs against Go's 25.2 µs for hello-world, and 37.5 µs against 66.1 µs
  for a read.
- Allocating, freeing and counting references are about a third of the loop's user code: 33%
  for hello-world and 37% for a read, by `profile.sh sample` on macOS. The warm machine does
  not let a job use `perf` (`perf_event_paranoid` is 4).
- With `PERCORE_CHECK` set, a thread says who counts the references to what it holds. The
  application's bridge and handler are constants nobody counts. The configuration, the table of
  sockets, a connection and its buffer are counted by one thread. None is shared.

#### Beside several processes, one process with a loop a core needs a third of the CPU

The numbers of "Several processes on the warm machine" above are from the same machine and
day, at 256 connections.

- Sixteen processes serve 120,047 reads a second on 22.7 cores, 189 µs a read.
  `core-db-read-8` serves 120,979 on 8.0 cores, 65.8 µs a read.
- Sixteen processes serve 472,938 hello-world requests a second on 28.3 cores. `core-32` serves
  1,278,362 on 31.0.
- At 1,024 connections `core-32` takes at most 83 MB for hello-world and 93 MB for reads.
  Sixteen processes take 1,365 MB together for reads.

#### What the prototype is, and what it leaves out

- 230 lines of C, 19 of them for kqueue, and 688 lines of Lean: 71 of bindings, 58 for the
  attempt and 559 for the loop.
- It serves plain TCP, with requests and responses that do not stream, to an application whose
  logic is a handler that asks for no ids, and connects to PostgreSQL with trust
  authentication.
- It leaves out TLS on both sides, WebSockets and other protocol switches, streamed bodies and
  responses, views, `arrive`, compression, the operators' endpoints, the access log and the
  counts.
- Its pool is a fixed number of connections a thread. A thread's requests wait for that
  thread's connections while another thread's are free. There is no checkout deadline, no
  second host, no name lookup, and a connection that closed is opened again at the next tick.
- Its deadlines are a look at every socket of the thread each 25 ms. A response the client does
  not take has no deadline, and a connection closes without the wait that lets the client read
  the last response.
- It has no stop: no drain, no signal, no `stop` told to a connection.
- The gate's bound (`maxPending`) and the bound on connections hold for each thread, so the
  process admits `N` times as many. Request ids are a thread's own, apart by a stride of 2^48.
- An application with actors is not served: a request would have to cross from a loop to the
  runtime's workers and back.

