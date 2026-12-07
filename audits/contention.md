# Contention under `SERIALIZABLE`: what is measured and what is not

An audit for issue #889, of commit `d5193e781cf8`. It reads the benchmark and the claims and
changes no code. One small smoke run is under "Smoke test".

## Headline findings

- **One conflict shape has a recorded number: many requests that read and write one row.**
  The number is from servers that are deleted (`bench/README.md` lines 531 and 566: 813 to 915
  requests a second on one key, 69% failed at 256 connections). The v0.1 driver has no recorded
  run under contention: `bench/README.md` line 629 says so for `lanes-db-contend` and
  `go-db-contend`.
- **No workload puts distinct rows on one page.** Every route spaces its rows 1,000 apart
  (`bench/LanesDb.lean` line 38, `bench/go/db/main.go` line 28). Issue #889 says "separate rows
  on one page" is measured. No server in `bench/servers.sh` does that.
- **No workload has a conflict that only `SERIALIZABLE` raises.** The hot row is a write-write
  conflict on one row, which `REPEATABLE READ` refuses too. A transaction that reads rows
  another writes, a scan beside an insert, and a promoted predicate lock are measured nowhere.
- **The five shapes of the issue are unmeasured**: the payments place-order transaction, readers
  and writers on shared pages, the lease worker's claim round with several workers, live queries
  with watchers, and idempotency keys under replay. Each can be added to `bench/LanesDb.lean`
  as a route; two need a small change to `bench/go/load/main.go`.
- **`docs/CLAIMS.md` states the limit in words and gives no number.** Lines 288, 291, 292, 341
  and 342 say what conflicts and what relieves it. No line says where throughput falls off, how
  many requests fail at the retry bound, or cites `bench/README.md` for it. `README.md`'s
  benchmark table has no contended row.

## How a serialization failure is retried

| Fact | Value | Where |
| --- | --- | --- |
| Attempts a call | 5 (`attempts_max`) | `Lanes/Db/CallFlow.lean` (`CallFlow.Config`), `Lanes/Services/Postgres/IO/Database.lean` (`Database.attempts_max`) |
| First wait | 10 ms (`backoff_ms`) | the same two structures |
| Longest wait | 200 ms (`backoffMax_ms`) | the same two structures |
| Wait before attempt `n + 1` | `min max (base * 2^n)`, the second half drawn at random | `Lanes/Db/Retry.lean` (`Retry.backoff_ms`, `Retry.backoff_le`, `Retry.half_le_backoff`) |
| What counts as a conflict | SQLSTATE `40001`, `40P01` and `23505` | `Lanes/Services/Postgres/Sql.lean` (`retryable`) |
| The decision | `Retry.next`, then `CallFlow.decide` with the call's `deadline_ms` | `Lanes/Db/Retry.lean`, `Lanes/Db/CallFlow.lean` |
| Who follows it | the pool's driver and the core's loop | `Lanes/Services/Postgres/IO/Core.lean` |
| Result at the bound | `Outcome.failed Failure.conflict` | `Lanes/Db/Retry.lean` (`Retry.next`) |
| What the client sees | `503` with `temporary error, please try again` | `Lanes/Web/Http/Router.lean` (`onDbOutcome`) |
| What the operator sees | `conflicts` (attempts rolled back) and `conflicted` (calls failed at the bound), by kind | `Lanes/Db/Counts.lean`; `lanes_store_conflicts_total` in `LanesTests/PostgresStore.lean` |

- With the defaults a call waits 5 to 10, 10 to 20, 20 to 40 and 40 to 80 ms between its five
  attempts: 75 to 150 ms in all before it fails.
- A lost `COMMIT` is never tried again. The call is answered `unknown`, HTTP `504`.
- The benchmark's Go server copies the policy (`attemptsMax`, `backoffMs`, `backoffMaxMs` in
  `bench/go/db/main.go`) and answers `503` at the bound. It counts `40001` and `40P01` only.
- The bench application answers `503` with `failed` (`renderOutcome` in `bench/LanesDb.lean`).
  It is given no `Counts`, so a run's conflicts come from PostgreSQL alone.

## How a run counts conflicts

- `bench/run.sh` (`db_counts`) reads `pg_stat_statements` and `pg_stat_database` after each run.
- `bench/go/summary/main.go` reports attempts a request (`BEGIN`s over responses) and conflicts a
  request (`BEGIN`s less `COMMIT`s over responses) for a database server.
- For a `hot-*` server it reports requests answered 2xx a second, the share answered otherwise,
  and `xact_rollback` a request.
- `bench/go/load/main.go` counts every answer outside 200 to 299 as `non2xx`. A `503` at the
  retry bound is one of them. Nothing separates it from a `503` of a full pool queue.

## Table A: the shapes measured

Every transaction is `SERIALIZABLE` on one table of 1,100,000 rows of two `bigint` columns.
Connection `k` uses row `1000 * k`. Line numbers are of `bench/README.md`.

| Workload | What can conflict | API | Connections | Requests a second | Conflicts or rollbacks a request | Failed at the bound | Lines |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `lanes-db-read` | nothing: each connection reads its own row, `READ ONLY` | `QueryM`, one `get` | 1, 16, 64 | 676 / 3,121 / 3,680 on one CPU | zero rollbacks | zero errors | 586 to 588, 602 |
| `lanes-db-read`, earlier driver | the same | the same | 64, 256, 1,024 | 127,164 / 122,933 / 121,175 | not recorded | none failed | 493, 503 |
| `lanes-db-write` | nothing: each connection reads and upserts its own row | `TxnM`, `get` then `upsert` | 1, 16, 64 | 229 / 1,365 / 1,694 on one CPU | zero rollbacks | zero errors | 586 to 588, 606 |
| `lanes-db-write`, earlier driver | the same | the same | 64, 256, 1,024 | 25,576 / 32,024 / 31,996 | not recorded here; "one attempt a request" in the run of line 366 | none failed | 493, 505, 366 |
| `lanes-db-write-x16`, earlier driver | the same, 16 processes | the same | 256 | 32,906 | one attempt a request | none failed | 364 to 366, 376, 392 |
| `lanes-db-write-live` | each write also inserts one row of `lanes_announced`; no client watches | `TxnM` on a live table | 1, 16, 64 | 195 / 1,066 / 1,289 on one CPU | "zero conflicts" | zero errors | 607, 619 to 621 |
| `lanes-db-read-live` | nothing: own row, no client watches | `runLiveQuery` | 1, 16, 64 | 496 / 2,119 / 2,570 on one CPU | zero rollbacks | zero errors | 603, 617 to 618 |
| `lanes-db-contend` | every connection reads and upserts row 0 | `TxnM`, `get` then `upsert` | not run | not recorded | not recorded | not recorded | 50, 629 |
| `go-db-contend` | the same, in Go | pgx | not run | not recorded | not recorded | not recorded | 56, 629 |
| `hot-loops-one` (deleted server) | every request adds one to one row | a `DbM` transaction on loops | 64, 256 | 915 / 809; again 898 / 813 | not recorded | 69% at 256, p99 150 ms | 531, 566 |
| `hot-loops-eight` (deleted) | eight rows, drawn evenly | the same | 64, 256 | 2,879 / 3,826 | not recorded | 26% at 256 | 531 |
| `hot-loops-zipf` (deleted) | 1,024 rows, Zipf 1.1 | the same | 64, 256 | 4,174 / 7,693 | not recorded | 16% at 256 | 531 |
| `hot-loops-apart` (deleted) | nothing: a row a connection | the same | 64, 256 | 32,759 / 32,057 | not recorded | none | 531 |
| `hot-tune-one` (deleted) | one row, longer retries | the same | 64, 256 | 829 / 838 | not recorded | 3% at 256; p99 0.5 to 7.7 s | 532, 547 to 548 |
| `hot-inc-one` (deleted) | one row, one `UPDATE` statement | one statement | 64, 256 | 748 / 453 | not recorded | 79% at 256 | 537, 549 to 550 |
| `hot-hotmerge64-one` (deleted library) | one row behind one writer that merges its queue | hot rows | 64, 256 | 25,196 / 42,769 | no rollback | none | 569, 571 |
| `hot-merge64-one-x4` (deleted) | one row, four processes with a lane each | lanes | 256 | 15,788 | about 0.01 rollbacks a request | 1.4% | 554 to 556 |
| `hot-go-one` | one row, in Go | pgx, `/hot/` | 64, 256 | 870 / 783 | not recorded | 54% at 256 | 539 |
| `hot-go-eight`, `hot-go-zipf` | eight rows; 1,024 rows by Zipf | pgx | 64, 256 | 2,800 / 3,546; 3,429 / 6,060 | not recorded | 17%; 12% at 256 | 539 |
| `hot-golane64-one`, `hot-goincbatch64-one` | one row behind a lane in Go | pgx | 64, 256 | 25,562 / 52,911; 30,688 / 61,094 | not recorded | none (line 543) | 540 to 541 |

What the table shows:

- **The servers left in `bench/servers.sh` that contend are `lanes-db-contend`, `go-db-contend`
  and the Go `hot-*` servers.** `HOT_IMPLS` lists Go servers only. `bench/README.md` lines 110
  to 112 say the Lean hot-row servers were removed.
- **The only Lanes numbers under contention are of removed code.** Lines 523 to 527 and 560 to
  562 date them to commits `4c7deb749` and `c9b8193`, before the unified driver.
- **`eight` and `zipf` are separate rows on separate pages.** The Go route uses row
  `rowSpacing * key`. They measure how often two requests draw one key, not page locks.
- **The rollbacks a request of the plain hot-row servers are in no table.** The report prints
  them (`bench/go/summary/main.go`), and `bench/README.md` records only the share failed.
- **Nothing measures conflicts on a schedule.** `LanesTests/Large.lean` runs the bounds, the live
  model, `LiveServe.tickCost` and the lease model. `LanesTests/Bounds.lean` measures bytes, rows
  and replay time. `.github/workflows/large.yml` runs them nightly, on no PostgreSQL.
  `.github/workflows/bench.yml` runs by hand only. `.github/workflows/services.yml` runs the
  oracles nightly and counts no conflicts.
- **Tests pin the mechanism, not a rate.** `LanesTests/PostgresStore.lean` has two calls on one
  row: three attempts, one conflict, two commits, and with one attempt each one call
  `failed .conflict`.

## Table B: the shapes not measured

A search of `bench/` for `placeOrder`, `onceM`, `claimDueM`, `Idempotency`, `scanWhere`,
`insert` and `/_lanes/live` finds no workload. `bench/LanesDb.lean` has three routes: `/`,
`/read/<k>` and `/write/<k>`.

| Shape | The real code | Covered now | Extend which workload |
| --- | --- | --- | --- |
| a. Read rows of several tables, write one or more | `Shop.placeOrder` in `examples/payments/Shop/Domain.lean` | no | a new route in `bench/LanesDb.lean` |
| b. Readers and writers on shared pages; lock promotion | any `get` or `scanWhere` beside a write | no | a `spacing=` argument and a mixed path |
| c. The lease worker's claim round, 2 to 8 workers | `Lease.claimDueM` in `Lanes/Db/Lease.lean` | no | two new routes in `bench/LanesDb.lean` |
| d. Live queries with many watchers during writes | `Lanes/Web/Http/LiveWire.lean`, `Lanes/Services/Postgres/Live.lean` | no: tokens are issued, nobody subscribes | `lanes-db-write-live` plus subscribers in the load generator |
| e. Idempotency keys under replay | `Keys.onceM` in `Lanes/Db/Once.lean` | no | a new route in `bench/LanesDb.lean` |
| f. Inserts under fresh ids | `DbM.freshId`, `TableRef.insert` | no: the bench only upserts rows that exist | a new route |
| g. A range scan beside inserts into its range | `TableRef.scanWhere`, `Queue.listDueM` | no | a new route |
| h. Several instances on one hot row, v0.1 driver | `<server>-x<N>` of `bench/servers.sh` | only for the deleted lanes (line 554) | `lanes-db-contend-x4`, no code |
| i. The live table's prune beside writers | `Live.pruneExcess`, `Reader.prune` | no: runs are too short | a longer `lanes-db-write-live` run |
| j. SQLite's one writer | `Lanes/Services/Sqlite/IO/Database.lean` | no SQLite server in `bench/` | a new server |

### a. The payments place-order transaction

- `Shop.placeOrder key order amount` is one `TxnM` over three tables, `placed`, `orders` and
  `charges` (`ShopDb`).
- It reads the key's row in `placed` (`Keys.checkM`).
- When the key is fresh it runs `Shop.addOrder`: a `get` of the order, an `insert` into
  `orders`, and `Queue.enqueueWithIdM` into `charges`, which reads the job's id and its unique
  `by_key` index and writes both the `by_key` and the `by_due` index.
- It then inserts the key's row (`Keys.recordM`), which also writes the `by_created` index.
- So it reads three tables and writes three. The route is `POST /orders` in
  `examples/payments/Shop/Web.lean`.
- To measure it: add the three tables to `BenchDb` in `bench/LanesDb.lean` and a route
  `GET /place/<n>` that runs the same four steps with key `k-<n>` and order `n`.
- The load generator sends one fixed path a connection, so add a `{seq}` placeholder to
  `bench/go/load/main.go`, beside `{key}`, that gives each request a number no other has.
- Count attempts a request, conflicts a request and `non2xx`, at 16, 64 and 256 connections.
  The report already has these columns for a server whose name holds `-db-`.
- What it would show: whether orders placed at once roll each other back through the last page
  of four indexes (`docs/CLAIMS.md` lines 288 and 342).

### b. Readers and writers on shared pages

- Every workload keeps rows 1,000 apart, so no two connections share a heap page or an index
  page. `rowSpacing` is a constant in `bench/LanesDb.lean` (line 38) and in
  `bench/go/db/main.go`.
- To measure it: give `benchDb` a `spacing=N` argument and `bench/go/db/main.go` a `-spacing`
  flag, and add servers `lanes-db-write-near` and `go-db-write-near` to `bench/servers.sh` with
  `spacing=1`. Then 64 connections write 64 rows of one heap page and one index leaf.
- For the mix: let odd connections ask `/read/{conn}` and even ones `/write/{conn}`. That needs
  a second path in `bench/go/load/main.go`, or a route `/mix/<k>` that picks by `k`.
- For promotion: add a route `/scan/<k>` that reads 64 rows with `scanWhere`. PostgreSQL's
  sample configuration has `max_pred_locks_per_page = 2` and `max_pred_locks_per_relation = -2`,
  which promotes past 31 locks on one table. A scan of 64 rows should then hold a lock on the
  whole table.
- Count attempts and conflicts a request for the readers and the writers apart. A Lanes read is
  `READ ONLY` and not `DEFERRABLE`, and `docs/CLAIMS.md` line 292 says it can still be rolled
  back or roll another back.
- `Lanes/Services/Postgres/README.md` lists promotion among what the oracle does not compare.

### c. The lease worker's claim round

- `Lease.claimDueM limit` is one `TxnM`. It reads the clock (`DbM.nowMs`).
- It lists up to `min limit batch_max` ids with `Queue.listDueM`: a `scanWhere` of pending rows
  due by now, earliest first, through the `by_due` index (`status`, `due_ms`, `id`).
- `Lease.claimEachM` then runs `Queue.claimM` for each id: a `get` by id and a `replace` that
  raises `attempts` and `lease` and moves `due_ms` forward by `lease_ms`.
- So a round reads the head of `by_due` and writes up to `batch_max` (16) rows, each moving
  inside `by_due`.
- Two workers that start a round at once list the same ids. Both write the same rows, so one
  round is rolled back and retried; after five attempts it claims nothing
  (`Lease.program`: `.failed _` gives `.claimed []`). The worker waits `poll_ms` (1,000) when a
  round finds nothing (`Lanes/Web/IO/Jobs.lean`).
- `LanesTests/Lease.lean` model-checks two workers for safety. `LanesTests/Worker.lean` runs
  two workers in turn. Neither counts rollbacks on PostgreSQL.
- To measure it: add a jobs table to `BenchDb` and two routes to `bench/LanesDb.lean`:
  `/enqueue/<n>` (`Queue.enqueueM`) and `/claim/<k>` (`Lease.claimDueM` with `limit` 16). Each
  connection of `/claim/{conn}` stands for a worker, so `CONNS="2 4 8"`.
- Fill the table first, then count rounds a second, attempts and conflicts a request, `non2xx`,
  and the jobs claimed (`SELECT count(*)` of rows with `attempts > 0` after the run, over the
  rounds).
- A second run with `/finish` after each claim (`Lease.finishM`) would show the finish's share.

### d. Live queries with watchers

- `lanes-db-read-live` answers each read with a watch token (the `lanes-live` header).
  `lanes-db-write-live` inserts a row of `lanes_announced` a write.
- The load generator only sends `GET` and never opens `POST /_lanes/live`. So no watch is held,
  nothing is told, and no client fetches again.
- `LanesTests/LiveServe.lean` (`tickCost`) measures the pure machine at `watches_max` (10,000)
  nightly. It measures no PostgreSQL and no socket.
- What is unmeasured: the fetches that follow a write. Each watcher told of a change reads its
  route again, one `SERIALIZABLE READ ONLY` transaction each, while the writers run.
- To measure it: add `-watchers N` to `bench/go/load/main.go`. Each watcher reads `/read/<k>`,
  posts its token to `/_lanes/live`, holds the stream, and reads the route again at each event.
  Run `lanes-db-write-live` with 0, 100, 1,000 and 10,000 watchers on the written rows.
- Count writes a second, events delivered a second, fetches a second, time from commit to
  event, and conflicts a request for writes and for fetches apart.

### e. Idempotency keys under replay

- `Keys.onceM ref key requestHash body onMismatch` reads the key's row. A row with the same hash
  answers the stored answer and runs nothing. A fresh key runs `body` and inserts the row in the
  same transaction.
- The key is the table's primary key. `Lanes/Db/Once.lean` says a repeat that races the first is
  a serialization failure or a unique violation, which the driver retries; the retry finds the
  key. `retryable` counts `23505` for that.
- Lanes' insert is not `ON CONFLICT DO NOTHING`. `Lanes/Services/Postgres/Sql.lean` (lines 36 to
  39) says why: a PostgreSQL without the fix takes no predicate lock on the row that clause
  finds. The insert reads that its key is free in the same statement instead. That is the
  comment `AGENTS.md` quotes.
- Three cases are unmeasured: a replay after the first committed (one read, no write), two first
  uses of one key at once (one is rolled back and replays), and first uses of neighbouring keys
  at once (they share an index page, as `docs/CLAIMS.md` line 342 says of enqueues).
- To measure it: add a `Keys` table to `BenchDb` and a route `/once/<key>` to
  `bench/LanesDb.lean` that runs `onceM` around `writeTxn`. Drive it with `{key}` and `-keys N`:
  a small `N` is mostly replay, `{seq}` is all fresh, and `-keys` equal to the connections
  races first uses in the warm-up.
- Count attempts and conflicts a request and `non2xx`. Check after the run that the counter rose
  once a key.

### Other shapes

- **f. Inserts under fresh ids.** `docs/CLAIMS.md` line 288 says inserts at once under ids of
  one index page may conflict. No number backs it. A route that inserts a row under
  `DbM.freshId` would give the rate.
- **g. A scan beside inserts.** `listDueM` and every index of an application read ranges. No
  bench route calls `scanWhere`.
- **h. Several instances.** `lanes-db-contend-x4` needs no code: `bench/servers.sh` already
  splits any server into N processes.
- **i. The live table's prune.** A writer prunes past `announced_max` (16,384) rows every 256
  writes, and a reader deletes rows `keep_ms` (10 s) old. The recorded run is 3 s at 1,289
  writes a second at most, about 5,000 rows. So neither delete ran beside the writers.
- **j. SQLite.** `docs/CLAIMS.md` line 311 states the one-writer limit. `bench/` has no SQLite
  server.

## Whether the documents state the limit

### `README.md`

- The benchmark table is at lines 190 to 194. Its rows are `lanes-db-read`, `lanes-db-write` and
  `lanes-handler`, each connection on its own row. It has no contended row.
- Line 202 is the only mention of conflicts: "enabled (`lanes-db-read-live` /
  `lanes-db-write-live`, zero conflicts)."
- Lines 119 to 120 say transactions are "retried automatically on serialization conflict". They
  give no bound and no cost.
- So `README.md` does not state the limit under contention.
- The table's numbers are of commit `65114ebf1134` (`bench/README.md` lines 489 to 505), on
  `Postgres.Typed.serve`. `bench/README.md` lines 629 to 631 say the v0.1 stack has no run on
  the 64-vCPU machine. The table does not say that.

### `docs/CLAIMS.md`

It states what conflicts and what relieves it. It states no rate, no fall-off and no retry
bound as a limit.

- Line 55: "HTTP requests a second at 1, 16 and 64 connections, beside Go `net/http`. measured:
  `bench/README.md`". This is the only `measured:` line that cites the benchmark. It names no
  database workload.
- Line 288: "limit: Inserts at once under ids that belong on one page of the key's index may
  conflict. …"
- Line 291: "limit: Two transactions that update one row conflict at `SERIALIZABLE`, also when
  each is a single statement such as an increment: the second fails with a serialization
  failure once the first commits, and is tried again. Rows inserted, or one writer, relieve a
  row every request writes."
- Line 292: "limit: A query's transaction is not `DEFERRABLE`: a serialization failure may still
  roll it back, the driver then tries it again, and it may be one of the transactions whose
  conflict rolls another back."
- Line 341: "limit: Workers on one table still roll back some of each other's claims and
  finishes. Jobs whose ids, keys or due times are neighbours share a page of an index, and
  PostgreSQL locks what a `SERIALIZABLE` transaction read by page. …"
- Line 342: "limit: Enqueues at once whose keys are neighbours in order may roll each other
  back: … Keys far apart in order do not."
- Line 232 claims the retry flow (`Lanes.Db.CallFlow.decide_wait_le`, `Lanes.Db.Retry.backoff_le`).
  Line 260 claims the counts.

What is missing from `docs/CLAIMS.md`:

- A line that a call fails with `503` after five attempts, and how often that happens on a hot
  row (69% of requests at 256 connections in the one recorded run).
- A `measured:` line for throughput on one row, with its place in `bench/README.md`.
- A line that rows of one page conflict as one row does, for plain reads and writes. Line 341
  says it of jobs only.
- A line on a round of two workers listing the same due jobs (shape c).
- The advice of issue #889, question 4: shape keys so that hot rows are apart, and keep a hot
  counter out of the rows a request also reads. Line 291 has half of it ("Rows inserted, or one
  writer").
- Line 291 points at "one writer". The hot-row library that was that writer is gone from
  `Lanes/` (`bench/README.md` lines 110 to 112), so the claim names a relief the library no
  longer ships.

### `known-limit` issues

One is open: #884, "Finished jobs and idempotency keys are never pruned: nothing schedules
pruneTerminalBeforeM or pruneBeforeM". None is about contention. #884 bears on shapes c and e:
both tables only grow, so their indexes do too.

## Smoke test

These are smoke-test numbers, not measurements. They show only that the workloads still build
and run at commit `d5193e7`. The container is shared and noisy, has 4 CPUs, and runs the load
generator, the server and PostgreSQL 16.15 together. Each run was made once.

- Built with `go build` in `bench/go` and `lake build benchDb` in `bench/`.
- Run as root under `scripts/with-postgres`, driving each server by hand: `bench/run.sh` starts a
  PostgreSQL of its own, which `initdb` refuses as root. So the report of
  `bench/go/summary/main.go` (attempts and conflicts a request) was not produced. Rollbacks are
  the `xact_rollback` delta of `pg_stat_database`, warm-up included.
- Each run: 8 connections, pool of 8, 2 cores, 1 s warm-up, 3 s measured.

| Server | Path | Requests a second | Non-2xx (of requests) | Commits | Rollbacks | p50 / p99 |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| `lanes-db-write` | `/write/{conn}` | 3,872 | 0 of 11,617 | 15,522 | 0 | 1.9 ms / 4.9 ms |
| `lanes-db-contend` | `/write/0` | 803 | 71 of 2,410 | 3,069 | 1,384 | 1.2 ms / 134 ms |
| `hot-go-one` | `/hot/0` | 793 | 37 of 2,379 | 3,153 | 1,235 | 1.3 ms / 221 ms |

What the smoke test shows:

- All three workloads start, load their rows and answer after the cleanup. No errors and no
  reconnects.
- The write workload on separate rows had no rollback.
- On one row both the Lanes server and the Go server rolled back and answered some requests
  `503` at the retry bound. So the conflict and retry path runs end to end on the v0.1 driver.
- Nothing here says how the rates compare with the recorded ones, or Lanes with Go.

## What I verified / what I inferred

Verified by reading the files at commit `d5193e781cf8`:

- All of `bench/README.md`, `bench/LanesDb.lean`, `bench/run.sh`, `bench/servers.sh`,
  `bench/go/db/main.go`, and the counting in `bench/go/summary/main.go` and
  `bench/go/load/main.go`.
- The retry policy in `Lanes/Db/Retry.lean`, `Lanes/Db/CallFlow.lean` and
  `Lanes/Services/Postgres/IO/Database.lean`, and the `503` in `Lanes/Web/Http/Router.lean`.
- `Shop.placeOrder`, `Keys.onceM`, `Lease.claimDueM`, `Queue.listDueM`, `Queue.claimM` and
  `Queue.enqueueWithIdM`, by their source.
- The quoted lines of `README.md` and `docs/CLAIMS.md`, with their line numbers.
- The open `known-limit` issues, through the GitHub API.
- That `LanesTests/Large.lean`, `LanesTests/Bounds.lean` and the workflows count no conflicts.

Inferred, not run:

- That rows 1,000 apart never share a page. A row of two `bigint` columns takes about 40 bytes,
  so a heap page holds about 200 and an index leaf a few hundred.
- That two rounds of `claimDueM` at once list the same ids and one is rolled back. It follows
  from `listDueM` reading the earliest due rows with no lock that skips; no test or run shows
  the rate.
- That a scan of 64 rows is promoted to a lock on the table. The thresholds are read from
  PostgreSQL 16's sample configuration, and the behaviour is from PostgreSQL's documentation.
- That neither delete of `lanes_announced` ran in the recorded live run, from its length and
  rate.
- That the Lean `hot-*` rows of `bench/README.md` cannot be run again: `HOT_IMPLS` lists none,
  and `Lanes/` has no hot-row module.

Not done:

- No benchmark was run beyond the smoke test above. Question 3 of issue #889, whether the recorded numbers
  still hold after the v0.1 cleanup, is open until `lanes-db-contend` and the write workloads
  run on the warm machine.
- `bench/profile.sh` and `bench/sample_shares.py` were searched for workloads and hold none;
  they profile the servers of `bench/servers.sh`.
- I did not read the per-core driver's use of a pool connection during a backoff, so whether a
  waiting retry holds a connection is not stated here.
