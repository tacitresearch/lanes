# Verification run on `main` after PRs #859–#871

Commit verified: `5a5450d` (merge of #870), the head of `main` when the run began. #872 (live
model) merged at 07:03 UTC, during the run, and is **not** covered. No library code was changed;
this branch adds only this file. Raw logs were kept in the session's scratch directory and are
quoted here where they matter.

Machine: 4 cores, 15 GB, Linux, Lean `v4.37.0-rc1`, PostgreSQL 16.15, Redis 7.0.15, Go 1.24.7,
Python 3.13.18, moto 5.2.6 (installed by `oracles/moto/run.sh`). No tool was missing.

## Summary

| Area | Result |
| --- | --- |
| Build, tests, checks, large checks, lint | all pass |
| Examples and `bench/` | all build and pass; `proved-runs` has no findings |
| Reference oracle, 100,000 cases × 20 packages | 0 disagreements |
| Redis and moto service oracles | pass |
| PostgreSQL service oracle, 5 runs at 40 cases | 5 of 5 pass; the flaky history did not fail in 50 runs of its shape |
| PostgreSQL service oracle, duration | **19 min a run at 40 cases**; the default 2000 cannot finish in the nightly's 90 min (introduced by #866) |
| Listed mutants run | 14 run: 13 killed, **1 only hangs** |
| Generated mutants run | 3 run: **2 survive**, **1 only hangs** |
| `lanesReach --library --unused` | 294 proved and not reached, 1158 unused |
| Stale references | 9 lines left by the night's deletions (section 6) |
| Flaky test | `pool runner: in-flight openConn…` failed 1 of 12 runs; older than the night's PRs |

Findings that need someone's attention, most important first:

1. **The PostgreSQL histories oracle is about three orders of magnitude slower** (section 4).
   `LANES_ORACLE_CASES=40` takes 19 min, 12.3–13.4 min of it in 40 random histories. The nightly
   `services.yml` run at `dac16a1` did the whole `oracles/postgres/run.sh --record` at 2000 cases
   in 2 min 43 s. Introduced by #866 (`e47c50c` adds `LanesTests/StoreTrace.lean` and moves
   `Pg.allowsFrom` onto it). No recorded answer needs re-recording.
2. **Listed mutant `memory store: commit listeners are never woken` only hangs** (section 3):
   no test fails, `lanesTest` does not end. `scripts/mutants.py` fails its gate on this.
3. **Two generated mutants survive**, in `Lanes/Services/Postgres/Attempt.lean:84` (#861) and
   `Lanes/Check/Service.lean:203` (#866), and one in `Lanes/Check/Service.lean:218` only hangs.
4. **`Lanes/Db/Lease.lean` gets no generated mutants** although its theorems are claimed and
   gated: `scripts/mutants.py` skips any file whose path appears in `TRUSTED.md`, and the jobs
   worker's row names it in prose (`TRUSTED.md:407`).
5. The scheduled `mutants.yml` run has failed on every night listed by the API (12-03 to 12-06);
   the last one reports every verdict `MISSING`, so there is no earlier verdict to compare with.
6. A pool test is flaky: 1 failure in 12 runs on unmutated code (section 3). It predates the
   night's PRs.
7. `lake build --wfail` here restored every module from Lake's artifact cache (1 s), so it
   re-checked no warnings. CI on `5a5450d` is green, which is the evidence for warnings.

## 1. Library checks

| Command | Duration | Result |
| --- | --- | --- |
| `lake build --wfail` | 1 s | pass, 1485 jobs, all restored from the artifact cache |
| `scripts/with-postgres lake test` | 269 s | 2731 passed, 0 bounded, 4 skipped, 0 failed |
| `lake exe lanesCheck` | 11 s | 16 passed, 0 bounded, 0 failed |
| `lake exe lanesCheck --large` | 154 s | 33 passed, 0 bounded, 0 failed |
| `lake exe lanes lint` | 8 s | 542 files, no findings |
| `lake exe lanes lint --fix` | 7 s | no findings, changes nothing |
| `python3 scripts/bounds.py` | <1 s | 115 bounds, 4 no test names, 4 known |
| `lake exe lanesReach --fixture` | 3 s | pass |

- Skipped in `lake test`: `tls: the call to example.com` (needs network), `postgres tls live` and
  `postgres over tls on a loop` (need `postgres-tls`; `with-postgres` was run without `--tls`),
  `websocket live: Python's websockets client` (needs `python`: `LANES_PYTHON` was not set).
- `lanesCheck --large` ran while the examples were building on the other cores. Every timed bound
  still passed.
- A clean rebuild from source (`LAKE_CACHE_DIR= lake build --wfail`) was not run.

## 2. Examples and `bench/`

| Package | `lake build --wfail` | `scripts/with-postgres lake test` | `lanesReach --app` |
| --- | --- | --- | --- |
| `examples/counter` | pass, 8 s | 22 passed, 13 s | 7 gated theorems, 0 findings, 1 s |
| `examples/chat` | pass, 9 s | 12 passed, 9 s | 5 gated theorems, 0 findings, 2 s |
| `examples/payments` | pass, 15 s | 28 passed, 24 s | 16 gated theorems, 1 baselined, 0 findings, 2 s |
| `examples/rookery` | pass, 20 s | 50 passed, 0 skipped, 10 s | 15 gated theorems, 0 findings, 2 s |
| `bench/` | pass, 8 s | none: `lake test` says `no test driver configured` | not an example |

- The builds were also mostly cache restores, so `--wfail` checked few warnings here.
- The one baselined violation is `payments Shop.Payments.Status.next`, still marked `unreviewed`
  in `LanesCli/reach/proved-runs-baseline.txt`.

## 3. Mutants

Run in a second worktree of the same commit with a small driver around `scripts/mutants.py`
(its `verdict`, `verdict_generated` and `mutated`), because the script has no way to choose
mutants by file. Time: 44 min of listed mutants and 18 min of generated ones (the 60-minute
box), both beside the oracle runs, then one more batch of 24 min on a quiet machine for the
PostgreSQL attempt machine and SQLite, which the box had not reached.

Files changed since `dac16a1` hold 40 of the 115 listed mutants and 318 of the 827 generated.

### Listed mutants: 14 run, 13 killed, 1 only hangs

| Mutant | File | Verdict |
| --- | --- | --- |
| jobs http: the job's id is not sent | `Lanes/Web/IO/Jobs.lean` | killed by "jobs http: an attempt carries its run's key…" and 1 more |
| jobs http: an attempt waits the client's timeout, not its deadline | `Lanes/Web/IO/Jobs.lean` | killed by "…unknown at its deadline, not the client's longer timeout" |
| jobs http: an attempt waits its deadline, not the client's shorter timeout | `Lanes/Web/IO/Jobs.lean` | killed by "…at the client's timeout, when it is the shorter" |
| jobs worker: a round that claimed does not wake the ticker | `Lanes/Web/IO/Jobs.lean` | killed by "jobs worker: the job a round claimed is attempted" and 1 more |
| jobs worker: the jobs a round claimed are not attempted | `Lanes/Web/IO/Jobs.lean` | killed by the same test and 4 more |
| memory store: schema mismatch is ignored at start | `Lanes/Web/IO/Memory.lean` | killed by "memory store: a table the store holds with another column or key is refused" and 1 more |
| **memory store: commit listeners are never woken** | `Lanes/Web/IO/Memory.lean` | **HUNG**: no test failed, `lanesTest` had not ended after 360 s |
| postgres store: BEGIN is sent at another isolation than asked | `Lanes/Services/Postgres/Attempt.lean` | killed: the `rfl` at line 368 no longer proves |
| postgres store: the first statement is sent without its BEGIN | `Lanes/Services/Postgres/Attempt.lean` | killed: line 368 |
| postgres store: a batch's BEGIN is sent at another isolation than asked | `Lanes/Services/Postgres/Attempt.lean` | killed: line 371 |
| postgres store: a transaction with no operation does not commit | `Lanes/Services/Postgres/Attempt.lean` | killed by "postgres store: a transaction with no operation is answered without a connection, and counted" |
| postgres store: a COMMIT answered committed does not end the attempt committed | `Lanes/Services/Postgres/Attempt.lean` | killed: the `simp` at line 480 no longer proves |
| sqlite: failed migration is not rolled back | `Lanes/Services/Sqlite/IO/Database.lean` | killed by "sqlite store: a migration that fails is refused…" and 1 more |
| sqlite: schema mismatch is ignored at start | `Lanes/Services/Sqlite/IO/Database.lean` | killed by "sqlite store: a file without the schema's table… is refused" and 5 more |

The one that hangs:

- Mutation, `Lanes/Web/IO/Memory.lean:157`:
  `if announced then for (_, l) in ← db.listeners.get do discard <| l.trySend ()` becomes
  `if false then …`. A commit to the store in memory then wakes no listener.
- Run again alone on a quiet machine: `lanesTest` still had not ended after 600 s and printed no
  `FAIL`. It is a hang, not a slow run.
- What should kill it: a test of `Memory.Database.listen` that commits and expects the listener
  to hear within a deadline, failing by assertion. Whatever waits on that listener now waits
  with no deadline. `lanesTest` prints its report only at the end, so the run does not say which
  test waited; I did not find it.
- Whether this is new is unknown. The mutant was listed before the night (#755, #760), but the
  scheduled `mutants.yml` run has failed on every night the API lists (12-03 to 12-06) and its
  last report gives every mutant as `MISSING`. `Lanes/Web/IO/Memory.lean` was changed by #859,
  #864 and #871.

### Generated mutants: 3 run, 2 survive, 1 only hangs

| Mutant | Change | Verdict |
| --- | --- | --- |
| `Lanes/Services/Postgres/Attempt.lean:84`, `≤` becomes `<` | `opsL.length + opsR.length ≤ DbFrontier.batch_max` | **SURVIVED**: build, every proof and `lanesTest` pass |
| `Lanes/Check/Service.lean:203`, `<` becomes `≤` | `if s.tasks.length < app.tasks_max then` in `startSteps` | **SURVIVED**: build, every proof, `lanesTest` and `lanesCheck` pass |
| `Lanes/Check/Service.lean:218`, the update is dropped | `{ s.faults with storeUnknowns := s.faults.storeUnknowns - 1 }` becomes `s.faults` | **HUNG**: no proof and no test failed, the checks had not ended after 480 s |

What should have killed each:

- `Attempt.lean:84` (#861): two read-only sides of a `DbM.both` whose operations together are
  exactly `DbFrontier.batch_max` are no longer sent as one batch. Nothing pins the bound: no
  theorem about `collect`'s batch at `batch_max`, and no test with a `both` of exactly
  `batch_max` reads in one round trip and one past it in two. The answer is the same either
  way, so only a count of round trips or a theorem can see it.
- `Service.lean:203` (#866): the model starts a recurring task when `tasks_max` tasks already
  run, one past the bound. No theorem states `s.tasks.length ≤ app.tasks_max` of the states
  `Check.Service.model` reaches, and no check runs `recur` with the tasks at `tasks_max`.
  `startable` at line 198 has the same guard and was not run.
- `Service.lean:218` (#866): a store call left unanswered no longer spends a `storeUnknowns`
  fault, so the faults are unbounded and the model checks do not end. The mutant is noticed and
  nothing is asserted. A theorem that each fault step lowers its count, or a check whose search
  ends at `maxStates` as a failure, would kill it.

### Not reached

- Listed, in the files named for this run (8, all need the `postgres` check):
  "jobs worker: an attempt is given another deadline than its own" (`Lanes/Web/IO/Jobs.lean`),
  the 6 of `Lanes/Services/Postgres/IO/Core.lean`, and "postgres store: a query's attempt begins
  as a transaction's" (`Lanes/Services/Postgres/CoreState.lean`).
- Listed, in other changed files (18): `Lanes/Web/IO/Router.lean` 6, `Lanes/Web/IO/Live.lean` 3,
  `Lanes/Services/Postgres/IO/Engine.lean` 2, `Lanes/Web/Http/Conn.lean` 2,
  `Lanes/Web/IO/Cores/Loop.lean` 2, `Lanes/Web/IO/Hub.lean` 2,
  `Lanes/Web/IO/Cores/Acceptor.lean` 1.
- Generated: 315 of 318. `Lanes/Check/Service.lean` 23 of 26 not run, `Lanes/Db/Jobs.lean` all
  34, and all of `Lanes/Web/Http/Conn.lean` 68, `Lanes/Web/Http/EffectRouter.lean` 38,
  `Lanes/Web/Http/WebSocketSession.lean` 36, `Lanes/Web/Http/Hub.lean` 23,
  `Lanes/Web/Http/LiveWire.lean` 20, `Lanes/Db/Migration.lean` 11, `Lanes/Db/Counts.lean` 10,
  and 14 smaller files. Two survivors in three is a rate worth a full
  `python3 scripts/mutants.py --generated` run.
- `native/sqlite.c` was not changed since `dac16a1`; its 3 listed mutants were not run.

### `Lanes/Db/Lease.lean` has no generated mutants

`scripts/mutants.py --generated --list` gives none for `Lanes/Db/Lease.lean`, though
`docs/CLAIMS.md` gives its theorems as proved and `LanesTests/Axioms/Db.lean` gates them under
`Lanes.Db.LeaseSound`. `claimed_files` drops a file when its backticked path appears anywhere in
`TRUSTED.md`, and the jobs worker's row there (`TRUSTED.md:407`) names it in prose. `mutants_in`
finds 5 mutants in it. The same rule hides `Lanes/Db/CallFlow.lean` (8),
`Lanes/Web/Http/Gate.lean` (4), `Lanes/Services/Sqlite/Attempt.lean` (2),
`Lanes/Services/Postgres/Probe.lean` (2) and `Lanes/Web/Auth/Callback.lean` (1), where they are
claimed. None is listed in `TRUSTED.md` with a line count.

### A flaky test, seen once

The baseline of the extra batch failed on unmutated code:
`FAIL pool runner: in-flight openConn completing after close is closed immediately and never idled`
(`LanesTests/PostgresPool.lean:181`). It failed in 1 of 12 runs that include it (3 full
`lanesTest` runs and 9 of `lanesTest impure`, 8 of those four at a time). The test starts
`close` as a task and at once lets the open finish, so the open can win. The test and
`Lanes/Lib/Net/IO/Pool.lean` were last changed on 12-05, before the night's PRs.

## 4. Oracles

| Command | Duration | Result |
| --- | --- | --- |
| `lake exe lanesOracle --cases 100000` | 465 s | 20 packages × 100,000 cases at seed 0: 0 disagreements |
| `oracles/redis/run.sh` | 3 s | 8 ok, 0 failed (Redis 7.0.15) |
| `oracles/moto/run.sh` | 16 s | 26 ok, 0 failed (moto 5.2.6) |
| `LANES_ORACLE_CASES=40 oracles/postgres/run.sh`, run 1 | 1143 s | 139 ok, 0 failed |
| the same, runs 2–5 | 1225 s, 1142 s, 1141 s, 1116 s | 139 ok, 0 failed, each |

- `lanesOracle` packages: `jose`, `json`, `websocket`, `rate`, `url`, `resp`, `base64`, `xml`,
  `der`, `cookie`, `expfmt`, `libpq`, `multipart`, `mime`, `time`, `sigv4`, `netip`, `base32`,
  `html`, `csv`. Every difference is one the oracle already lists as known. It ran beside the
  mutant runs, so 465 s is an upper bound.
- Runs 2–5 of the PostgreSQL oracle called the built binary directly
  (`scripts/with-postgres .lake/build/bin/lanesServiceOracle db edges histories faults migrations`,
  what `run.sh` runs through `lake exe`), two at a time, each on its own cluster. Run 1 and
  runs 2–3 overlapped the mutant runs; runs 4–5 mostly did not.
- No recorded answer or trace differed. Nothing needs re-recording.

### The flaky history did not fail

"A read-only query between two writers, tables of 2000 rows" is run 10 times in each oracle run.
In all 5 runs it printed `committed; committed; committed after 40001 (10 of 10)` and its check
passed: 0 failures in 50 runs of the shape on 2000-row tables, and 0 in 50 on small tables. The
40 random histories of each run were also all allowed (`0 refused`). No failing trace exists to
capture. The PR's 2 of 9 is not reproduced on `main` at `5a5450d` on PostgreSQL 16.15; 50 clean
runs do not rule out a rate of a few percent.

### The histories oracle is too slow to run at its default size

- At `LANES_ORACLE_CASES=40` the step `histories … 40 at random, a quarter on tables of 2000
  rows` reported 771,585 ms, 802,280 ms, 738,706 ms, 749,986 ms and 755,490 ms: 12.3–13.4 min of
  each 19-min run. `edges` took 11.5 s and `faults` 1.1 s.
- The time is CPU in the checker, not PostgreSQL. A stack sample during the silent stretch:
  `Histories.run` → `Pg.allowsFrom` → `StoreTrace.allows` → `StoreTrace.closure` →
  `List.eraseDups` → `DecidableEq (Check.Service.State …)` → `DecidableEq Db` → `List.beq`.
  `closure` (`LanesTests/StoreTrace.lean:60`) dedups whole model states, each holding the
  database, with a quadratic `eraseDups`; on the filled tables every comparison walks 2 × 2000
  rows.
- Before: the scheduled `services.yml` run 47728774902 on `dac16a1` ran
  `oracles/postgres/run.sh --record` at the default 2000 cases in 2 min 43 s, and the two
  `--version` jobs in 2 min 33 s and 3 min 17 s.
- Now: 40 cases take 19 min. 2000 random histories at this rate are about 10 hours; the job's
  limit is 90 min. The next scheduled `services.yml` run should time out in "The store model
  against PostgreSQL", and with it the `--version 17.12` and `18.7` jobs.
- Introduced by **#866** (`e47c50c`, "Replace the actor worker and the store-as-Outside harness
  with the lease worker and the service model"): it adds `LanesTests/StoreTrace.lean` and
  replaces the old `allowsFrom`, which folded `DbM.Store.State.observe`/`allow` over the events.
  #871 (`1dbff46`) later touched the same files only to rename outcomes. This attribution is from
  the stack, the diff and the nightly's timing; I did not build and time the commits on each side
  of #866.
- `AGENTS.md` calls `LANES_ORACLE_CASES=40` "a quick run"; it is not one now.
- Also seen: the oracle's output is block-buffered when not on a terminal, so a run prints
  nothing for 13 minutes and looks hung.

## 5. `lake exe lanesReach --library --unused`

Run with every example built, 16 s, exit 0 (advisory):

> from 537 roots (the server and what the examples call), **294** executable definitions in gated
> statements are not reached, and **1158** definitions are unused

The 1158 unused, by directory: `Lanes/Web/Http` 181, `Lanes/Services/S3` 151, `Lanes/Db` 140,
`Lanes/Web/Html` 96, `Lanes/Services/Redis` 88, `Lanes/Lib/Encoding` 80, `Lanes/Web/Auth` 67,
`Lanes/Services/Postgres` 46, `Lanes/Lib/Net` 38, `Lanes/Web/IO` 38,
`Lanes/Services/Postgres/IO` 36, `Lanes/Services/Redis/IO` 35, `Lanes/Services/S3/IO` 35,
`Lanes/Lib/Encoding/Json` 34, `Lanes/Lib/Crypto` 25, `Lanes/Lib/Net/IO` 11, `Lanes/Runtime/IO` 10,
`Lanes/Lib` 9, `Lanes/Services/Sqlite` 9, `Lanes/Services/Sqlite/IO` 9, `Lanes/Data` 7,
`Lanes/Services/Oidc` 6, `Lanes/Lib/Time` 3, and 1 each in `Lanes/Lib/Time/IO`,
`Lanes/Web/IO/Cores`, `Lanes/Web`, `Lanes/Lib/RateLimit`.

### The 294 proved and not reached

Marks, which are mine and made by text search, not by the elaborator:

- **T** (35): the report itself names a sibling that is reached. Proved, and something else
  runs: the strongest dead-twin candidates.
- **D** (62): no use outside theorems found in `Lanes/` production files or the examples
  (matching `Namespace.name`, or the bare name in its own file). Dead unless meant as public API.
- **A** (197): library code does use it; nothing reaches it only because no example and no
  path from `Http.serve` calls that feature (S3, Redis, OAuth/JOSE, SigV4, DER, Base32, CSV, URL
  resolution), or because it is the specification a theorem compares the running code with
  (`Db.DbM.run`, `Postgres.Conn.run`, `Http.Conn.run`, `Http.Gate.*`, `Http.Offload.step`).

Worth a look first, among those the night's PRs touched or left behind:

- `Db.TypedRunnerE.exec` (marked **A** only because the abbreviation `TypedRunner.exec` names
  it): `TypedRunner`/`TypedRunnerE` and `CmdHandler`/`CmdHandlerE` are still pairs in
  `LanesCli/twins-baseline.txt`, and nothing runs `exec`.
- `Db.Jobs.Queue.finishM` (**T**): `finishWithM` runs; `finishM_once` and `finishM_keeps` are
  about the one that does not.
- `Db.Jobs.Queue.pruneTerminalBeforeM`, `Db.Keys.pruneBeforeM`, `Db.Jobs.JobRow.standaloneRef`
  (**D**): proved, called by nothing.
- `Db.Live.step` and `Db.Live.held` (marked **D** and **A**): the unindexed machine;
  `Db.Live.Indexed.step` is the one that runs.
- `Db.Migration.applyLayout`, `Db.MigrationOp.applyLayoutAll`, `Db.TableMap.updateWhere`, and
  `Db.TableRef.{deleteReturningOp, deleteWhereCountOp, deleteWhereOp, replaceReturningOp}`
  (**T**).
- `Db.TableRef` operations with no user at all (**D**): `avgWhereOp`, `containsOp`,
  `countWhereOp`, `existsWhereOp`, `getManyOp`, `maxWhereOp`, `minWhereOp`, `patchOp`,
  `patchReturningOp`, `sumWhereOp`, `updateWhereCountOp`, `updateWhereOp`. These read as public
  API no example calls, each with one theorem.
- `Postgres.Live.pruneExcessModel`, `Postgres.SslMode.defaultFor`, `Html.escape`,
  `Html.escapeRaw`, `Html.startTag`, `Html.Attr.render`, `Http.Response.wireAfter`,
  `wireChunked`, `wireToEnd`, `wireOwnLowered`, `WebSocket.decode`, `Auth.head` (**T**):
  reference versions beside the function that runs. Whether each theorem also binds the running
  one is what to check.

Full list, by directory and file:

**`Lanes/Db/`** (43)

- `Counts.lean`: `Db.Tallies.get` **D**, `Db.Tallies.slot` **D**
- `DbMCore.lean`: `Db.DbM.IdMemo.stream` **D**, `Db.DbM.run` **A**, `Db.DbM.runMemo` **A**, `Db.DbM.runQuery` **A**, `Db.DbM.runQueryViaSql` **D**, `Db.DbM.runViaSql` **A**, `Db.TableRef.avgWhereOp` **D**, `Db.TableRef.containsOp` **D**, `Db.TableRef.countWhereOp` **D**, `Db.TableRef.deleteReturningOp` **T** (runs: `Db.TableRef.deleteOp`), `Db.TableRef.deleteWhereCountOp` **T** (runs: `Db.TableRef.deleteOp`), `Db.TableRef.deleteWhereOp` **T** (runs: `Db.TableRef.deleteOp`), `Db.TableRef.existsWhereOp` **D**, `Db.TableRef.getManyOp` **D**, `Db.TableRef.maxWhereOp` **D**, `Db.TableRef.minWhereOp` **D**, `Db.TableRef.patchOp` **D**, `Db.TableRef.patchReturningOp` **D**, `Db.TableRef.replaceReturningOp` **T** (runs: `Db.TableRef.replace`), `Db.TableRef.sumWhereOp` **D**, `Db.TableRef.updateWhereCountOp` **D**, `Db.TableRef.updateWhereOp` **D**, `Db.TypedRunnerE.exec` **A**
- `Footprint.lean`: `Db.Change.covers` **A**
- `Jobs.lean`: `Db.Jobs.JobRow.standaloneRef` **D**, `Db.Jobs.Queue.finishM` **T** (runs: `Db.Jobs.Queue.finishWithM`), `Db.Jobs.Queue.pruneTerminalBeforeM` **D**, `Db.Jobs.Run.key` **A**, `Db.Jobs.Run.next` **A**, `Db.Jobs.Run.sentKey` **A**
- `Live.lean`: `Db.Live.Config.interval` **A**, `Db.Live.held` **A**, `Db.Live.step` **D**
- `Migration.lean`: `Db.Migration.addColumn` **A**, `Db.Migration.applyLayout` **T** (runs: `Db.Migration.apply`), `Db.MigrationOp.applyLayoutAll` **T** (runs: `Db.MigrationOp.applySchemaAll`)
- `Once.lean`: `Db.Keys.pruneBeforeM` **D**
- `Program.lean`: `Db.Program.map` **A**
- `TableMap.lean`: `Db.TableMap.existsWhere` **D**, `Db.TableMap.rows` **D**, `Db.TableMap.updateWhere` **T** (runs: `Db.TableMap.updateReturning`)

**`Lanes/Lib/`** (12)

- `Environment.lean`: `Environment.Reader.run` **T** (runs: `Environment.Reader.runM`), `Environment.Vars.get` **A**
- `Log.lean`: `Log.Record.json` **A**
- `Metrics.lean`: `Metrics.Histogram.buckets` **A**, `Metrics.Histogram.observeAll` **T** (runs: `Metrics.Histogram.observe`), `Metrics.readHelp` **A**, `Metrics.readLabelValue` **A**, `Metrics.valid` **A**
- `Pool.lean`: `Pool.run` **A**
- `RateLimit.lean`: `RateLimit.allowAll` **T** (runs: `RateLimit.allow`), `RateLimit.reserve` **A**
- `TimerQueue.lean`: `TimerQueue.toList` **D**

**`Lanes/Lib/Crypto/`** (5)

- `Hkdf.lean`: `Hkdf.bytes_max` **A**, `Hkdf.expand` **A**
- `PublicKey.lean`: `Bytes.ofNat` **A**, `Rsa.powMod` **A**
- `Verify.lean`: `PublicKey.verifies` **A**

**`Lanes/Lib/Encoding/`** (30)

- `Base32.lean`: `Base32.decode` **A**, `Base32.decodeList` **A**, `Base32.decodeListTR` **D**, `Base32.encode` **A**, `Base32.encodeList` **A**, `Base32.encodeListTR` **D**, `Base32.encodedLength` **D**
- `Base64.lean`: `Base64.encodedLength` **T** (runs: `Base64.encodeList`)
- `Csv.lean`: `Csv.parse` **A**, `Csv.write` **A**
- `Der.lean`: `Der.BitString.valid` **A**, `Der.bits` **A**, `Der.bits?` **D**, `Der.bool` **D**, `Der.bool?` **D**, `Der.depth` **A**, `Der.encode` **D**, `Der.generalizedTime` **A**, `Der.generalizedTime?` **D**, `Der.int` **D**, `Der.int?` **A**, `Der.intBytes` **A**, `Der.maxIntegerBytes` **A**, `Der.octets` **D**, `Der.octets?` **D**, `Der.oid` **A**, `Der.oidValid` **D**, `Der.sequence` **T** (runs: `Der.sequence?`), `Der.utcTime` **A**, `Der.utcTime?` **D**

**`Lanes/Lib/Encoding/Json/`** (11)

- `Basic.lean`: `Json.getArrVal?` **T** (runs: `Json.getArr?`), `Json.getBool?` **A**, `Json.getNum?` **T** (runs: `Json.getNat?`), `Json.getObj?` **T** (runs: `Json.getObjVal?`), `Json.isNull` **D**
- `Derive.lean`: `Json.tag` **A**
- `Grammar.lean`: `Json.depth` **A**, `Json.digits` **A**, `Json.normalize` **A**, `JsonNumber.digits` **A**
- `Printer.lean`: `Json.pretty` **A**

**`Lanes/Lib/Net/`** (17)

- `Channel.lean`: `Channel.Ending.step` **A**, `Channel.Reading.step` **A**, `Channel.record` **A**, `Channel.socketRead` **A**
- `Dial.lean`: `Dial.Dialing.step` **A**, `Dial.Lookups.step` **A**
- `Ip.lean`: `Ip.Addr.ofBytes?` **A**, `Ip.Addr.toNat` **A**, `Ip.Prefix.masked` **A**, `Ip.Prefix.print` **A**, `Ip.print` **T** (runs: `Ip.print6`)
- `Url.lean`: `Url.normalize` **A**, `Url.print` **A**, `Url.removeDots` **A**, `Url.resolve` **A**, `Url.resolveExamples` **D**, `Url.resolveText` **D**

**`Lanes/Lib/RateLimit/`** (1)

- `Table.lean`: `RateLimit.Table.allowed` **T** (runs: `RateLimit.Table.allow`)

**`Lanes/Lib/Time/`** (2)

- `Format.lean`: `TimeFormat.Timestamp.toUnix` **A**, `TimeFormat.parseRfc3339` **T** (runs: `TimeFormat.parseHttpDate`)

**`Lanes/Services/Postgres/`** (32)

- `Bytes.lean`: `Postgres.byte` **A**, `Postgres.getList16` **D**, `Postgres.getStr` **D**, `Postgres.getTerminated` **A**, `Postgres.getU16` **A**, `Postgres.getU32` **A**, `Postgres.getValue` **D**, `Postgres.many` **A**, `Postgres.putList16` **D**, `Postgres.putStr` **D**, `Postgres.putTerminated` **D**, `Postgres.putU16` **A**, `Postgres.putU32` **A**, `Postgres.putValue` **D**, `Postgres.take` **A**, `Postgres.untilNul` **A**, `Postgres.whole` **D**
- `Conn.lean`: `Postgres.Conn.Frontend.ends` **A**, `Postgres.Conn.run` **A**
- `Live.lean`: `Postgres.Live.pruneExcessModel` **T** (runs: `Postgres.Live.pruneExcess`)
- `Message.lean`: `Postgres.Backend.body` **A**, `Postgres.Backend.decodeBody` **T** (runs: `Postgres.Backend.decode`), `Postgres.Backend.encode` **A**, `Postgres.Backend.tag` **A**, `Postgres.Frontend.body` **A**, `Postgres.Frontend.decode` **A**, `Postgres.Frontend.expect` **A**, `Postgres.Frontend.wire` **A**
- `Probe.lean`: `Postgres.Listen.Probe.follow` **A**
- `Settings.lean`: `Postgres.Address.name` **A**, `Postgres.Address.preferred` **A**, `Postgres.SslMode.defaultFor` **T** (runs: `Postgres.SslMode.defaultForAll`)

**`Lanes/Services/Redis/`** (8)

- `Conn.lean`: `Redis.Conn.fail` **A**, `Redis.Conn.onValue` **A**, `Redis.Conn.submit` **A**
- `Resp.lean`: `Redis.Command.encode` **A**, `Redis.Value.encode` **A**, `Redis.Value.read` **A**, `Redis.isDouble` **A**
- `Tls.lean`: `Redis.TlsMode.trustFor` **D**

**`Lanes/Services/S3/`** (30)

- `Basic.lean`: `S3.expiryWithin` **A**
- `Imds.lean`: `S3.Imds.chain` **A**, `S3.Imds.containerSource?` **A**, `S3.Imds.metadataDisabled` **A**
- `Multipart.lean`: `S3.Multipart.Flow.answer` **A**, `S3.Multipart.Flow.bound` **A**, `S3.Multipart.Flow.confirms` **A**, `S3.Multipart.Flow.next` **A**, `S3.Multipart.Flow.start` **D**, `S3.Multipart.Flow.transient` **A**, `S3.Multipart.Phase.sent` **A**, `S3.Multipart.Plan.count` **A**, `S3.Multipart.Plan.range` **A**, `S3.Multipart.maxPart_bytes` **A**, `S3.Multipart.maxParts` **A**, `S3.Multipart.minPart_bytes` **A**
- `Post.lean`: `S3.Post.Condition.holds` **A**, `S3.Post.Document.encode` **A**, `S3.Post.check` **A**, `S3.Post.decode?` **A**, `S3.Post.document` **A**, `S3.Post.expiration` **A**, `S3.Post.form` **A**, `S3.Post.maxObject_bytes` **A**
- `Refresh.lean`: `S3.Refresh.accept` **A**, `S3.Refresh.answers` **A**, `S3.Refresh.current` **A**, `S3.Refresh.currentHeld` **A**, `S3.Refresh.run` **D**, `S3.Refresh.step` **A**

**`Lanes/Web/Auth/`** (35)

- `Callback.lean`: `OAuth.Callback.arrived` **D**, `OAuth.Callback.claim` **A**, `OAuth.Callback.done` **D**, `OAuth.Callback.finish` **A**, `OAuth.Callback.known` **A**
- `IdToken.lean`: `OAuth.DisplayName.allowed` **A**, `OAuth.DisplayName.maxChars` **A**, `OAuth.IdToken.Claims.identity` **A**, `OAuth.IdToken.Claims.read` **A**, `OAuth.IdToken.accept` **A**, `OAuth.IdToken.check` **A**, `OAuth.IdToken.verify` **A**
- `Jose.lean`: `Jose.Alg.name` **A**, `Jose.Alg.parse?` **A**, `Jose.Compact.read` **A**, `Jose.Compact.verify` **A**, `Jose.Jwk.fits` **A**, `Jose.readHeader` **A**, `Jose.verify` **A**
- `OAuth.lean`: `OAuth.Answer.read` **A**, `OAuth.Answer.state` **A**, `OAuth.Identity.under` **A**, `OAuth.Keys.claim` **A**, `OAuth.Keys.fetched` **A**, `OAuth.Keys.lookup` **A**, `OAuth.Ticket.grant` **A**, `OAuth.Ticket.ofCookie` **A**, `OAuth.Used.claim` **A**, `OAuth.Used.run` **A**, `OAuth.check` **A**, `OAuth.same` **A**, `OAuth.tokenForm` **D**
- `Password.lean`: `Auth.Stored.text` **D**
- `Token.lean`: `Auth.Keys.rotate` **A**, `Auth.head` **T** (runs: `Auth.headRaw`)

**`Lanes/Web/Html/`** (11)

- `Basic.lean`: `Html.Attr.render` **T** (runs: `Html.Attr.renderTo`), `Html.escape` **T** (runs: `Html.escapeRawTo`), `Html.escapeRaw` **T** (runs: `Html.escapeRawTo`), `Html.startTag` **T** (runs: `Html.startTagTo`)
- `Form.lean`: `Form.Data.valid` **A**, `Form.runData` **A**
- `Htmx.lean`: `Hx.Trigger.render` **A**, `Hx.eventName` **A**
- `Sanitize.lean`: `Html.Policy.keepsAttr` **A**, `Html.Policy.keepsTag` **A**, `Html.sanitize` **A**

**`Lanes/Web/Http/`** (57)

- `Accept.lean`: `Http.Acceptor.World.open` **A**, `Http.Acceptor.World.start` **A**, `Http.Acceptor.step` **A**
- `Basic.lean`: `Http.Request.file?` **A**, `Http.Request.param?` **D**
- `Conn.lean`: `Http.Conn.Count.admit` **A**, `Http.Conn.run` **A**
- `Cookie.lean`: `Http.Request.bodyWithin` **D**
- `EffectRouter.lean`: `Http.Effect.RouteEff.isPure` **D**, `Http.Effect.StreamSource.drain` **A**, `Http.Effect.WsEndpoint.checkOrigin` **A**
- `Gate.lean`: `Http.Gate.admit` **A**, `Http.Gate.expire` **A**, `Http.Gate.receive` **A**
- `Hub.lean`: `Http.Hub.State.subscribed` **T** (runs: `Http.Hub.State.subscribe`)
- `LiveWire.lean`: `Http.Live.SubRequest.toJson` **A**, `Http.Live.SubResponse.ofJson?` **A**
- `MediaType.lean`: `MediaType.format` **A**
- `Multipart.lean`: `Multipart.Part.field` **A**, `Multipart.Part.file` **T** (runs: `Multipart.Part.filename?`), `Multipart.Part.valid` **A**, `Multipart.clear` **A**, `Multipart.file?` **A**, `Multipart.write` **A**
- `Offload.lean`: `Http.Offload.step` **A**
- `Ops.lean`: `Http.Ops.Access.json` **A**, `Http.Ops.Refused.json` **A**
- `Route.lean`: `Http.Path.parseInt64?` **A**, `Http.Path.printInt64` **A**, `Http.Route.handle` **D**, `Http.Route.link` **A**, `Http.Route.match?` **A**, `Http.Route.under` **A**, `Http.dispatch` **D**
- `SigV4.lean`: `SigV4.canonicalHeaders` **A**, `SigV4.canonicalPath` **A**, `SigV4.canonicalQuery` **A**, `SigV4.credentialsOf?` **A**, `SigV4.encode` **A**, `SigV4.encodePair` **A**, `SigV4.pairLe` **A**, `SigV4.segments` **A**, `SigV4.sign` **A**, `SigV4.sortQuery` **A**
- `Sse.lean`: `Http.Sse.Event.valid` **D**, `Http.Sse.parse` **A**
- `Waiting.lean`: `Http.Waiting.exec` **A**
- `WebSocket.lean`: `WebSocket.decode` **T** (runs: `WebSocket.decodeAt`)
- `Wire.lean`: `Http.Request.fieldsKeepAlive` **T** (runs: `Http.Request.fields`), `Http.Response.connectionCloses` **A**, `Http.Response.keepAlive` **A**
- `WireSpec.lean`: `Http.Response.interim` **D**, `Http.Response.lowered` **D**, `Http.Response.wireAfter` **T** (runs: `Http.Response.wireKept`), `Http.Response.wireChunked` **T** (runs: `Http.Response.wireKept`), `Http.Response.wireOwnLowered` **T** (runs: `Http.Response.wireOwn`), `Http.Response.wireToEnd` **T** (runs: `Http.Response.wireKept`)

## 6. Leftovers of deleted designs

Searched with `git grep` over code, comments and docs (recorded `.jsonl` answers and
`oracles/go` excluded).

No hit at all: `WorkerModel`, `Store.outside`, `effectBackend`, `dbmBackend`, `JsonWire`,
`DbStage`, `AllSqlSound`, `CmdSqlSound`, `forUpdateSkipLocked`, `shopProcess`, `actor`.

Stale, all left by the night's deletions (each name was defined at `dac16a1` and is not now):

| Where | Says | Now |
| --- | --- | --- |
| `AGENTS.md:387` | `Model.Process` invariants "(e.g., `Db.Worker`)" | `Db.Worker` is the IO handle in `Lanes/Web/IO/Jobs.lean:67`; no worker process is left |
| `AGENTS.md:397` | `Process.par` in `Lanes/Model/Process.lean` | no `par` is defined |
| `LanesTests/DbM.lean:629` | heading: `DbM.checkModel`/`DbM.dst`, live `Worker.startDbM` | none exists; the section uses `Check.Service.model` and `Db.Worker.start` |
| `LanesTests/DbM.lean:798` | `testDbMCheckAndDst` | named after the deleted module `Lanes.Db.DbMCheck` |
| `LanesTests/DbM.lean:916` | test name "`DbM.checkModel & DbM.dst: … dstWithOutside composition`" | the test runs `Check.search` and `Check.dstWithRole` on `Check.Service.model` |
| `LanesTests/TypedDb.lean:11` | header: "decoupled `Worker.startDbMWith`" | it is `Worker.start` (line 186) |
| `LanesTests/Lint.lean:200` | `Layers.home? "Lanes/Db/DbMCheck.lean" == some .check` | no such file; `Lanes/Db/LeaseCheck.lean` is the live one of that kind |
| `LanesTests/PostgresStore.lean:290` | docstring: "`DbM` / `TypedStore` suite" | `TypedStore` is gone; the store is `Db.Store` |
| `TRUSTED.md:635` | `IO/Core.lean` … "and `TypedStoreE`" | `TypedStoreE` is gone |

Hits that are not stale:

- `Worker.`: `Db.Worker.start`/`Worker.stop` (the lease worker's handle) in
  `Lanes/Web/IO/Jobs.lean`, `docs/ARCHITECTURE.md:137`, `TRUSTED.md:416`,
  `examples/payments`; `LanesTests/Worker.lean` as a path; `bridgeWorker` in
  `Lanes/Web/IO/Hub.lean`.
- `TypedStore` in `LanesReach/Main.lean:275–285`: text of the `twins` fixture.
- `inbox` (69 hits): the bounded inbox of `Model.Process` (`Lanes/Model/Process.lean`,
  `Lanes/Check/Bridge.lean`), the live runner's `inbox_max` (`Lanes/Web/IO/Live.lean`,
  `docs/LIVE.md`, `TRUSTED.md:352`), the PostgreSQL engine and the WebSocket session.
- `mailbox` (30 hits): the hub's per-socket `mailbox_max` (`Lanes/Web/Http/Hub.lean`,
  `Lanes/Web/IO/Hub.lean`, `Lanes/Web/IO/Router.lean`).

Found by the way, stale before the night began (absent at `dac16a1` too):

- `TRUSTED.md:945` and `Lanes/Check/Search.lean:150` name `Check.system_sound` and
  `Check.system_sound_of_respects`; no such theorem exists (`search_sound` does).
- `docs/CLAIMS.md:238` names `Loops.cores_max`; nothing defines it.
- `docs/DESIGN_3A.md:29` names `DbM.both'`; nothing defines it.

## 7. Not done

- A clean build from source with `--wfail` (the cache restored everything).
- Listed mutants not reached and generated mutants not run: listed in section 3.
- `oracles/postgres/run.sh --version 17.12` / `18.7`, and the default 2000 cases: at the measured
  rate each would take hours.
- Timing the histories oracle on the commits either side of #866.
- Anything on #872, which merged during the run.
