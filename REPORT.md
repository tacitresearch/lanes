# Verification run 2 on `main` after PRs #859–#891

**Verdict.** `main` at `d5193e7` builds clean from source with no warning, and every check that
was run to its end on the code as it is passes: `lake test` with and without PostgreSQL (and
with TLS), 20 repeated runs of the impure and live groups with no failure, `lanesCheck`, the large
checks (exact, 34 passed, 0 bounded), lint and `lint --fix` (no change), the scripts' tests,
`bounds.py`, all four examples with their `proved-runs` gates, a generated app, `bench/`, the pure
oracles at 100,000 cases (0 disagreements), and the PostgreSQL 16, Redis and moto service oracles.
What does not hold: **8 of the 120 listed mutants are not killed** by `scripts/mutants.py`
(4 survive, 3 only hang by its verdict, 1 only crashes), so the mutation gate fails on `main`;
**11 of 127 generated mutants survive** every check, most of them in the schema half of
`Lanes/Db/Migration.lean` and in `Table.valid`; **one live test failed 1 of 12 runs** made four at
a time; and the documents name about two dozen declarations, and one module
(`Lanes.Services.Sqlite`), that do not exist. **Not run:** the PostgreSQL oracle on 17.12 and
18.7, because this session's network policy refuses the host their source is fetched from; 158 of
the 285 generated mutants of the priority files, and all 578 of other files.

Commit verified: `d5193e7` (merge of #891), the head of `main` when the run began. No library,
test or workflow file was changed; this branch adds only this file. Raw logs were kept in the
session's scratch directory and are quoted where they matter.

Machine: 4 cores, 15 GB, Linux, Lean `v4.37.0-rc1` (Lake 5.0.0), PostgreSQL 16.15, Redis 7.0.15,
Go 1.24.7, Python 3.13.18, moto 5.2.6 (installed by `oracles/moto/run.sh`). No Docker daemon.
Outbound network is limited to an allowlist, which has package registries and not
`ftp.postgresql.org`.

## Summary

| # | Item | Result |
| --- | --- | --- |
| 1 | Clean build from source, `--wfail` | **pass**: 385 s, 1509 jobs, no warning |
| 2 | `lake test`; with PostgreSQL; impure and live groups 10 times | **pass**: 2630, 2752 and (with TLS) 2767 passed, 0 failed; 10 of 10 impure and 10 of 10 live runs pass. **Flake under load**: one websocket live test failed 1 of 12 runs made four at a time |
| 3 | `lanesCheck`, `lanesCheck --large` | **pass**: 16 passed in 12 s; large 34 passed, 0 bounded, 178 s, exact; state counts in section 3 |
| 4 | lint, `lint --fix`, scripts' tests, `bounds.py` | **pass**: no findings, `--fix` changes nothing, 56 tests OK, `115 bounds, 4 no test names, 4 known` |
| 5 | Examples, generated app, `bench/` | **pass**: all four build with `--wfail`, pass their tests with and without PostgreSQL, and have 0 `proved-runs` findings; the generated app builds and passes; `bench/` builds |
| 6 | Oracles | **pass** where run: 20 packages × 100,000 cases, 0 disagreements; PostgreSQL 16.15 at 2000 cases in 704 s; Redis; moto. **Not run**: PostgreSQL 17.12 and 18.7 (source download refused by the network policy) |
| 7 | Mutants | **fails**: listed, 112 of 120 killed, 4 survive, 3 hang (2 of them only because the script's 360 s limit is too short), 1 crashes. Generated, 127 run: 59 proved, 45 killed, 10 invalid, 11 survive every check, 2 more survive the script's check and are killed only beside PostgreSQL |
| 8 | Reach reports, public roots | 467 public definitions called by nothing (Lib 85, Data 6, Db 89, Web 191, Runtime 8, Services 88); **0 in a gated statement** and unreached, so no names |
| 9 | Stale references | none of the fourteen named names is left as a reference; two test names still say `effectRouter` and `IdMemo`; 24 rows of names in documents that name no declaration; `Lanes.Services.Sqlite` is documented and does not exist |

`main` moved during the run: #892, #893 and #894 merged after `d5193e7` (head `8855524` when
last looked at). They are **not covered**. #892 and #893 touch the S3 credentials' and
PostgreSQL's deadline code, where three of the listed mutants below are.

Findings that need someone, most important first:

1. **The listed-mutant gate fails on `main`** (section 7): 4 survivors, 3 hangs, 1 crash, each
   reproduced alone. The nightly `mutants.yml` cannot show this: its last scheduled run failed in
   `mutants-build`.
2. **`scripts/mutants.py` calls a kill a hang**: `limit_s` (360 s) is shorter than a `lanesTest`
   run in which two groups each wait out `GROUP_LIMIT_S` (180 s), and failures are printed only
   at the end (section 7).
3. **`verdict_generated` runs no PostgreSQL test**, so a generated mutant of PostgreSQL's SQL
   text survives it: two did, and both are killed beside PostgreSQL (section 7).
4. **Eleven generated survivors**, seven of them about a schema's foreign keys and indexes after
   `dropColumn`, `renameTable` and `dropIndex`, and about `Table.valid` (section 7).
5. **A live test fails under load**, 1 of 12 (section 2). A loaded mutant shard counts such a
   failure as a kill: one listed and one generated mutant were "killed" this way and survive
   alone.
6. **`import Lanes.Services.Sqlite` does not resolve**, though `AGENTS.md` and four documents
   name it (section 9).
7. PostgreSQL 17.12 and 18.7 were not checked by anything in this run (section 6).

## 1. Clean build from source

| Command | Wall time | Result |
| --- | --- | --- |
| `rm -rf .lake/build && LAKE_CACHE_DIR= lake build --wfail` | 385.4 s | pass, exit 0 |

- `Build completed successfully (1509 jobs)`. 978 jobs printed `Built`, none `Replayed`, and the
  log holds no `warning`. The job times add to 975 s over the 4 cores.
- Slowest jobs: `LanesReach.Graph` 35 s, `Lanes.Services.S3.Multipart` 26 s, `Lanes.Lib.Net.Ip`
  22 s, the SQLite amalgamation 22 s.

## 2. Tests

| Command | Wall time | Result |
| --- | --- | --- |
| `lake test` | 138.9 s | pass: 2630 passed, 0 bounded, 15 skipped, 0 failed |
| `LANES_REQUIRE=postgres,psql,openssl scripts/with-postgres lake test` | 142.8 s | pass: 2752 passed, 0 bounded, 4 skipped, 0 failed |
| `LANES_REQUIRE=postgres,postgres-tls,psql,openssl scripts/with-postgres --tls lake test` | 150.8 s | pass: 2767 passed, 0 bounded, 2 skipped, 0 failed |
| `LANES_REQUIRE=postgres,psql,openssl scripts/with-postgres ./.lake/build/bin/lanesTest impure`, 10 times | 35.5–44.0 s each | 10 of 10 pass: 682 passed, 0 skipped, 0 failed each time |
| `LANES_REQUIRE=postgres,psql,openssl scripts/with-postgres ./.lake/build/bin/lanesTest live`, 10 times | 103.7–107.3 s each | 10 of 10 pass: 717 passed, 4 skipped, 0 failed each time |

- **No test failed in any run: no flake was seen.** Ten runs do not show there is none: a test
  that fails one run in 30 passes ten in a row 71% of the time.
- The 20 repeated runs were one after another on an otherwise idle machine, each beside a fresh
  PostgreSQL 16.15. They were not run under load, the condition under which the earlier report's
  pool test failed 1 of 12.
- The 15 skips without PostgreSQL: 12 need `postgres`, 2 need `postgres-tls`,
  `tls: the call to example.com` needs `network`, and `websocket live: Python's websockets
  client (on 2 loops)` needs `python`.
- Still skipped in every run of this section: the `network` test and the `python` test. The
  `python` test's virtual environment is made by `lanesOracle`; it was run after, and passed
  (section 6).
- The pure group was run 3 times, inside the three `lake test` runs.

Under load, tests do fail:

| Test | Where it failed | Rate |
| --- | --- | --- |
| `websocket live: a peer that closes and shuts its socket with messages unread: the endpoint is handed each, then told it ended (on 2 loops)` (`LanesTests/WebSocket.lean:496`) | the live group run four at a time, three rounds, each run beside its own PostgreSQL, on the code as it is | **1 of 12** runs (the other 11: 718 passed, 0 failed) |
| `websocket live: publishOthers skips its sender, and a close removes the socket from the hub` (`LanesTests/WebSocket.lean:583`) | once, in a mutant run beside three other jobs (load average 9 to 12), with a mutant of `Lanes/Db/Migration.lean` applied, which no websocket code reads; the same mutant alone passes every test | 1 failure seen; about 250 loaded runs of `lanesTest` in section 7 |
| `live push: DB commit delivers SSE changed event in < 50ms with 5s tick_ms (#647, actual=0ms)` (`LanesTests/LiveServe.lean:500`) | once, in a mutant run under the same load, with a mutant of `Lanes/Services/Postgres/IO/Core.lean` applied; the same mutant alone passes every test | 1 failure seen. It printed `actual=0ms`, so it was not the 50 ms that failed |

- The last two were seen with a mutant in the tree, so they are not clean evidence about `main`:
  the first mutant cannot reach the test, the second can.
- The four-at-a-time command: `LANES_REQUIRE=postgres,psql,openssl scripts/with-postgres
  ./.lake/build/bin/lanesTest live`, 107.2–109.4 s each.

## 3. Model checks

| Command | Wall time | Result |
| --- | --- | --- |
| `lake exe lanesCheck` | 12.2 s | pass: 16 passed, 0 bounded, 0 skipped, 0 failed |
| `lake exe lanesCheck --large` | 178.2 s | pass: 34 passed, 0 bounded, 0 skipped, 0 failed |
| `lake exe lanesCheck --large --json` (a second run) | 169.3 s | pass: the same 34, `"bounded":0`, `"failed":0` |

The large run is green and exact: no check is `bounded`, and no file on its path uses
`Check.fingerprint` (`LanesTests/Large.lean`, `LanesTests/LiveWatch.lean`, `LanesTests/Lease.lean`,
`LanesTests/Bounds.lean`, `LanesTests/LiveServe.lean`).

| Large check | States | Time |
| --- | --- | --- |
| live, one client with two faults | 2,070,842 | the three live scenarios together: 118.2 s (111.1 s in the second run) |
| live, one client with a fault, fetching twice at once | 3,011,319 | |
| live, two clients over the bounds, two commits | 63,467 | |
| live: the scenarios reach every witness | — | passed |
| live: a commit, two ticks and a re-check at `watches_max` (10000) under `tick_ms` | — | 1.54 ms; 0.35 ms at a quarter |
| lease worker, two workers, every fault at once | 229,118 (752,077 transitions, depth 35, 6 witnesses, `complete`) | 2.8 s |
| lease worker, rounds started with nothing due | 58,658 (203,699 transitions, depth 27, 7 witnesses, `complete`) | 0.7 s |
| lease worker, a pending job is in time done or failed, with every fault | 695,184 | 22.6 s |
| the three lease checks together, as `--large` times them | | 26.1 s (26.7 s in the second run) |
| bounds: a recorded run of 5 calls open at once | 844 (36 for 3 calls) | 1.98 s |
| bounds: 26 further checks at HTTP's and PostgreSQL's bounds | — | all passed; the slowest is a PostgreSQL reply of 67,108,864 bytes, 2.27 s |

- `--large` prints the states of the live scenarios and one time for each group. It prints
  neither states nor a time for each lease check. Those in the table are from a scratch program
  in a throwaway worktree that evaluates the same three expressions of `LeaseModel.large`
  (`safety allFaults`, `idle faults`, `liveness allFaults [.made, .busy, .rejected]`) and prints
  the fields of their reports. Its times are close to the group's 26.1 s.
- `--json` carries no state count: every `detail` is empty.
- Not asserted by the run: `LiveWatch.explore` stops after `levels_max` (1,000,000) levels and
  returns the `frontier` it has left, and `LiveWatch.report` passes on `bad.isNone` without
  looking at it. No search here can have run that many levels, so this is a remark on the check,
  not a doubt about the result.

## 4. Lint, scripts and bounds

| Command | Wall time | Result |
| --- | --- | --- |
| `lake exe lanes lint` | 6.5 s | pass: `552 files, no findings` |
| `lake exe lanes lint --fix` | 6.9 s | pass: `552 files, no findings`; `git status` shows no file changed |
| `python3 -m unittest discover -s scripts -p 'test_*.py'` | 4.0 s | pass: `Ran 56 tests`, `OK` |
| `python3 scripts/bounds.py` | 0.6 s | pass: `115 bounds, 4 no test names, 4 known` |

- Both lint runs were made with this `REPORT.md` moved out of the tree, since it is not on `main`
  and cites paths that do not exist.
- The four bounds no test names are the four of `KNOWN` in `scripts/bounds.py`:
  `Lanes.Db.Jobs.Config.note_max`, `Lanes.Http.OpsConfig.requestIdMax`, `Lanes.Pools.length_max`,
  `Lanes.WebSocket.Session.Config.read_max`.

## 5. Examples, a generated app and `bench/`

Each example was built from source: `rm -rf .lake/build`, then `LAKE_CACHE_DIR= lake build --wfail`
in its directory. The listed mutants (section 7) were running in other worktrees from here on, so
the wall times of sections 5, 6 and 8 are those of a busy machine.

| Package | `lake build --wfail` | `lake test` | `scripts/with-postgres lake test`, `LANES_REQUIRE=postgres` | `lake exe lanesReach --app` |
| --- | --- | --- | --- | --- |
| `examples/counter` | pass, 7.8 s, no warning | pass, 9.9 s: 16 passed, 1 skipped (PostgreSQL) | pass, 5.2 s: 22 passed, 0 skipped | 7 gated theorems, 0 baselined, 0 findings |
| `examples/chat` | pass, 16.6 s, no warning | pass, 17.5 s: 16 passed, 1 skipped | pass, 21.5 s: 17 passed, 0 skipped | 6 gated theorems, 0 baselined, 0 findings |
| `examples/payments` | pass, 15.3 s, no warning | pass, 31.6 s: 19 passed, 1 skipped | pass, 34.7 s: 28 passed, 0 skipped | 22 gated theorems, 0 baselined, 0 findings |
| `examples/rookery` | pass, 17.7 s, no warning | pass, 2.4 s: 25 passed, 1 skipped | pass, 13.7 s: 50 passed, 0 skipped | 15 gated theorems, 0 baselined, 0 findings |
| generated app | pass, 10.6 s | pass, 11.2 s: 16 passed, 1 skipped | pass, 5.8 s: 22 passed, 0 skipped | not run: the gate is for the examples |
| `bench/` | pass, 6.8 s, no warning | — | — | — |

- The generated app: `lake exe lanes new demo-app --dir <temp>/demo-app --lanes-path
  /home/user/lanes` (0.4 s), then `lake build --wfail` and `lake test` there. As CI checks, with
  no database to reach (`PGHOST=127.0.0.1 PGPORT=1 PGUSER=nobody .lake/build/bin/demo-app 8090`)
  it prints `demo-app: cannot connect to PostgreSQL at 127.0.0.1:1` and exits 1.
- `bench/`: `rm -rf .lake/build && LAKE_CACHE_DIR= lake build --wfail`. Only the build was asked
  for; no benchmark was run.
- Every example's own test run is well under the minute `AGENTS.md` allows.

## 6. Oracles

| Command | Wall time | Result |
| --- | --- | --- |
| `lake exe lanesOracle --cases 100000` | 416.9 s | pass, exit 0: 20 packages × 100,000 cases, **0 disagreements** in each |
| `oracles/postgres/run.sh` (2000 cases, the distribution's PostgreSQL 16.15) | 703.7 s | pass, exit 0: 139 lines `ok`, none failing |
| `LANES_ORACLE_CASES=300 oracles/postgres/run.sh --version 17.12` | — | **not run**: `oracles/postgres/build.sh 17.12` fails at its download, `curl: (22) The requested URL returned error: 403` |
| `LANES_ORACLE_CASES=300 oracles/postgres/run.sh --version 18.7` | — | **not run**: the same, `curl: (22) … 403` |
| `oracles/redis/run.sh` (Redis 7.0.15) | 2.4 s | pass, exit 0: 8 lines `ok` |
| `oracles/moto/run.sh` (moto 5.2.6) | 17.4 s | pass, exit 0: 26 lines `ok` |

- **PostgreSQL 17.12 and 18.7 were not checked.** This session's network policy refuses
  `ftp.postgresql.org` (the egress proxy answers `CONNECT` with 403), where `build.sh` fetches
  the pinned source. Nothing was put in their place. Section 6 has no evidence about either
  version.
- The pure oracle's packages, each `100000 cases at seed 0`: `jose`, `json`, `websocket`, `rate`,
  `url`, `resp`, `base64`, `xml`, `der`, `cookie`, `expfmt`, `libpq`, `multipart`, `mime`,
  `time`, `sigv4`, `netip`, `base32`, `html`, `csv`. Every difference printed is a `known` one
  with its reason. The fewest agreeing outright: `mime` 63,132, `cookie` 74,180, `url` 74,461.
- The default PostgreSQL oracle took 11.7 min at 2000 cases on a machine also running three
  mutant shards. The earlier report measured 19 min at 40 cases; #879 is what changed. Its `ok`
  lines: 51 `typed store on postgres` and 12 `typed` (the 80,000 calls), 14 `edges`, 42
  `histories`, 5 `faults`, 10 `sequences`, 5 `migrations`.
- After `lanesOracle` had made the Python environment of `websockets`, the live group was run
  once more with every need but `network` required: `LANES_REQUIRE=postgres,postgres-tls,psql,
  openssl,python,redis,go scripts/with-postgres --tls ./.lake/build/bin/lanesTest live`, 132.4 s,
  733 passed, 1 skipped (`tls: the call to example.com`, which needs `network`), 0 failed.
- The one test never run in this report is that call to `example.com`.

## 7. Mutants

### Listed mutants: all 120 run

Command, in three worktrees of `d5193e7` at once:
`python3 scripts/mutants.py --all --shard i/3 --json listed-i.json` for `i` = 1, 2, 3. Each
shard's baseline passed (`lanesTest` and `postgres`: "every test passed"). The shards took
2 h 27 min of wall time (13:06 to 15:33 UTC), with the oracles and the generated mutants on the same 4 cores.

| Verdict | Mutants |
| --- | --- |
| killed by a test that fails | 91 |
| killed: no longer builds (a theorem or another definition) | 21 |
| **survived** | **4** |
| **only hangs**, by the script's verdict | **3** |
| **only crashes** | **1** |
| stale or missing | 0 |

`scripts/mutants.py` fails its gate on each of the last eight.

The machine was loaded (load average 9 to 12), so every mutant not killed was run again alone
(`python3 scripts/mutants.py --all "<name>"`, one at a time), and so were three kills whose
failing test did not look like the mutant's own. The eight verdicts below are those of the runs
alone.

| Mutant | File | Change | Verdict alone |
| --- | --- | --- | --- |
| aws credentials: a fetch waits its deadline, not the client's shorter timeout | `Lanes/Services/S3/IO/Credentials.lean` | `min client.timeout_ms left` becomes `left` | **survived**: every test passed |
| aws credentials: a provider stopped goes on fetching | `Lanes/Services/S3/IO/Credentials.lean` | `if ← p.stopped.get then break` becomes `if false then break` | **survived**: every test passed |
| postgres store ids: the first id of a block is given to two calls | `Lanes/Services/Postgres/IO/Core.lean` | `refill … used` becomes `refill … 0` | **survived** the `postgres` check: every test passed |
| postgres store ids: calls one after another take ids of one block | `Lanes/Services/Postgres/IO/Core.lean` | `·.take pool.policy.max n` becomes `·.take 1 n` | **survived** the `postgres` check alone. In its shard it was counted killed, by `live push: DB commit delivers SSE changed event in < 50ms with 5s tick_ms`, a timing test that failed under the load |
| websocket: a socket's call is not admitted through WsCalls | `Lanes/Web/IO/Router.lean` | `if ← sock.calls.modifyGet (Effect.WsCalls.admit …) then` becomes `if true then` | **crashed**, twice the same: no test failed and one threw, `websocket: threw connection already in progress (error code: 114)` |
| http client: a stream of events is read past its deadline | `Lanes/Testing/Http.lean` | `Async.within timeout_ms (…)` becomes `some <$> (…)` | **hung**: no test failed and the run had not ended after 360 s |
| router: a call's result is given to the gate under another call's id | `Lanes/Web/IO/Router.lean` | `place.answer (id, resp)` becomes `place.answer (id + 1, resp)` | **hung** by the script; tests do fail on it (below) |
| loop c: peer EOF is treated as EAGAIN instead of ended | `native/loop.c` | `if (n == 0) return lean_box(2);` becomes `lean_box(1)` | **hung** by the script; tests do fail on it (below) |

What the three hangs are. Each was built by hand and `lanesTest` run with
`LANES_TEST_LIMIT_S=180` and 25 minutes to end, beside one other job:

| Mutant | `lanesTest` | What it printed |
| --- | --- | --- |
| http client: a stream of events is read past its deadline | ends after 637 s, exit 1 | only `FAIL (test) web: not ended after 180000 ms`, the same for `live serve` and for `sqlite store`. No assertion fails: a hang, and a test to write |
| router: a call's result is given to the gate under another call's id | ends after 690 s, exit 1 | assertions fail, among them `web: each of fifty concurrent requests gets the answer to its own input, under an id of its own`; `oauth: not ended after 180000 ms` |
| loop c: peer EOF is treated as EAGAIN instead of ended | ends after 498 s, exit 1 | assertions fail, among them `web: a stream of events whose client sent Connection: close and left stops pulling the system`; `cores: not ended after 180000 ms` |

- **`limit_s` of 360 s is shorter than a run with a group that hangs.** `lanesTest` prints its
  failures when it ends. A run takes about 140 s; each group that does not end adds
  `GROUP_LIMIT_S` (180 s). One such group ends near 320 s on an idle machine, two or more never
  inside 360 s. So `scripts/mutants.py` stops the run before any failure is printed and reports
  `HUNG` with no group's name, where its docstring says the hang is reported "with the group's
  name, soon after that limit". The router and `loop.c` mutants are noticed by tests and would be
  kills with a longer `limit_s`; the script as it is fails the gate on them.
- The four survivors and the crash are of trusted IO files. `docs/CLAIMS.md` names neither
  `Lanes/Services/S3/IO/Credentials.lean` nor `Lanes/Services/Postgres/IO/Core.lean`; their rows
  are in `TRUSTED.md`. #892 and #893, merged to `main` while this ran, change the S3 credentials'
  deadline and PostgreSQL's deadline code, and are not covered here.
- The other 88 kills by a test were not run again alone. Their failing test was read against the
  mutant's name and matches its subject. Of the three that did not look like a match, two were
  killed again alone (`ops: an operator's request is also handed on to the system`,
  `websocket: a request that does not ask to switch opens a socket`) and one survives (above).
- For comparison: the scheduled `mutants.yml` run on `main` at `cd8996e` (2026-12-07 13:44 UTC)
  failed in `mutants-build`, and its shards and `theorems` were skipped, so the nightly still
  gives no verdict on any of these.

Every listed mutant, by file. "By what" is the first test that failed or the first line that no
longer builds.

| Mutant | File | Check | Verdict | By what |
| --- | --- | --- | --- | --- |
| lease worker: a finish the store failed is not sent again | `Lanes/Db/Lease.lean` | lanesTest | killed: does not build | Lanes/Db/LeaseTxnSound.lean:33:6: Type mismatch |
| lease worker: an attempt not answered is recorded done | `Lanes/Db/Lease.lean` | lanesTest | killed: does not build | Lanes/Db/LeaseTasksSound.lean:376:46: Application type mismatch: The argument |
| lease worker: the jobs a round claimed start no attempts | `Lanes/Db/Lease.lean` | lanesTest | killed: does not build | Lanes/Db/LeaseTasksSound.lean:184:47: Application type mismatch: The argument |
| hkdf: a block is made without the info | `Lanes/Lib/Crypto/Hkdf.lean` | lanesTest | killed by a test | hkdf: RFC 5869 A.1, and 3 more |
| hkdf: blocks are numbered from zero | `Lanes/Lib/Crypto/Hkdf.lean` | lanesTest | killed by a test | hkdf: RFC 5869 A.1, and 4 more |
| signature: an ECDSA signature is handed over as JWS writes it, not as DER | `Lanes/Lib/Crypto/PublicKey.lean` | lanesTest | killed by a test | signature: RFC 7515 A.3, ES256, checks, and 3 more |
| deadline: a request's deadline is the one of the request before it | `Lanes/Lib/Net/Deadline.lean` | lanesTest | killed: does not build | Lanes/Lib/Net/Deadline.lean:84:66: unsolved goals |
| deadline: the watcher leaves a request in flight unwatched | `Lanes/Lib/Net/Deadline.lean` | lanesTest | killed: does not build | Lanes/Lib/Net/Deadline.lean:104:24: unsolved goals |
| tls channel: a connection ends without close_notify | `Lanes/Lib/Net/IO/Channel.lean` | lanesTest | killed by a test | tls server: several requests on one connection are answered, ALPN chose http/1.1, and the server says it cl… |
| tls channel: farewell does not flush what the TLS session gave | `Lanes/Lib/Net/IO/Channel.lean` | lanesTest | killed by a test | tls server: several requests on one connection are answered, ALPN chose http/1.1, and the server says it cl… |
| tls channel: what is written is sent in the clear | `Lanes/Lib/Net/IO/Channel.lean` | lanesTest | killed by a test | http proxy: 5 pooled HTTPS requests through authenticated CONNECT proxy reuse 1 tunnel (connects=5), and 15… |
| deadline: the work is given five times its time | `Lanes/Lib/Net/IO/Deadline.lean` | lanesTest | killed by a test | imds provider: they are fetched again before they expire, and are never missing meanwhile |
| pool: a client whose deadline passed is not told to the policy | `Lanes/Lib/Net/IO/Pool.lean` | lanesTest | killed by a test | pool runner: a client waiting past its deadline for the one connection is refused at it |
| pool: a connection handed back broken is taken as reusable | `Lanes/Lib/Net/IO/Pool.lean` | postgres | killed by a test | http client pool: Connection: close discards connection and next call dials fresh (accepts=1), and 3 more |
| pool: the policy is not told that the pool closes | `Lanes/Lib/Net/IO/Pool.lean` | lanesTest | killed by a test | pool runner: close shuts idle sessions, closes checked-out sessions on checkin, refuses new checkouts, and … |
| tls: the trust store given is not the one used | `Lanes/Lib/Net/IO/Tls.lean` | lanesTest | killed by a test | http proxy: 5 pooled HTTPS requests through authenticated CONNECT proxy reuse 1 tunnel (connects=5), and 23… |
| https client: the end of the connection is taken for the server's close_notify | `Lanes/Lib/Net/IO/Transport.lean` | lanesTest | killed by a test | tls: an answer framed by the end of the connection, cut before the server says it closes, is no answer |
| clock: a time before one given, or before the floor, is handed out | `Lanes/Runtime/IO/Clock.lean` | lanesTest | killed by a test | clock: the real clock does only what its model allows, and 2 more |
| postgres store: BEGIN is sent at another isolation than asked | `Lanes/Services/Postgres/Attempt.lean` | lanesTest | killed: does not build | Lanes/Services/Postgres/Attempt.lean:392:8: Tactic `rfl` failed: The left-hand side |
| postgres store: a COMMIT answered committed does not end the attempt committed | `Lanes/Services/Postgres/Attempt.lean` | lanesTest | killed: does not build | Lanes/Services/Postgres/Attempt.lean:504:6: `simp` made no progress |
| postgres store: a batch's BEGIN is sent at another isolation than asked | `Lanes/Services/Postgres/Attempt.lean` | lanesTest | killed: does not build | Lanes/Services/Postgres/Attempt.lean:395:8: Tactic `rfl` failed: The left-hand side |
| postgres store: a transaction with no operation does not commit | `Lanes/Services/Postgres/Attempt.lean` | lanesTest | killed by a test | postgres store: a transaction with no operation is answered without a connection, and counted |
| postgres store: the first statement is sent without its BEGIN | `Lanes/Services/Postgres/Attempt.lean` | lanesTest | killed: does not build | Lanes/Services/Postgres/Attempt.lean:392:8: Tactic `rfl` failed: The left-hand side |
| postgres store: a query's attempt begins as a transaction's | `Lanes/Services/Postgres/CoreState.lean` | postgres | killed by a test | postgres attempt: so does a live query (1 states), and 4 more |
| postgres client: a request has no deadline | `Lanes/Services/Postgres/EngineState.lean` | postgres | killed by a test | postgres live: a request past its deadline is answered unknown, at its own deadline, and 3 more; postgres t… |
| postgres store ids: a sequence that differs from the one declared is taken | `Lanes/Services/Postgres/IO/Core.lean` | postgres | killed by a test | jobs worker on postgres: prepare refuses a sequence of another increment, and one that is not there |
| postgres store ids: calls one after another take ids of one block | `Lanes/Services/Postgres/IO/Core.lean` | postgres | **SURVIVED** | every test passed In the shard it was "killed" by `live push: DB commit delivers SSE changed event in < 50ms with 5s tick…`, a test that fails under load; run again alone: survived. |
| postgres store ids: the first id of a block is given to two calls | `Lanes/Services/Postgres/IO/Core.lean` | postgres | **SURVIVED** | every test passed Run again alone: survived. |
| postgres store: a call's end is not counted | `Lanes/Services/Postgres/IO/Core.lean` | postgres | killed by a test | postgres store: a transaction with no operation is answered without a connection, and counted, and 7 more |
| postgres store: an attempt is not counted | `Lanes/Services/Postgres/IO/Core.lean` | postgres | killed by a test | postgres store: a transaction with no operation is answered without a connection, and counted, and 8 more |
| postgres store: prepare takes tables that differ from those declared | `Lanes/Services/Postgres/IO/Core.lean` | postgres | killed by a test | jobs worker on postgres: prepare refuses a table that differs from the one declared, and 1 more |
| postgres client: after the handshake, bytes are sent in the clear | `Lanes/Services/Postgres/IO/Engine.lean` | lanesTest | killed by a test | postgres tls: direct TLS with ALPN postgresql sends the start-up through TLS |
| postgres client: verifyFull checks the chain only | `Lanes/Services/Postgres/IO/Engine.lean` | lanesTest | killed by a test | postgres tls: verifyFull refuses a certificate for another name; require takes it |
| s3: the answer is taken from another operation | `Lanes/Services/S3/IO/Client.lean` | lanesTest | killed by a test | s3 fake: a put is signed as S3 checks it, and stored, and 22 more |
| aws credentials: a fetch waits its deadline, not the client's shorter timeout | `Lanes/Services/S3/IO/Credentials.lean` | lanesTest | **SURVIVED** | every test passed Run again alone: survived. |
| aws credentials: a fetch waits the client's timeout, not its own deadline | `Lanes/Services/S3/IO/Credentials.lean` | lanesTest | killed by a test | imds provider: a fetch's deadline counts from its start, across its calls |
| aws credentials: a fetch's deadline is not counted from its start | `Lanes/Services/S3/IO/Credentials.lean` | lanesTest | killed by a test | imds provider: a fetch's deadline counts from its start, across its calls |
| aws credentials: a provider stopped goes on fetching | `Lanes/Services/S3/IO/Credentials.lean` | lanesTest | **SURVIVED** | every test passed Run again alone: survived. |
| aws credentials: read hands out credentials past their expiry | `Lanes/Services/S3/IO/Credentials.lean` | lanesTest | killed by a test | imds provider: credentials past their expiry less the skew are not handed out |
| aws credentials: what is signed with gets credentials past their expiry | `Lanes/Services/S3/IO/Credentials.lean` | lanesTest | killed by a test | imds provider: credentials past their expiry less the skew are not handed out |
| sqlite: failed migration is not rolled back | `Lanes/Services/Sqlite/IO/Database.lean` | lanesTest | killed by a test | sqlite store: a migration that fails is refused, and its transaction is rolled back, the lock let go, and 1… |
| sqlite: schema mismatch is ignored at start | `Lanes/Services/Sqlite/IO/Database.lean` | lanesTest | killed by a test | sqlite store: a file without the schema's table, and no migration that makes it, is refused, and 5 more |
| http client: a stream of events is read past its deadline | `Lanes/Testing/Http.lean` | lanesTest | **HUNG** | no test failed and the run had not ended after 360 s Run again alone: hung. |
| id token: the audience is not checked | `Lanes/Web/Auth/IdToken.lean` | lanesTest | killed: does not build | Lanes/Web/Auth/IdToken.lean:186:16: Application type mismatch: The argument |
| id token: the expiry is not checked | `Lanes/Web/Auth/IdToken.lean` | lanesTest | killed: does not build | Lanes/Web/Auth/IdToken.lean:186:37: omega could not prove the goal: |
| id token: the nonce is not checked | `Lanes/Web/Auth/IdToken.lean` | lanesTest | killed: does not build | Lanes/Web/Auth/IdToken.lean:186:83: Application type mismatch: The argument |
| jose: a key checks a signature of the other algorithm | `Lanes/Web/Auth/Jose.lean` | lanesTest | killed by a test | signature: a key of another type or kid does not check it |
| jose: the kid a token names is ignored | `Lanes/Web/Auth/Jose.lean` | lanesTest | killed: does not build | Lanes/Web/Auth/Jose.lean:204:22: Invalid projection: Projections extract constructor fields for one-constru… |
| oauth: a JWK Set is fetched for every unknown kid | `Lanes/Web/Auth/OAuth.lean` | lanesTest | killed: does not build | Lanes/Web/Auth/OAuth.lean:555:6: Tactic `assumption` failed |
| oauth: a full set drops states without raising the floor | `Lanes/Web/Auth/OAuth.lean` | lanesTest | killed: does not build | Lanes/Web/Auth/OAuth.lean:254:6: Tactic `split` failed: Could not split an `if` or `match` expression in th… |
| oauth: a sign-in that has expired is accepted | `Lanes/Web/Auth/OAuth.lean` | lanesTest | killed: does not build | Lanes/Web/Auth/OAuth.lean:213:54: omega could not prove the goal: |
| oauth: a state accepted is not used up | `Lanes/Web/Auth/OAuth.lean` | lanesTest | killed: does not build | Lanes/Web/Auth/OAuth.lean:308:21: Application type mismatch: The argument |
| oauth: a state is accepted from another browser | `Lanes/Web/Auth/OAuth.lean` | lanesTest | killed: does not build | Lanes/Web/Auth/OAuth.lean:213:43: Application type mismatch: The argument |
| oauth: a ticket is read without its tag | `Lanes/Web/Auth/OAuth.lean` | lanesTest | killed by a test | oauth: the cookie holds the ticket under the server's tag, and neither the nonce nor the verifier, and 2 more |
| oauth: http provider URLs are accepted when HTTPS is required | `Lanes/Web/Auth/OAuth.lean` | lanesTest | killed by a test | oauth edge: endpoints are parsed into calls, and requireHttps rejects http://, and 1 more |
| http client: the Host header leaves out a port that is not the scheme's | `Lanes/Web/Http/Client.lean` | lanesTest | killed by a test | s3 call: path-style, over http on a port of its own, which the Host names, and 23 more |
| jobs http: the job's id is sent beside a key the call had | `Lanes/Web/Http/Client.lean` | lanesTest | killed by a test | http client: a call takes the application's idempotency key, unless it has one, and 1 more |
| http stream: a stream that opens after stop goes on until the client leaves | `Lanes/Web/Http/Conn.lean` | lanesTest | killed: does not build | Lanes/Web/Http/ConnSound.lean:1802:73: unsolved goals |
| http stream: a stream to a client that sent Connection: close is not read for its end | `Lanes/Web/Http/Conn.lean` | lanesTest | killed by a test | http conn: a stream of events after a head that says Connection: close is read for its end, what else comes… |
| http client: no deadline | `Lanes/Web/IO/Client.lean` | lanesTest | killed by a test | http client: a server that never answers is given up on at the deadline (4002 ms), and 6 more |
| http client: the answer to a HEAD is read as if it had a body | `Lanes/Web/IO/Client.lean` | lanesTest | killed by a test | s3 fake: a head, sent as HEAD and read without a body, and 7 more |
| http client: the socket of a call given up on is left open | `Lanes/Web/IO/Client.lean` | lanesTest | killed by a test | http client: a server that never answers is given up on at the deadline (4004 ms), and 5 more |
| https client: the call is made in the clear | `Lanes/Web/IO/Client.lean` | lanesTest | killed by a test | http proxy: noProxy bypasses the proxy and connects directly over TLS, and 13 more |
| cores: acceptor ignores connections_max bound | `Lanes/Web/IO/Cores/Acceptor.lean` | lanesTest | killed by a test | web: a connection beyond the bound is closed without an answer, and 3 more |
| cores: a connection that closes is not given back to the own listeners' count | `Lanes/Web/IO/Cores/Loop.lean` | lanesTest | killed by a test | cores: a connection past connections_max on the cores' own listeners is closed, and counted, and 1 more |
| cores: a core's own listener ignores connections_max bound | `Lanes/Web/IO/Cores/Loop.lean` | lanesTest | killed by a test | cores: a connection past connections_max on the cores' own listeners is closed, and counted, and 1 more |
| cores: a core's own listener is not asked again at its tick | `Lanes/Web/IO/Cores/Loop.lean` | lanesTest | killed by a test | cores: a burst past accepts_max on a core's own listener is all accepted with no later arrival |
| cores: dispatch.prepare is skipped before requests enter the gate | `Lanes/Web/IO/Cores/Loop.lean` | lanesTest | killed by a test | web: dispatch decodes a request as it prepared it, and not as it was sent, and 1 more |
| hub: a stopped hub still delivers messages | `Lanes/Web/IO/Hub.lean` | lanesTest | killed by a test | websocket live: Hub.publish from outside a request reaches an open socket, and is refused after the stop (o… |
| hub: publishOthers delivers to the sender as well | `Lanes/Web/IO/Hub.lean` | lanesTest | killed by a test | websocket live: publishOthers skips its sender, and a close removes the socket from the hub, and 1 more |
| jobs http: an attempt waits its deadline, not the client's shorter timeout | `Lanes/Web/IO/Jobs.lean` | lanesTest | killed by a test | jobs http: and at the client's timeout, when it is the shorter |
| jobs http: an attempt waits the client's timeout, not its deadline | `Lanes/Web/IO/Jobs.lean` | lanesTest | killed by a test | jobs http: an attempt with no answer is unknown at its deadline, not the client's longer timeout |
| jobs http: the job's id is not sent | `Lanes/Web/IO/Jobs.lean` | lanesTest | killed by a test | jobs http: an attempt carries its run's key; a key the application names is sent at the first run, and with… |
| jobs worker: a round that claimed does not wake the ticker | `Lanes/Web/IO/Jobs.lean` | lanesTest | killed by a test | jobs worker: the job a round claimed is attempted, and 1 more |
| jobs worker: an attempt is given another deadline than its own | `Lanes/Web/IO/Jobs.lean` | postgres | killed by a test | jobs worker on postgres: each attempt is given the attempt's deadline |
| jobs worker: the jobs a round claimed are not attempted | `Lanes/Web/IO/Jobs.lean` | lanesTest | killed by a test | jobs worker: the job a round claimed is attempted, and 4 more |
| live runner: commit announcements are dropped | `Lanes/Web/IO/Live.lean` | lanesTest | killed by a test | live serve: the stream opens, and a write to what a route read is told as its index, and 7 more |
| live runner: periodic recheck timer never fires | `Lanes/Web/IO/Live.lean` | lanesTest | killed by a test | live serve: a watch nothing wrote to is told by a re-check, within recheck_ms, and 1 more |
| live runner: unverified watch tokens are accepted | `Lanes/Web/IO/Live.lean` | lanesTest | killed by a test | live serve: a forged token is rejected on POST /_lanes/live, and 1 more |
| memory store: commit listeners are never woken | `Lanes/Web/IO/Memory.lean` | lanesTest | killed by a test | live store: a listener hears lost with the version now, then each commit that changed something, in order w… |
| memory store: schema mismatch is ignored at start | `Lanes/Web/IO/Memory.lean` | lanesTest | killed by a test | memory store: a table the store holds with another column or key is refused, and 1 more |
| ops: a connection refused at the bound is not counted | `Lanes/Web/IO/Ops.lean` | lanesTest | killed by a test | ops: a connection beyond the bound is closed and counted, and 3 more |
| ops: a request id of any length is taken from the client | `Lanes/Web/IO/Ops.lean` | lanesTest | killed by a test | ops: an id of the longest length allowed is echoed, and one longer replaced, and 2 more |
| ops: an operator's request is also handed on to the system | `Lanes/Web/IO/Ops.lean` | lanesTest | killed by a test | tls server: on SIGTERM readiness answers 503 over TLS while a request in flight is answered, and the proces… Run again alone: the same. |
| ops: every new request id is the same | `Lanes/Web/IO/Ops.lean` | lanesTest | killed by a test | ops: a malformed or missing one is replaced by a new one, echoed and logged |
| ops: readiness stays 200 through a drain | `Lanes/Web/IO/Ops.lean` | lanesTest | killed by a test | tls server: on SIGTERM readiness answers 503 over TLS while a request in flight is answered, and the proces… |
| ops: the metrics page is shown to a peer elsewhere, as to the loopback address | `Lanes/Web/IO/Ops.lean` | lanesTest | killed by a test | ops: from elsewhere, the metrics page is not found, written plainly or percent-encoded |
| ops: the metrics page leaves out what the configuration reads | `Lanes/Web/IO/Ops.lean` | lanesTest | killed by a test | ops: the page holds the metrics the configuration reads, after the server's own, and 3 more |
| ops: the response is not tagged with its request id | `Lanes/Web/IO/Ops.lean` | lanesTest | killed by a test | ops: a well-formed request id is echoed and logged, and 3 more |
| router: a call's result is given to the gate under another call's id | `Lanes/Web/IO/Router.lean` | lanesTest | **HUNG** | no test failed and the run had not ended after 360 s Run again alone: hung. |
| router: live token is omitted from live query responses | `Lanes/Web/IO/Router.lean` | lanesTest | killed by a test | router+websocket: Router, liveQuery, and WsEndpoint share one DbM store and inherit auth.origin, and 32 more |
| router: per-subrouter rate limit check is skipped | `Lanes/Web/IO/Router.lean` | lanesTest | killed by a test | cores: Request.peerAddr is populated on real TCP and SubRouter.rateLimit triggers 429 on .pure routes, and … |
| websocket: a closed socket is not removed from the hub | `Lanes/Web/IO/Router.lean` | lanesTest | killed by a test | websocket live: publishOthers skips its sender, and a close removes the socket from the hub, and 1 more |
| websocket: a request that does not ask to switch opens a socket | `Lanes/Web/IO/Router.lean` | lanesTest | killed by a test | websocket live: publishOthers skips its sender, and a close removes the socket from the hub, and 1 more Run again alone: the same. |
| websocket: a socket's call is not admitted through WsCalls | `Lanes/Web/IO/Router.lean` | lanesTest | **CRASHED** | no test failed and one threw (websocket: threw connection already in progress (error code: 114)) Run again alone: crashed. |
| sign-in: secure start allows http provider URLs | `Lanes/Web/IO/SignIn.lean` | lanesTest | killed by a test | oauth live: SignIn.start rejects http:// provider URLs when secure = true, and 1 more |
| sign-in: the state of a sign-in callback is not claimed | `Lanes/Web/IO/SignIn.lean` | lanesTest | killed by a test | oauth live: the same callback again is refused |
| store counts: core tallies are not merged when read | `Lanes/Web/IO/Store.lean` | lanesTest | killed by a test | memory store: counts record core transactions accurately |
| aead: a message is given whatever its tag | `native/aead.c` | lanesTest | killed by a test | live wire: a watch's token is encrypted, session-bound, rotatable, and expires (#653), and 6 more |
| aead: chacha20-poly1305 encrypts as aes-256-gcm | `native/aead.c` | lanesTest | killed by a test | router: encrypted flash cookie round-trips, clears only on 2xx HTML without new flash, and expires, and 32 … |
| aead: the associated data is left out of what is encrypted | `native/aead.c` | lanesTest | killed by a test | router: encrypted flash cookie round-trips, clears only on 2xx HTML without new flash, and expires, and 35 … |
| crypto: an hmac key cut to a block | `native/lanes.c` | lanesTest | killed by a test | hkdf: RFC 5869 A.2, longer inputs and output, and 4 more |
| crypto: argon2id in one lane whatever is asked | `native/lanes.c` | lanesTest | killed by a test | argon2id: RFC 9106's example |
| crypto: sha-256 of half the message | `native/lanes.c` | lanesTest | killed by a test | signature: the binding and the Lean reference agree, on the vectors and changed in a byte, and 53 more |
| crypto: the comparison reads only the first byte | `native/lanes.c` | lanesTest | killed by a test | oauth: the cookie holds the ticket under the server's tag, and neither the nonce nor the verifier, and 21 more |
| loop c: peer EOF is treated as EAGAIN instead of ended | `native/loop.c` | lanesTest | **HUNG** | no test failed and the run had not ended after 360 s Run again alone: hung. |
| loop c: peer address is never reported | `native/loop.c` | lanesTest | killed by a test | ops: the metrics page is served in the text format, to a peer on the loopback address, and 14 more |
| sqlite c: bytes_max limit is ignored | `native/sqlite.c` | lanesTest | killed by a test | sqlite: a reply stops where its Lean reference says, at each bound and one past it, and 1 more |
| sqlite c: multiple SQL statements in one prepare are accepted | `native/sqlite.c` | lanesTest | killed by a test | sqlite: text after the first statement is refused |
| sqlite c: rows_max limit is ignored | `native/sqlite.c` | lanesTest | killed by a test | sqlite: a reply stops where its Lean reference says, at each bound and one past it |
| tls server: TLS 1.2 suites are not limited to forward-secret AEAD ones | `native/tls.c` | lanesTest | killed by a test | tls server: a TLS 1.2 suite without AEAD is refused |
| tls server: a client that offers no protocol the server speaks is served | `native/tls.c` | lanesTest | killed by a test | tls server: a client that offers only h2 is refused with no_application_protocol, and 1 more |
| tls server: no ALPN protocol is chosen | `native/tls.c` | lanesTest | killed: does not build | does not build (/home/user/lanes-mut2/native/tls.c:265:12: error: ‘lanes_tls_select’ defined but not used [… |
| tls: no ALPN protocol is offered | `native/tls.c` | lanesTest | killed by a test | tls server: several requests on one connection are answered, ALPN chose http/1.1, and the server says it cl… |
| tls: the address the certificate is for is not checked | `native/tls.c` | lanesTest | killed by a test | tls: a certificate not for the address called is refused |
| tls: the certificate is not verified | `native/tls.c` | lanesTest | killed by a test | http proxy: TLS SNI and hostname verification check target host rather than proxy host, and 19 more |
| tls: the name is not sent (SNI) | `native/tls.c` | lanesTest | killed by a test | tls: the name is sent (SNI), and the server picks its certificate by it |
| tls: the name the certificate is for is not checked | `native/tls.c` | lanesTest | killed by a test | http proxy: TLS SNI and hostname verification check target host rather than proxy host, and 5 more |
| tls: the server's certificate is not given | `native/tls.c` | lanesTest | killed by a test | postgres tls: the handshake gives the server's certificate, and 1 more |
| signature: every signature checks | `native/verify.c` | lanesTest | killed: does not build | does not build (/home/user/lanes-mut1/native/verify.c:26:14: error: suggest parentheses around ‘&&’ within … |

### Generated mutants

Run with a driver kept outside the repository that imports `scripts/mutants.py` and uses its
`generated()`, `mutated()` and `verdict_generated()` unchanged, so each verdict is the script's.
It differs from `--generated` only in which mutants it takes: those of `Lanes/Db/`,
`Lanes/Web/Http/Router.lean`, `Lanes/Web/Http/Conn.lean`, `Lanes/Services/Postgres/` and
`Lanes/Services/S3/`, less the six files #883 ran (`Db/Jobs`, `Db/CallFlow`, `Db/Lease`,
`Web/Http/Gate`, `Postgres/Attempt`, `Postgres/Probe`), taken a file at a time in turn so that
every file is sampled. `Lanes/Web/Http/Gate.lean` is the only `Gate*` file with generated
mutants, and #883 ran all four.

- The script lists 863 generated mutants in 108 files. 285 are in the files above.
- **127 of the 285 were run**, in 4 h 2 min of mutant time (13:32 to 17:36 UTC), after a baseline
  that passed. The first 2 h were beside the three listed shards. 158 of the 285, and the 578
  mutants of other files, were not run.

| Verdict of the script | Mutants |
| --- | --- |
| proved: a theorem, an example or a gate no longer builds | 59 |
| killed by a test that fails | 44 |
| killed: another definition no longer builds | 2 |
| invalid: its own declaration does not build | 10 |
| **survived** | **12** |
| hung, crashed, error | 0 |

Two corrections to those verdicts, each from a run alone:

- `Lanes/Db/Migration.lean:66` is among the 44 kills, by `websocket live: publishOthers skips
  its sender, and a close removes the socket from the hub`, which has nothing to do with a
  migration. Run again alone it **survives**: every test passed. That test failed under load.
- `verdict_generated` runs `lanesTest` with no PostgreSQL, so the PostgreSQL tests are skipped.
  Each survivor was run again with the tests beside PostgreSQL
  (`scripts/with-postgres --tls env LANES_TEST_LIMIT_S=180 ./.lake/build/bin/lanesTest`). The two
  in `Lanes/Services/Postgres/Live.lean` are then **killed**; the other eleven survive there too.

So **11 generated mutants survive every check here**, and 2 more survive the script's own check.

| File and line | Mutation | Alone, beside PostgreSQL | Claim in `docs/CLAIMS.md` that rests on the file |
| --- | --- | --- | --- |
| `Lanes/Db/Ddl.lean:20` | `if n < 10 then Char.ofNat ('0'.toNat + n)` becomes `n ≤ 10` (`hexDigit`: the digit for 10 becomes `:`) | survives | line 233, "DDL generation (`Lanes/Db/Ddl.lean`) emits one `CREATE TABLE` plus one `CREATE INDEX` per declared index…" |
| `Lanes/Db/Basic.lean:230` | `fk.columns.all (fun n => n < t.columns.length)` becomes `≤` (`Table.valid`) | survives | line 281, "The model orders text as the UTF-8 bytes the driver sends…" (the only claim the script ties to the file; it is not about `valid`) |
| `Lanes/Db/Basic.lean:238` | `t.name.length + 1 + i.name.length ≤ 63` becomes `<` (`Table.valid`: an index name of exactly 63 bytes) | survives | line 281, as above |
| `Lanes/Db/Basic.lean:239` | `if i.unique then t.required n else n < t.columns.length` becomes `≤` (`Table.valid`) | survives | line 281, as above |
| `Lanes/Db/Memory.lean:73` | `ms.mergeSort fun a b => decide (a.name ≤ b.name)` becomes `<` (`Held.migrate`) | survives | line 223, "The store in memory runs each transaction by one pure function…"; line 235, "…runs the migrations it is given in the order of their names" |
| `Lanes/Db/Migration.lean:66` | dropping a column: `some { i with columns := i.columns.map (shiftColPos pos) }` becomes `some i` (an index's column positions are not shifted) | survives | line 234, "A migration is a list of structured `MigrationOp` operations…"; line 235 |
| `Lanes/Db/Migration.lean:69` | the same for a foreign key: `some { fk with columns := … }` becomes `some fk` | survives | lines 234, 235 |
| `Lanes/Db/Migration.lean:86` | renaming a table: `{ fk with refTable := newName }` becomes `fk` | survives | lines 234, 235 |
| `Lanes/Db/Migration.lean:88` | renaming a table: `else { t with foreignKeys := fks }` becomes `else t` | survives | lines 234, 235 |
| `Lanes/Db/Migration.lean:101` | `dropIndex`: `{ t with indexes := t.indexes.filter (·.name != name) }` becomes `t` (the index stays in the schema) | survives | lines 234, 235 |
| `Lanes/Web/Http/Router.lean:1275` | `Loopback`'s `randomBytes`: `{ lb with rngCounter := lb.rngCounter + n + 1 }` becomes `lb` (every draw gives the same bytes) | survives | line 83, "A typed `Effect.Router` enforces per-route body limits…"; line 84, "A router WebSocket's correlated calls…" |
| `Lanes/Services/Postgres/Live.lean:93` | in the SQL text, `AND xid < pg_snapshot_xmin(…)` becomes `≤` | survives the script's check; **killed** beside PostgreSQL by `postgres live store: the per-core loop driver periodically prunes lanes_announced to announced_max`, and 4 more | line 267, "On PostgreSQL, a row's changes are at most `Live.changes_max` bytes…" |
| `Lanes/Services/Postgres/Live.lean:170` | in the SQL text, `WHERE xid < $1::xid8` becomes `≤` | survives the script's check; **killed** beside PostgreSQL by `postgres live reader: rows a snapshot keep_ms old saw are let go` | line 267 |

- `Lanes/Db/Memory.lean:73` is probably an equivalent mutant: the two orders differ only for
  two migrations of the same name. It was not checked whether such a pair can be given.
- Seven of the eleven are in the schema half of a migration (`Migration.lean`) and in
  `Table.valid` (`Basic.lean`): foreign keys and indexes after a dropped column, a renamed table
  or a dropped index. No theorem and no test here looks at a schema's foreign keys or index
  positions after such an operation.
- No generated mutant hung, crashed or ended as an error of the run.
- The other 43 kills by a test were read against their file: each failing test is about the
  mutated file's subject. They were not run again alone.

By file:

| File | Generated | Run | Proved | Killed by a test | Killed, no build | Invalid | Survived (script) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `Lanes/Db/Basic.lean` | 10 | 9 | 1 | 5 | 0 | 0 | 3 |
| `Lanes/Db/Counts.lean` | 10 | 9 | 2 | 7 | 0 | 0 | 0 |
| `Lanes/Db/Ddl.lean` | 1 | 1 | 0 | 0 | 0 | 0 | 1 |
| `Lanes/Db/Footprint.lean` | 2 | 2 | 0 | 0 | 0 | 2 | 0 |
| `Lanes/Db/Live.lean` | 33 | 9 | 7 | 0 | 1 | 1 | 0 |
| `Lanes/Db/Memory.lean` | 3 | 3 | 2 | 0 | 0 | 0 | 1 |
| `Lanes/Db/Migration.lean` | 11 | 9 | 0 | 5 (4 alone) | 0 | 0 | 4 (5 alone) |
| `Lanes/Db/Once.lean` | 3 | 3 | 0 | 0 | 0 | 3 | 0 |
| `Lanes/Db/Retry.lean` | 2 | 2 | 2 | 0 | 0 | 0 | 0 |
| `Lanes/Db/TableMap.lean` | 2 | 2 | 2 | 0 | 0 | 0 | 0 |
| `Lanes/Db/TableRefSql.lean` | 2 | 2 | 2 | 0 | 0 | 0 | 0 |
| `Lanes/Db/Version.lean` | 1 | 1 | 1 | 0 | 0 | 0 | 0 |
| `Lanes/Services/Postgres/Conn.lean` | 46 | 9 | 5 | 4 | 0 | 0 | 0 |
| `Lanes/Services/Postgres/Live.lean` | 11 | 9 | 4 | 3 | 0 | 0 | 2 (0 beside PostgreSQL) |
| `Lanes/Services/Postgres/Message.lean` | 12 | 9 | 6 | 0 | 0 | 3 | 0 |
| `Lanes/Services/Postgres/Settings.lean` | 2 | 2 | 0 | 2 | 0 | 0 | 0 |
| `Lanes/Services/S3/Basic.lean` | 1 | 1 | 0 | 1 | 0 | 0 | 0 |
| `Lanes/Services/S3/Multipart.lean` | 8 | 8 | 7 | 1 | 0 | 0 | 0 |
| `Lanes/Services/S3/MultipartModel.lean` | 9 | 9 | 1 | 8 | 0 | 0 | 0 |
| `Lanes/Services/S3/Post.lean` | 2 | 2 | 2 | 0 | 0 | 0 | 0 |
| `Lanes/Services/S3/Refresh.lean` | 10 | 9 | 9 | 0 | 0 | 0 | 0 |
| `Lanes/Web/Http/Conn.lean` | 66 | 9 | 4 | 4 | 1 | 0 | 0 |
| `Lanes/Web/Http/Router.lean` | 38 | 8 | 2 | 4 | 0 | 1 | 1 |

- Least covered here: `Lanes/Web/Http/Conn.lean` (9 of 66), `Lanes/Services/Postgres/Conn.lean`
  (9 of 46), `Lanes/Web/Http/Router.lean` (8 of 38) and `Lanes/Db/Live.lean` (9 of 33).
- Every `Lanes/Db/Once.lean` and `Lanes/Db/Footprint.lean` mutant is invalid: the files have
  generated mutants but none that is a mutant.

Every generated mutant run, with the script's verdict:

| Place | Mutation | Verdict of the script | By what |
| --- | --- | --- | --- |
| `Lanes/Db/Basic.lean:175` | ≤ becomes < | killed by a test | typed store: a name of 1 to 63 bytes, and a key of 1 column to every column |
| `Lanes/Db/Basic.lean:211` | ≤ becomes < | killed by a test | typed store: Table.admits bounds row wire bytes (text and hex-encoded bytes) at Table.r… |
| `Lanes/Db/Basic.lean:212` | ≤ becomes < | killed by a test | typed store: Table.admits bounds primary key, composite key, and secondary index bytes … |
| `Lanes/Db/Basic.lean:213` | ≤ becomes < | killed by a test | typed store: Table.admits bounds primary key, composite key, and secondary index bytes … |
| `Lanes/Db/Basic.lean:230` | < becomes ≤ | SURVIVED | every test passed |
| `Lanes/Db/Basic.lean:237` | ≤ becomes < | proved | Lanes/Db/TableRefSql.lean:932 does not build |
| `Lanes/Db/Basic.lean:237` | < becomes ≤ | killed by a test | typed store: a name of 1 to 63 bytes, and a key of 1 column to every column |
| `Lanes/Db/Basic.lean:238` | ≤ becomes < | SURVIVED | every test passed |
| `Lanes/Db/Basic.lean:239` | < becomes ≤ | SURVIVED | every test passed |
| `Lanes/Db/Counts.lean:57` | the update is dropped | killed by a test | typed store counts: a call, its attempts, their conflicts and its outcome are counted u… |
| `Lanes/Db/Counts.lean:65` | the update is dropped | killed by a test | typed store counts: a call, its attempts, their conflicts and its outcome are counted u… |
| `Lanes/Db/Counts.lean:66` | the update is dropped | killed by a test | typed store counts: each way a call ends is an outcome of its own, and 3 more |
| `Lanes/Db/Counts.lean:67` | the update is dropped | killed by a test | typed store counts: a call, its attempts, their conflicts and its outcome are counted u… |
| `Lanes/Db/Counts.lean:68` | the update is dropped | killed by a test | typed store counts: each way a call ends is an outcome of its own, and 2 more |
| `Lanes/Db/Counts.lean:69` | the update is dropped | killed by a test | typed store counts: each way a call ends is an outcome of its own, and 1 more |
| `Lanes/Db/Counts.lean:70` | the update is dropped | killed by a test | typed store counts: each way a call ends is an outcome of its own, and 1 more |
| `Lanes/Db/Counts.lean:108` | < becomes ≤ | proved | Lanes/Db/Counts.lean:166 does not build |
| `Lanes/Db/Counts.lean:124` | the update is dropped | proved | Lanes/Db/Counts.lean:153 does not build |
| `Lanes/Db/Ddl.lean:20` | < becomes ≤ | SURVIVED | every test passed |
| `Lanes/Db/Footprint.lean:161` | the insert is dropped | invalid | its own declaration does not build |
| `Lanes/Db/Footprint.lean:185` | the insert is dropped | invalid | its own declaration does not build |
| `Lanes/Db/Live.lean:105` | ≤ becomes < | proved | Lanes/Db/LiveSound.lean:113 does not build |
| `Lanes/Db/Live.lean:106` | the update is dropped | proved | Lanes/Db/LiveSound.lean:988 does not build |
| `Lanes/Db/Live.lean:113` | the update is dropped | proved | Lanes/Db/LiveSound.lean:1022 does not build |
| `Lanes/Db/Live.lean:114` | ≤ becomes < | proved | Lanes/Db/LiveSound.lean:93 does not build |
| `Lanes/Db/Live.lean:122` | the update is dropped | killed: another definition does not build | Lanes/Db/Live.lean:161, a def, does not build |
| `Lanes/Db/Live.lean:288` | the update is dropped | proved | Lanes/Db/LiveSound.lean:990 does not build |
| `Lanes/Db/Live.lean:298` | the insert is dropped | invalid | its own declaration does not build |
| `Lanes/Db/Live.lean:300` | the update is dropped | proved | Lanes/Db/LiveSound.lean:1022 does not build |
| `Lanes/Db/Live.lean:304` | ≤ becomes < | proved | Lanes/Db/LiveSound.lean:1121 does not build |
| `Lanes/Db/Memory.lean:73` | ≤ becomes < | SURVIVED | every test passed |
| `Lanes/Db/Memory.lean:74` | the update is dropped | proved | Lanes/Db/MigrationSound.lean:285 does not build |
| `Lanes/Db/Memory.lean:135` | ≤ becomes < | proved | Lanes/Db/MemorySound.lean:85 does not build |
| `Lanes/Db/Migration.lean:66` | the update is dropped | killed by a test | websocket live: publishOthers skips its sender, and a close removes the socket from the… |
| `Lanes/Db/Migration.lean:69` | the update is dropped | SURVIVED | every test passed |
| `Lanes/Db/Migration.lean:70` | < becomes ≤ | killed by a test | sqlite migration ops: compiled MigrationOp sequence executes cleanly and matches applyS… |
| `Lanes/Db/Migration.lean:71` | the update is dropped | killed by a test | sqlite migration ops: compiled MigrationOp sequence executes cleanly and matches applyS… |
| `Lanes/Db/Migration.lean:86` | the update is dropped | SURVIVED | every test passed |
| `Lanes/Db/Migration.lean:88` | the update is dropped | SURVIVED | every test passed |
| `Lanes/Db/Migration.lean:90` | the update is dropped | killed by a test | Migration consolidation: MigrationOp single source of truth for Postgres/SQLite SQL & s… |
| `Lanes/Db/Migration.lean:96` | the update is dropped | killed by a test | Migration consolidation: MigrationOp single source of truth for Postgres/SQLite SQL & s… |
| `Lanes/Db/Migration.lean:101` | the update is dropped | SURVIVED | every test passed |
| `Lanes/Db/Once.lean:92` | the update is dropped | invalid | its own declaration does not build |
| `Lanes/Db/Once.lean:95` | the update is dropped | invalid | its own declaration does not build |
| `Lanes/Db/Once.lean:150` | the update is dropped | invalid | its own declaration does not build |
| `Lanes/Db/Retry.lean:116` | < becomes ≤ | proved | Lanes/Db/CallFlow.lean:100 does not build |
| `Lanes/Db/Retry.lean:117` | < becomes ≤ | proved | Lanes/Db/CallFlow.lean:100 does not build |
| `Lanes/Db/TableMap.lean:214` | < becomes ≤ | proved | Lanes/Db/TableRefSql.lean:1385 does not build |
| `Lanes/Db/TableMap.lean:221` | < becomes ≤ | proved | Lanes/Db/TableRefSql.lean:1404 does not build |
| `Lanes/Db/TableRefSql.lean:418` | < becomes ≤ | proved | Lanes/Db/TableRefSql.lean:427 does not build |
| `Lanes/Db/TableRefSql.lean:442` | < becomes ≤ | proved | Lanes/Db/TableRefSql.lean:451 does not build |
| `Lanes/Db/Version.lean:34` | ≤ becomes < | proved | Lanes/Db/VersionSound.lean:24 does not build |
| `Lanes/Services/Postgres/Conn.lean:303` | ≤ becomes < | killed by a test | postgres: a message of message_max bytes is sent, and bytes up to message_max and one m… |
| `Lanes/Services/Postgres/Conn.lean:303` | < becomes ≤ | proved | Lanes/Services/Postgres/ConnSound.lean:593 does not build |
| `Lanes/Services/Postgres/Conn.lean:428` | < becomes ≤ | proved | Lanes/Services/Postgres/ConnSound.lean:777 does not build |
| `Lanes/Services/Postgres/Conn.lean:444` | < becomes ≤ | proved | Lanes/Services/Postgres/ConnSound.lean:729 does not build |
| `Lanes/Services/Postgres/Conn.lean:455` | the update is dropped | proved | Lanes/Services/Postgres/ConnSound.lean:109 does not build |
| `Lanes/Services/Postgres/Conn.lean:541` | the update is dropped | proved | Lanes/Services/Postgres/ConnSound.lean:124 does not build |
| `Lanes/Services/Postgres/Conn.lean:546` | ≤ becomes < | killed by a test | postgres: SCRAM's nonce is printable ASCII from ! to ~ but the comma (RFC 5802 §7) |
| `Lanes/Services/Postgres/Conn.lean:570` | the update is dropped | killed by a test | postgres: with requireScram off, trust and an allowed MD5 open as before, and 11 more |
| `Lanes/Services/Postgres/Conn.lean:576` | the update is dropped | killed by a test | postgres: once a password is sent, the server asking again closes the connection: the p… |
| `Lanes/Services/Postgres/Live.lean:44` | ≤ becomes < | proved | Lanes/Services/Postgres/Live.lean:51 does not build |
| `Lanes/Services/Postgres/Live.lean:45` | ≤ becomes < | proved | Lanes/Services/Postgres/Live.lean:53 does not build |
| `Lanes/Services/Postgres/Live.lean:93` | < becomes ≤ | SURVIVED | every test passed |
| `Lanes/Services/Postgres/Live.lean:111` | ≤ becomes < | proved | Lanes/Services/Postgres/LiveSound.lean:373 does not build |
| `Lanes/Services/Postgres/Live.lean:117` | ≤ becomes < | proved | Lanes/Services/Postgres/LiveSound.lean:406 does not build |
| `Lanes/Services/Postgres/Live.lean:170` | < becomes ≤ | SURVIVED | every test passed |
| `Lanes/Services/Postgres/Live.lean:175` | ≤ becomes < | killed by a test | postgres live: a read within half of keep_ms hears its rows' changes at its snapshot, a… |
| `Lanes/Services/Postgres/Live.lean:182` | ≤ becomes < | killed by a test | postgres live: a read within half of keep_ms hears its rows' changes at its snapshot, a… |
| `Lanes/Services/Postgres/Live.lean:183` | < becomes ≤ | killed by a test | postgres live: a read within half of keep_ms hears its rows' changes at its snapshot, a… |
| `Lanes/Services/Postgres/Message.lean:118` | the push or erase is dropped | invalid | its own declaration does not build |
| `Lanes/Services/Postgres/Message.lean:121` | the push or erase is dropped | invalid | its own declaration does not build |
| `Lanes/Services/Postgres/Message.lean:122` | the push or erase is dropped | invalid | its own declaration does not build |
| `Lanes/Services/Postgres/Message.lean:125` | the push or erase is dropped | proved | Lanes/Services/Postgres/MessageSound.lean:39 does not build |
| `Lanes/Services/Postgres/Message.lean:140` | the push or erase is dropped | proved | Lanes/Services/Postgres/MessageSound.lean:70 does not build |
| `Lanes/Services/Postgres/Message.lean:495` | the push or erase is dropped | proved | Lanes/Services/Postgres/MessageSound.lean:90 does not build |
| `Lanes/Services/Postgres/Message.lean:496` | the push or erase is dropped | proved | Lanes/Services/Postgres/MessageSound.lean:92 does not build |
| `Lanes/Services/Postgres/Message.lean:527` | the push or erase is dropped | proved | Lanes/Services/Postgres/MessageSound.lean:109 does not build |
| `Lanes/Services/Postgres/Message.lean:534` | the push or erase is dropped | proved | Lanes/Services/Postgres/MessageSound.lean:117 does not build |
| `Lanes/Services/Postgres/Settings.lean:181` | < becomes ≤ | killed by a test | postgres settings: a password file is read as libpq reads it: escapes, *, comments, the… |
| `Lanes/Services/Postgres/Settings.lean:356` | < becomes ≤ | killed by a test | postgres settings: what the client cannot do is refused: prefer, allow, a socket, a bad… |
| `Lanes/Services/S3/Basic.lean:216` | the update is dropped | killed by a test | s3 call: virtual-hosted, over https, the range and the payload signed, and 28 more |
| `Lanes/Services/S3/Multipart.lean:230` | the update is dropped | proved | Lanes/Services/S3/Multipart.lean:425 does not build |
| `Lanes/Services/S3/Multipart.lean:230` | < becomes ≤ | proved | Lanes/Services/S3/Multipart.lean:550 does not build |
| `Lanes/Services/S3/Multipart.lean:231` | the update is dropped | proved | Lanes/Services/S3/Multipart.lean:425 does not build |
| `Lanes/Services/S3/Multipart.lean:233` | the update is dropped | proved | Lanes/Services/S3/Multipart.lean:419 does not build |
| `Lanes/Services/S3/Multipart.lean:238` | ≤ becomes < | killed by a test | multipart: a 500, a 429, an error in a 200, a credential expired or an operation aborte… |
| `Lanes/Services/S3/Multipart.lean:245` | < becomes ≤ | proved | Lanes/Services/S3/Multipart.lean:550 does not build |
| `Lanes/Services/S3/Multipart.lean:277` | ≤ becomes < | proved | Lanes/Services/S3/Multipart.lean:403 does not build |
| `Lanes/Services/S3/Multipart.lean:277` | < becomes ≤ | proved | Lanes/Services/S3/Multipart.lean:403 does not build |
| `Lanes/Services/S3/MultipartModel.lean:111` | < becomes ≤ | killed by a test | multipart model: a Complete answered for a part never sent, or out of order, is not all… |
| `Lanes/Services/S3/MultipartModel.lean:134` | < becomes ≤ | killed by a test | multipart model: gone only after another call's Complete or abort, and a read of nothin… |
| `Lanes/Services/S3/MultipartModel.lean:140` | the update is dropped | killed by a test | multipart model: parts out of order, completed in order, read back in order, and 11 more |
| `Lanes/Services/S3/MultipartModel.lean:142` | the update is dropped | killed by a test | multipart model: parts out of order, completed in order, read back in order, and 9 more |
| `Lanes/Services/S3/MultipartModel.lean:144` | the update is dropped | killed by a test | multipart model: parts out of order, completed in order, read back in order, and 9 more |
| `Lanes/Services/S3/MultipartModel.lean:145` | the update is dropped | killed by a test | multipart model: gone only after another call's Complete or abort, and a read of nothin… |
| `Lanes/Services/S3/MultipartModel.lean:149` | the update is dropped | killed by a test | multipart model: a call answered is no longer open |
| `Lanes/Services/S3/MultipartModel.lean:154` | ≤ becomes < | killed by a test | multipart model: parts out of order, completed in order, read back in order, and 8 more |
| `Lanes/Services/S3/MultipartModel.lean:174` | the push or erase is dropped | proved | Lanes/Services/S3/MultipartModel.lean:439 does not build |
| `Lanes/Services/S3/Post.lean:115` | ≤ becomes < | proved | Lanes/Services/S3/PostSound.lean:199 does not build |
| `Lanes/Services/S3/Post.lean:135` | < becomes ≤ | proved | Lanes/Services/S3/PostSound.lean:179 does not build |
| `Lanes/Services/S3/Refresh.lean:99` | the update is dropped | proved | Lanes/Services/S3/Refresh.lean:253 does not build |
| `Lanes/Services/S3/Refresh.lean:109` | < becomes ≤ | proved | Lanes/Services/S3/Refresh.lean:312 does not build |
| `Lanes/Services/S3/Refresh.lean:110` | the update is dropped | proved | Lanes/Services/S3/Refresh.lean:210 does not build |
| `Lanes/Services/S3/Refresh.lean:110` | < becomes ≤ | proved | Lanes/Services/S3/Refresh.lean:312 does not build |
| `Lanes/Services/S3/Refresh.lean:111` | the update is dropped | proved | Lanes/Services/S3/Refresh.lean:211 does not build |
| `Lanes/Services/S3/Refresh.lean:118` | ≤ becomes < | proved | Lanes/Services/S3/Refresh.lean:300 does not build |
| `Lanes/Services/S3/Refresh.lean:119` | the update is dropped | proved | Lanes/Services/S3/Refresh.lean:334 does not build |
| `Lanes/Services/S3/Refresh.lean:122` | ≤ becomes < | proved | Lanes/Services/S3/Refresh.lean:291 does not build |
| `Lanes/Services/S3/Refresh.lean:135` | < becomes ≤ | proved | Lanes/Services/S3/Refresh.lean:147 does not build |
| `Lanes/Web/Http/Conn.lean:282` | the update is dropped | proved | Lanes/Web/Http/ConnSound.lean:2213 does not build |
| `Lanes/Web/Http/Conn.lean:301` | the update is dropped | killed by a test | http conn: a stream that opens after the server stops ends at once, of events with its … |
| `Lanes/Web/Http/Conn.lean:335` | < becomes ≤ | proved | Lanes/Web/Http/ConnSound.lean:1118 does not build |
| `Lanes/Web/Http/Conn.lean:347` | the update is dropped | killed by a test | http conn: a request cut short at its deadline is noted as a 408; an idle close is not,… |
| `Lanes/Web/Http/Conn.lean:350` | ≤ becomes < | killed by a test | http conn: an idle connection is closed at its deadline, with nothing written |
| `Lanes/Web/Http/Conn.lean:641` | the update is dropped | killed: another definition does not build | Lanes/Web/Http/Conn.lean:655, a def, does not build |
| `Lanes/Web/Http/Conn.lean:642` | the update is dropped | killed by a test | live serve: the stream opens, and a write to what a route read is told as its index, an… |
| `Lanes/Web/Http/Conn.lean:643` | the update is dropped | proved | Lanes/Web/Http/ConnSound.lean:1831 does not build |
| `Lanes/Web/Http/Conn.lean:647` | ≤ becomes < | proved | Lanes/Web/Http/ConnSound.lean:1831 does not build |
| `Lanes/Web/Http/Router.lean:325` | ≤ becomes < | proved | Lanes/Web/Http/RouterSound.lean:94 does not build |
| `Lanes/Web/Http/Router.lean:336` | ≤ becomes < | proved | Lanes/Web/Http/RouterSound.lean:132 does not build |
| `Lanes/Web/Http/Router.lean:583` | the update is dropped | invalid | its own declaration does not build |
| `Lanes/Web/Http/Router.lean:696` | ≤ becomes < | killed by a test | router: encrypted flash cookie round-trips, clears only on 2xx HTML without new flash, … |
| `Lanes/Web/Http/Router.lean:1264` | the update is dropped | killed by a test | router: valid cookie + CSRF commits to DB, sets flash cookie, and Response.view negotia… |
| `Lanes/Web/Http/Router.lean:1275` | the update is dropped | SURVIVED | every test passed |
| `Lanes/Web/Http/Router.lean:1304` | the update is dropped | killed by a test | effect router: unified RouteEff, mounted SubRouters, checkDb revocation, AuthZ, CORS, R… |
| `Lanes/Web/Http/Router.lean:1304` | the insert is dropped | killed by a test | effect router: unified RouteEff, mounted SubRouters, checkDb revocation, AuthZ, CORS, R… |


## 8. Reach reports

Every example was built before these were run. Each command is
`lake exe lanesReach --library --public-roots --only Lanes/<dir>/`; each exits 0 (the report is
advisory) and reads its roots as "28942 roots (the server and what an importer can name)".

| Directory | Wall time | Public, called by nothing | In a gated statement, not reached | Unused |
| --- | --- | --- | --- | --- |
| `Lanes/Lib/` | 11.3 s | 85 | 0 | 2 |
| `Lanes/Data/` | 15.3 s | 6 | 0 | 0 |
| `Lanes/Db/` | 15.8 s | 89 | 0 | 2 |
| `Lanes/Web/` | 15.3 s | 191 | 0 | 0 |
| `Lanes/Runtime/` | 14.2 s | 8 | 0 | 0 |
| `Lanes/Services/` | 13.8 s | 88 | 0 | 1 |
| all six | | 467 | 0 | 5 |

- **No name is in a gated statement and unreached under public roots**, in any of the six: no
  `[proved, not reached]` line is printed, so there are no names to list.
- The six in `Lanes/Data/`: `Lanes.Enum.values`, `Lanes.brief`, `Lanes.lanesDataInductive`,
  `Lanes.lanesDataSchema`, `Lanes.lanesDataStructure`, `Lean.Parser.Category.lanesDataIndex`. The
  last four are syntax, which nothing calls by name.
- For comparison, the report with the server and the examples for roots, `lake exe lanesReach
  --library --unused` (13.0 s, exit 0): **289** executable definitions in gated statements are
  not reached from 535 roots (`Lanes/Web/` 103, `Lanes/Lib/` 77, `Lanes/Services/` 70,
  `Lanes/Db/` 39) and 1,135 definitions are unused (`Lanes/Services/` 410, `Lanes/Web/` 380,
  `Lanes/Lib/` 202, `Lanes/Db/` 126, `Lanes/Runtime/` 10, `Lanes/Data/` 7). The earlier report had
  294 and 1,158 at `5a5450d`.

## 9. Stale references

Method, three passes:

1. `grep -rnE` for each of the fourteen names the task gave, case-sensitive and then
   case-insensitive, over `*.md`, `*.lean`, `*.py`, `*.txt`, `*.yml`.
2. Every declaration name in the tree at `dac16a1` (the parent of #859) that is no longer declared
   at `d5193e7`, searched for in the same files.
3. Every backticked dotted name in every tracked `*.md` (1,248 distinct), looked up in an
   environment that imports every module of `Lanes/` plus `LanesTests.Axioms` and
   `LanesTests.Main`. A name passes when it is a contiguous part of a constant's full name, so
   `Stage.next` would pass for `Lanes.Sqlite.Stage.next`. Names of the examples' own namespaces
   were set aside.

### The fourteen named names

None is left as a reference to the removed declaration. `runMemo`, `Runner.exec`,
`serveEffect`, `TxnME`, `TypedRunner`, `standaloneRef`, `Offload.overdue`, `Count.stopping`,
`Url.resolveExamples` and `payloadHashHex` have no hit at all.

| Name | Hits | Stale? |
| --- | --- | --- |
| `finishM` | `Lanes/Db/Lease.lean:64` and its theorems, `docs/CLAIMS.md:344` | No: `Lease.finishM` is live code. Nothing names a `finishM` of `Jobs.Queue` (the queue has `finishWithM`) |
| `QueryME`, `TypedStoreE` | `LanesReach/Main.lean:291`–`302` | No: the text of the `twins` check's own fixture |
| `EffectRouter` | no hit as a type. Test names keep the word: `LanesTests/CoresLive.lean:778` (`def effectRouterLive`), `:944`, `:952`, `:957`, `:1039`, `:1078`; `LanesTests/PostgresLiveStore.lean:513`, `:519` (labels `"effectRouter: …"`, `"postgres effectRouter: …"`) | Stale wording: no `EffectRouter` exists |
| `IdMemo` | `LanesTests/Sqlite/Store.lean:524` (`def dbmIdMemo`), `:557` (`idmemo_lazy.db`), `:596` | Stale wording: a test named after the removed `IdMemo` |

### Names in documents and comments that name nothing

Each of these does not resolve in the built library. "Now" is the nearest declaration found.

| Name as written | Where | Now |
| --- | --- | --- |
| `Http.Cores.serveDispatch`, `Cores.serveDispatch` | `TRUSTED.md:249`, `TRUSTED.md:325`, `TRUSTED.md:874`, `docs/CLAIMS.md:69`, `docs/ARCHITECTURE.md:46`, `bench/README.md:26` | `Lanes.Http.serveDispatch` (`Lanes/Web/IO/Cores.lean:62`) |
| `Cores.unpulled`, `Cores.untaken` | `TRUSTED.md:266` | private `Lanes.Http.Cores.Core.unpulled`, `.untaken` (`Lanes/Web/IO/Cores/Loop.lean:365`, `:368`) |
| `Cores.EffectDriver.liveQuery`, `EffectDriver.liveQuery` | `docs/LIVE.md:49`, `TRUSTED.md:359` | `Lanes.Http.Cores.EffectDriver` has no `liveQuery`; the only one is `Lanes.Http.Effect.RouteEff.liveQuery` |
| `Engine.Wire` | `README.md:196`, `TRUSTED.md:637`, `TRUSTED.md:648`, `docs/ARCHITECTURE.md:58`, `bench/README.md:583` | no `Engine` namespace; the only constant named `Wire` is `LanesTests.Oracle.Service.Wire` |
| `Engine.Budget` | `TRUSTED.md:650`, `docs/DEPLOY.md:210` | `Lanes.Postgres.Budget` |
| `Engine.startBgListener` | `TRUSTED.md:616` | `Lanes.Postgres.startBgListener` |
| `BgListener` | `Lanes/Services/Postgres/EngineState.lean:394` (docstring) | `BgListenerOf` |
| `Driver.backend` | `TRUSTED.md:637`, `Lanes/Services/Postgres/README.md:15` | no `backend` in `Lanes/` (only `LanesTests.CoresLive.backend`) |
| `Db.Answers` | `TRUSTED.md:877` | no declaration named `Answers` |
| `DbM.Store.State` | `docs/ARCHITECTURE.md:143` | no `State` in `Lanes/Db/DbMModel.lean` |
| `Database.Core`, `Database.prepare` | `TRUSTED.md:713`, `TRUSTED.md:683` | no such constants (`Lanes.Postgres.Typed.prepare`, `Lanes.Http.Cores.Core` exist) |
| `Session.attempt` | `TRUSTED.md:167`, `TRUSTED.md:188` | no `Sqlite.Session.attempt` (only `LanesTests.Sqlite.Sql.attempt`) |
| `Stage.begin`, `Stage.next`, `Sqlite.Stage.next_committed` | `TRUSTED.md:153`, `oracles/README.md:327` | `Lanes.Sqlite.DbMStage.begin`, `.next`, `.next_committed` |
| `Sql.start`, `Sql.reply` | `oracles/README.md:192` | no such constants |
| `Txn.run`, `State.run` | `oracles/README.md:204`, `oracles/README.md:227`, `oracles/README.md:255` | no such constants |
| `Op.apply` | `oracles/README.md:330`, `Lanes/Services/Sqlite/README.md:5` | `SqlOp.apply` (`Lanes/Db/Query.lean:388`) |
| `Postgres.Typed.serve` | `bench/README.md:492` | no such constant |
| `SignIn.routes` | `TRUSTED.md:445` | no such constant (`Lanes.OAuth.SignIn.start` exists) |
| `SigV4.Secret` | `TRUSTED.md:786` | `Lanes.Secret` |
| `Crypto.randomBytes` | `docs/CLAIMS.md:147` | `Lanes.Random.randomBytes` |
| `EffectOptions.live.keys` | `docs/DEPLOY.md:74`, `docs/LIVE.md:53`, `docs/LIVE.md:83` | `Lanes.Http.EffectOptions.live` exists; `.keys` under it did not resolve |
| `Router.Loopback` | `examples/counter/AGENTS.md:40` | `Lanes.Http.Effect.Loopback` |
| `Lanes.Postgres.Conn.encodeMessages` | `scripts/visibility/services-candidates.txt:85` | gone (the other 2,889 names of `scripts/visibility/*-candidates.txt` resolve) |

- Some of these may be shorthand the authors intend (`Stage.next` for `DbMStage.next`). They are
  listed because the name as written is not a declaration.
- Not checked: names of the examples' own namespaces (`Shop.`, `Chat.`, `Counter.`, `Rookery.`)
  beyond a text search for a declaration with the same last part, which each has.

### A module the documents tell applications to import does not exist

`import Lanes.Services.Sqlite` fails: `object file '.lake/build/lib/lean/Lanes/Services/Sqlite.olean'
of module Lanes.Services.Sqlite does not exist`. There is no `Lanes/Services/Sqlite.lean`;
`lakefile.lean:234` names it as a root, and the library builds through its `globs`. Every
import in the tree is of a submodule (`Lanes.Services.Sqlite.IO.Database`, `.Store`, …).

- `AGENTS.md:188` lists it among the production service umbrellas.
- `docs/DEPLOY.md:179`, `docs/APP_LAYOUT.md:127`, `docs/APP_LAYOUT.md:131`, `docs/CLAIMS.md:136`
  and `docs/CLAIMS.md:315` tell an application to import it.
- The file is not in the 273 commits of history this checkout holds, so this is older than the
  cleanup.
