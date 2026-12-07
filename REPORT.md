# Verification run 2 on `main` after PRs #859–#891

VERDICT-PLACEHOLDER

Commit verified: `d5193e7` (merge of #891), the head of `main` when the run began. No library,
test or workflow file was changed; this branch adds only this file. Raw logs were kept in the
session's scratch directory and are quoted where they matter.

Machine: 4 cores, 15 GB, Linux, Lean `v4.37.0-rc1` (Lake 5.0.0), PostgreSQL 16.15, Redis 7.0.15,
Go 1.24.7, Python 3.13.18. No Docker daemon.

## Summary

SUMMARY-PLACEHOLDER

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

ITEM7-PLACEHOLDER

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
