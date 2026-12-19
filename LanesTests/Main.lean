/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesTests.Live
import LanesTests.Contention
import LanesTests.Sqlite.Binding
import LanesTests.Sqlite.Sql
import LanesTests.Sqlite.Store
import LanesTests.Oracle.Service.Sqlite
import LanesTests.Json
import LanesTests.Html
import LanesTests.Router
import LanesTests.Caching
import LanesTests.GatePending
import LanesTests.Web
import LanesTests.Csrf
import LanesTests.WebSocket
import LanesTests.Clock
import LanesTests.HttpClient
import LanesTests.Tls
import LanesTests.TlsServer
import LanesTests.Signature
import LanesTests.OAuth
import LanesTests.ReadRequest
import LanesTests.Derive
import LanesTests.HttpConn
import LanesTests.Accept
import LanesTests.Offload
import LanesTests.Runner
import LanesTests.LiveWatch
import LanesTests.LiveClients
import LanesTests.LiveRestart
import LanesTests.LiveStore
import LanesTests.LiveServe
import LanesTests.PostgresLiveStore
import LanesTests.PostgresAttempt
import LanesTests.Footprint
import LanesTests.Channel
import LanesTests.Dial
import LanesTests.Streaming
import LanesTests.Crypto
import LanesTests.Aead
import LanesTests.Hkdf
import LanesTests.Wycheproof
import LanesTests.Environment
import LanesTests.Signal
import LanesTests.Auth
import LanesTests.Lint
import LanesTests.Dev
import LanesTests.New
import LanesTests.CoresLive
import LanesTests.CoresStream
import LanesTests.CoresTls
import LanesTests.CoresOffload
import LanesTests.PostgresCores
import LanesTests.Find
import LanesTests.Oracle.All
import LanesTests.Redis.Client
import LanesTests.Redis.Model
import LanesTests.Oracle.Service.All
import LanesTests.Worker
import LanesTests.Outside
import LanesTests.WallClock
import LanesTests.Ops
import LanesTests.Log
import LanesTests.FormData
import LanesTests.Postgres
import LanesTests.PostgresConn
import LanesTests.PostgresPool
import LanesTests.Deadline
import LanesTests.PostgresSettings
import LanesTests.PostgresLive
import LanesTests.Migration
import LanesTests.PostgresMigrations
import LanesTests.PostgresStore
import LanesTests.Memory
import LanesTests.MemoryStore
import LanesTests.Db
import LanesTests.DbM
import LanesTests.PostgresTls
import LanesTests.SigV4
import LanesTests.S3
import LanesTests.Multipart
import LanesTests.S3Upload
import LanesTests.Testing
import LanesTests.AppRun
import LanesTests.S3Refresh
import LanesTests.S3Imds
import LanesTests.Oidc.Google
import LanesTests.Oidc.GitHub
import LanesTests.TypedDb
import LanesTests.DbCheck
import LanesTests.Service
import LanesTests.ServiceMem
import LanesTests.RpcFake
import LanesTests.MemLive
import LanesTests.Lease
import LanesTests.Lasso
import LanesTests.Dst
import LanesTests.Adversarial
import LanesTests.StoreParity
import LanesTests.TimerQueue
import LanesTests.Sim.Serve
import LanesTests.Mail
import LanesTests.Sim.Postgres
import LanesTests.Time

/-!
The test driver behind `lake test`: the pure tests and the live runtime tests (`AGENTS.md`,
"Build & Checks", says how long they take). `lanesTest fast` runs all but the live tier, as
`lanesTest pure` and `lanesTest impure` do between them, and `lanesTest live` only the live
tier, the one worth repeating. `--json` prints the results as JSON (`lake test -- --json`). The larger
model checks are a separate binary, `lanesCheck`, because their results are computed when the
program starts.
-/

/-- Print the failures of `results`, unless the output is JSON: those of the pure tests before the
live ones start, and those of each live group as it ends. -/
def failures (json : Bool) (results : List (String × Bool)) : IO Unit := do
  if json then return
  for line in (Lanes.Testing.Result.tests results).filterMap (Lanes.Testing.line ·) do
    IO.println line
  (← IO.getStdout).flush

/-- `shown` results at the start have had their failures printed already. With `--json` in
`args`, every result is printed as JSON (`Testing.report`). -/
def report (args : List String) (results : List (String × Bool)) (shown : Nat := 0) :
    IO UInt32 := do
  let code ← Lanes.Testing.report args (Lanes.Testing.Result.tests results)
    (if Lanes.Testing.wantsJson args then 0 else shown) (passes := false)
  IO.Process.exit code.toUInt8

/-- The live tier, each group's failures printed as it ends: no thread of a group that hangs can be
stopped, so the run may hang or be killed after it, and what failed before is printed already. -/
def live (json : Bool) : IO (List (String × Bool)) := do
  let shown := fun (results : List (String × Bool)) => do failures json results; return results
  let safely := fun (name : String) (tests : Std.Async.Async (List (String × Bool))) => do
    shown (← LanesTests.Live.safely name tests)
  let group (name : String) (tests : IO (List (String × Bool))) := safely name (liftM tests)
  return (← group "web" LanesTests.Web.tests)
    ++ (← safely "clock" LanesTests.Clock.live)
    ++ (← safely "http client" LanesTests.HttpClient.live) ++ (← safely "tls" LanesTests.Tls.live)
    ++ (← safely "tls server" LanesTests.TlsServer.live)
    ++ (← safely "signature" (liftM LanesTests.Signature.live))
    ++ (← safely "oauth" LanesTests.OAuth.live)
    ++ (← safely "jobs worker" LanesTests.Worker.live)
    ++ (← safely "ops" LanesTests.Ops.live) ++ (← shown (← LanesTests.Crypto.live))
    ++ (← safely "environment" LanesTests.Environment.live)
    ++ (← safely "signal" LanesTests.Signal.live)
    ++ (← safely "log" LanesTests.Log.live)
    ++ (← safely "postgres testing" LanesTests.PostgresSettings.testingLive)
    ++ (← safely "postgres" LanesTests.PostgresLive.live)
    ++ (← safely "redis" LanesTests.Redis.Client.live)
    ++ (← safely "postgres tls" LanesTests.PostgresTls.live)
    ++ (← safely "postgres pool" LanesTests.PostgresPool.live)
    ++ (← safely "postgres store" LanesTests.PostgresStore.live)
    ++ (← safely "postgres migrations" LanesTests.PostgresMigrations.live)
    ++ (← safely "s3" LanesTests.S3.live) ++ (← safely "s3 uploads" LanesTests.S3Upload.live)
    ++ (← safely "test kit" LanesTests.Testing.live)
    ++ (← safely "app" LanesTests.AppRun.live) ++ (← safely "app on postgres" LanesTests.AppRun.onPostgres)
    ++ (← safely "memory store" LanesTests.MemoryStore.live) ++ (← safely "live store" LanesTests.LiveStore.live)
    ++ (← safely "live serve" LanesTests.LiveServe.live)
    ++ (← safely "postgres live store" LanesTests.PostgresLiveStore.live)
    ++ (← safely "postgres live reader" LanesTests.PostgresLiveStore.reader_live)
    ++ (← safely "postgres live prune" LanesTests.PostgresLiveStore.prune_live)
    ++ (← safely "postgres live serve" LanesTests.PostgresLiveStore.serve)
    ++ (← safely "sqlite" LanesTests.Sqlite.Binding.live) ++ (← safely "sqlite sql" LanesTests.Sqlite.Sql.live)
    ++ (← safely "sqlite store" LanesTests.Sqlite.Store.live)
    ++ (← safely "sqlite oracle" LanesTests.Oracle.Service.SqliteStore.live)
    ++ (← safely "cores" LanesTests.CoresLive.live) ++ (← safely "cores stream" LanesTests.CoresStream.live) ++ (← safely "cores tls" LanesTests.CoresTls.live)
    ++ (← safely "websocket" LanesTests.WebSocket.live)
    ++ (← safely "cores offload" LanesTests.CoresOffload.live) ++ (← safely "memory" LanesTests.MemLive.live) ++ (← safely "runner" LanesTests.Runner.live)
    ++ (← safely "postgres on a loop" LanesTests.PostgresCores.live)
    ++ (← safely "postgres pool on a server" LanesTests.PostgresCores.pooled)
    ++ (← safely "postgres over tls on a loop" LanesTests.PostgresCores.overTls)
    ++ (← safely "postgres on a loop by name: lookups again" LanesTests.PostgresCores.keptAddress)
    ++ (← safely "database refusals" LanesTests.PostgresCores.refusals)
    ++ (← safely "credentials" Checks.Imds.live)
    ++ (← safely "router" LanesTests.Router.liveTests)
    ++ (← group "cache" LanesTests.Caching.tests) ++ (← group "cache live" LanesTests.Caching.live)
    ++ (← safely "typed-db" LanesTests.TypedDb.live)
    ++ (← safely "dbm jobs worker" LanesTests.DbM.live)
    ++ (← safely "store parity" LanesTests.StoreParity.live)

set_option compiler.extract_closed false in
-- A function, as are the checks it calls, so that a binary that imports their modules does not run them as it starts.
def pure (_ : Unit) : List (String × Bool) :=
  let oauthTasks := LanesTests.OAuth.spawnModelChecks ()
  let liveWatchTasks := LanesTests.LiveWatch.spawnChecks LanesTests.LiveWatch.scenarios
  let work : List (Unit → List (String × Bool)) :=
    [ LanesTests.HttpClient.tests, LanesTests.DbCheck.tests, LanesTests.Accept.tests, LanesTests.Offload.tests,
      LanesTests.Channel.tests, LanesTests.Crypto.tests, LanesTests.Outside.tests,
      LanesTests.WallClock.tests, LanesTests.Lasso.systemTests,
      LanesTests.Dst.tests, LanesTests.ServiceModel.tests, LanesTests.ServiceMem.tests, LanesTests.RpcFake.tests, LanesTests.LeaseModel.tests,
      LanesTests.LiveClients.tests, LanesTests.LiveRestart.tests ]
    ++ LanesTests.Worker.pureTasks
    ++ Checks.Refresh.pureTasks
  let spawned := work.map Task.spawn
  let unit :=
    LanesTests.Json.tests ++ LanesTests.Html.tests ++ LanesTests.Router.tests ++ LanesTests.Router.sessionFaultTests
      ++ LanesTests.GatePending.tests ++ LanesTests.Clock.tests ++ LanesTests.Tls.tests
      ++ LanesTests.Signature.tests ++ LanesTests.OAuth.unitTests
      ++ LanesTests.Derive.tests ++ LanesTests.TypedDb.pureTests ++ LanesTests.Lasso.tests
      ++ LanesTests.Adversarial.tests ++ LanesTests.StoreParity.tests ++ LanesTests.TimerQueue.tests
      ++ LanesTests.Footprint.tests ++ LanesTests.LiveWatch.unitTests ++ LanesTests.LiveServe.tests
      ++ LanesTests.PostgresLiveStore.tests ++ LanesTests.PostgresAttempt.tests ++ LanesTests.Dial.tests
      ++ LanesTests.Aead.tests ++ LanesTests.Hkdf.tests
      ++ LanesTests.Wycheproof.tests ++ LanesTests.Environment.tests ++ LanesTests.Environment.dotenvTests ++ LanesTests.Environment.ruleTests ++ LanesTests.Signal.tests ++ LanesTests.Auth.tests
      ++ LanesTests.Log.tests ++ LanesTests.FormData.tests
      ++ LanesTests.ReadRequest.tests ++ LanesTests.Oracle.unitTests ++ LanesTests.Redis.Resp.tests
      ++ LanesTests.Redis.Client.tests ++ LanesTests.Redis.Model.tests
      ++ LanesTests.HttpConn.tests ++ LanesTests.WebSocket.tests ++ LanesTests.Csrf.tests
      ++ LanesTests.Postgres.vectorTests ++ LanesTests.Postgres.downgradeTests ++ LanesTests.Postgres.tlsTests
      ++ LanesTests.Postgres.endPointTests ++ LanesTests.Postgres.replyTests ++ LanesTests.Postgres.scriptTests
      ++ LanesTests.PostgresSettings.tests ++ LanesTests.Db.tests ++ LanesTests.DbM.tests
      ++ LanesTests.PostgresMigrations.tests
      ++ LanesTests.Memory.tests ++ LanesTests.MemoryStore.tests
      ++ LanesTests.PostgresCores.paths ++ LanesTests.Find.tests ++ LanesTests.Migration.tests
      ++ LanesTests.Ops.tests ++ LanesTests.SigV4.tests ++ LanesTests.S3.tests ++ LanesTests.MultipartModel.tests
      ++ LanesTests.S3Upload.tests ++ LanesTests.Testing.tests ++ LanesTests.AppRun.tests
      ++ Checks.Imds.unitTests ++ Checks.Imds.chainTests ++ Checks.Google.tests ++ Checks.GitHub.tests
      ++ LanesTests.Dev.tests ++ LanesTests.Mail.tests ++ LanesTests.Time.tests
  unit
    ++ LanesTests.OAuth.reportModelChecks oauthTasks.1.get oauthTasks.2.get
    ++ LanesTests.LiveWatch.report "" (liveWatchTasks.map fun (name, t) => (name, t.get))
    ++ spawned.flatMap Task.get

def pureBounded : IO (List (String × Bool)) :=
  LanesTests.Live.bounded "pure tests" (IO.lazyPure pure)

def main (args : List String) : IO UInt32 := do
  let json := Lanes.Testing.wantsJson args
  let impure : IO (List (String × Bool)) := do
    return (← LanesTests.ReadRequest.corpusTests) ++ (← LanesTests.Lint.tests)
      ++ (← LanesTests.New.tests) ++ (← LanesTests.Dev.walkTests) ++ (← LanesTests.Oracle.replayAll) ++ (← LanesTests.Oracle.Der.limitTests) ++ (← LanesTests.Oracle.Service.replayAll)
      ++ (← LanesTests.Json.suite) ++ (← LanesTests.HttpConn.checks) ++ (← LanesTests.Streaming.checks) ++ (← LanesTests.Postgres.psqlTests) ++ (← LanesTests.PostgresConn.checks) ++ (← LanesTests.PostgresPool.checks) ++ (← LanesTests.Deadline.checks)
      ++ (← LanesTests.MultipartModel.checks) ++ (← LanesTests.Testing.runnerTests) ++ (← LanesTests.Live.boundedTests) ++ (← LanesTests.Contention.small)
      ++ (← LanesTests.Sim.Serve.tests) ++ (← LanesTests.Mail.fakeTests) ++ (← LanesTests.Sim.Postgres.tests)
  let impure := LanesTests.Live.bounded "impure tests" impure
  match args.filter (· != "--json") with
  | [] =>
    let pure := (← pureBounded) ++ (← impure)
    failures json pure
    let live ← live json
    report args (pure ++ live) (pure.length + live.length)
  | ["fast"] => report args ((← pureBounded) ++ (← impure))
  | ["pure"] => report args (← pureBounded)
  | ["impure"] => report args (← impure)
  | ["live"] =>
    let live ← live json
    report args live live.length
  | _ =>
    IO.eprintln "usage: lanesTest [fast|pure|impure|live] [--json]"
    return 2
