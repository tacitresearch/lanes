/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Live
import Tests.Sqlite.Binding
import Tests.Sqlite.Sql
import Tests.Sqlite.Store
import Tests.Sqlite.Todo
import Tests.Sqlite.Sequenced
import Tests.Oracle.Service.Sqlite
import Tests.Engine
import Tests.Fair
import Tests.Bank
import Tests.Lasso
import Tests.Json
import Tests.Html
import Tests.HotRows
import Tests.HotRowsLive
import Tests.KV
import Tests.Gate
import Tests.GatePending
import Tests.Fronted
import Tests.Kernel
import Tests.Web
import Tests.WebSocket
import Tests.Join
import Tests.Clock
import Tests.HttpClient
import Tests.Tls
import Tests.TlsServer
import Tests.Signature
import Tests.OAuth
import Tests.ReadRequest
import Tests.Derive
import Tests.Cbor
import Tests.HttpConn
import Tests.Loopback
import Tests.Batch
import Tests.OtlpBatch
import Tests.Otel
import Tests.Sched
import Tests.Accept
import Tests.Offload
import Tests.Hub
import Tests.LiveWatch
import Tests.LiveStore
import Tests.LiveServe
import Tests.PostgresLiveStore
import Tests.Footprint
import Tests.Channel
import Tests.Dial
import Tests.Streaming
import Tests.Cores
import Tests.Mailbox
import Tests.CoresActors
import Tests.CoresHttp
import Tests.Reads
import Tests.Crypto
import Tests.Aead
import Tests.Curve
import Tests.Hkdf
import Tests.Wycheproof
import Tests.FileSystem
import Tests.Environment
import Tests.Signal
import Tests.Auth
import Tests.Clients
import Tests.Lease
import Tests.Leases
import Tests.Lint
import Tests.New
import Tests.Copies
import Tests.Relay
import Tests.Direct
import Tests.CoresLive
import Tests.CoresStream
import Tests.CoresTls
import Tests.CoresOffload
import Tests.PostgresCores
import Tests.Find
import Tests.FindActor
import Tests.ReadOnly
import Tests.Stale
import Tests.Shelf
import Tests.Release
import Tests.Oracle.All
import Tests.Redis.Client
import Tests.Redis.Model
import Tests.Oracle.Service.All
import Tests.Worker
import Tests.JobContract
import Tests.Outside
import Tests.Queue
import Tests.Restart
import Tests.Reduce
import Tests.SharedCache
import Tests.Cache
import Tests.Throttle
import Tests.WallClock
import Tests.Ops
import Tests.Log
import Tests.PublicSuffix
import Tests.FormData
import Tests.Compress
import Tests.Postgres
import Tests.PostgresConn
import Tests.PostgresPool
import Tests.Deadline
import Tests.ListenProbe
import Tests.PostgresSettings
import Tests.PostgresLive
import Tests.PostgresListen
import Tests.PostgresFanout
import Tests.PostgresSequenced
import Tests.Sequenced
import Tests.Fanout
import Tests.Migration
import Tests.PostgresMigrations
import Tests.PostgresStore
import Tests.PostgresTodo
import Tests.Todo
import Tests.Contract
import Tests.Memory
import Tests.MemoryStore
import Tests.Db
import Tests.PostgresTls
import Tests.Store
import Tests.SigV4
import Tests.S3
import Tests.Multipart
import Tests.S3Upload
import Tests.Testing
import Tests.S3Refresh
import Tests.S3Imds
import Tests.Oidc.Google
import Tests.Oidc.GitHub
import Tests.Smtp
import Tests.Stripe
import Tests.Anthropic

/-!
The test driver behind `lake test`: the pure tests and the live runtime tests (`AGENTS.md`,
"Build and checks", says how long they take). `lanesTest fast` runs all but the live tier, as
`lanesTest pure` and `lanesTest impure` do between them, and `lanesTest live` only the live
tier, the one worth repeating. `--json` prints the results as JSON (`lake test -- --json`). The larger
model checks are a separate binary, `lanesCheck`, because their results are computed when the
program starts.
-/

/-- Print the failures of the pure tests before the live ones start, unless the output is JSON. -/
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

open Tests.Live (safely) in
def live : IO (List (String × Bool)) := do
  let group (name : String) (tests : IO (List (String × Bool))) := safely name (liftM tests)
  return (← group "web" Tests.Web.tests)
    ++ (← safely "clock" Tests.Clock.live)
    ++ (← safely "http client" Tests.HttpClient.live) ++ (← safely "tls" Tests.Tls.live)
    ++ (← safely "tls server" Tests.TlsServer.live)
    ++ (← safely "signature" (liftM Tests.Signature.live))
    ++ (← safely "oauth" Tests.OAuth.live)
    ++ (← safely "memos" Tests.Fronted.memoTest)
    ++ (← safely "release" Tests.Release.liveTests) ++ (← safely "jobs worker" Tests.Worker.live)
    ++ (← safely "ops" Tests.Ops.live) ++ (← safely "otel" Tests.Otel.live) ++ (← Tests.Crypto.live)
    ++ (← safely "file system" Tests.FileSystem.live) ++ (← safely "environment" Tests.Environment.live)
    ++ (← safely "signal" Tests.Signal.live)
    ++ (← safely "log" Tests.Log.live) ++ (← safely "compress" Tests.Compress.live)
    ++ (← safely "postgres" Tests.PostgresLive.live)
    ++ (← safely "redis" Tests.Redis.Client.live)
    ++ (← safely "postgres listen" Tests.PostgresListen.live)
    ++ (← safely "postgres fanout" Tests.PostgresFanout.live)
    ++ (← safely "postgres sequenced" Tests.PostgresSequenced.live)
    ++ (← safely "fanout" Tests.Fanout.live) ++ (← safely "fanout throw" Tests.Fanout.throwMidStep)
    ++ (← safely "postgres tls" Tests.PostgresTls.live)
    ++ (← safely "postgres pool" Tests.PostgresPool.live)
    ++ (← safely "postgres store" Tests.PostgresStore.live)
    ++ (← safely "postgres to-dos" Tests.PostgresTodo.live)
    ++ (← safely "postgres migrations" Tests.PostgresMigrations.live)
    ++ (← safely "s3" Tests.S3.live) ++ (← safely "s3 uploads" Tests.S3Upload.live)
    ++ (← safely "reads" Tests.Reads.live)
    ++ (← safely "websocket" Tests.WebSocket.live) ++ (← safely "smtp" Tests.Smtp.liveTests)
    ++ (← safely "test kit" Tests.Testing.live)
    ++ (← safely "shelf" Tests.Shelf.live) ++ (← group "direct" Tests.Direct.live)
    ++ (← safely "memory store" Tests.MemoryStore.live) ++ (← safely "live store" Tests.LiveStore.live)
    ++ (← safely "live serve" Tests.LiveServe.live)
    ++ (← safely "postgres live store" Tests.PostgresLiveStore.live)
    ++ (← safely "postgres live reader" Tests.PostgresLiveStore.reader_live)
    ++ (← safely "postgres live serve" Tests.PostgresLiveStore.serve) ++ (← safely "hot rows" Tests.HotRowsLive.live)
    ++ (← safely "sqlite" Tests.Sqlite.Binding.live) ++ (← safely "sqlite sql" Tests.Sqlite.Sql.live)
    ++ (← safely "sqlite store" Tests.Sqlite.Store.live)
    ++ (← safely "sqlite to-dos" Tests.Sqlite.Todo.live)
    ++ (← safely "sequenced stores" Tests.Sqlite.Sequenced.live)
    ++ (← safely "sqlite oracle" Tests.Oracle.Service.SqliteStore.live)
    ++ (← safely "mailbox" Tests.Mailbox.live)
    ++ (← safely "actors on cores" Tests.CoresActors.live)
    ++ (← safely "actors on loops" Tests.CoresHttp.live)
    ++ (← safely "cores" Tests.CoresLive.live) ++ (← safely "cores stream" Tests.CoresStream.live) ++ (← safely "cores tls" Tests.CoresTls.live)
    ++ (← safely "cores offload" Tests.CoresOffload.live)
    ++ (← safely "postgres on a loop" Tests.PostgresCores.live)
    ++ (← safely "postgres over tls on a loop" Tests.PostgresCores.overTls)
    ++ (← safely "postgres on a loop by name: lookups again" Tests.PostgresCores.keptAddress)
    ++ (← safely "database refusals" Tests.PostgresCores.refusals)
    ++ (← safely "stripe" Tests.Stripe.live) ++ (← safely "leases" Tests.Leases.live)
    ++ (← safely "anthropic" Tests.Anthropic.live)
    ++ (← safely "credentials" Checks.Imds.live)

set_option compiler.extract_closed false in
-- A function, as are the checks it calls, so that a binary that imports their modules does not run them as it starts.
def pure (_ : Unit) : List (String × Bool) :=
  Tests.Engine.tests ++ Tests.Bank.tests ++ Tests.Json.tests ++ Tests.Html.tests
    ++ Tests.KV.tests ++ Tests.Gate.tests ++ Tests.GatePending.tests ++ Tests.Fronted.tests ++ Tests.Join.tests
    ++ Tests.Kernel.tests ++ Tests.Clock.tests ++ Tests.HttpClient.tests () ++ Tests.Tls.tests
    ++ Tests.Signature.tests ++ Tests.OAuth.tests ()
    ++ Tests.Fair.tests ++ Tests.Lasso.tests () ++ Tests.Derive.tests ++ Tests.Cbor.tests
    ++ Tests.Sched.tests ++ Tests.Cores.tests ++ Tests.Mailbox.tests ++ Tests.Accept.tests ++ Tests.Offload.tests () ++ Tests.Hub.tests () ++ Tests.Footprint.tests ++ Tests.Sequenced.tests () ++ Tests.LiveWatch.tests () ++ Tests.LiveServe.tests ++ Tests.PostgresLiveStore.tests ++ Tests.Channel.tests ++ Tests.Dial.tests ++ Tests.Batch.tests ++ Tests.OtlpBatch.tests ++ Tests.HotRows.tests
    ++ Tests.Reads.tests
    ++ Tests.Crypto.tests ++ Tests.Aead.tests ++ Tests.Curve.tests ++ Tests.Hkdf.tests
    ++ Tests.Wycheproof.tests ++ Tests.FileSystem.tests ++ Tests.Environment.tests ++ Tests.Signal.tests ++ Tests.Auth.tests ++ Tests.Clients.tests ++ Tests.Lease.tests ++ Tests.Leases.tests ()
    ++ Tests.Log.tests ++ Tests.FormData.tests ++ Tests.Compress.tests
    ++ Tests.Release.tests ++ Tests.ReadRequest.tests ++ Tests.Oracle.unitTests ++ Tests.Redis.Resp.tests ++ Tests.Redis.Client.tests ++ Tests.Redis.Model.tests
    ++ Tests.HttpConn.tests ++ Tests.Loopback.tests ++ Tests.WebSocket.tests
    ++ Tests.Worker.tests () ++ Tests.JobContract.tests () ++ Tests.Outside.tests ++ Tests.Postgres.vectorTests
    ++ Tests.Postgres.downgradeTests ++ Tests.Postgres.tlsTests ++ Tests.Postgres.endPointTests
    ++ Tests.Postgres.replyTests
    ++ Tests.PostgresSettings.tests ++ Tests.Db.tests ++ Tests.PostgresMigrations.tests ++ Tests.Contract.tests ++ Tests.Memory.tests ++ Tests.MemoryStore.tests ++ Tests.Relay.tests ++ Tests.Direct.tests
    ++ Tests.PostgresCores.paths
    ++ Tests.Find.tests ++ Tests.Todo.tests () ++ Tests.Migration.tests ++ Tests.FindActor.tests ++ Tests.ReadOnly.tests ++ Tests.Stale.tests
    ++ Tests.Ops.tests ++ Tests.Otel.environmentTests
    ++ Tests.SigV4.tests ++ Tests.S3.tests ++ Tests.MultipartModel.tests ++ Tests.S3Upload.tests
    ++ Tests.Testing.tests
    ++ Tests.Queue.tests ++ Tests.Reduce.tests ++ Tests.Cache.tests ++ Tests.WallClock.tests ++ Tests.Throttle.tests
    ++ Tests.SharedCache.tests ++ Tests.PublicSuffix.tests
    ++ Checks.Refresh.tests () ++ Checks.Imds.unitTests ++ Checks.Imds.chainTests ++ Checks.Google.tests ++ Checks.GitHub.tests
    ++ Tests.Restart.tests ++ Tests.Smtp.tests ++ Tests.Stripe.tests ++ Tests.Anthropic.tests

def main (args : List String) : IO UInt32 := do
  let json := Lanes.Testing.wantsJson args
  let impure : IO (List (String × Bool)) := do
    return (← Tests.ReadRequest.corpusTests) ++ (← Tests.Lint.tests)
      ++ (← Tests.New.tests) ++ (← Tests.Copies.tests) ++ (← Tests.Shelf.tests) ++ (← Tests.Oracle.replayAll) ++ (← Tests.Oracle.Der.limitTests) ++ (← Tests.Oracle.Float.timeTests) ++ (← Tests.Oracle.NameAddr.timeTests) ++ (← Tests.Oracle.Service.replayAll)
      ++ (← Tests.Json.suite) ++ (← Tests.HttpConn.checks) ++ (← Tests.Streaming.checks) ++ (← Tests.Postgres.psqlTests) ++ (← Tests.PostgresConn.checks) ++ (← Tests.PostgresPool.checks) ++ (← Tests.Deadline.checks) ++ (← Tests.ListenProbe.checks) ++ (← Tests.StoreModel.checks)
      ++ (← Tests.MultipartModel.checks) ++ (← Tests.Testing.runnerTests) ++ (← Tests.Smtp.recordedTests)
      ++ (← Tests.PublicSuffix.fileTests) ++ (← Tests.Oracle.Normalize.fileTests)
  match args.filter (· != "--json") with
  | [] =>
    let pure := pure () ++ (← impure)
    failures json pure
    report args (pure ++ (← live)) pure.length
  | ["fast"] => report args (pure () ++ (← impure))
  | ["pure"] => report args (pure ())
  | ["impure"] => report args (← impure)
  | ["live"] => report args (← live)
  | _ =>
    IO.eprintln "usage: lanesTest [fast|pure|impure|live] [--json]"
    return 2
