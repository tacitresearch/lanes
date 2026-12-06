/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres

/-! An application whose logic is typed `DbM` transactions served directly on per-core loops:
`benchDb [port] [pool=N] [waiting=N] [cores=N] [arrive=cheap] [offload=N] [live]`, PostgreSQL
at `LANES_POSTGRES=host:port` as `scripts/postgres-test-server` makes it. Without
`LANES_POSTGRES` it starts with no database, for `GET /` alone.

It is served by `Http.App.serveEffect` on `Postgres.Database.effectBackendTxnM`: on loops, `cores`
of them, or as many as the process has CPUs and the pool connections. With `arrive=cheap` every
request has an `arrive` that does nothing, off its core's thread on one of `offload` threads
(1 by default, as many as the cores when 0): what running work in IO before a request costs. With
`live`, `GET /read/<k>` is a live route (`docs/LIVE.md`), answered with its version and encrypted
watch token, and each write announces its change to `lanes_announced`.

`GET /` is an empty `DbM` transaction, which sends PostgreSQL nothing.
`GET /read/<k>` is one `QueryM` with one `get` of connection `k`'s row. `GET /write/<k>` is
one `TxnM` that reads that row and upserts it one higher. The table has `rows` rows, and
connection `k`'s is row `rowSpacing * k`: `SERIALIZABLE` locks what a transaction read by page
of the table and of its index, so rows of one page conflict as one row does. -/

open Lanes Lanes.Db Lanes.Db.DbM

lanes_data structure Count where
  id : Int64
  value : Int64
  deriving DecidableEq, Repr, Hashable
  table benchCounts key id

lanes_data schema BenchDb where
  counts : Int64 => Count := benchCounts

def rows : Nat := 1100000
def rowSpacing : Nat := 1000

def migrations : List (String × String) :=
  [("0001_bench_counts.sql",
    BenchDb.postgresDdl ++ "\n"
      ++ s!"INSERT INTO bench_counts SELECT n, 0 FROM generate_series(0, {rows} - 1) AS n;\n"
      ++ "ANALYZE bench_counts;")]

abbrev BenchQuery := QueryM BenchDb
abbrev BenchTxn := TxnM BenchDb

def helloTxn : BenchTxn (Option Int64) := DbM.pure none

def readQ (connection : Nat) : BenchQuery (Option Int64) := do
  let id := Int64.ofNat (rowSpacing * connection)
  return some (((← BenchDb.countsRef.get id).map (·.value)).getD 0)

def writeTxn (connection : Nat) : BenchTxn (Option Int64) := do
  let id := Int64.ofNat (rowSpacing * connection)
  let c := (← BenchDb.countsRef.get id).getD { id, value := 0 }
  let c := { c with value := c.value + 1 }
  let _ ← BenchDb.countsRef.upsert c
  return some c.value

def helloRoute : Http.TypedRoute Unit Unit := .get .root
def readRoute : Http.TypedRoute Nat Unit := .get ("read" /> .nat)
def writeRoute : Http.TypedRoute Nat Unit := .get ("write" /> .nat)

def withLiveHeaders (resp : Http.Response) (tok? : Option Http.Effect.LiveToken) : Http.Response :=
  match tok? with
  | none => resp
  | some tok =>
    let r := match tok.token with
      | some t => resp.withHeader Http.Live.tokenHeader t
      | none => resp
    match tok.versionHeader with
    | some v => r.withHeader "lanes-version" v
    | none => r

def renderOutcome : Db.Outcome String (Option Int64) → Http.Response
  | .ok none => .text "hello\n"
  | .ok (some value) => .text s!"{value}\n"
  | .aborted _ | .failed _ => .text "failed\n" 503
  | .unknown _ => .text "unknown\n" 504

def router (live : Bool) : Http.Effect.EffectRouter BenchQuery BenchTxn Http.Effect.NoExt String :=
  let p : Http.RoutePolicy := { csrf := false, securityHeaders := false }
  let sub : Http.Effect.SubRouter BenchQuery BenchTxn Unit Http.Effect.NoExt String := {
    endpoints := [
      .eff "hello" helloRoute p fun () () _ => do
        return renderOutcome (← Http.Effect.RouteEff.runTxn helloTxn),
      if live then
        .eff "read" readRoute p fun connection () _ => do
          let (res, tok?) ← Http.Effect.RouteEff.runLiveQuery (readQ connection) (readRoute.link connection)
          return withLiveHeaders (renderOutcome res) tok?
      else
        .eff "read" readRoute p fun connection () _ => do
          return renderOutcome (← Http.Effect.RouteEff.runQuery (readQ connection)),
      .eff "write" writeRoute p fun connection () _ => do
        return renderOutcome (← Http.Effect.RouteEff.runTxn (writeTxn connection))
    ]
  }
  Http.Effect.EffectRouter.empty.mount sub

/-- The value of `key=N` among the arguments. -/
def option (args : List String) (key : String) : Option Nat :=
  args.findSome? fun a => (a.dropPrefix? (key ++ "=")).bind (·.toString.toNat?)

/-- PostgreSQL's address from `LANES_POSTGRES`, and whether it was given: without it, an address
nothing listens on. -/
def postgres : IO (Postgres.Client.Config × Bool) := do
  let conn : Postgres.Conn.Config := { user := "lanes_trust", database := "lanes_test" }
  let some spec ← IO.getEnv "LANES_POSTGRES"
    | return ({ host := "127.0.0.1", port := 1, sslmode := .disable, conn }, false)
  match spec.splitOn ":" with
  | [host, port] =>
    let some port := port.toNat? | throw (IO.userError s!"benchDb: LANES_POSTGRES={spec}")
    return ({ host, port := port.toUInt16, sslmode := .disable, conn }, true)
  | _ => throw (IO.userError "benchDb: LANES_POSTGRES is host:port")

def main (args : List String) : IO UInt32 := do
  let positional := args.filter (!·.contains '=')
  let listen := (positional.head? >>= String.toNat?).getD 8094
  let config : Http.ServerConfig :=
    { port := listen.toUInt16, cores := (option args "cores").getD 0, connections_max := 65536, offload_max := 65536
      offloadThreads := (option args "offload").getD 1
      gate := { maxPending := 65536 } }
  let (cfg, given) ← postgres
  let pool ← Postgres.Pool.new cfg
    { max := (option args "pool").getD 64, waiting_max := (option args "waiting").getD 100 }
  let db : Postgres.Database := { pool, migrations }
  let live := args.contains "live"
  let liveTables := if live then [benchCounts.table.name] else []
  if given then
    let problems ← (db.prepareSchema BenchDb.schema liveTables).block
    unless problems.isEmpty do
      IO.eprintln s!"benchDb: the database is not ready: {problems}"
      Lanes.block db.close
      return 1
  let arrive : Option (Http.Request → IO (Except Http.Response Http.Request)) :=
    if args.contains "arrive=cheap" then some fun r => pure (.ok r) else none
  let opts : Http.EffectOptions :=
    if live then
      { live := { keys := [⟨0, Hmac.Key.of "benchDb".toUTF8⟩] }
        announcements := some { listen := db.listen } }
    else {}
  let backend := db.effectBackendTxnM BenchDb liveTables
  let server : Http.Running ←
    Http.serve (Http.App.serveEffect (router live) backend opts) { config with arrive }
  IO.println s!"listening on {server.port}"
  (← IO.getStdout).flush
  Lanes.block server.wait
  Lanes.block db.close
  return 0
