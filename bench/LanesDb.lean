/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import Lanes.Services.Postgres.Testing

/-! An application whose logic is typed `DbM` transactions served directly on per-core loops:
`benchDb [port] [pool=N] [waiting=N] [cores=N] [live]`, PostgreSQL
at `LANES_POSTGRES=host:port` as `scripts/postgres-test-server` makes it. Without
`LANES_POSTGRES` it starts with no database, for `GET /` alone.

It is served by `Http.Site.serve` on `Postgres.Database.store`: on loops, `cores`
of them, or as many as the process has CPUs and the pool connections. With
`live`, `GET /read/<k>` is a live route (`docs/LIVE.md`), answered with its version and encrypted
watch token, and each write announces its change to `lanes_announced`.

`GET /` is an empty `DbM` transaction, which sends PostgreSQL nothing.
`GET /read/<k>` is one `QueryM` with one `get` of connection `k`'s row. `GET /write/<k>` is
one `TxnM` that reads that row and upserts it one higher. The table has `rows` rows, and
connection `k`'s is row `rowSpacing * k`: `SERIALIZABLE` locks what a transaction read by page
of the table and of its index, so rows of one page conflict as one row does.

Two ways to count on one hot counter, beside `/write/0` (issue #1334):
- `GET /append/<c>` inserts one row of `+1` for counter `c` under a fresh id and reads no other
  row (`appendTxn`); `GET /appended/<c>` sums them.
- `GET /shard/<c>` adds one to one of `shards` rows of counter `c`, chosen by the transaction's
  `Moment` (`shardTxn`), each row `rowSpacing` apart and half that from a connection's;
  `GET /sharded/<c>` sums them. -/

open Lanes Lanes.Db Lanes.Db.DbM

lanes_data structure Count where
  id : Int64
  value : Int64
  deriving DecidableEq, Repr, Hashable
  table benchCounts key id

/-- One `+delta` to counter `counter`, appended. -/
lanes_data structure Increment where
  id : Int64
  counter : Int64
  delta : Int64
  deriving DecidableEq, Repr, Hashable
  table benchIncrements key id

lanes_data schema BenchDb where
  counts : benchCounts
  increments : benchIncrements

def rows : Nat := 1100000
def rowSpacing : Nat := 1000

/-- The rows of one sharded counter. -/
def shards : Nat := 16

def migrations : List (String × String) :=
  [("0001_bench_counts.sql",
    BenchDb.postgresDdl ++ "\n"
      ++ s!"INSERT INTO bench_counts SELECT n, 0 FROM generate_series(0, {rows} - 1) AS n;\n"
      ++ "ANALYZE bench_counts;\n" ++ (Postgres.Sql.Sequence.create {}).sql)]

abbrev BenchQuery := QueryM BenchDb String
abbrev BenchTxn := TxnM BenchDb String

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

/-- Append `+1` to counter `counter`: an insert under a fresh id (`lanes_ids`), which reads no
other row. -/
def appendTxn (counter : Nat) : BenchTxn (Option Int64) :=
  BenchDb.incrementsRef.insertFresh fun id => { id, counter := Int64.ofNat counter, delta := 1 }

/-- Counter `counter`'s appended rows, summed by PostgreSQL. -/
def appendedQ (counter : Nat) : BenchQuery (Option Int64) := do
  return some (← BenchDb.incrementsRef.sumWhere (benchIncrements.col.counter.eq (Int64.ofNat counter))
    benchIncrements.col.delta)

/-- Row `s` of counter `counter`'s `shards` rows: half a spacing past a connection's row, so that
no shard is a row `/write` counts on, nor on its page. -/
def shardRow (counter s : Nat) : Int64 :=
  Int64.ofNat (rowSpacing * (counter * shards + s) + rowSpacing / 2)

/-- Add one to one of counter `counter`'s rows, chosen by the transaction's `Moment`. -/
def shardTxn (counter : Nat) : BenchTxn (Option Int64) := do
  let m ← DbM.getMoment
  let id := shardRow counter (m.seed.toNat % shards)
  let c := (← BenchDb.countsRef.get id).getD { id, value := 0 }
  let _ ← BenchDb.countsRef.upsert { c with value := c.value + 1 }
  return some (c.value + 1)

/-- Counter `counter`'s rows, summed. -/
def shardedQ (counter : Nat) : BenchQuery (Option Int64) := do
  let mut total : Int64 := 0
  for s in List.range shards do
    total := total + (((← BenchDb.countsRef.get (shardRow counter s)).map (·.value)).getD 0)
  return some total

lanes_data inductive BenchCmd : Type → Type where
  | hello : BenchCmd (Option Int64)
  | write (connection : Nat) : BenchCmd (Option Int64)
  | append (counter : Nat) : BenchCmd (Option Int64)
  | shard (counter : Nat) : BenchCmd (Option Int64)
  deriving CmdKind

def runCmd {R : Type} : BenchCmd R → BenchTxn R
  | .hello => helloTxn
  | .write connection => writeTxn connection
  | .append counter => appendTxn counter
  | .shard counter => shardTxn counter

def helloRoute : Http.Route Unit Unit := .get .root
def readRoute : Http.Route Nat Unit := .get ("read" /> .nat)
def writeRoute : Http.Route Nat Unit := .get ("write" /> .nat)
def appendRoute : Http.Route Nat Unit := .get ("append" /> .nat)
def appendedRoute : Http.Route Nat Unit := .get ("appended" /> .nat)
def shardRoute : Http.Route Nat Unit := .get ("shard" /> .nat)
def shardedRoute : Http.Route Nat Unit := .get ("sharded" /> .nat)

def renderOutcome : Except String (Option Int64) → Http.Response
  | .ok none => .text "hello\n"
  | .ok (some value) => .text s!"{value}\n"
  | .error _ => .text "failed\n" 503

def router (live : Bool) : Http.Router BenchDb String BenchCmd :=
  let p : Http.RoutePolicy := { csrf := false, securityHeaders := false }
  let sub : Http.SubRouter BenchDb String BenchCmd := {
    name := "bench"
    endpoints := [
      .writeGet "hello" helloRoute .anon (policy := p) fun _ => do
        return renderOutcome (← Http.HandlerM.cmd .hello),
      if live then
        .read "read" readRoute .anon (policy := p) fun r =>
          Http.HandlerM.live r.request (readQ r.captures) fun res =>
            return renderOutcome (res.map (·.1))
      else
        .read "read" readRoute .anon (policy := p) fun r => do
          return renderOutcome (← Http.HandlerM.query (readQ r.captures)),
      .writeGet "write" writeRoute .anon (policy := p) fun r => do
        return renderOutcome (← Http.HandlerM.cmd (.write r.captures)),
      .writeGet "append" appendRoute .anon (policy := p) fun r => do
        return renderOutcome (← Http.HandlerM.cmd (.append r.captures)),
      .read "appended" appendedRoute .anon (policy := p) fun r => do
        return renderOutcome (← Http.HandlerM.query (appendedQ r.captures)),
      .writeGet "shard" shardRoute .anon (policy := p) fun r => do
        return renderOutcome (← Http.HandlerM.cmd (.shard r.captures)),
      .read "sharded" shardedRoute .anon (policy := p) fun r => do
        return renderOutcome (← Http.HandlerM.query (shardedQ r.captures))
    ]
  }
  Http.Router.of [sub.mount]

/-- The value of `key=N` among the arguments. -/
def option (args : List String) (key : String) : Option Nat :=
  args.findSome? fun a => (a.dropPrefix? (key ++ "=")).bind (·.toString.toNat?)

/-- The PostgreSQL server `LANES_POSTGRES` names, read by `Postgres.Testing.config`, and whether
it was given: without it, an address nothing listens on. -/
def postgres : IO (Postgres.Client.Config × Bool) := do
  let some spec ← IO.getEnv "LANES_POSTGRES"
    | return ({ host := "127.0.0.1", port := 1, sslmode := .disable,
                conn := { user := "lanes_trust", database := "lanes_test" } }, false)
  match ← Postgres.Testing.config spec with
  | .ok cfg => return (cfg, true)
  | .error why => throw (IO.userError s!"benchDb: {why}")

def main (args : List String) : IO UInt32 := do
  let positional := args.filter (!·.contains '=')
  let listen := (positional.head? >>= String.toNat?).getD 8094
  let config : Http.ServerConfig :=
    { port := listen.toUInt16, cores := (option args "cores").getD 0, connections_max := 65536, offload_max := 65536
      gate := { pending_max := 65536 } }
  let (cfg, given) ← postgres
  let pool ← Postgres.Pool.new cfg
    { max := (option args "pool").getD 64, waiting_max := (option args "waiting").getD 100 }
  let db ← Postgres.Database.open { pool, migrations, source := some { sequence := {} } }
  let live := args.contains "live"
  let liveTables := if live then [benchCounts.table.name] else []
  if given then
    let problems ← (db.prepareSchema BenchDb.schema liveTables).block
    unless problems.isEmpty do
      IO.eprintln s!"benchDb: the database is not ready: {problems}"
      Lanes.block db.close
      return 1
  let opts : Http.RouterOptions :=
    if live then
      { live := { keys := [⟨0, Hmac.Key.of "benchDb, thirty-two bytes or more of it".toUTF8⟩] }
        announcements := some { listen := db.listen } }
    else {}
  let server : Http.Running ←
    Http.serve (Http.Site.serve (router live) (db.store BenchDb String liveTables) runCmd (opts := opts)) config
  IO.println s!"listening on {server.port}"
  (← IO.getStdout).flush
  Lanes.block server.wait
  Lanes.block db.close
  return 0
