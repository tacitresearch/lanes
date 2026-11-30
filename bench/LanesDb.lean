/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres

/-! An application whose logic is a handler, as `examples/counter` is:
`benchDb [port] [pool=N] [waiting=N] [cores=N] [io=N] [path=runtime] [workers=N] [arrive=cheap]
[offload=N]`, PostgreSQL
at `LANES_POSTGRES=host:port` as `scripts/postgres-test-server` makes it. Without
`LANES_POSTGRES` it starts with no database, for `GET /` alone.

It is served by `Http.serveCalls` on `Postgres.Database`: on loops, `cores` of them, or as many
as the process has CPUs and the pool connections. With `path=runtime` it is served by `Http.serveStore` over
the relay, on a runtime of `workers` workers: the path of a system that is more than a relay.
With `arrive=cheap` every request has an `arrive` that does nothing, off its core's thread on one
of `offload` threads (1 by default, as many as the cores when 0): what running work in IO before a request
costs.

`GET /` is a transaction with no operation, which sends PostgreSQL nothing.
`GET /read/<k>` is one transaction with one `get` of connection `k`'s row. `GET /write/<k>` is
one transaction that reads that row and upserts it one higher. The table has `rows` rows, and
connection `k`'s is row `rowSpacing * k`: `SERIALIZABLE` locks what a transaction read by page
of the table and of its index, so rows of one page conflict as one row does. -/

open Lanes Lanes.Db

lanes_data structure Count where
  id : Int64
  value : Int64
  deriving DecidableEq, Repr, Hashable
  table benchCounts key id

def rows : Nat := 1100000
def rowSpacing : Nat := 1000

def migrations : List (String × String) :=
  [("0001_bench_counts.sql",
    s!"CREATE TABLE bench_counts (id bigint NOT NULL PRIMARY KEY, value bigint NOT NULL);
       INSERT INTO bench_counts SELECT n, 0 FROM generate_series(0, {rows} - 1) AS n;
       ANALYZE bench_counts;")]

inductive Request where
  | hello
  | read (connection : Nat)
  | write (connection : Nat)
  deriving DecidableEq, Repr, Hashable

def current (connection : Nat) : Txn Count := do
  let id := Int64.ofNat (rowSpacing * connection)
  return (← benchCounts.get [.int id]).getD { id, value := 0 }

def handler : Handler Request (Option Int64) where
  txn
    | .hello => return none
    | .read connection => do return some (← current connection).value
    | .write connection => do
      let c ← current connection
      let c := { c with value := c.value + 1 }
      let _ ← benchCounts.upsert c
      return some c.value

def helloRoute : Http.Route Unit := .get .root
def readRoute : Http.Route Nat := .get ("read" /> .nat)
def writeRoute : Http.Route Nat := .get ("write" /> .nat)

def bridge : Http.Bridge (Relay.sig Request (Option Int64)) where
  decode id request :=
    (Http.dispatch [
      helloRoute.handle fun _ _ => .ok (.request id .hello),
      readRoute.handle fun connection _ => .ok (.request id (.read connection)),
      writeRoute.handle fun connection _ => .ok (.request id (.write connection))
    ] request).getD (.error (.text "not found\n" 404))
  encode
    | .answered id none => some (id, .text "hello\n")
    | .answered id (some value) => some (id, .text s!"{value}\n")
    | .failed id => some (id, .text "failed\n" 503)
    | .unknown id => some (id, .text "unknown\n" 504)
    | .call _ => none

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
    { port := listen.toUInt16, ioThreads := (option args "io").getD 0
      cores := (option args "cores").getD 0, connections_max := 65536, offload_max := 65536
      offloadThreads := (option args "offload").getD 1
      gate := { maxPending := 65536 } }
  let runtimeConfig : Runtime.Config := { workers := (option args "workers").getD 1 }
  let (cfg, given) ← postgres
  if given then
    let problems ← (Postgres.Typed.prepare cfg [benchCounts.table] migrations).block
    unless problems.isEmpty do
      IO.eprintln s!"benchDb: the database is not ready: {problems}"
      return 1
  let pool ← Postgres.Pool.new cfg
    { max := (option args "pool").getD 64, waiting_max := (option args "waiting").getD 100 }
  let db : Postgres.Database := { pool }
  let program : Program Request (Option Int64) := { schema := [benchCounts.table], handler }
  let driver : Postgres.Typed.Driver Request (Option Int64) := { pool, handler }
  let calls : Calls program := { call := driver.call }
  let server ← (if args.contains "path=runtime" then
      (Http.Running.ofServer · "path=runtime") <$> Http.serveStore
        (Relay.system Request (Option Int64)) bridge (Relay.port Request (Option Int64)) calls.call
        config runtimeConfig
    else Http.serveCalls bridge calls (db.loops program) config
      (arrive := if args.contains "arrive=cheap" then some fun r => pure (.ok r) else none)).block
  IO.println s!"listening on {server.port.getD 0}"
  (← IO.getStdout).flush
  Lanes.block server.wait
  return 0
