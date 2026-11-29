/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres

/-! `Postgres.Typed.serve` with one front actor that sends each request to the typed store, as
`examples/counter` does: `benchDb [port] [pool=N] [io=N] [workers=N]`, PostgreSQL at
`LANES_POSTGRES=host:port` as `scripts/postgres-test-server` makes it.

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

def rows : Nat := 100000
def rowSpacing : Nat := 1000

def migrations : List (String × String) :=
  [("0001_bench_counts.sql",
    s!"CREATE TABLE bench_counts (id bigint NOT NULL PRIMARY KEY, value bigint NOT NULL);
       INSERT INTO bench_counts SELECT n, 0 FROM generate_series(0, {rows} - 1) AS n;
       ANALYZE bench_counts;")]

inductive Request where
  | read (connection : Nat)
  | write (connection : Nat)
  deriving DecidableEq, Repr, Hashable

def current (connection : Nat) : Txn Count := do
  let id := Int64.ofNat (rowSpacing * connection)
  return (← benchCounts.get [.int id]).getD { id, value := 0 }

def handler : Handler Request Int64 where
  txn
    | .read connection => do return (← current connection).value
    | .write connection => do
      let c ← current connection
      let c := { c with value := c.value + 1 }
      let _ ← benchCounts.upsert c
      return c.value

inductive In where
  | request (id : Nat) (r : Request)
  | store (reply : Db.Reply Int64)
  deriving DecidableEq, Repr, Hashable

inductive Out where
  | call (c : Db.Call Request)
  | answered (id : Nat) (value : Int64)
  | failed (id : Nat)
  deriving DecidableEq, Repr, Hashable

abbrev sig : Signature where
  Id := Unit
  Msg _ := In
  In := In
  Out := Out

def step : In → List (Effect sig ())
  | .request id r => [.emit (.call ⟨id, r⟩)]
  | .store ⟨id, .committed value⟩ => [.emit (.answered id value)]
  | .store ⟨id, _⟩ => [.emit (.failed id)]

def front : sig.Actor () Unit where
  init := ()
  step _ x := ((), step x)

abbrev system : System sig where
  State _ := Unit
  actor _ := front
  accept x := ⟨(), x⟩

def storePort : Db.Port sig Request Int64 where
  call
    | .call c => some c
    | _ => none
  reply r := .store r
  replied
    | .store r => some r
    | _ => none

def readRoute : Http.Route Nat := .get ("read" /> .nat)
def writeRoute : Http.Route Nat := .get ("write" /> .nat)

def bridge : Http.Bridge sig where
  decode id request :=
    (Http.dispatch [
      readRoute.handle fun connection _ => .ok (.request id (.read connection)),
      writeRoute.handle fun connection _ => .ok (.request id (.write connection))
    ] request).getD (.error (.text "not found\n" 404))
  encode
    | .answered id value => some (id, .text s!"{value}\n")
    | .failed id => some (id, .text "failed\n" 503)
    | .call _ => none

/-- The value of `key=N` among the arguments. -/
def option (args : List String) (key : String) : Option Nat :=
  args.findSome? fun a => (a.dropPrefix? (key ++ "=")).bind (·.toString.toNat?)

def postgres : IO Postgres.Client.Config := do
  let spec := (← IO.getEnv "LANES_POSTGRES").getD ""
  match spec.splitOn ":" with
  | [host, port] =>
    let some port := port.toNat? | throw (IO.userError s!"benchDb: LANES_POSTGRES={spec}")
    return { host, port := port.toUInt16, sslmode := .disable,
             conn := { user := "lanes_trust", database := "lanes_test" } }
  | _ => throw (IO.userError "benchDb: set LANES_POSTGRES=host:port")

def main (args : List String) : IO UInt32 := do
  let positional := args.filter (!·.contains '=')
  let listen := (positional.head? >>= String.toNat?).getD 8094
  let config : Http.ServerConfig := { port := listen.toUInt16, ioThreads := (option args "io").getD 0 }
  let runtimeConfig : Runtime.Config := { workers := (option args "workers").getD 1 }
  let cfg ← postgres
  let problems ← (Postgres.Typed.prepare cfg [benchCounts.table] migrations).block
  unless problems.isEmpty do
    IO.eprintln s!"benchDb: the database is not ready: {problems}"
    return 1
  let pool ← Postgres.Pool.new cfg { max := (option args "pool").getD 64 }
  let store : Postgres.Typed.Store Request Int64 := { pool, handler }
  let server ← (Postgres.Typed.serve system bridge storePort store config runtimeConfig).block
  IO.println s!"listening on {server.port.getD 0}"
  (← IO.getStdout).flush
  Lanes.block server.wait
  return 0
