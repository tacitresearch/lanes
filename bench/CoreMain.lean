/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import PerCore.Loop

/-! The application of `bench/LanesDb.lean` and a hello-world, served by a loop a core
(`PerCore.serve`, issue #403): `benchCore [port] threads=N pg=K`, PostgreSQL at
`LANES_POSTGRES=host:port` when `K`, a thread's connections to it, is not 0. With
`PERCORE_CHECK` set, each thread says at its first answer who counts the references to what it
holds (`PerCore.Sys.owner`).

`GET /` is a transaction with no operation, which sends PostgreSQL nothing. `GET /read/<k>` and
`GET /write/<k>` are `bench/LanesDb.lean`'s. -/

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
  | hello
  | read (connection : Nat)
  | write (connection : Nat)
  deriving DecidableEq, Repr, Hashable

inductive Answer where
  | hello
  | value (value : Int64)
  deriving DecidableEq, Repr, Hashable

def current (connection : Nat) : Txn Count := do
  let id := Int64.ofNat (rowSpacing * connection)
  return (← benchCounts.get [.int id]).getD { id, value := 0 }

def handler : Handler Request Answer where
  txn
    | .hello => return .hello
    | .read connection => do return .value (← current connection).value
    | .write connection => do
      let c ← current connection
      let c := { c with value := c.value + 1 }
      let _ ← benchCounts.upsert c
      return .value c.value

def helloRoute : Http.Route Unit := .get .root
def readRoute : Http.Route Nat := .get ("read" /> .nat)
def writeRoute : Http.Route Nat := .get ("write" /> .nat)

def bridge : Http.Bridge (Relay.sig Request Answer) where
  decode id request :=
    (Http.dispatch [
      helloRoute.handle fun _ _ => .ok (.request id .hello),
      readRoute.handle fun connection _ => .ok (.request id (.read connection)),
      writeRoute.handle fun connection _ => .ok (.request id (.write connection))
    ] request).getD (.error (.text "not found\n" 404))
  encode
    | .answered id .hello => some (id, .text "hello\n")
    | .answered id (.value value) => some (id, .text s!"{value}\n")
    | .failed id => some (id, .text "failed\n" 503)
    | .unknown id => some (id, .text "unknown\n" 504)
    | .call _ => none

def app : PerCore.App Request Answer := { bridge, handler }

/-- The value of `key=N` among the arguments. -/
def option (args : List String) (key : String) : Option Nat :=
  args.findSome? fun a => (a.dropPrefix? (key ++ "=")).bind (·.toString.toNat?)

/-- `a.b.c.d:port`. -/
def address (spec : String) : Option (UInt32 × UInt16) :=
  match spec.splitOn ":" with
  | [host, port] =>
    match (host.splitOn ".").mapM String.toNat?, port.toNat? with
    | some [a, b, c, d], some port =>
      some ((((a * 256 + b) * 256 + c) * 256 + d).toUInt32, port.toUInt16)
    | _, _ => none
  | _ => none

def main (args : List String) : IO UInt32 := do
  let positional := args.filter (!·.contains '=')
  let port := ((positional.head? >>= String.toNat?).getD 8095).toUInt16
  let threads := (option args "threads").getD 1
  let pgConns := (option args "pg").getD 0
  let mut pgIpv4 : UInt32 := 0
  let mut pgPort : UInt16 := 0
  if pgConns != 0 then
    let spec := (← IO.getEnv "LANES_POSTGRES").getD ""
    let some (ipv4, port) := address spec
      | IO.eprintln s!"benchCore: LANES_POSTGRES={spec} is not a.b.c.d:port"; return 1
    pgIpv4 := ipv4
    pgPort := port
    let cfg : Postgres.Client.Config := {
      host := (spec.splitOn ":").headD "", port, sslmode := .disable
      conn := { user := "lanes_trust", database := "lanes_test" } }
    let problems ← (Postgres.Typed.prepare cfg [benchCounts.table] migrations).block
    unless problems.isEmpty do
      IO.eprintln s!"benchCore: the database is not ready: {problems}"
      return 1
  let check := (← IO.getEnv "PERCORE_CHECK").isSome
  IO.println s!"listening on {port}"
  (← IO.getStdout).flush
  PerCore.serve threads (app := app) fun _ =>
    { port, pgIpv4, pgPort, pgConns, check, pg := { user := "lanes_trust", database := "lanes_test" } }
  return 0
