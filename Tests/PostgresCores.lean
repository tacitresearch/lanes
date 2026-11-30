/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import Tests.PostgresStore

/-!
The typed store's driver on a core's loop (`Lanes/Services/Postgres/IO/Core.lean`) against a
live PostgreSQL, with `LANES_POSTGRES` set: the stores of `Tests/PostgresStore.lean`, served by
`Http.serveProgram` on `Postgres.Database`, on one loop and asked over HTTP.

A transaction commits and a query reads it, a query's attempt is read only, calls take ids of
two blocks in turn, writes of one row from two connections at once lose no update, and the
counts of the core are the store's.
-/

namespace Tests.PostgresCores

open Lanes Lanes.Db Lanes.Http Lanes.Postgres
open Tests.PostgresStore (Ask asked queries given ids)

def asks : Bridge (Relay.sig Ask String) where
  decode id request :=
    match request.path with
    | ["add"] => .ok (.request id .add)
    | ["count"] => .ok (.request id .count)
    | ["mode"] => .ok (.request id .mode)
    | ["modeOfTransaction"] => .ok (.request id .modeOfTransaction)
    | _ => .error (.text "not found\n" 404)
  encode
    | .answered id a => some (id, .text a)
    | .failed id => some (id, .text "failed" 503)
    | .unknown id => some (id, .text "unknown" 504)
    | .call _ => none

def gives : Bridge (Relay.sig Unit (List Int64)) where
  decode id _ := .ok (.request id ())
  encode
    | .answered id a => some (id, .text s!"{a}")
    | .failed id => some (id, .text "failed" 503)
    | .unknown id => some (id, .text "unknown" 504)
    | .call _ => none

def get (port : UInt16) (path : String) : IO (Nat × String) := do
  let r ← Client.fetch port { method := .get, path := [path] }
  return (r.status, (String.fromUTF8? r.body).getD "")

/-- `n` requests for `add`, one after another on connections of its own: how many committed. -/
def adds (port : UInt16) (n : Nat) : IO Nat := do
  let mut committed := 0
  for _ in [0:n] do
    if (← get port "add").1 == 200 then committed := committed + 1
  return committed

def clear : Postgres.Client.Config :=
  { host := "10.0.0.5", sslmode := .disable, conn := { user := "u", database := "d" } }

def why (postgres : Postgres.Client.Config) (config : ServerConfig := {}) (arrives : Bool := false) :
    Option String :=
  match Http.loopsServe config arrives *> Database.address postgres with
  | .ok _ => none
  | .error why => some why

/-- Which applications loops serve (`Http.loopsServe`, `Database.address`), a condition at a time. -/
def paths : List (String × Bool) :=
  [ ("path: PostgreSQL in the clear at an IPv4 address, a server that asks nothing more: loops",
      (Database.address clear).toOption.map (·.data.toList) == some [10, 0, 0, 5]),
    ("path: localhost is this machine's address, and an IPv6 address is 16 bytes",
      (Database.address { clear with host := "localhost" }).toOption.map (·.data.toList)
          == some [127, 0, 0, 1]
        && (Database.address { clear with host := "::1" }).toOption.map (·.size) == some 16),
    ("path: a remote PostgreSQL is reached with TLS unless told otherwise, so it is on tasks",
      why { host := "10.0.0.5", conn := clear.conn } == some "PostgreSQL is reached with TLS"),
    ("path: a host that is a name is on tasks",
      why { clear with host := "db.internal" } == some "PostgreSQL's host is a name"),
    ("path: more hosts are on tasks",
      why { clear with moreHosts := [{ host := "10.0.0.6", port := 5432, password := none }] }
        == some "PostgreSQL has more than one host"),
    ("path: a kind of server asked for is on tasks",
      why { clear with targetSessionAttrs := .readWrite } == some "a kind of PostgreSQL server is asked for"),
    ("path: a server with TLS is on tasks",
      why clear { tls := some { cert := "c", key := "k" } } == some "the server has TLS"),
    ("path: streams are on tasks",
      why clear { streams := some fun _ => true } == some "requests may stream"),
    ("path: arrive is on tasks",
      why clear {} true == some "requests have work in IO before they enter (arrive)") ]

/-- Where nothing listens: a `start` that got past its check of ids would fail to connect. -/
def nowhere : Postgres.Client.Config := { clear with host := "127.0.0.1", port := 1 }

/-- A call of five ids, more than a block of `ids` (4). -/
def five : Handler Unit (List Int64) where
  ids := 5
  txnAt _ _ := .pure []

/-- Whether `start` refuses `program` on `db` for its ids, and `loops` says the same. -/
def refusesIds (db : Database) (program : Db.Program Unit (List Int64)) : IO Bool := do
  let refused := match ← (Db.Store.start db program).block with
    | .error [why] => why == db.tooManyIds program
    | _ => false
  let onLoops := match db.loops program with
    | .error why => why == db.tooManyIds program
    | .ok _ => false
  return refused && onLoops

/-- `start` refuses, before it connects, a program whose calls take more ids than a block of the
store's source: with no source, and with one of a small block. `loops` says why such a program
does not run on loops, and gives a program that fits at most as many cores as the pool has
connections. -/
def refusals : IO (List (String × Bool)) := do
  let pool ← Pool.new nowhere { max := 3 }
  let noSource ← refusesIds { pool } { schema := [], handler := given }
  let small : Database := { pool, source := some (← Typed.Source.new ids) }
  let smallBlock ← refusesIds small { schema := [], handler := five }
  let capped := match small.loops ({ schema := [], handler := given } : Db.Program Unit (List Int64)) with
    | .ok l => l.cores_max == some 3
    | .error _ => false
  return [("database: a program whose calls take ids from no source is refused, and not served", noSource),
    ("database: a program whose calls take more ids than a block of its source is refused, and not served",
      smallBlock),
    ("database: on loops a program is served on at most as many cores as the pool has connections", capped)]

def live : IO (List (String × Bool)) := do
  let some (host, port) ← Tests.PostgresLive.server
    | return ← Lanes.Testing.skip "postgres on a loop" .postgres
  let cfg := Tests.PostgresLive.config host port "lanes_trust" none
  let errors ← (Tests.PostgresStore.reset cfg).block
  unless errors.isEmpty do return [(s!"postgres on a loop: the table is created: {errors}", false)]
  let counts ← Lanes.Db.Counts.new
  let db : Database := { pool := ← Pool.new cfg { max := 2 }, counts := some counts }
  let program : Db.Program Ask String :=
    { schema := [], handler := asked, queries, kind := fun q => if q matches .add then "add" else "asked" }
  let .ok server ← (Http.serveProgram asks db program { port := 0, cores := 1 }).block
    | return [("postgres on a loop: the program starts", false)]
  let some at_ := server.port | return [("postgres on a loop: the server reports its port", false)]
  let served := server.served
  let added ← get at_ "add"
  let counted ← get at_ "count"
  let mode ← get at_ "mode"
  let modeOfTransaction ← get at_ "modeOfTransaction"
  let first ← IO.asTask (prio := .dedicated) (adds at_ 20)
  let second ← adds at_ 20
  let committed := second + (← IO.ofExcept (← IO.wait first))
  let after ← get at_ "count"
  let tally := (← counts.read).get "add"
  server.stop.block
  let giving : Database := { pool := ← Pool.new cfg { max := 2 }, source := some (← Typed.Source.new ids) }
  let .ok server ← (Http.serveProgram gives giving { schema := [], handler := given } { port := 0, cores := 1 }).block
    | return [("postgres on a loop: the program with ids starts", false)]
  let some at_ := server.port | return [("postgres on a loop: the server reports its port", false)]
  let mut given := []
  for _ in [0:8] do given := given ++ [(← get at_ "ids").2]
  server.stop.block
  -- A source whose sequence is not there: a call that took an id from it would fail.
  let missing ← Typed.Source.new { name := "lanes_no_such_ids" }
  let none_ : Db.Program Unit (List Int64) := { schema := [], handler := { txn := fun _ => .pure [] } }
  let driver : Typed.Driver Unit (List Int64) :=
    { pool := ← Pool.new cfg { max := 2 }, handler := none_.handler, source := some missing
      fits := Nat.zero_le _ }
  let onTasks ← (driver.call ()).block
  let calls : Db.Calls none_ := { call := driver.call }
  let toLoops := (Database.address cfg).map fun a =>
    ({ cores_max := some 1, backend := driver.backend a } : Http.Loops none_)
  let server ← (Http.serveCalls gives calls toLoops { port := 0, cores := 1 }).block
  let some at_ := server.port | return [("postgres on a loop: the server reports its port", false)]
  let onLoop ← get at_ "none"
  let servedNone := server.served
  server.stop.block
  return [
    ("postgres on a loop: a store in the clear at an address is served on a loop",
      served == .loops 1),
    ("postgres on a loop: a transaction commits, and a query reads what it wrote",
      added == (200, "1") && counted == (200, "1")),
    ("postgres on a loop: a query's call runs in a read-only transaction, and a transaction's does not",
      mode == (200, "on") && modeOfTransaction == (200, "off")),
    ("postgres on a loop: writes of one row from two connections at once lose no update",
      after == (200, s!"{1 + committed}") && committed ≥ 20),
    ("postgres on a loop: the counts are the core's: every call, its attempts and the commits",
      tally.calls == 41 && tally.committed == 1 + committed && tally.calls ≤ tally.attempts
        && tally.attempts == tally.committed + tally.conflicts),
    ("postgres on a loop: calls one after another take ids of two blocks in turn, a block fetched when one is used up",
      given == ["[1, 2]", "[5, 6]", "[3, 4]", "[7, 8]", "[9, 10]", "[13, 14]", "[11, 12]", "[15, 16]"]),
    ("postgres store: a call that takes no id draws none from the store's source, on tasks and on a loop",
      onTasks == .committed [] && onLoop == (200, "[]") && servedNone == .loops 1) ]

end Tests.PostgresCores
