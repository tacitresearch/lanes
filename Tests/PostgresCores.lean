/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import Tests.PostgresStore
import Tests.PostgresTls

/-!
The typed store's driver on a core's loop (`Lanes/Services/Postgres/IO/Core.lean`) against a
live PostgreSQL, with `LANES_POSTGRES` set: the stores of `Tests/PostgresStore.lean`, served by
`Http.serveProgram` on `Postgres.Database`, on one loop and asked over HTTP.

A transaction commits and a query reads it, a query's attempt is read only, calls take ids of
two blocks in turn, writes of one row from two connections at once lose no update, and the
counts of the core are the store's. A store whose host is a name is looked up off the loop,
and with `LANES_POSTGRES_TLS` one over TLS is verified and served on the loop.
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

def why (postgres : Postgres.Client.Config) (config : ServerConfig := {}) : Option String :=
  match Http.loopsServe config *> Database.address postgres with
  | .ok _ => none
  | .error why => some why

/-- The bytes of the address a target names, or none for a name. -/
def bytes : Except String Typed.Target → Option (List UInt8)
  | .ok (.address b) => some b.data.toList
  | .ok (.name _) | .error _ => none

/-- Which applications loops serve (`Http.loopsServe`, `Database.address`), a condition at a time. -/
def paths : List (String × Bool) :=
  [ ("path: PostgreSQL in the clear at an IPv4 address, a server that asks nothing more: loops",
      bytes (Database.address clear) == some [10, 0, 0, 5]),
    ("path: localhost is this machine's address, and an IPv6 address is 16 bytes",
      bytes (Database.address { clear with host := "localhost" }) == some [127, 0, 0, 1]
        && (bytes (Database.address { clear with host := "::1" })).map (·.length) == some 16),
    ("path: a remote PostgreSQL, reached with TLS unless told otherwise, is on loops",
      why { host := "10.0.0.5", conn := clear.conn } == none),
    ("path: a host that is a name is on loops, looked up as a name",
      why { clear with host := "db.internal" } == none
        && (match Database.address { clear with host := "db.internal" } with
            | .ok (.name n) => n == "db.internal"
            | .ok (.address _) | .error _ => false)),
    ("path: more hosts are on tasks",
      why { clear with moreHosts := [{ host := "10.0.0.6", port := 5432, password := none }] }
        == some "PostgreSQL has more than one host"),
    ("path: a kind of server asked for is on tasks",
      why { clear with targetSessionAttrs := .readWrite } == some "a kind of PostgreSQL server is asked for"),
    ("path: a server with TLS is on loops", why clear { tls := some { cert := "c", key := "k" } } == none),
    ("path: streams are on tasks",
      why clear { streams := some fun _ => true } == some "requests may stream") ]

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

/-- A store that starts on `ready` and runs its loops on `loop`: what the loop alone decides. -/
structure Split where
  ready : Database
  loop : Database

instance : Http.WebStore Split where
  lifetime _ := .durable
  start s p := s.ready.start p
  loops s p := s.loop.loops p
  metrics _ := pure []

/-- A program served on loops on `db`: how it is served, and what `count` answers. -/
def countOn {S : Type} [Http.WebStore S] (db : S) : IO (Http.Served × Nat × String) := do
  let program : Db.Program Ask String :=
    { schema := [], handler := asked, queries, kind := fun q => if q matches .add then "add" else "asked" }
  let .ok server ← (Http.serveProgram asks db program { port := 0, cores := 1 }).block
    | return (.tasks "the program does not start", 0, "")
  let some at_ := server.port | return (.tasks "no port", 0, "")
  let counted ← get at_ "count"
  server.stop.block
  return (server.served, counted)

def countWith (cfg : Postgres.Client.Config) : IO (Http.Served × Nat × String) := do
  countOn ({ pool := ← Pool.new cfg { max := 2 } } : Database)

/-- The store on a loop over TLS, to a PostgreSQL with `LANES_POSTGRES_TLS`: verified against
the test's authority, it is served on the loop and answers; a loop trusting none of it, or
verifying another name, fails the call. -/
def overTls : IO (List (String × Bool)) := do
  let some (port, certs) ← Tests.PostgresTls.server
    | return ← Lanes.Testing.skip "postgres over tls on a loop" .postgresTls
  let cfg : Postgres.Client.Config :=
    { Tests.PostgresLive.config "127.0.0.1" port "lanes_trust" none with
      sslmode := .verifyFull, trust := .file (System.FilePath.mk certs / "ca.pem") }
  let errors ← (Tests.PostgresStore.reset cfg).block
  unless errors.isEmpty do return [(s!"postgres over tls on a loop: the table is created: {errors}", false)]
  let (served, counted) ← countWith cfg
  let ready : Database := { pool := ← Pool.new cfg { max := 2 } }
  let loop : Database := { pool := ← Pool.new { cfg with trust := .system } { max := 2 } }
  let (untrustedServed, untrusted) ← countOn ({ ready, loop } : Split)
  let misnamed : Database :=
    { pool := ← Pool.new { cfg with serverName := some "elsewhere.invalid" } { max := 2 } }
  let (misnamedServed, misnamedCount) ← countOn ({ ready, loop := misnamed } : Split)
  return [
    ("postgres over tls on a loop: a store reached over TLS, the server's certificate verified, is "
      ++ "served on a loop and answers", served == .loops 1 && counted.1 == 200),
    ("postgres over tls on a loop: a server whose certificate chains to no trusted authority is "
      ++ "not reached on the loop", untrustedServed == .loops 1 && untrusted.1 != 200),
    ("postgres over tls on a loop: a server whose certificate is for another name is not reached "
      ++ "on the loop", misnamedServed == .loops 1 && misnamedCount.1 != 200) ]

/-- A host given as a name, `localhost`: looked up off the loop, and served on it; a name that
is not there finds no address. -/
def named (host : String) (port : UInt16) : IO (List (String × Bool)) := do
  let name := "localhost"
  if (← Typed.lookup name) != some (ByteArray.mk #[127, 0, 0, 1]) then
    return ← Lanes.Testing.skip "postgres on a loop by name: localhost at 127.0.0.1" .network
  let cfg := { Tests.PostgresLive.config host port "lanes_trust" none with host := name }
  let (served, counted) ← countWith cfg
  return [
    ("postgres on a loop by name: a store whose host is a name is looked up off the loop, served on "
      ++ "it, and answers", served == .loops 1 && counted.1 == 200),
    ("postgres on a loop by name: a name that is not there finds no address",
      (← Typed.lookup "no-such-host.invalid").isNone) ]

/-- Lookups of a name, the first finding an address and every later one none: the address
found is kept, the name is looked up again, and no more once the core is done; an address is
never looked up. -/
def keptAddress : IO (List (String × Bool)) := do
  let first := ByteArray.mk #[127, 0, 0, 1]
  let looked ← IO.mkRef 0
  let look : String → BaseIO (Option ByteArray) := fun _ => do
    let n ← looked.modifyGet fun n => (n, n + 1)
    return if n == 0 then some first else none
  let done ← IO.mkRef false
  let address ← Typed.resolving look (.name "db") 1 done
  let mut waited := 0
  while (← looked.get) < 3 && waited < 5000 do
    IO.sleep 10
    waited := waited + 10
  let again := (← looked.get) ≥ 3
  done.set true
  IO.sleep 300
  let atDone ← looked.get
  IO.sleep 300
  let byAddress ← IO.mkRef 0
  let _ ← Typed.resolving (fun _ => do byAddress.modify (· + 1); pure none) (.address first) 1 done
  return [
    ("postgres on a loop by name: a name is looked up again, and a lookup that finds none keeps "
      ++ "the address found before", again && (← address.get) == some first),
    ("postgres on a loop by name: lookups end once the core is done", (← looked.get) == atDone),
    ("postgres on a loop by name: an address is not looked up", (← byAddress.get) == 0)]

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
  return (← named host port) ++ [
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
