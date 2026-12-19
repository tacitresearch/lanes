/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Testing
import Lanes.Services.Postgres
import LanesTests.PostgresStore
import LanesTests.PostgresTls

/-!
The typed store's driver on a core's loop (`Lanes/Services/Postgres/IO/Core.lean`) against a
live PostgreSQL, with `LANES_POSTGRES` set: the stores of `LanesTests/PostgresStore.lean`, served by
`Http.serve` and `Http.Site.serve` on `Postgres.Database`, on one loop and asked over HTTP.

A transaction commits and a query reads it, a query's attempt is read only, calls take ids of
two blocks in turn, writes of one row from two connections at once lose no update, and the
counts of the core are the store's. A store whose host is a name is looked up off the loop,
and with `LANES_POSTGRES_TLS` one over TLS is verified and served on the loop.
-/

namespace LanesTests.PostgresCores

open Lanes Lanes.Db Lanes.Http Lanes.Postgres
open LanesTests.PostgresStore (PgStoreDb addTxn countQuery modeQuery modeTxn givenTxn ids)

local instance {S E : Type} [Db.DbState S] : Lanes.CmdKind (Db.TxnM S E) where
  cmdKind _ := "txn"

def asksRouter : Router PgStoreDb String (TxnM PgStoreDb String) :=
  Router.of [SubRouter.mount ({ name := "main", endpoints := [
        Endpoint.writeGet "add" (Route.get (.seg "add")) .anon (policy := some { csrf := false, securityHeaders := false })
          (fun _ => do
            match ← HandlerM.cmd addTxn with
            | .ok n => return Response.text s!"{n}"
            | .error e => return Response.text e 500),
        Endpoint.read "count" (Route.get (.seg "count")) .anon (policy := some { csrf := false, securityHeaders := false })
          (fun _ => do
            match ← HandlerM.query countQuery with
            | .ok s => return Response.text s
            | .error e => return Response.text e 500),
        Endpoint.read "mode" (Route.get (.seg "mode")) .anon (policy := some { csrf := false, securityHeaders := false })
          (fun _ => do
            match ← HandlerM.query modeQuery with
            | .ok s => return Response.text s
            | .error e => return Response.text e 500),
        Endpoint.writeGet "modeOfTransaction" (Route.get (.seg "modeOfTransaction")) .anon (policy := some { csrf := false, securityHeaders := false })
          (fun _ => do
            match ← HandlerM.cmd modeTxn with
            | .ok s => return Response.text s
            | .error e => return Response.text e 500)] } :
      SubRouter PgStoreDb String (TxnM PgStoreDb String) Unit)]

def givesRouter (txn : TxnM PgStoreDb String (List Int64)) : Router PgStoreDb String (TxnM PgStoreDb String) :=
  Router.of [SubRouter.mount ({ name := "main", endpoints := [
        Endpoint.writeGet "ids" (Route.get (.seg "ids")) .anon (policy := some { csrf := false, securityHeaders := false })
          (fun _ => do
            match ← HandlerM.cmd txn with
            | .ok xs => return Response.text s!"{xs}"
            | .error e => return Response.text e 500),
        Endpoint.writeGet "none" (Route.get (.seg "none")) .anon (policy := some { csrf := false, securityHeaders := false })
          (fun _ => do
            match ← HandlerM.cmd txn with
            | .ok xs => return Response.text s!"{xs}"
            | .error e => return Response.text e 500)] } :
      SubRouter PgStoreDb String (TxnM PgStoreDb String) Unit)]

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

def why (postgres : Postgres.Client.Config) : Option String :=
  match Database.address postgres with
  | .ok _ => none
  | .error why => some why

/-- The bytes of the address a target names, or none for a name. -/
def bytes : Except String Database.Target → Option (List UInt8)
  | .ok (.address b) => some b.data.toList
  | .ok (.name _) | .error _ => none

/-- Which applications loops serve (`Database.address`), a condition at a time. -/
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
    ("path: more hosts are on loops via unified HA failover",
      why { clear with moreHosts := [{ host := "10.0.0.6", port := 5432, password := none }] } == none),
    ("path: a kind of server asked for (targetSessionAttrs) is on loops",
      why { clear with targetSessionAttrs := .readWrite } == none) ]

/-- Where nothing listens: a `freshId` without a source fails closed before opening any connection. -/
def nowhere : Postgres.Client.Config := { clear with host := "127.0.0.1", port := 1 }

/-- `freshId` without a `Postgres.Source` fails closed before connecting, and a database or server
whose pool cannot give the runner and each core a connection refuses to start. -/
def refusals : IO (List (String × Bool)) := do
  let pool ← Pool.new nowhere { max := 3 }
  let db ← Database.open { pool, checkout_ms := 500 }
  let noSourceRes ← (PostgresLive.run db "ids" givenTxn).block
  db.close.block
  let noSource := match noSourceRes with
    | .failed why => why.describe.contains "Postgres.Source"
    | _ => false
  let refused (start : IO Unit) : IO Bool := do
    match ← start.toBaseIO with
    | .ok () => return false
    | .error e => return (toString e).contains "lanes: PostgreSQL:"
  let noRunner ← refused do
    (← Database.open { pool := ← Pool.new nowhere { max := 3 }, runner_max := 0 }).close.block
  let small ← Database.open { pool := ← Pool.new nowhere { max := 2 } }
  let tooMany ← refused do
    let server ← Http.serve (Site.serve asksRouter (small.store PgStoreDb String) id)
      { port := 0, cores := 2, offload_max := 0 }
    server.stop.block
  let fits ← refused do
    let server ← Http.serve (Site.serve asksRouter (small.store PgStoreDb String) id)
      { port := 0, cores := 1, offload_max := 0 }
    server.stop.block
  small.close.block
  return [("database: a transaction calling freshId with no source fails closed", noSource),
    ("database: a runner given no connection, or a server with more cores than the pool has connections past the runner's, refuses to start",
      noRunner && tooMany && !fits)]

/-- Serve `asksRouter` on loops backed by `db`: whether the store's driver serves on one core
with zero offload threads, and what `count` answers. -/
def countOn (db : Database) : IO (Bool × Nat × String) := do
  let server ← Http.serve (Site.serve asksRouter (db.store PgStoreDb String) id) { port := 0, cores := 1, offload_max := 0 }
  let at_ := server.port
  let counted ← get at_ "count"
  server.stop.block
  db.close.block
  return (server.cores == 1, counted)

def countWith (cfg : Postgres.Client.Config) : IO (Bool × Nat × String) := do
  countOn (← Database.open { pool := ← Pool.new cfg { max := 2 } })

/-- The store on a loop over TLS, to a PostgreSQL with `LANES_POSTGRES_TLS`: verified against
the test's authority, it is served on the loop and answers; a loop trusting none of it, or
verifying another name, fails the call. -/
def overTls : IO (List (String × Bool)) := do
  let some (port, certs) ← LanesTests.PostgresTls.server
    | return ← Lanes.Testing.skip "postgres over tls on a loop" .postgresTls
  let cfg : Postgres.Client.Config :=
    { Lanes.Postgres.Testing.trust "127.0.0.1" port with
      sslmode := .verifyFull, trust := .file (System.FilePath.mk certs / "ca.pem") }
  let errors ← (LanesTests.PostgresStore.reset cfg).block
  unless errors.isEmpty do return [(s!"postgres over tls on a loop: the table is created: {errors}", false)]
  let (served, counted) ← countWith cfg
  let loop ← Database.open { pool := ← Pool.new { cfg with trust := .system } { max := 2 } }
  let (untrustedServed, untrusted) ← countOn loop
  let misnamed ← Database.open
    { pool := ← Pool.new { cfg with serverName := some "elsewhere.invalid" } { max := 2 } }
  let (misnamedServed, misnamedCount) ← countOn misnamed
  return [
    ("postgres over tls on a loop: a store reached over TLS, the server's certificate verified, is "
      ++ "served on a loop and answers", served && counted.1 == 200),
    ("postgres over tls on a loop: a server whose certificate chains to no trusted authority is "
      ++ "not reached on the loop", untrustedServed && untrusted.1 != 200),
    ("postgres over tls on a loop: a server whose certificate is for another name is not reached "
      ++ "on the loop", misnamedServed && misnamedCount.1 != 200) ]

/-- A host given as a name, `localhost`: looked up off the loop, and served on it; a name that
is not there finds no address. -/
def named (base : Postgres.Client.Config) : IO (List (String × Bool)) := do
  let name := "localhost"
  if (← Postgres.lookupHost name) != some (ByteArray.mk #[127, 0, 0, 1]) then
    return ← Lanes.Testing.skip "postgres on a loop by name: localhost at 127.0.0.1" .network
  let cfg := { base with host := name }
  let (served, counted) ← countWith cfg
  return [
    ("postgres on a loop by name: a store whose host is a name is looked up off the loop, served on "
      ++ "it, and answers", served && counted.1 == 200),
    ("postgres on a loop by name: a name that is not there finds no address",
      (← Postgres.lookupHost "no-such-host.invalid").isNone) ]

/-- Lookups of a name, the first finding an address and every later one none: the address
found is kept, the name is looked up again, and no more once the core is done. -/
def keptAddress : IO (List (String × Bool)) := do
  let first := ByteArray.mk #[127, 0, 0, 1]
  let looked ← IO.mkRef 0
  let look : BaseIO (Option ByteArray) := do
    let n ← looked.modifyGet fun n => (n, n + 1)
    return if n == 0 then some first else none
  let address ← IO.mkRef (none : Option ByteArray)
  let done ← IO.mkRef false
  let task ← Postgres.spawnLookups look 1 address done
  let mut waited := 0
  while (← looked.get) < 3 && waited < 5000 do
    IO.sleep 10
    waited := waited + 10
  let again := (← looked.get) ≥ 3
  done.set true
  discard <| IO.wait task
  let atDone ← looked.get
  IO.sleep 200
  let lastAddress ← address.get
  let lookedAtEnd ← looked.get
  return [
    ("postgres on a loop by name: a name is looked up again, and a lookup that finds none keeps "
      ++ "the address found before", again && lastAddress == some first),
    ("postgres on a loop by name: lookups end once the core is done", lookedAtEnd == atDone)]

def live : IO (List (String × Bool)) := do
  let some base ← LanesTests.PostgresLive.server
    | return ← Lanes.Testing.skip "postgres on a loop" .postgres
  let cfg := base
  let errors ← (LanesTests.PostgresStore.reset cfg).block
  unless errors.isEmpty do return [(s!"postgres on a loop: the table is created: {errors}", false)]
  let counts ← Lanes.Db.Counts.new
  let db ← Database.open { pool := ← Pool.new cfg { max := 2 }, counts := some counts }
  let server ← Http.serve (Site.serve asksRouter (db.store PgStoreDb String) id)
    { port := 0, cores := 1, offload_max := 0 }
  let at_ := server.port
  let served := server.cores == 1
  let added ← get at_ "add"
  let counted ← get at_ "count"
  let mode ← get at_ "mode"
  let modeOfTransaction ← get at_ "modeOfTransaction"
  let first ← IO.asTask (prio := .dedicated) (adds at_ 20)
  let second ← adds at_ 20
  let committed := second + (← IO.ofExcept (← IO.wait first))
  let after ← get at_ "count"
  let snap ← counts.read
  let tally := snap.get "txn"
  let countTally := snap.get "count"
  let modeTally := snap.get "mode"
  server.stop.block
  db.close.block
  let giving ← Database.open { pool := ← Pool.new cfg { max := 3 }, source := some (⟨ids⟩ : Postgres.Source) }
  let server ← Http.serve (Site.serve (givesRouter givenTxn) (giving.store PgStoreDb String) id)
    { port := 0, cores := 1, offload_max := 0 }
  let at_ := server.port
  let mut given := []
  for _ in [0:8] do given := given ++ [(← get at_ "ids").2]
  server.stop.block
  giving.close.block
  -- A source whose sequence is not there: a call that took an id from it would fail.
  let missing : Postgres.Source := ⟨{ name := "lanes_no_such_ids" }⟩
  let noneTxn : TxnM PgStoreDb String (List Int64) := pure []
  let noneDb ← Database.open { pool := ← Pool.new cfg { max := 2 }, source := some missing }
  let onTasks ← ((noneDb.store _ _).txn "none" (← Moment.read) noneTxn).block
  let server ← Http.serve (Site.serve (givesRouter noneTxn) (noneDb.store PgStoreDb String) id)
    { port := 0, cores := 1, offload_max := 0 }
  let at_ := server.port
  let onLoop ← get at_ "none"
  let servedNone := server.cores == 1
  server.stop.block
  noneDb.close.block
  return (← named base) ++ [
    ("postgres on a loop: a store in the clear at an address is served on a loop",
      served),
    ("postgres on a loop: a transaction commits, and a query reads what it wrote",
      added == (200, "1") && counted == (200, "1")),
    ("postgres on a loop: a query's call runs in a read-only transaction, and a transaction's does not",
      mode == (200, "on") && modeOfTransaction == (200, "off")),
    ("postgres on a loop: writes of one row from two connections at once lose no update",
      after == (200, s!"{1 + committed}") && committed ≥ 20),
    ("postgres on a loop: the counts are the core's: every call, its attempts, commits, and per-endpoint queries",
      tally.calls == 42 && tally.committed == 2 + committed && tally.calls ≤ tally.attempts
        && tally.attempts == tally.committed + tally.conflicts
        && countTally.calls == 2 && countTally.committed == 2
        && modeTally.calls == 1 && modeTally.committed == 1),
    ("postgres on a loop: calls one after another take ids of two blocks in turn, a block fetched when one is used up",
      given == ["[1, 5]", "[2, 6]", "[3, 7]", "[4, 8]", "[9, 13]", "[10, 14]", "[11, 15]", "[12, 16]"]),
    ("postgres store: a call that takes no id draws none from the store's source, on tasks and on a loop",
      onTasks == .ok [] && onLoop == (200, "[]") && servedNone) ]

/-- The pool on a server: a database is closed with a connection idle, and with one out and a
call waiting; the runner and a core each hold a connection of their own. -/
def pooled : IO (List (String × Bool)) := do
  let some base ← LanesTests.PostgresLive.server
    | return ← Lanes.Testing.skip "postgres pool on a server" .postgres
  let cfg := base
  let errors ← (LanesTests.PostgresStore.reset cfg).block
  unless errors.isEmpty do return [(s!"postgres pool on a server: the table is created: {errors}", false)]
  let eventually (done : IO Bool) : IO Bool := do
    for _ in [0:300] do
      if ← done then return true
      IO.sleep 10
    return false
  let pid := Script.statement { sql := "SELECT pg_backend_pid()::text" }
  let db ← Database.open { pool := ← Pool.new cfg { max := 1, waiting_max := 2 } }
  let .ok first ← (db.script pid).block
    | return [("postgres pool on a server: a connection opens", false)]
  let .ok next ← (db.script pid).block
    | return [("postgres pool on a server: a connection opens", false)]
  let idle ← eventually (return (← db.connections) == 1)
  db.close.block
  let closedIdle := (← db.connections) == 0
  -- Close is told once the server runs the held statement and the waiter's call is on the
  -- runner, each seen, not guessed from a sleep. The held statement, outside a transaction, may
  -- have taken effect when its connection is closed: its call ends `unknown`, never `failed`
  -- (`Postgres.scriptMayCommit`). The waiter never had a connection: it fails.
  -- The sleep outlasts both waits below. The server sleeps on after the connection closes, so
  -- the observer finds the statement's backend by its exact text, tagged for this run, and
  -- ends it, whatever is thrown.
  let heldSql := s!"SELECT pg_sleep(30)::text || ' lanes-held-{← IO.rand 0 1000000000}'"
  let isHeld := s!"query = '{heldSql.replace "'" "''"}'"
  let observer ← Database.open { pool := ← Pool.new cfg { max := 1 } }
  let counts ← Lanes.Db.Counts.new
  let out ← Database.open
    { pool := ← Pool.new cfg { max := 1, waiting_max := 2 }, attempts_max := 1, counts := some counts }
  let heldPid ← IO.mkRef (none : Option Nat)
  let closedOut ← try
      let held ← IO.asTask (prio := .dedicated)
        (out.script (Script.statement { sql := heldSql })).block
      let running := Script.statement
        { sql := s!"SELECT pid::text FROM pg_stat_activity WHERE {isHeld} AND state = 'active'" }
      let sent ← eventually do
        match ← (observer.script running).block with
        | .ok reply =>
          match (Sql.rowsOf reply).map (·.rows) with
          | some [[some p]] => heldPid.set p.toNat?; return p.toNat?.isSome
          | _ => return false
        | _ => return false
      let waiter ← IO.asTask (prio := .dedicated)
        (out.attempt (E := Empty) (.committed <$> pid) (kind := "waiter")).block
      let waits ← eventually (return ((← counts.read).get "waiter").calls == 1)
      out.close.block
      let heldLost := match ← IO.wait held with
        | .ok (.unknown why) => why == Outcome.lostCommit
        | .ok _ | .error _ => false
      let waiterFailed := match ← IO.wait waiter with
        | .ok (.failed .unavailable) => true
        | .ok _ | .error _ => false
      let connections ← out.connections
      pure (sent && waits && heldLost && waiterFailed && connections == 0)
    finally
      -- On a throw before the close above; after it, a second close does nothing.
      out.close.block
      let which := match ← heldPid.get with
        | some p => s!"pid = {p}"
        | none => isHeld
      discard <| (observer.script (Script.statement
        { sql := s!"SELECT pg_terminate_backend(pid)::text FROM pg_stat_activity WHERE {which}" })).block
      observer.close.block
  let both ← Database.open { pool := ← Pool.new cfg { max := 2, waiting_max := 2 } }
  let server ← Http.serve (Site.serve asksRouter (both.store PgStoreDb String) id)
    { port := 0, cores := 1, offload_max := 0 }
  let onCore ← get server.port "count"
  let onEngine ← (both.script pid).block
  let connections ← both.connections
  let ownEach := onEngine matches .ok _ && connections == 1
  let onCoreAgain ← (get server.port "count").toBaseIO
  server.stop.block
  both.close.block
  return [
    ("postgres pool on a server: the runner's one connection, idle, serves its next call",
      idle && first == next),
    ("postgres pool on a server: close closes the idle connection and gives its room back",
      closedIdle),
    ("postgres pool on a server: close leaves the call whose statement was sent unknown, fails the one waiting, and gives the room back",
      closedOut),
    ("postgres pool on a server: a core and the runner each call on a connection of their own",
      onCore.1 == 200 && ownEach && (onCoreAgain.toOption.map (·.1)) == some 200) ]

/-- A pool at the bound of two cores and one past it, each on a database whose runner holds a
connection, as `bench/LanesDb.lean` serves one after its schema's check: at the bound, the
runner's one connection and one for each core, it serves on both; one past it, `Http.serve`
refuses and says why with the pool's `max`, the runner's, the cores and what they need, and the
database answers on the runner's connection still and closes with no connection left. -/
def slices : IO (List (String × Bool)) := do
  let some cfg ← LanesTests.PostgresLive.server
    | return ← Lanes.Testing.skip "postgres pool slices on a server" .postgres
  let errors ← (LanesTests.PostgresStore.reset cfg).block
  unless errors.isEmpty do return [(s!"postgres pool slices: the table is created: {errors}", false)]
  let cores := 2
  let config : ServerConfig := { port := 0, cores, offload_max := 0 }
  let pid := Script.statement { sql := "SELECT pg_backend_pid()::text" }
  let atBound ← Database.open { pool := ← Pool.new cfg { max := 1 + cores } }
  let served ← try
      let ran ← (atBound.script pid).block
      let server ← Http.serve (Site.serve asksRouter (atBound.store PgStoreDb String) id) config
      let counted ← (List.range cores).mapM fun _ => get server.port "count"
      server.stop.block
      pure (ran matches .ok _ && server.cores == cores && counted.all (· == (200, "0")))
    finally atBound.close.block
  let short ← Database.open { pool := ← Pool.new cfg { max := cores } }
  let (refusal, same, closed) ← try
      let before ← (short.script pid).block
      let refusal ← match ← (Http.serve (Site.serve asksRouter (short.store PgStoreDb String) id) config).toBaseIO with
        | .ok server => server.stop.block; pure none
        | .error e => pure (some (toString e))
      let after ← (short.script pid).block
      let same := match before, after with
        | .ok b, .ok a => (Sql.rowsOf b).map (·.rows) == (Sql.rowsOf a).map (·.rows)
        | _, _ => false
      short.close.block
      pure (refusal, same, (← short.connections) == 0)
    finally short.close.block
  let names := refusal.any fun why =>
    ["lanes: PostgreSQL: Pool.Config.max is 2", "the runner's 1", "each of 2 cores", "need 3"].all
      fun (part : String) => why.contains part
  return [
    ("postgres pool slices: the runner's one connection and one for each of two cores serve on both",
      served),
    ("postgres pool slices: one connection fewer, the server refuses and says why: the pool's max, the runner's, the cores and what they need",
      names),
    ("postgres pool slices: after a server refused, the database answers on the runner's connection and closes with none left",
      same && closed) ]

end LanesTests.PostgresCores
