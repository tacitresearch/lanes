/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Testing
import Lanes.Services.Postgres
import Lanes.Services.Postgres.Testing
import Lanes.Services.Sqlite

/-!
How a binary starts (`Lanes.App`): the public origin it takes from its environment and arguments
(`App.publicOrigin`), the exit codes of `App.run` for a store it serves, for none, and for
arguments it refuses, and, on PostgreSQL, two instances preparing the schema at once, and a table
that differs from the declared one refused at startup.
-/

namespace LanesTests.AppRun

open Lanes Lanes.Db Lanes.Testing

lanes_data structure Item where
  id : Int64
  deriving DecidableEq, Repr, Hashable
  live table items "lanes_app_items" key id

lanes_data schema ItemDb where
  items : items

lanes_data inductive ItemCmd : Type → Type where
  | add : ItemCmd Item
  deriving CmdKind

section HandlerTypes

private abbrev ReadHandler :=
  Http.ReadHandlerM.Of ItemDb String Nat Bool Mem.Breaker.Op
private abbrev Handler :=
  Http.HandlerM.Of ItemDb String ItemCmd Nat Bool Mem.Breaker.Op

-- The same operations elaborate at the right capability. A read cannot issue a
-- command, swap in a cache, or assume a different answer from the outside.
example : Handler (Except String Item) := Http.HandlerM.cmd ItemCmd.add
example : ReadHandler (Rpc.Reply Bool) := Http.HandlerM.call 0 100
example : ReadHandler (Option Mem.Breaker.Ticket) := Http.HandlerM.mem (.allow 0)
example : True := by
  fail_if_success (have : ReadHandler (Except String Item) := Http.HandlerM.cmd ItemCmd.add)
  fail_if_success (have : ReadHandler (Rpc.Reply Nat) := Http.HandlerM.call 0 100)
  let op : Mem.Cache.Op String ByteArray (Option ByteArray) := .get 0 "key"
  fail_if_success (have : ReadHandler (Option ByteArray) := Http.HandlerM.mem op)
  trivial

end HandlerTypes

def runCmd : ∀ {R : Type}, ItemCmd R → TxnM ItemDb String R
  | _, .add => do
    let item : Item := { id := ← DbM.freshId }
    ItemDb.itemsRef.upsert_ item
    return item

def writes : App.Writes ItemDb String ItemCmd where
  commands := { run := runCmd }

/-- `GET /add` adds an item and answers 200: a request that reaches the store and commits. -/
def router (_ : String) : Http.Router ItemDb String ItemCmd :=
  Http.Router.of [Http.SubRouter.mount ({ name := "main", endpoints := [
    Http.Endpoint.writeGet "add" (Http.Route.get (.seg "add")) .anon
      (policy := some { csrf := false, securityHeaders := false })
      fun _ => do
        match ← Http.HandlerM.cmd ItemCmd.add with
        | .ok _ => return Http.Response.text "added"
        | .error e => return Http.Response.text e 500] } :
    Http.SubRouter ItemDb String ItemCmd Unit)]

def migrations : List Db.Migration := [.ofOps "0001_items.sql" [.createTable items.table]]

local instance {ε α : Type} [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

def origin : String := "http://127.0.0.1"

def env (database : Option Secret := none) : App.EnvConfig :=
  { host := "127.0.0.1", origin := some origin, idle_ms := 10000, drain_ms := 1000, database,
    liveKey := none, uses := .live }

def originOf (env : App.EnvConfig) (args : List String) : Except String String :=
  App.publicOrigin App.serverConfig env args

def tests : List (String × Bool) :=
  let bare := { env with origin := none }
  [ ("app: the public origin is the environment's, whatever port the arguments give",
      originOf env ["--memory", "9000"] == .ok origin && originOf env ["0"] == .ok origin),
    ("app: without one, the origin is where it listens: the port argument, a wildcard host as localhost, IPv6 in brackets once",
      originOf bare ["--memory", "9000"] == .ok "http://127.0.0.1:9000"
        && originOf { bare with host := "0.0.0.0" } [] == .ok "http://localhost:8080"
        && originOf { bare with host := "::1" } [] == .ok "http://[::1]:8080"
        && originOf { bare with host := "[::1]" } [] == .ok "http://[::1]:8080"),
    ("app: port 0 needs the environment's origin, and a port out of range or an argument after the port is refused",
      (originOf bare ["0"]).toOption == none
        && originOf env ["99999"] == .error "invalid port '99999' (must be 0..65535)"
        && originOf env ["8080", "extra"] == .error "unexpected argument 'extra' after the port"
        && originOf env ["--memroy", "8080"] == .error "invalid port '--memroy' (must be 0..65535)"),
    ("app: a port of no arguments is the default, and the first argument is read before a second is blamed",
      App.parsePort [] == .ok 8080 && App.parsePort [] 9 == .ok 9 && App.parsePort ["65535"] == .ok 65535
        && App.parsePort ["65536", "x"] == .error "invalid port '65536' (must be 0..65535)") ]

def app : App.Config ItemDb String ItemCmd :=
  { name := "lanes-app-test", migrations, writes, router, env := some env }

/-- `App.run` with `args`, stopped once it has answered `/readyz` and committed `GET /add` on its
store: its exit code, and whether it answered both. -/
def runReady (cfg : App.Config ItemDb String ItemCmd) (args : List String) : IO (UInt32 × Bool) := do
  let ready ← IO.mkRef false
  let code ← App.run
    { cfg with
      waitForStop := some fun running => do
        try
          let r ← Http.Client.fetch running.port { method := .get, path := ["readyz"] }
          let added ← Http.Client.fetch running.port { method := .get, path := ["add"] }
          ready.set (r.status == 200 && added.status == 200 && Testing.text added == "added")
        finally Lanes.block running.stop }
    args
  return (code, ← ready.get)

/-- A second observation would select a different store. Reject before opening, or
open exactly the driver that the initialization step saw, even on a failed open. -/
private def startupTests : IO (List (String × Bool)) := do
  let log ← IO.mkRef ([] : List String)
  let driver : App.LinkedStore ItemDb String := {
    serves := .postgres
    named := fun _ => do
      let first := (← log.get).isEmpty
      log.modify (· ++ ["observe"])
      return first
    withOpened := fun _ _ _ _ _ _ _ => do
      log.modify (· ++ ["open postgres"])
      return .error ["scripted refusal"] }
  let cfg := { app with stores := [driver] }
  let run (args : List String) (refuse : Bool) := do
    log.set []
    let code ← App.run { cfg with prepare := some fun ctx => {
      Resource := Unit
      acquire := do
        let store := if ctx.choice == .postgres then "postgres" else "other"
        log.modify (· ++ [store, ctx.origin.getD "worker"])
        if refuse then return .error ["scripted initialization failure"]
        return .ok ()
      handlers := fun _ => cfg.handlers ctx
      release := fun _ => log.modify (· ++ ["release"]) } } args
    return (code, ← log.get)
  let serve ← run ["0"] false
  let worker ← run ["--worker-only", "0"] false
  let refused ← run ["0"] true
  let invalid ← run ["65536"] false
  let cli ← run ["cli"] false
  return [
    ("startup: observe once, prepare for that choice, then open it",
      serve == (1, ["observe", "postgres", origin, "open postgres", "release"])),
    ("startup: workers see their store and no origin",
      worker == (1, ["observe", "postgres", "worker", "open postgres", "release"])),
    ("startup: failed initialization opens nothing",
      refused == (1, ["observe", "postgres", origin])),
    ("startup: invalid ports and unsupported CLI skip observation and initialization",
      invalid == (2, []) && cli == (2, [])) ]

def live : IO (List (String × Bool)) := do
  let memory ← runReady app ["--memory", "0"]
  let events ← IO.mkRef ([] : List String)
  let listener ← IO.mkRef (none : Option Http.Running)
  let ready (srv : Http.Running) := Http.Client.fetch srv.port { method := .get, path := ["readyz"] }
  let prepared := { app with prepare := some fun ctx => {
    Resource := Unit
    acquire := do events.modify (· ++ ["acquire"]); return .ok ()
    handlers := fun _ => app.handlers ctx
    release := fun _ => do
      if let some srv ← listener.get then
        if (← (ready srv).toBaseIO).toBool then
          events.modify (· ++ ["still serving"])
          Lanes.block srv.stop  -- Clean up even on a regression.
      events.modify (· ++ ["release"]) } }
  let stopped ← try
    discard <| App.run { prepared with waitForStop := some fun srv => do
      listener.set (some srv)
      if (← ready srv).status == 200 then events.modify (· ++ ["client"])
      throw (IO.userError "hook failed") } ["--memory", "0"]
    pure false
  catch e => pure (toString e |>.contains "hook failed")
  let trace ← events.get
  let thrown : Except String Unit ← Testing.withApp app ["--memory", "0"] fun _ =>
    throw (IO.userError "client stopped")
  let refused ← Testing.withApp app ["--memory", "99999"] fun _ => pure ()
  let noStore ← App.run app []
  let badPort ← App.run app ["--memory", "99999"]
  let extra ← App.run app ["--memory", "0", "extra"]
  let badPortNoStore ← App.run app ["99999"]
  let dir ← IO.FS.createTempDir
  let path := (dir / "app.db").toString
  let sqlite ← try
      runReady { app with stores := [Sqlite.App.store], env := some (env (some ⟨s!"sqlite:{path}"⟩)) } ["0"]
    finally
      IO.FS.removeDirAll dir
  return (← startupTests) ++ [
    ("app: a client exception stops the listener before releasing initialization resources once",
      stopped && trace == ["acquire", "client", "release"]),
    ("app: the live test harness reports early refusal and a client exception",
      (refused matches .error _) && (match thrown with | .error why => why.contains "client stopped" | _ => false)),
    ("app: App.run serves --memory and sqlite:, a command committing on the store, and ends with 0 when stopped",
      memory == (0, true) && sqlite == (0, true)),
    ("app: App.run ends with 1 with no store, and with 2 on a bad port or an argument after the port, before choosing a store",
      noStore == 1 && badPort == 2 && extra == 2 && badPortNoStore == 2) ]

def onPostgres : IO (List (String × Bool)) :=
  Postgres.Testing.withServer "app on postgres" fun pg => do
    let files := Db.Migration.postgresFiles migrations
    let reset ← (Postgres.Database.once pg (Postgres.reset ItemDb.schema (files.map (·.1)))).block
    unless reset.isEmpty do return [(s!"app on postgres: reset: {reset}", false)]
    -- Gone, so that both instances below race to make the table of live changes too.
    discard <| (Postgres.Database.once pg do
      discard <| Postgres.Script.statement { sql := "DROP TABLE IF EXISTS lanes_announced" }
      return ([] : List String)).block
    let prepare (schema : Db.Sql.Schema) (liveTables : List String := []) : IO (List String) := do
      let db ← Postgres.Database.open { pool := ← Postgres.Pool.new pg, migrations := files }
      try (db.prepareSchema schema liveTables).block
      finally Lanes.block db.close
    let liveTables := ItemDb.schema.liveTables
    let starts ← [0, 1].mapM fun _ => IO.asTask (prepare ItemDb.schema liveTables)
    let prepared ← starts.mapM fun t => (IO.wait t : IO _)
    let announced ← (Postgres.Database.once pg do
      let r ← Postgres.Script.statement { sql := "SELECT 1 FROM lanes_announced LIMIT 1" }
      return (if (Postgres.Sql.rowsOf r).isSome then [] else ["no lanes_announced"])).block
    let wider := { items.table with columns := items.table.columns ++ [{ name := "extra", ty := .int }] }
    let drift ← prepare [wider]
    return [
      ("app on postgres: two instances of a live table starting at once both run the migrations, make the table of live changes and start",
        liveTables == [items.table.name] && announced.isEmpty
          && prepared.all fun | .ok [] => true | _ => false),
      ("app on postgres: a table that differs from the declared schema is refused at startup",
        !drift.isEmpty) ]

end LanesTests.AppRun
