/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.AppSpec
public import Lanes.Web.IO.Jobs
public import Lanes.Web.IO.Router.Serve

/-! Starting a server binary: environment settings, the store backend, and `App.run`, which starts everything an `App.Spec` writes with and nothing else. -/

public section

namespace Lanes.Http

open Lanes.Db Std.Async

universe v

/-- Standard environment settings shared by Lanes server binaries. -/
structure App.EnvConfig where
  host : String
  origin : Option String
  idle_ms : Nat
  drain_ms : Nat
  database : Option Secret
  liveKey : Option Secret

/-- `Environment.Reader` for `App.EnvConfig` (`LANES_HOST`, `LANES_ORIGIN`, `LANES_IDLE_MS`,
`LANES_DRAIN_MS`, `DATABASE_URL`, `LANES_LIVE_KEY`). -/
def App.envReader : Environment.Reader App.EnvConfig := do
  return {
    host := ← Environment.get "LANES_HOST" "127.0.0.1" (doc := "Listen address (0.0.0.0 behind a load balancer).")
    origin := ← Environment.opt "LANES_ORIGIN" (doc := "Public origin for same-origin CSRF checks.")
    idle_ms := ← Environment.get "LANES_IDLE_MS" 10000 (doc := "Idle connection timeout in ms.")
    drain_ms := ← Environment.get "LANES_DRAIN_MS" 10000 (doc := "Graceful shutdown drain timeout in ms.")
    database := ← Environment.secret? "DATABASE_URL" (doc := "postgresql:// URI, libpq conninfo, or sqlite:PATH.")
    liveKey := ← Environment.secret? "LANES_LIVE_KEY" (doc := "Shared HMAC key for multi-instance /_lanes/live.") }

/-- Parse an optional CLI port argument (defaulting to `defaultPort`). -/
def App.parsePort (args : List String) (defaultPort : UInt16 := 8080) : Except String UInt16 :=
  match args with
  | [] => .ok defaultPort
  | raw :: _ =>
    match raw.toNat? with
    | some p => if p < 65536 then .ok p.toUInt16 else .error s!"invalid port '{raw}' (must be 0..65535)"
    | none => .error s!"invalid port '{raw}' (must be 0..65535)"

/-- Resolve the public origin for same-origin CSRF checks. Ephemeral port `0` requires an explicit
`origin` because the bound port is unknown before listening. -/
def App.defaultOrigin (server : ServerConfig) (origin : Option String) : Except String String :=
  match origin with
  | some o => .ok o
  | none =>
    if server.port == 0 then
      .error "origin is required when server.port is 0 (set LANES_ORIGIN or pass origin)"
    else
      let host := if server.host == "0.0.0.0" || server.host == "::" then "localhost" else server.host
      .ok s!"http://{host}:{server.port}"

end Lanes.Http

namespace Lanes.App

open Lanes.Http Std.Async

/-- A database a binary links (PostgreSQL, SQLite) for `Lanes.App.withStore` and `Lanes.App.run`,
and the choice it serves. Services provide these independently so PostgreSQL-only apps never link
SQLite. -/
structure StoreBackend (S E : Type) [Db.Tables S] where
  serves : Db.Linked
  named : String → IO Bool := fun _ => pure false
  naming : String := ""
  /-- Open the store at the location (conninfo or path) for a server of `cores` cores, verify or
  migrate the schema, and run the body on it. -/
  withOpened : String → Db.Schema → List String → Db.Counts → (cores : Nat) →
    (Db.Store S E → Db.Announcements → IO UInt32) → IO (Except (List String) UInt32)

/-- Open the store selected by `args` / `conninfo` (`--memory`, or the one of `stores` serving
`sqlite:PATH` or PostgreSQL), verify/migrate `schema`, run `body` with the choice made, and always
close the store on exit. -/
def withStore {S E : Type} [Db.Tables S]
    (appName : String) (schema : Db.Schema)
    (args : List String) (conninfo : String)
    (stores : List (StoreBackend S E))
    (liveTables : List String := schema.map (·.name))
    (cores : Nat)
    (body : Db.Choice → List String → Db.Store S E → Db.Announcements → Db.Counts → IO UInt32) :
    IO UInt32 := do
  let fail (ps : List String) : IO UInt32 := do
    for p in ps do IO.eprintln s!"{appName}: {p}"
    return 1
  let database := stores.find? (·.serves == .database)
  let named ← match database with
    | some pg => pg.named (if (Db.Choice.sqlite? conninfo).isSome then "" else conninfo)
    | none => pure false
  let naming := (database.map (·.naming)).getD ""
  let counts ← Db.Counts.new
  let linked (serves : Db.Linked) (location : String) (choice : Db.Choice) (rest : List String) :
      IO UInt32 := do
    match stores.find? (·.serves == serves) with
    | none => fail [s!"not started: this app does not link {serves.name}"]
    | some b =>
      match ← b.withOpened location schema liveTables counts cores
          (fun store ann => body choice rest store ann counts) with
      | .error ps => fail ps
      | .ok code => return code
  match Db.Choice.of args conninfo named naming with
  | .error why => fail [s!"not started: {why}"]
  | .ok (.memory, rest) =>
    let mem ← Db.Memory.Database.new (counts := some counts)
    try
      if let .error ps ← mem.declareSchema schema then return ← fail ps
      body .memory rest (mem.store S E liveTables) { listen := mem.listen } counts
    finally mem.close
  | .ok (.sqlite path, rest) => linked .sqlite path (.sqlite path) rest
  | .ok (.database, rest) => linked .database conninfo .database rest

/-- Start `spec`'s workers and pruner on `store`, and serve `router`, whose commands `spec.handler`
runs. Stopping the server stops them. -/
def start {S E : Type} [Db.Tables S] {Cmd : Type → Type} [Lanes.CmdKind Cmd] {Ext : Type → Type}
    (spec : Spec S E Cmd) (router : DbRouter S Cmd Ext E)
    (store : Db.Store S E) (server : ServerConfig) (opts : ServeOptions Ext := {})
    (kind : {R : Type} → Cmd R → String := Lanes.CmdKind.cmdKind) : IO Running := do
  let workers ← spec.workers.mapM fun w =>
    Lanes.block (Db.Worker.start w.lease.jobs w.program store w.call w.poll_ms)
  let pruner ← Db.Pruner.start store spec.prunes
  let stopBg : Async Unit := do
    pruner.stop
    for w in workers do w.stop
  let stopped : BaseIO Unit := do discard <| IO.wait (← stopBg.toBaseIO)
  try
    return (← Http.serve (App.serve router store spec.handler.run kind opts) server).alsoStop stopped
  catch e =>
    stopped
    throw e

/-- The server `App.run` starts by default: `ServerConfig`'s bounds, with `/readyz`, `/healthz`,
`/metrics`, request ids and the access log on stderr. -/
def serverConfig : ServerConfig :=
  { ops := { readinessPath := some "/readyz", livenessPath := some "/healthz",
             metricsPath := some "/metrics", requestIds := true, accessLog := .stderr } }

/-- Everything `App.run` starts a binary with. -/
structure Config (S E : Type) [Db.Tables S] (Cmd : Type → Type) [Lanes.CmdKind Cmd]
    (Ext : Type → Type) where
  name : String
  schema : Db.Schema
  spec : Spec S E Cmd
  /-- The router for the public origin. -/
  router : String → DbRouter S Cmd Ext E
  /-- The databases the binary links; the store in memory is always there. -/
  stores : List (StoreBackend S E) := []
  liveTables : List String := schema.map (·.name)
  /-- The server's bounds; the environment sets `host` and `idle_ms`, and the arguments `port`
  (this `port` when they give none). -/
  server : ServerConfig := serverConfig
  /-- Applied to the options `App.run` makes (live keys, announcements, metrics). -/
  options : ServeOptions Ext → ServeOptions Ext := id
  /-- The environment settings, when not read from the environment. -/
  env : Option Http.App.EnvConfig := none
  kind : {R : Type} → Cmd R → String := Lanes.CmdKind.cmdKind
  /-- Run once listening, in place of waiting for a signal to stop. -/
  waitForStop : Option (Running → IO Unit) := none

/-- Open the selected store (`--memory`, `sqlite:PATH`, or PostgreSQL), verify/migrate the schema,
and run `start` on it with the router `cfg.router` makes for the public origin, until signaled to
stop: port parsing, live HMAC keys (`Live.startKey`: on PostgreSQL with `liveTables` watched,
`LANES_LIVE_KEY` is required), `/readyz`/`/healthz`/`/metrics`, and the listening announcement. -/
def run {S E : Type} [Db.Tables S] {Cmd : Type → Type} [Lanes.CmdKind Cmd] {Ext : Type → Type}
    (cfg : Config S E Cmd Ext) (args : List String) : IO UInt32 := do
  let env ← match cfg.env with
    | some e => pure e
    | none => Environment.load Http.App.envReader cfg.name
  let conninfo := (env.database.map (·.reveal)).getD ""
  let cores ← Cores.count cfg.server
  withStore cfg.name cfg.schema args conninfo cfg.stores cfg.liveTables cores
      fun choice rest store ann counts => do
    let port ← match Http.App.parsePort rest cfg.server.port with
      | .ok p => pure p
      | .error why => IO.eprintln s!"{cfg.name}: {why}"; return 2
    let given : List Auth.Signer := match env.liveKey with
      | some s => [⟨0, Hmac.Key.of s.reveal.toUTF8⟩]
      | none => []
    let base : ServeOptions Ext := cfg.options
      { live := { keys := given }
        announcements := some ann
        metrics := counts.metrics }
    let keys ← match Live.startKey choice (!cfg.liveTables.isEmpty) (!base.live.keys.isEmpty) with
      | .given => pure base.live.keys
      | .fresh => pure [⟨0, Hmac.Key.of (← Random.randomBytes 32)⟩]
      | .refused why => IO.eprintln s!"{cfg.name}: not started: {why}"; return 1
    let opts : ServeOptions Ext := { base with live := { base.live with keys } }
    let server : ServerConfig := { cfg.server with host := env.host, port, idle_ms := env.idle_ms }
    let origin ← match Http.App.defaultOrigin server env.origin with
      | .ok o => pure o
      | .error why => IO.eprintln s!"{cfg.name}: {why}"; return 1
    let running ← start cfg.spec (cfg.router origin) store server opts cfg.kind
    IO.println s!"{cfg.name} listening on http://{env.host}:{running.port}"
    (← IO.getStdout).flush
    match cfg.waitForStop with
    | some f => f running
    | none => Lanes.block (running.stopOnSignal env.drain_ms)
    return 0

end Lanes.App
