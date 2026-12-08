/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.IO.Router.Serve

/-! Starting a server binary: environment settings, the store backend, and `App.run`. -/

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

/-- Start serving a `DbRouter` over an already-opened `Db.Store` on per-core event loops,
resolving the public `origin` for same-origin CSRF checks. Shared by `App.runMain` and live tests. -/
def App.start {S E : Type} [Db.Tables S] {Cmd : Type → Type v} [Lanes.CmdKind Cmd] {Ext : Type → Type}
    (mkRouter : String → Effect.Router (Db.QueryM S E) Cmd Ext E)
    (store : Db.Store S E)
    (runCmd : {R : Type} → Cmd R → Db.TxnM S E R)
    (server : ServerConfig)
    (origin : Option String := none)
    (opts : EffectOptions Ext := {})
    (kind : {R : Type} → Cmd R → String := Lanes.CmdKind.cmdKind) :
    IO (Except (List String) Running) := do
  let origin ← match App.defaultOrigin server origin with
    | .ok o => pure o
    | .error why => return .error [why]
  return .ok (← Http.serve (App.serve (mkRouter origin) store runCmd kind opts) server)

/-- Start and run a Lanes HTTP app over an already-opened `Db.Store`, wiring port parsing, origin
resolution, live HMAC keys, `/readyz`/`/healthz`/`/metrics`, listening announcement, and graceful
signal shutdown. -/
def App.runMain {S E : Type} [Db.Tables S] {Cmd : Type → Type v} [Lanes.CmdKind Cmd] {Ext : Type → Type}
    (appName : String) (env : App.EnvConfig) (portArgs : List String)
    (store : Db.Store S E) (announcements : Db.Announcements) (counts : Db.Counts)
    (mkRouter : String → Effect.Router (Db.QueryM S E) Cmd Ext E)
    (runCmd : {R : Type} → Cmd R → Db.TxnM S E R)
    (kind : {R : Type} → Cmd R → String := Lanes.CmdKind.cmdKind)
    (defaultPort : UInt16 := 8080)
    (extraOpts : EffectOptions Ext → EffectOptions Ext := id)
    (waitForStop : Option (Running → IO Unit) := none) : IO UInt32 := do
  let port ← match App.parsePort portArgs defaultPort with
    | .ok p => pure p
    | .error why => IO.eprintln s!"{appName}: {why}"; return 2
  let keyBytes ← match env.liveKey with
    | some s => pure s.reveal.toUTF8
    | none => Random.randomBytes 32
  let opts : EffectOptions Ext := extraOpts
    { live := { keys := [⟨0, Hmac.Key.of keyBytes⟩] }
      announcements := some announcements
      metrics := counts.metrics }
  let server : ServerConfig :=
    { host := env.host, port, idle_ms := env.idle_ms
      ops := { readinessPath := some "/readyz", livenessPath := some "/healthz",
               metricsPath := some "/metrics", requestIds := true, accessLog := .stderr } }
  let running ← match ← App.start mkRouter store runCmd server env.origin opts kind with
    | .ok r => pure r
    | .error ps =>
      for p in ps do IO.eprintln s!"{appName}: {p}"
      return 1
  IO.println s!"{appName} listening on http://{env.host}:{running.port}"
  (← IO.getStdout).flush
  match waitForStop with
  | some f => f running
  | none => Lanes.block (running.stopOnSignal env.drain_ms)
  return 0

end Lanes.Http

namespace Lanes.App

open Lanes.Http

/-- Pluggable database backend (PostgreSQL or SQLite) for `Lanes.App.withStore` and `Lanes.App.run`.
Services provide these independently so PostgreSQL-only apps never link SQLite. -/
structure StoreBackend (S E : Type) [Db.Tables S] where
  named : String → IO Bool := fun _ => pure false
  naming : String := ""
  withOpened : String → Db.Schema → List String → Db.Counts →
    (Db.Store S E → Db.Announcements → IO UInt32) → IO (Except (List String) UInt32)

/-- Open the store selected by `args` / `conninfo` (`--memory`, `sqlite:PATH`, or PostgreSQL),
verify/migrate `schema`, run `body`, and always close the store on exit. -/
def withStore {S E : Type} [Db.Tables S]
    (appName : String) (schema : Db.Schema)
    (args : List String) (conninfo : String)
    (postgres : Option (StoreBackend S E) := none)
    (sqlite : Option (StoreBackend S E) := none)
    (liveTables : List String := schema.map (·.name))
    (body : List String → Db.Store S E → Db.Announcements → Db.Counts → IO UInt32) : IO UInt32 := do
  let fail (ps : List String) : IO UInt32 := do
    for p in ps do IO.eprintln s!"{appName}: {p}"
    return 1
  let named ← match postgres with
    | some pg => pg.named (if (Db.Choice.sqlite? conninfo).isSome then "" else conninfo)
    | none => pure false
  let naming := (postgres.map (·.naming)).getD ""
  let counts ← Db.Counts.new
  match Db.Choice.of args conninfo named naming with
  | .error why => fail [s!"not started: {why}"]
  | .ok (.memory, rest) =>
    let mem ← Db.Memory.Database.new (counts := some counts)
    if let .error ps ← mem.declareSchema schema then return ← fail ps
    body rest (mem.store S E liveTables) { listen := mem.listen } counts
  | .ok (.sqlite path, rest) =>
    match sqlite with
    | none => fail ["not started: this app does not link SQLite"]
    | some sq =>
      match ← sq.withOpened path schema liveTables counts (fun store ann => body rest store ann counts) with
      | .error ps => fail ps
      | .ok code => return code
  | .ok (.database, rest) =>
    match postgres with
    | none => fail ["not started: this app does not link PostgreSQL"]
    | some pg =>
      match ← pg.withOpened conninfo schema liveTables counts (fun store ann => body rest store ann counts) with
      | .error ps => fail ps
      | .ok code => return code

/-- Open the selected store (`--memory`, `sqlite:PATH`, or PostgreSQL), verify/migrate `schema`,
optionally start background tasks via `around`, and serve `mkRouter` on per-core event loops until
signaled to stop. -/
def run {S E : Type} [Db.Tables S] {Cmd : Type → Type} [Lanes.CmdKind Cmd] {Ext : Type → Type}
    (appName : String) (schema : Db.Schema)
    (mkRouter : String → Effect.Router (Db.QueryM S E) Cmd Ext E)
    (handler : Db.CmdHandler S E Cmd)
    (args : List String)
    (postgres : Option (StoreBackend S E) := none)
    (sqlite : Option (StoreBackend S E) := none)
    (liveTables : List String := schema.map (·.name))
    (defaultPort : UInt16 := 8080)
    (extraOpts : EffectOptions Ext → EffectOptions Ext := id)
    (envOverride : Option Http.App.EnvConfig := none)
    (around : Db.Store S E → IO (IO Unit) := fun _ => pure (pure ()))
    (kind : {R : Type} → Cmd R → String := Lanes.CmdKind.cmdKind)
    (waitForStop : Option (Running → IO Unit) := none) : IO UInt32 := do
  let env ← match envOverride with
    | some e => pure e
    | none => Environment.load Http.App.envReader appName
  let conninfo := (env.database.map (·.reveal)).getD ""
  withStore appName schema args conninfo postgres sqlite liveTables fun rest store ann counts => do
    let stopBg ← around store
    try
      Http.App.runMain appName env rest store ann counts mkRouter handler.run kind defaultPort
        extraOpts waitForStop
    finally
      stopBg

end Lanes.App
