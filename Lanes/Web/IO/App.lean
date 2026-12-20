/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Application
public import Lanes.Db.IO.Prune
public import Lanes.Web.IO.Jobs
public import Lanes.Web.IO.Router.Serve

/-!
# Running an application: `App.Config`, `App.run`

Use it for an application's `main`: read the settings once (`Environment.load setup`, with the
variables every binary reads from `App.envReader`), build an `App.Config` in a pure function (the
template's `Serve.app`, so the tests serve what `main` serves: its name, `migrations`, `writes`,
router, and the drivers `main` links in `stores`), and hand it to `App.run`, which opens the store
`DATABASE_URL` or `--memory` selects, applies the migrations, checks the schema, and serves the
router, the workers and the health routes until it is signalled to stop. A `cli` in the config gives
the binary one-shot commands on the same store (`App.withStore`). `App.start` serves a router and
its `App.Writes` on a store a test already holds. Instead of: a `main` that opens the database,
parses the port, or starts the server loop itself, or a variable of the application's own for its
origin, port or database.

`App.run` serves every shape through one path: store-backed, worker-only, store-less
(`Db.Choice.none`) and CLI (`Args.parse`).
-/

public section

namespace Lanes.App

open Lanes.Http Std.Async

/-- What of the standard environment an application reads beyond its server's settings:
nothing (`server`, an application with no store), a store's location (`store`), or that and the
key that signs live tokens (`live`, a store with tables `/_lanes/live` watches). `Config.uses`
says which an `App.Config` is, and `App.run` refuses an environment read for another. -/
inductive Uses where
  | server
  | store
  | live
  deriving DecidableEq, Repr

/-- `server` when `storeless`, else `live` when `liveTables` names a table, else `store`. -/
def Uses.of (storeless : Bool) (liveTables : List String) : Uses :=
  if storeless then .server else if liveTables.isEmpty then .store else .live

/-- What each `Uses` asks of the environment, by name. -/
def Uses.reads : Uses → List String
  | .server => []
  | .store => ["DATABASE_URL"]
  | .live => ["DATABASE_URL", "LANES_LIVE_KEY"]

/-- Standard environment settings shared by Lanes server binaries, and what they were read for. -/
structure EnvConfig where
  host : String
  origin : Option String
  idle_ms : Nat
  drain_ms : Nat
  database : Option Secret
  liveKey : Option Hmac.Key
  uses : Uses

/-- `Environment.Reader` for `EnvConfig`, reading only what an application of `uses` uses, so that
`--env-example` lists no variable it ignores: `LANES_HOST`, `LANES_ORIGIN`, `LANES_IDLE_MS` and
`LANES_DRAIN_MS`, then `Uses.reads uses` (`DATABASE_URL`, `LANES_LIVE_KEY`; one not read is
`none`). `App.run` reads it with its `App.Config`'s `Config.uses`; a `main` that reads its own
variables beside it names its `Uses`, and `App.run` refuses to start when that is not its config's
(`Config.checkEnv`). Use it instead of variables of the application's own for its host, origin or
database. -/
def envReader (uses : Uses) : Environment.Reader EnvConfig := do
  return {
    host := ← Environment.get "LANES_HOST" "127.0.0.1" (doc := "Listen address (0.0.0.0 behind a load balancer).")
    origin := ← Environment.opt "LANES_ORIGIN" (doc := "Public origin for same-origin CSRF checks.")
    idle_ms := ← Environment.get "LANES_IDLE_MS" 10000 (doc := "Idle connection timeout in ms.")
    drain_ms := ← Environment.get "LANES_DRAIN_MS" 10000 (doc := "Graceful shutdown drain timeout in ms.")
    database := ← match uses with
      | .server => pure none
      | .store | .live =>
        Environment.secret? "DATABASE_URL" (doc := "postgresql:// URI, libpq conninfo, or sqlite:PATH.")
    liveKey := ← match uses with
      | .server | .store => pure none
      | .live =>
        Environment.key? "LANES_LIVE_KEY"
          (doc := "Shared signing key for multi-instance /_lanes/live: at least 32 bytes of text.")
    uses }

/-- The port the arguments left after the store's flag give: none is `defaultPort`, the first is
the port, and an argument after a port is refused, so that none is dropped unread. The first is
read before a second is blamed: of `--memroy 8080` it is `--memroy` that is no port. -/
def parsePort (args : List String) (defaultPort : UInt16 := 8080) : Except String UInt16 :=
  match args with
  | [] => .ok defaultPort
  | raw :: rest =>
    match raw.toNat?, rest with
    | some p, [] => if p < 65536 then .ok p.toUInt16 else .error s!"invalid port '{raw}' (must be 0..65535)"
    | some p, extra :: _ =>
      if p < 65536 then .error s!"unexpected argument '{extra}' after the port"
      else .error s!"invalid port '{raw}' (must be 0..65535)"
    | none, _ => .error s!"invalid port '{raw}' (must be 0..65535)"

/-- A host as a URL writes it: an IPv6 address in brackets, once. -/
def hostText (host : String) : String :=
  if host.contains ':' && !host.startsWith "[" then s!"[{host}]" else host

/-- The argument that starts a binary as a worker-only replica (`Mode.workerOnly`). -/
def workerOnlyFlag : String := "--worker-only"

/-- What a binary's arguments ask of it (`Args.parse`). -/
inductive Mode where
  /-- Serve the router, with the workers and the pruners. -/
  | serve
  /-- Run the workers and the pruners, and serve the ops endpoints alone: no route of the router,
  no live updates, and so no public origin and no live key. -/
  | workerOnly
  /-- Run `App.Config.cli` once on the store, with these arguments. -/
  | cli (args : List String)
  deriving DecidableEq, Repr

/-- A binary's arguments, read once: its mode, and the arguments the store and the port are read
from (`--memory` and a port), without the mode's own: before `cli`, the store's flags alone. -/
structure Args where
  mode : Mode
  rest : List String
  deriving DecidableEq, Repr

/-- The mode `args` ask for, and the rest. `cli`, after any `--memory`, is a command, and every
argument after it is the command's, a `--memory` among them; else `--worker-only`, anywhere, is a
worker-only replica; else the binary serves. -/
def Args.parse (args : List String) : Args :=
  let after := args.dropWhile (· == "--memory")
  if after.head? == some "cli" then
    { mode := .cli (after.drop 1), rest := args.takeWhile (· == "--memory") }
  else if args.contains workerOnlyFlag then
    { mode := .workerOnly, rest := args.filter (· != workerOnlyFlag) }
  else { mode := .serve, rest := args }

/-- The server a binary listens as: `server` with the environment's `host` and `idle_ms`, and the
port the arguments give after the store's flag (`Db.Choice.rest`), else `server.port`. -/
def Args.listening (args : Args) (server : ServerConfig) (env : EnvConfig) : Except String ServerConfig :=
  match parsePort (Db.Choice.rest args.rest) server.port with
  | .ok port => .ok { server with host := env.host, port, idle_ms := env.idle_ms }
  | .error why => .error why

/-- Preview the listener from the unparsed command line. -/
def listening (server : ServerConfig) (env : EnvConfig) (args : List String) : Except String ServerConfig :=
  (Args.parse args).listening server env

/-- The public origin of the resolved listener. A port assigned by the OS is not known yet. -/
def originFor (listens : ServerConfig) (env : EnvConfig) : Except String String :=
  match env.origin with
  | some origin => .ok origin
  | none =>
    if listens.port == 0 then
      .error "origin is required when server.port is 0 (set LANES_ORIGIN or pass origin)"
    else
      let host := if listens.host == "0.0.0.0" || listens.host == "::" then "localhost" else listens.host
      .ok s!"http://{hostText host}:{listens.port}"

/-- Preview a served origin. Startup hooks receive the resolved value in `OptionsContext`. -/
def publicOrigin (server : ServerConfig) (env : EnvConfig) (args : List String) : Except String String :=
  (listening server env args).bind (originFor · env)

/-- `key`, else one made at this start, with a line on stderr that says what its variable `name`
being unset costs: for a key a `main` reads with `Environment.key?` because the program may run as
one process. Where instances share what the key signs, read it with `Environment.key`, which refuses
to start without it. -/
def keyOrFresh (program name : String) (key : Option Hmac.Key) : IO Hmac.Key :=
  match key with
  | some key => pure key
  | none => do
    IO.eprintln s!"{program}: {name} is not set: using a key made at this start, so what it \
      signs is refused after a restart and by every other replica"
    Hmac.Key.fresh

/-- A database a binary links (PostgreSQL, SQLite) for `Lanes.App.withStore` and `Lanes.App.run`,
and the choice it serves. Services provide these independently so PostgreSQL-only apps never link
SQLite. -/
structure LinkedStore (S E : Type) [Db.DbState S] where
  serves : Db.Linked
  named : String → IO Bool := fun _ => pure false
  naming : String := ""
  /-- Open the store at the location (conninfo or path) for a server of `cores` cores, run
  `migrations`, verify `schema`, and run the body on it. -/
  withOpened : String → Db.Sql.Schema → List Db.Migration → List String → Db.Counts → (cores : Nat) →
    (Db.Store S E → Db.Announcements → IO UInt32) → IO (Except (List String) UInt32)

/-- Whether an application opens no store (`Db.Choice.none`): no table, no migration, and no
database linked. -/
def storeless {S E : Type} [Db.DbState S] (schema : Db.Sql.Schema) (migrations : List Db.Migration)
    (stores : List (LinkedStore S E)) : Bool :=
  schema.isEmpty && migrations.isEmpty && stores.isEmpty

/-- The store `args` and `conninfo` select among `stores` (`Db.Choice.of`), and the arguments
left, or why there is none. -/
private def choose {S E : Type} [Db.DbState S]
    (schema : Db.Sql.Schema) (migrations : List Db.Migration) (args : List String) (conninfo : String)
    (stores : List (LinkedStore S E)) : IO (Except String (Db.Choice × List String)) := do
  let postgres := stores.find? (·.serves == .postgres)
  let named ← match postgres with
    | some pg => pg.named (if (Db.Choice.sqlite? conninfo).isSome then "" else conninfo)
    | none => pure false
  let naming := (postgres.map (·.naming)).getD ""
  return Db.Choice.of args conninfo named naming (storeless schema migrations stores)

/-- Interpret a single resolved choice. There is no environment probe here.
The body runs inside the driver's lifetime. -/
private def openStore {S E : Type} [Db.DbState S]
    (appName : String) (schema : Db.Sql.Schema) (migrations : List Db.Migration)
    (choice : Db.Choice) (conninfo : String)
    (stores : List (LinkedStore S E)) (liveTables : List String) (cores : Nat)
    (body : Db.Store S E → Db.Announcements → Db.Counts → IO UInt32) :
    IO UInt32 := do
  let fail (ps : List String) : IO UInt32 := do
    for p in ps do IO.eprintln s!"{appName}: {p}"
    return 1
  let counts ← Db.Counts.new
  let linked (serves : Db.Linked) (location : String) :
      IO UInt32 := do
    match stores.find? (·.serves == serves) with
    | none => fail [s!"not started: this app does not link {serves.name}"]
    | some b =>
      match ← b.withOpened location schema migrations liveTables counts cores
          (fun store ann => body store ann counts) with
      | .error ps => fail ps
      | .ok code => return code
  match choice with
  | .none =>
    Db.Store.withEmpty (S := S) (E := E) fun store =>
      body store { listen := fun _ => pure (pure ()) } counts
  | .memory =>
    let mem ← Db.Memory.Database.new (counts := some counts) (migrations := migrations)
    try
      if let .error ps ← mem.declareSchema schema then return ← fail ps
      body (mem.store S E liveTables) { listen := mem.listen } counts
    finally mem.close
  | .sqlite path => linked .sqlite path
  | .postgres => linked .postgres conninfo

/-- Pure `App.Worker` paired with its runtime IO adapter. -/
structure BoundWorker (S E : Type) [Db.DbState S] where
  worker : Worker S E
  call : Db.Lease.Call worker.W → Nat → Async (Rpc.Reply worker.A)

/-- Start `writes`'s workers and pruner on `store`, and serve `router`, whose commands `writes.commands`
runs, each request stepping `memory`, the server's process memory (none by default). Stopping the
server stops them. -/
def start {S E : Type} [Db.DbState S] {Cmd : Type → Type} [Lanes.CmdKind Cmd] {C A : Type} {L : Type → Type}
    (writes : Writes S E Cmd) (router : Http.Router S E Cmd C A L)
    (store : Db.Store S E) (server : ServerConfig) (opts : RouterOptions C A L := by exact {})
    (kind : {R : Type} → Cmd R → String := Lanes.CmdKind.cmdKind)
    (workers : List (BoundWorker S E) := [])
    (workers_eq : workers.map (·.worker) = writes.workers := by rfl)
    (memory : Mem.Kept L := by exact Mem.Kept.none) : IO Running := do
  let _ := workers_eq
  let runningWorkers ← workers.mapM fun bw =>
    Lanes.block (Db.Worker.start bw.worker.lease.jobs bw.worker.workflow store bw.call bw.worker.poll_ms
      (claimStep := some fun m lim =>
        store.claimDue "jobs.claim" m bw.worker.queue bw.worker.lease.jobs bw.worker.onEnd lim))
  let pruner ← Db.Pruner.start store writes.prunes
  let stopBg : Async Unit := do
    pruner.stop
    for w in runningWorkers do w.stop
  let stopped : BaseIO Unit := do discard <| IO.wait (← stopBg.toBaseIO)
  try
    return (← Http.serve (Site.serve router store writes.commands.run kind opts memory) server).alsoStop stopped
  catch e =>
    stopped
    throw e

/-- The server `App.run` starts by default: `ServerConfig`'s bounds, with `/readyz`, `/healthz`,
`/metrics`, request ids and the access log on stderr. -/
def serverConfig : ServerConfig :=
  { ops := { readinessPath := some "/readyz", livenessPath := some "/healthz",
             metricsPath := some "/metrics", requestIds := true, accessLog := .stderr } }

/-- The same choice is consumed by initialization and opening. A worker has no origin.
No raw store, driver or transaction runner crosses this boundary. -/
structure OptionsContext where
  choice : Db.Choice
  origin : Option String

/-- Sealed store handle for CLI tools, one-shot tasks, and admin scripts (`App.withStore`):
exposes read-only `QueryM S E` queries and only the proved `Cmd` alphabet of `App.Writes`, so every
write preserves `App.Writes.invariant_sql` by type. -/
structure StoreHandle (S E : Type) [Db.DbState S] (Cmd : Type → Type) where
  choice : Db.Choice
  /-- Command-line arguments remaining after `--memory` flag extraction. -/
  args : List String
  query : {β : Type} → Db.QueryM S E β → (kind : String := "cli.query") → IO (Db.Outcome E β)
  command : {R : Type} → Cmd R → IO (Db.Outcome E R)

/-- The HTTP side of an application initialized at its resolved origin. The router
and its adapter share one call and reply type. They cannot replace writes, the
memory, driver, schema, or worker bindings selected by the application. -/
structure Handlers (S E : Type) [Db.DbState S] (Cmd : Type → Type) (L : Type → Type := Mem.None) where
  C : Type := Empty
  A : Type := Empty
  router : Http.Router S E Cmd C A L := Http.Router.of []
  call : C → Nat → IO (Lanes.Rpc.Reply A) := by intro c _; exact Empty.elim c
  options : RouterOptions C A L → RouterOptions C A L := id

/-- One selected startup effect. Only its small result crosses IO. The application
builds typed handlers from it purely. The release runs after the store closes,
including when opening, serving, or a test callback fails. -/
structure Preparation (S E : Type) [Db.DbState S] (Cmd : Type → Type) (L : Type → Type := Mem.None) where
  Resource : Type
  acquire : IO (Except (List String) Resource)
  handlers : Resource → Handlers S E Cmd L
  release : Resource → IO Unit := fun _ => pure ()

namespace Preparation
variable {S E : Type} [Db.DbState S] {Cmd : Type → Type} {L : Type → Type}

def ready (h : Handlers S E Cmd L) : Preparation S E Cmd L :=
  { Resource := Unit, acquire := pure (.ok ()), handlers := fun _ => h }

def refuse (reasons : List String) : Preparation S E Cmd L :=
  { Resource := Empty, acquire := pure (.error reasons), handlers := nofun }

end Preparation

/-- Everything `App.run` and `App.withStore` configure a binary with. -/
structure Config (S E : Type) [Db.DbState S] (Cmd : Type → Type) [Lanes.CmdKind Cmd]
    (C : Type := Empty) (A : Type := Empty) (L : Type → Type := Mem.None)
    extends Definition S E Cmd C A L where
  name : String
  schema : Db.Sql.Schema := Db.DbState.schema S
  migrations : List Db.Migration := []
  /-- Paired `(worker, call)` bindings for `writes.workers` (automatic when `writes.workers = []`). -/
  workers : List (BoundWorker S E) := []
  workers_eq : workers.map (·.worker) = writes.workers := by rfl
  /-- Single-attempt adapter for modelled outside `.call request deadline_ms` steps. -/
  call : C → (deadline_ms : Nat) → IO (Lanes.Rpc.Reply A) := by intro c _; exact Empty.elim c
  /-- The databases the binary links; the store in memory is always there. -/
  stores : List (LinkedStore S E) := []
  /-- Tables watched by `/_lanes/live` (`[]` by default unless marked `live` or listed explicitly). -/
  liveTables : List String := schema.liveTables
  /-- The server's bounds; the environment sets `host` and `idle_ms`, and the arguments `port`
  (this `port` when they give none). -/
  server : ServerConfig := serverConfig
  /-- Applied to the options `App.run` makes (`call`, live keys, origin, `cookieSecure`, announcements,
  metrics). Worker-only replicas have no origin and drop live and public snapshot settings. -/
  options : OptionsContext → RouterOptions C A L → RouterOptions C A L := fun _ => id
  /-- The environment settings, when not read from the environment. -/
  env : Option EnvConfig := none
  /-- For HTTP bindings that depend on the actual driver or served origin. When
  present, this supplies the complete router, call and options instead of their
  static defaults. CLI commands always use the sealed handle and skip this step. -/
  prepare : Option (OptionsContext → Preparation S E Cmd L) := none
  kind : {R : Type} → Cmd R → String := Lanes.CmdKind.cmdKind
  /-- Run once listening, in place of waiting for a signal. `App.run` stops the server
  when the callback returns or throws, unless the callback already stopped it. -/
  waitForStop : Option (Running → IO Unit) := none
  /-- The binary's one-shot commands: `App.run` runs `cli` on a sealed store handle
  (`App.withStore`) when the first argument is `cli`, with the arguments after it, and exits with
  what it returns. With none, `cli` is no command and the arguments are the server's. -/
  cli : Option (StoreHandle S E Cmd → IO UInt32) := none

/-- Ordinary configurations need no startup effect. -/
def Config.handlers {S E : Type} [Db.DbState S] {Cmd : Type → Type} [Lanes.CmdKind Cmd] {C A : Type}
    {L : Type → Type} (cfg : Config S E Cmd C A L) (ctx : OptionsContext) : Handlers S E Cmd L :=
  { C, A, router := ctx.origin.elim (Http.Router.of []) cfg.router
    call := cfg.call, options := cfg.options ctx }

/-- What `cfg` reads of the environment: no store when it opens none (`storeless`, as `App.run`
decides `Db.Choice.none`), and the live key when it watches tables. -/
def Config.uses {S E : Type} [Db.DbState S] {Cmd : Type → Type} [Lanes.CmdKind Cmd] {C A : Type}
    {L : Type → Type} (cfg : Config S E Cmd C A L) : Uses :=
  .of (storeless cfg.schema cfg.migrations cfg.stores) cfg.liveTables

/-- Why `env` is not what `cfg` runs on: it was read for other `Uses` than `cfg`'s, so a variable
`cfg` needs was not read, or one it ignores was. -/
def Config.checkEnv {S E : Type} [Db.DbState S] {Cmd : Type → Type} [Lanes.CmdKind Cmd] {C A : Type}
    {L : Type → Type} (cfg : Config S E Cmd C A L) (env : EnvConfig) : Except String Unit :=
  if env.uses = cfg.uses then .ok ()
  else .error s!"not started: the environment was read with App.envReader {repr env.uses}, which \
    reads {env.uses.reads}, but this app is App.envReader {repr cfg.uses}, which reads {cfg.uses.reads}"

/-- The environment `cfg` runs on: `cfg.env`, checked against `cfg` (`Config.checkEnv`), or read
with `envReader cfg.uses`. -/
def Config.loadEnv {S E : Type} [Db.DbState S] {Cmd : Type → Type} [Lanes.CmdKind Cmd] {C A : Type}
    {L : Type → Type} (cfg : Config S E Cmd C A L) (args : List String) : IO (Except String EnvConfig) :=
  match cfg.env with
  | some e => return (cfg.checkEnv e).map fun () => e
  | none => return .ok (← Environment.load (envReader cfg.uses) cfg.name args)

/-- Open `cfg`'s selected store (`--memory`, `sqlite:PATH`, PostgreSQL, or `Choice.none`), run
`cfg.migrations`, verify `cfg.schema`, and execute `body` with a sealed `App.StoreHandle S E Cmd`,
always closing the store on exit. -/
def withStore {S E : Type} [Db.DbState S] {Cmd : Type → Type} [Lanes.CmdKind Cmd] {C A : Type}
    {L : Type → Type} (cfg : Config S E Cmd C A L) (args : List String)
    (body : StoreHandle S E Cmd → IO UInt32) : IO UInt32 := do
  let env ← match ← cfg.loadEnv args with
    | .ok env => pure env
    | .error why => IO.eprintln s!"{cfg.name}: {why}"; return 1
  let conninfo := (env.database.map (·.reveal)).getD ""
  let (choice, rest) ← match ← choose cfg.schema cfg.migrations args conninfo cfg.stores with
    | .error why => IO.eprintln s!"{cfg.name}: not started: {why}"; return 1
    | .ok selected => pure selected
  openStore cfg.name cfg.schema cfg.migrations choice conninfo cfg.stores cfg.liveTables 1
      fun store _ _ => do
    let handle : StoreHandle S E Cmd := {
      choice
      args := rest
      query := fun q kind => do
        Lanes.block (store.query kind (← Moment.read) q)
      command := fun c => do
        Lanes.block (store.txn (cfg.kind c) (← Moment.read) (cfg.writes.commands.run c)) }
    body handle

/-- Run the binary as `args` ask (`Args.parse`). As `cli`, run `cfg.cli` once on the store
(`withStore`). Otherwise open the selected store (`Db.Choice.none`, `--memory`, `sqlite:PATH`, or
PostgreSQL), run `cfg.migrations`, verify `cfg.schema`, and `start` on it, until signaled to
stop: serving, the router `cfg.router` makes for the public origin (`publicOrigin`), with live
signing keys (`Live.startKey`: on PostgreSQL with `liveTables` watched, `LANES_LIVE_KEY` is
required, and one shorter than 32 bytes is refused wherever it is set); as a worker-only replica,
no route and no live updates, so neither an origin nor a live key. Either serves
`/readyz`/`/healthz`/`/metrics` and announces where it listens. The arguments are read before the
store is opened (`listening`: a port that is none ends with `2` and nothing opened).
When HTTP needs an adapter initialized with the chosen store or public origin, `prepare`
supplies the handlers once before opening. CLI commands skip HTTP initialization. -/
def run {S E : Type} [Db.DbState S] {Cmd : Type → Type} [Lanes.CmdKind Cmd] {C A : Type}
    {L : Type → Type} (cfg : Config S E Cmd C A L) (args : List String) : IO UInt32 := do
  let parsed := Args.parse args
  if let .cli command := parsed.mode then
    match cfg.cli with
    | some body => return ← withStore cfg parsed.rest fun handle => body { handle with args := command }
    | none => IO.eprintln s!"{cfg.name}: it has no command `cli`"; return 2
  Runtime.Resources.installReport
  let env ← match ← cfg.loadEnv args with
    | .ok env => pure env
    | .error why => IO.eprintln s!"{cfg.name}: {why}"; return 1
  let conninfo := (env.database.map (·.reveal)).getD ""
  let server ← match parsed.listening cfg.server env with
    | .ok server => pure server
    | .error why => IO.eprintln s!"{cfg.name}: {why}"; return 2
  -- A worker-only replica serves no route, so it has no public origin to check requests against.
  let origin ← match parsed.mode with
    | .workerOnly => pure none
    | .serve | .cli _ => match originFor server env with
      | .ok o => pure (some o)
      | .error why => IO.eprintln s!"{cfg.name}: {why}"; return 1
  let choice ← match ← choose cfg.schema cfg.migrations parsed.rest conninfo cfg.stores with
    | .error why => IO.eprintln s!"{cfg.name}: not started: {why}"; return 1
    | .ok (choice, _) => pure choice
  let ctx : OptionsContext := { choice, origin }
  let plan := match cfg.prepare with
    | some prepare => prepare ctx
    | none => Preparation.ready (cfg.handlers ctx)
  let resource ← match ← plan.acquire with
    | .error reasons =>
      for why in reasons do IO.eprintln s!"{cfg.name}: not started: {why}"
      return 1
    | .ok h => pure h
  try
    let handlers := plan.handlers resource
    let cores ← Cores.count server
    let serve (router : Http.Router S E Cmd handlers.C handlers.A L)
        (opts : RouterOptions handlers.C handlers.A L) (store : Db.Store S E) :
        IO UInt32 := do
      let stopped ← IO.mkRef false
      let server ← start cfg.writes router store server opts cfg.kind cfg.workers cfg.workers_eq
        cfg.memory
      -- Both an explicit stop and graceful signal shutdown already join the server and workers.
      let running := server.alsoStop (stopped.set true)
      try
        IO.println s!"{cfg.name} listening on http://{hostText env.host}:{running.port}"
        (← IO.getStdout).flush
        match cfg.waitForStop with
        | some f => f running
        | none => Lanes.block (running.stopOnSignal env.drain_ms)
        return 0
      finally
        unless ← stopped.get do Lanes.block running.stop
    openStore cfg.name cfg.schema cfg.migrations choice conninfo cfg.stores cfg.liveTables cores
        fun store ann counts => do
      match origin with
      | none =>
        -- Workers keep the app's call and metrics, but have no endpoints to watch or snapshot.
        let opts := handlers.options { call := handlers.call, metrics := counts.metrics }
        serve (Http.Router.of []) { opts with live := {}, announcements := none, publicSnapshots := [] } store
      | some origin =>
        let given : List Auth.Signer := (env.liveKey.map fun key => ⟨0, key⟩).toList
        let base := handlers.options
          { call := handlers.call
            live := { keys := given, origin := some origin, cookieSecure := Origin.isSecure origin }
            announcements := some ann
            metrics := counts.metrics }
        let keys ← match Live.startKey choice (!cfg.liveTables.isEmpty) (!base.live.keys.isEmpty) with
          | .given => pure base.live.keys
          | .fresh => pure [⟨0, ← Hmac.Key.fresh⟩]
          | .refused why => IO.eprintln s!"{cfg.name}: not started: {why}"; return 1
        serve handlers.router { base with live := { base.live with keys } } store
  finally plan.release resource

end Lanes.App
