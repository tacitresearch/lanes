/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.IO.Core

/-!
PostgreSQL as the store `main` chooses (`Http.WebStore`): `Database`. Runs both legacy `Db.Program`
and v0.1 `DbM` / `TypedStore` over the unified `Loop`-backed PostgreSQL driver (`Engine.lean` +
`Core.lean`), supporting HA multi-host failover and `targetSessionAttrs` directly on HTTP core loops.
-/

public section

namespace Lanes.Postgres

open Std.Async Lanes.Db Lanes.Postgres.Typed

/-- A database on PostgreSQL, as the store of an application. -/
structure Database where
  pool : Pool
  /-- Each a file's name and its text, run once each, in the order of their names
  (`Typed.migrateOnce`). -/
  migrations : List (String × String) := []
  /-- Where every program started on it draws its ids, if any asks for them. -/
  source : Option Source := none
  /-- Where the calls of every program started on it are counted, if anywhere. -/
  counts : Option Counts := none
  /-- Attempts of one call, the first included. -/
  attempts_max : Nat := 5
  /-- How long a call waits for a connection of the pool. -/
  checkout_ms : Nat := 10000
  /-- The longest wait before the second attempt, doubled for each later one up to
  `backoffMax_ms` (`Retry.backoff_ms`). -/
  backoff_ms : Nat := 10
  backoffMax_ms : Nat := 200
  /-- How each instance reads the commits' changes (`Live.Reader`). -/
  live : Live.Reader.Config := {}
  /-- Accept extra nullable or defaulted columns during startup schema verification for rolling
  deploys. Defaults to `false` (strict). -/
  allowExtraColumns : Bool := false

namespace Database

/-- Primary target address for a core's loop: multi-host configs and `targetSessionAttrs` are
supported directly on loops by `Wire.dialPlan`. -/
def address (cfg : Client.Config) : Except String Typed.Target :=
  match Address.of cfg.host with
  | .ip (.v4 n) => .ok (.address ⟨((Digits.split 256 4 n.val).map Nat.toUInt8).toArray⟩)
  | .ip (.v6 n) => .ok (.address ⟨((Digits.split 256 16 n.val).map Nat.toUInt8).toArray⟩)
  | .name name => .ok (.name name)

/-- The driver of `p`'s calls on the database. -/
def driver (db : Database) {Q A : Type} (p : Program Q A)
    (fits : p.handler.ids ≤ Source.block db.source)
    (announcedWrites : Option (IO.Ref Nat) := none) : Typed.Driver Q A :=
  { pool := db.pool, handler := p.handler, source := db.source, fits, queries := p.queries
    kind := p.kind, liveTables := p.liveTables, live := p.live, ordered := p.ordered, counts := db.counts,
    attempts_max := db.attempts_max, checkout_ms := db.checkout_ms, backoff_ms := db.backoff_ms,
    backoffMax_ms := db.backoffMax_ms, announced_max := db.live.announced_max, announcedWrites }

def tooManyIds (db : Database) {Q A : Type} (p : Program Q A) : String :=
  s!"a call takes {p.handler.ids} ids, more than a block of the store's source gives: \
    {Source.block db.source}"

/-- Ensure the live-announcement table `lanes_announced` exists under an advisory transaction lock. -/
def ensureLiveTable (db : Database) : Async (Except String Unit) := do
  let created ← db.pool.withSession db.checkout_ms fun s => do
    let began ← s.exec (.begin .readCommitted)
    unless (Sql.rowsOf began).isSome do return false
    let locked ← s.exec (.statement { sql := s!"SELECT pg_advisory_xact_lock({migrationsLock})" })
    unless (Sql.rowsOf locked).isSome do
      discard <| s.exec .rollback
      return false
    let made ← s.exec (.statement Live.create)
    let ended ← s.exec .commit
    return (Sql.rowsOf made).isSome && ended == .committed
  if created matches .ok true then return .ok ()
  else return .error s!"cannot create {Live.table}"

def start (db : Database) {Q A : Type} (p : Program Q A) : Async (Except (List String) (Calls p)) := do
  if h : p.handler.ids ≤ Source.block db.source then
    let problems ← prepare db.pool.cfg p.schema db.migrations (db.source.map (·.sequence)).toList
      db.allowExtraColumns
    unless problems.isEmpty do return .error problems
    let announcedWrites ←
      if p.liveTables.isEmpty then pure none
      else
        match ← db.ensureLiveTable with
        | .ok () => pure (some (← IO.mkRef 0))
        | .error why => return .error [why]
    let drv := db.driver p h announcedWrites
    return .ok { call := drv.call, watch := some drv.watch }
  else return .error [db.tooManyIds p]

/-- Open a `Postgres.Database` with a configured pool and default sequence `Source`. -/
def «open» (cfg : Client.Config) (policy : Lanes.Pool.Config := {})
    (migrations : List (String × String) := []) (sequence : Sql.Sequence := {}) : IO Database := do
  let pool ← Pool.new cfg policy
  let source ← Source.new sequence
  return { pool, migrations, source := some source }

/-- Run migrations and verify `schema` against the database before calling `typedStore` or
`effectBackend`. When `liveTables` is non-empty, also ensures `lanes_announced` exists. -/
def prepareSchema (db : Database) (schema : Schema) (liveTables : List String := []) :
    Async (List String) := do
  let problems ← prepare db.pool.cfg schema db.migrations (db.source.map (·.sequence)).toList
    db.allowExtraColumns
  unless problems.isEmpty do return problems
  if liveTables.isEmpty then return []
  match ← db.ensureLiveTable with
  | .ok () => return []
  | .error why => return [why]

def flowConfig (db : Database) : CallFlow.Config :=
  { attempts_max := db.attempts_max, backoff_ms := db.backoff_ms, backoffMax_ms := db.backoffMax_ms }

/-- Execute a read-only `QueryME` directly over `db`. -/
def runQuery (db : Database) {S E α : Type} (q : QueryME S E α) (kind : String := "query") :
    Async (Outcome E α) :=
  Typed.runDbM db.pool db.source db.counts kind db.flowConfig db.checkout_ms q

/-- Execute a write `TxnME` directly over `db`, announcing changes touching `liveTables` to
`lanes_announced` inside the same `SERIALIZABLE` transaction before `COMMIT`. -/
def runTxn (db : Database) {S E α : Type} (t : TxnME S E α) (kind : String := "txn")
    (liveTables : List String := []) (announcedWrites : Option (IO.Ref Nat) := none) :
    Async (Outcome E α) :=
  Typed.runDbM db.pool db.source db.counts kind db.flowConfig db.checkout_ms t
    liveTables announcedWrites db.live.announced_max

/-- Watch a live `QueryME` directly over `db`, returning `(answer, snapshotVersion, spans)`
verified against `liveTables`. -/
def watchQuery (db : Database) {S E α : Type} (q : QueryME S E α) (liveTables : List String)
    (kind : String := "watch") : Async (Outcome E (α × Version × List Span)) :=
  Typed.watchDbM db.pool db.counts kind db.flowConfig db.checkout_ms liveTables q

/-- Execute a standalone read-only `RawQuery` inside a `SERIALIZABLE READ ONLY` transaction. -/
def runRawQuery (db : Database) {Db E α : Type} (q : RawQuery Db E α)
    (kind : String := "rawQuery") : Async (Outcome E α) :=
  Typed.runRawQuery db.pool db.counts kind db.flowConfig db.checkout_ms q

/-- Build a v0.1 `Db.TypedStoreE Db E Cmd` backed by the unified `Loop` PostgreSQL driver
(with 1-RTT `DbM.both` pipelining, lazy `IdMemo`, `CallFlow`, live announcements, and `Counts`).
Requires a non-optional `Source` by type so `DbM.freshId` can never silently reset. -/
def typedStoreE (db : Database) {Db E : Type} {Cmd : Type → Type} (handler : CmdHandlerE Db E Cmd)
    (source : Source) (liveTables : List String := [])
    (announcedWrites : Option (IO.Ref Nat) := none) : TypedStoreE Db E Cmd :=
  Typed.typedStoreE db.pool handler source db.counts db.flowConfig db.checkout_ms
    liveTables announcedWrites db.live.announced_max

/-- Build a v0.1 `Db.TypedStore Db Cmd` backed by the unified `Loop` PostgreSQL driver. -/
def typedStore (db : Database) {Db : Type} {Cmd : Type → Type} (handler : CmdHandler Db Cmd)
    (source : Source) (liveTables : List String := [])
    (announcedWrites : Option (IO.Ref Nat) := none) : TypedStore Db Cmd :=
  db.typedStoreE handler source liveTables announcedWrites

/-- Real on-loop `Http.Cores.EffectBackend` for PostgreSQL running `QueryME`, `watchQuery`, and
`TxnME` directly on each HTTP core's event loop with zero offload threads. -/
def effectBackendTxnME (db : Database) (S E : Type) (liveTables : List String := []) :
    Http.Cores.EffectBackend (QueryME S E) (TxnME S E) E :=
  Typed.dbmBackendTxnME S E db.pool db.source db.counts liveTables db.flowConfig db.checkout_ms
    db.live.announced_max

/-- Real on-loop `Http.Cores.EffectBackend` for PostgreSQL running `QueryM`, `watchQuery`, and
`TxnM` directly on each HTTP core's event loop with zero offload threads. -/
def effectBackendTxnM (db : Database) (S : Type) (liveTables : List String := []) :
    Http.Cores.EffectBackend (QueryM S) (TxnM S) String :=
  db.effectBackendTxnME S String liveTables

/-- Real on-loop `Http.Cores.EffectBackend` for PostgreSQL running `QueryME`, `watchQuery`, and a
`CmdHandlerE` directly on each HTTP core's event loop with zero offload threads. -/
def effectBackendE (db : Database) {S E : Type} {Cmd : Type → Type} (handler : CmdHandlerE S E Cmd)
    (liveTables : List String := []) (cmdKind : ∀ {R : Type}, Cmd R → String := fun _ => "cmd") :
    Http.Cores.EffectBackend (QueryME S E) Cmd E :=
  Typed.dbmBackendE db.pool handler db.source db.counts liveTables db.flowConfig db.checkout_ms
    db.live.announced_max cmdKind

/-- Real on-loop `Http.Cores.EffectBackend` for PostgreSQL running `QueryM`, `watchQuery`, and a
`CmdHandler` directly on each HTTP core's event loop with zero offload threads. -/
def effectBackend (db : Database) {S : Type} {Cmd : Type → Type} (handler : CmdHandler S Cmd)
    (liveTables : List String := []) (cmdKind : ∀ {R : Type}, Cmd R → String := fun _ => "cmd") :
    Http.Cores.EffectBackend (QueryM S) Cmd String :=
  db.effectBackendE handler liveTables cmdKind

/-- A statement's rows, on a session of the pool; none if it did not run. -/
def exec (db : Database) (st : Statement) : Async (Option (List (List (Option String)))) := do
  match ← db.pool.withSession db.checkout_ms (fun s => s.exec (.statement st)) with
  | .ok reply => return (Sql.rowsOf reply).map (·.rows)
  | .error _ => return none

/-- Read `Live.table` every `poll_ms` and tell what `Live.Reader.step` heard; what stops it
returns once its last read has been told and its task has joined cleanly. -/
def listen (db : Database) (hear : Heard → BaseIO Unit) : IO (BaseIO Unit) := do
  let stopped ← IO.mkRef false
  let run : IO Unit := do
    let mut r : Live.Reader := {}
    let sleepMs := CallFlow.clampUInt32 db.live.poll_ms
    while !(← stopped.get) do
      -- Read before and after the statement so freshness and pruning bound the snapshot time.
      let began_ms ← IO.monoMsNow
      let rows ← match ← (do IO.wait (← (db.exec (r.read db.live)).asTask)).toBaseIO with
        | .ok (.ok rows) => pure (rows.bind Live.Reader.rows?)
        | .ok (.error _) | .error _ => pure none
      let finished_ms ← IO.monoMsNow
      let (r', heard, prune) := r.step db.live began_ms rows finished_ms
      r := r'
      for h in heard do hear h
      if let some st := prune then
        discard <| (do IO.wait (← (db.exec st).asTask)).toBaseIO
      unless ← stopped.get do IO.sleep sleepMs
  let task ← IO.asTask run (prio := .dedicated)
  return do
    stopped.set true
    discard <| IO.wait task

def loops (db : Database) {Q A : Type} (p : Program Q A) : Except String (Http.Loops p) :=
  if h : p.handler.ids ≤ Source.block db.source then
    (address db.pool.cfg).map fun addr =>
      -- All cores share `db.pool.budget` (capped at `Pool.Config.max`), so no artificial
      -- `cores_max` cap is required; idle cores shed connections on demand for busy cores.
      { cores_max := none, backend := (db.driver p h).backend addr }
  else .error (db.tooManyIds p)

/-- Close the database's connection pool cleanly. -/
def close (db : Database) : Async Unit :=
  db.pool.close

end Database

instance : Http.WebStore Database where
  lifetime _ := .durable
  start db p := db.start p
  loops db p := db.loops p
  announcements db := some { listen := db.listen }
  metrics db := match db.counts with
    | some c => c.metrics
    | none => pure []

end Lanes.Postgres
