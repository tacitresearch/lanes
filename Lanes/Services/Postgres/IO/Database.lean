/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.IO.Core

/-!
PostgreSQL database handle (`Postgres.Database`): its store (`Database.store`) runs `DbM` over
the unified `Loop`-backed PostgreSQL driver (`Engine.lean` + `Core.lean`),
supporting HA multi-host failover and `targetSessionAttrs` directly on HTTP core loops.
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
  /-- Where transactions draw fresh ids (`DbM.freshId`). -/
  source : Option Source := none
  /-- Where calls are counted, if anywhere. -/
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

/-- Ensure the live-announcement table `lanes_announced` exists under an advisory transaction lock. -/
private def ensureLiveTable (db : Database) : Async (Except String Unit) := do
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

/-- Open a `Postgres.Database` with a configured pool and default sequence `Source`. -/
def «open» (cfg : Client.Config) (policy : Lanes.Pool.Config := {})
    (migrations : List (String × String) := []) (sequence : Sql.Sequence := {}) : IO Database := do
  let pool ← Pool.new cfg policy
  let source ← Source.new sequence
  return { pool, migrations, source := some source }

/-- Open a `Postgres.Database` with typed `Migration`s (including `Migration.ofOps`), compiling
them to PostgreSQL SQL, matching `Memory.Database.openMigrations` and
`Sqlite.Database.openMigrations`. -/
def openMigrations (cfg : Client.Config) (migrations : List Migration) (before : Schema := [])
    (policy : Lanes.Pool.Config := {}) (counts : Option Counts := none)
    (sequence : Sql.Sequence := {}) : IO Database := do
  let pool ← Pool.new cfg policy
  let source ← Source.new sequence
  return { pool, migrations := Migration.postgresFiles migrations before, source := some source, counts }

/-- Run migrations and verify `schema` against the database before calling `store`. When
`liveTables` is non-empty, also ensures `lanes_announced` exists. -/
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

/-- Execute a standalone read-only `RawQuery` inside a `SERIALIZABLE READ ONLY` transaction. -/
def runRawQuery (db : Database) {Db E α : Type} (q : RawQuery Db E α)
    (kind : String := "rawQuery") : Async (Outcome E α) :=
  Typed.runRawQuery db.pool db.counts kind db.flowConfig db.checkout_ms q

/-- The store on `db`, of the tables `S`: a write to one of `liveTables` is announced to
`lanes_announced` inside its `SERIALIZABLE` transaction, before `COMMIT`. Call `prepareSchema`
before serving. -/
def store (db : Database) (S E : Type) [Tables S] (liveTables : List String := [])
    (announcedWrites : Option (IO.Ref Nat) := none) : Store S E where
  txn kind t := Typed.runDbM db.pool db.source db.counts kind db.flowConfig db.checkout_ms t
    liveTables announcedWrites db.live.announced_max
  query kind q := Typed.runDbM db.pool db.source db.counts kind db.flowConfig db.checkout_ms q
  watch kind q := Typed.watchDbM db.pool db.counts kind db.flowConfig db.checkout_ms liveTables q
  onCores := some (Typed.onCores S E db.pool db.source db.counts liveTables db.flowConfig
    db.checkout_ms db.live.announced_max)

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

/-- Live commit announcements for `EffectOptions.announcements`. -/
def announcements (db : Database) : Announcements := { listen := db.listen }

/-- Store call metrics families for `EffectOptions.metrics`. -/
def metrics (db : Database) : BaseIO (List Metrics.Family) :=
  match db.counts with
  | some c => c.metrics
  | none => pure []

/-- Close the database's connection pool cleanly. -/
def close (db : Database) : Async Unit :=
  db.pool.close

end Database

end Lanes.Postgres
