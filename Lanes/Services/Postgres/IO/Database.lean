/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.IO.Core

/-!
PostgreSQL database handle (`Postgres.Database`): its store (`Database.store`) runs `DbM` on each
HTTP core's loop and, for every other caller, on the `Runtime.Runner` the database owns, which
also runs its scripts (`Database.script`): migrations, the schema's check, raw queries, and the
live announcements' reads.
-/

public section

namespace Lanes.Postgres

open Std.Async Lanes.Db Lanes.Db.Sql

/-- What a `Postgres.Database` is opened with (`Database.open`). -/
structure Database.Config where
  pool : Pool
  /-- The connections of the pool's `max` the database's runner holds; the HTTP cores split the
  rest (`Postgres.coreSlice`). At least 1. -/
  runner_max : Nat := 1
  /-- Each a file's name and its text, run once each, in the order of their names
  (`Postgres.migrateOnce`). -/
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
  `backoff_max_ms` (`Retry.backoff_ms`). -/
  backoff_ms : Nat := 10
  backoff_max_ms : Nat := 200
  /-- How each instance reads the commits' changes (`Live.Reader`). -/
  live : Live.Reader.Config := {}
  /-- Accept extra nullable or defaulted columns during startup schema verification for rolling
  deploys. Defaults to `false` (strict). -/
  allowExtraColumns : Bool := false

/-- A database on PostgreSQL, as the store of an application: the runner it owns runs every
call that is not on an HTTP core, from `Database.open` until `Database.close`. -/
structure Database extends Database.Config where
  private runner : Runtime.Runner
  /-- The core on `runner`'s thread, used by no other. -/
  private core : Core

namespace Database

def Config.flowConfig (c : Database.Config) : CallFlow.Config :=
  { attempts_max := c.attempts_max, backoff_ms := c.backoff_ms, backoff_max_ms := c.backoff_max_ms }

/-- Open `c`, starting the runner its calls off the HTTP cores run on; refused when the pool's
`max` cannot give the runner `runner_max` (`Postgres.sliceProblem`). The cores are not known
yet: a server of more than `max - runner_max` of them is refused by `Http.serve`, which throws
why (`Postgres.onCores`). Close the database on every path from here, a throw's included
(`Postgres.App.store` does): until then its runner's thread runs, and a Lean `main` waits for
every thread to end before it reports what it threw, so it would never end. -/
def «open» (c : Database.Config) : IO Database := do
  if let some why := sliceProblem c.pool.policy.max c.runner_max 0 then
    throw (IO.userError s!"lanes: PostgreSQL: {why}")
  let (runner, core) ← Runtime.Runner.start {}
    (Core.openOnPlace c.pool (runnerPool c.pool.policy c.runner_max) c.source c.counts c.flowConfig
      c.checkout_ms c.live.announced_max) Core.hooks
  return { c with runner, core }

/-- Open a `Postgres.Database` with typed `Migration`s (including `Migration.ofOps`), compiling
them to PostgreSQL SQL, matching `Memory.Database.openMigrations` and
`Sqlite.Database.openMigrations`. -/
def openMigrations (cfg : Client.Config) (migrations : List Migration) (before : Schema := [])
    (policy : Lanes.Pool.Config := {}) (counts : Option Counts := none)
    (sequence : Sql.Sequence := {}) : IO Database := do
  let pool ← Pool.new cfg policy
  Database.open
    { pool, migrations := Migration.postgresFiles migrations before, source := some ⟨sequence⟩, counts }

/-- Primary target address for a core's loop: multi-host configs and `targetSessionAttrs` are
supported directly on loops by `Wire.dialPlan`. -/
def address (cfg : Client.Config) : Except String Database.Target :=
  match Address.of cfg.host with
  | .ip (.v4 n) => .ok (.address ⟨((Digits.split 256 4 n.val).map Nat.toUInt8).toArray⟩)
  | .ip (.v6 n) => .ok (.address ⟨((Digits.split 256 16 n.val).map Nat.toUInt8).toArray⟩)
  | .name name => .ok (.name name)

/-- Run `s` on one connection, attempted again as `CallFlow` decides; a call with a `kind` is
counted under it. -/
def attempt (db : Database) {E α : Type} (s : Script (Attempt E α)) (kind : Option String := none) :
    Async (Outcome E α) :=
  db.runner.submit (.failed .unavailable) fun id onDone => db.core.script id kind s onDone

/-- Run `s` on one connection. It is tried again only while no connection was handed to it. -/
def script (db : Database) {α : Type} (s : Script α) : Async (Outcome Empty α) :=
  db.attempt (.committed <$> s)

/-- A statement's rows, on a connection of the database; none if it did not run. -/
def exec (db : Database) (st : Statement) : Async (Option (List (List (Option String)))) := do
  match ← db.script (Script.statement st) with
  | .ok reply => return (Sql.rowsOf reply).map (·.rows)
  | .aborted e => nomatch e
  | .failed _ | .unknown _ => return none

/-- Why the last connection that failed to open closed, if one has. -/
def lastFailure (db : Database) : BaseIO (Option Closing) := db.core.lastFailure

/-- The runner's connections, open or being opened, as its thread last left them. -/
def connections (db : Database) : BaseIO Nat := return (← db.core.state.get).lines.size

/-- What a script's problems are, or why it did not run. -/
def problems (db : Database) (s : Script (List String)) : Async (List String) := do
  match ← db.script s with
  | .ok problems => return problems
  | .aborted e => nomatch e
  | .failed _ | .unknown _ =>
    let why := match ← db.lastFailure with
      | some w => s!": {repr w}"
      | none => ""
    return [s!"cannot run on PostgreSQL at {db.pool.cfg.host}:{db.pool.cfg.port}{why}"]

/-- Run migrations and verify `schema` against the database before calling `store`. When
`liveTables` is non-empty, also ensures `lanes_announced` exists. -/
def prepareSchema (db : Database) (schema : Schema) (liveTables : List String := []) :
    Async (List String) := do
  let problems ← db.problems (Postgres.prepare schema db.migrations (db.source.map (·.sequence)).toList
    db.allowExtraColumns)
  unless problems.isEmpty do return problems
  if liveTables.isEmpty then return []
  match ← db.script Postgres.ensureLiveTable with
  | .ok true => return []
  | .ok false | .failed _ | .unknown _ => return [s!"cannot create {Live.table}"]
  | .aborted e => nomatch e

/-- Claim up to `limit` unspent pending due jobs from `table` using PostgreSQL
`FOR UPDATE SKIP LOCKED` in autocommit `READ COMMITTED`, returning `(leasedRows, spentIds)`.
Counted under `kind` in `db.counts` and retried via `CallFlow` on transient failures. -/
def claimSkipLocked {E : Type} (db : Database) (kind : String) (moment : Moment)
    (table : Db.Sql.Table) (maxAttempts nextDue : Int64) (limit : Nat) :
    Async (Outcome E (List Db.Sql.Row × List Int64)) := do
  if limit == 0 then return .ok ([], [])
  let now_ms := Int64.ofNat moment.now_ms
  let stmt := Sql.claimSkipLockedStmt table.name now_ms maxAttempts nextDue limit
  let s : Script (Attempt E (List Db.Sql.Row × List Int64)) := do
    let reply ← Script.statement stmt
    return Sql.claimSkipLockedAttempt table reply
  db.attempt s (some kind)

/-- The store on `db`, of the tables `S`: a write to one of `liveTables` is announced to
`lanes_announced` inside its `SERIALIZABLE` transaction, before `COMMIT`. Call `prepareSchema`
before serving. -/
def store (db : Database) (S E : Type) [DbState S] (liveTables : List String := []) : Store S E where
  backend := Postgres.onCores S E db.pool db.runner_max db.source db.counts liveTables db.flowConfig
    db.checkout_ms db.live.announced_max
  runner := db.runner
  onRunner := Core.driver S E db.core liveTables
  claimSkipLocked := fun kind moment table maxAttempts nextDue limit =>
    if liveTables.contains table.name then none
    else some (db.claimSkipLocked kind moment table maxAttempts nextDue limit)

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

/-- Live commit announcements for `ServeOptions.announcements`. -/
def announcements (db : Database) : Announcements := { listen := db.listen }

/-- Store call metrics families for `ServeOptions.metrics`. -/
def metrics (db : Database) : BaseIO (List Metrics.Family) :=
  match db.counts with
  | some c => c.metrics
  | none => pure []

/-- Stop the database's runner: calls still waiting fail, and its connections close. -/
def close (db : Database) : Async Unit :=
  db.runner.stop

/-- A database opened on `cfg` for `s` alone, and closed: the script's problems, or why it did
not run. -/
def once (cfg : Client.Config) (s : Script (List String)) : Async (List String) := do
  let db ← Database.open { pool := ← Pool.new cfg { max := 1 }, attempts_max := 1 }
  try db.problems s finally db.close

end Database

end Lanes.Postgres
