/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Memory
public import Lanes.Db.DbM
public import Lanes.Db.Store
public import Lanes.Lib.Crypto.Random
public import Lanes.Lib.Log
public import Lanes.Lib.Time.IO.Clock
public import Lanes.Db.Backend
public import Lanes.Db.IO.Backend
public import Lanes.Db.IO.Counts
public import Lanes.Lib.Net.IO.Hint

/-!
The store in memory as the store `main` chooses (`Db.Choice`): `Db.Memory.Database`. What it
holds is one reference, and each call and each start of a program is one `modifyGet` of a pure
function of it (`Memory.Held.txn`, `Memory.Held.declare`, `DbM`). It decides nothing.

- `new` runs the migrations it is given as their functions (`Memory.Held.migrate`, including
  `Migration.ofOps`).
- `start` takes the program's tables as PostgreSQL's `start` compares them
  (`Memory.Held.declare`), and refuses a program whose calls take more ids than a block.
- `store` runs typed `DbM` programs directly via `Sql.Op` + `decode` with lazy `freshId`, live
  change capture, and `Counts` tallies.
- Its calls run by its driver on each core's loop and on its runner's thread, each calling the
  same reference, at the moment the caller gives.
- Its calls are numbered from a beginning drawn at random below `Memory.begin_max`, unless a test
  gives one.
-/

public section

namespace Lanes.Db.Memory

open Lanes.Db.Sql

open Std.Async

/-- What the store holds: its tables and calls, and the last `Database.heard_max` numbered
commits in a bounded `HeardRing` for listeners. -/
structure Stored where
  held : Held
  ring : HeardRing := {}

/-- The store in memory. Every program started on it shares its tables, its numbers of calls
and its counts. What it holds ends with its process. -/
structure Database where
  private mk ::
  private held : IO.Ref Stored
  /-- The thread of every call off the cores, and the counts it keeps. -/
  private runner : Runtime.Runner
  private runnerCounts : Option Counts
  /-- Where the calls of every program started on it are counted, if anywhere. -/
  counts : Option Counts
  /-- Given after each call that committed and changed something, so that a waiter whose own
  calls change nothing is not woken by them. -/
  written : Hint
  /-- The most announcements held for listeners behind; one further behind hears `lost`. -/
  heard_max : Nat
  /-- The most listeners at once; one more is refused. -/
  listeners_max : Nat
  private listeners : HeardRing.Listeners

namespace Database

/-- A beginning below `begin_max`, from 8 random bytes. -/
def drawBegin : IO (Fin begin_max) := do
  let n ← Random.randomNat 8
  return ⟨n % begin_max, Nat.mod_lt _ (by decide)⟩

/-- A store that holds the tables the migrations make, as their functions leave them
(`Memory.Held.migrate`), its calls numbered from `begin`, drawn at random unless given, and its
live versions from `liveBase` (`HeardRing.base`), unless given the clock's milliseconds times
`HeardRing.span`: past those of a store an earlier process held, in memory or on a SQLite file
(`Sqlite.Store.boot`), while the clock goes forward. A test that compares it with `Http.Loopback`, which numbers from zero, gives `0`. -/
def new (begin : Option (Fin begin_max) := none)
    (counts : Option Counts := none) (migrations : List Migration := []) (heard_max : Nat := 1024)
    (listeners_max : Nat := 64) (liveBase : Option Nat := none) : IO Database := do
  let first ← match begin with
    | some b => pure b
    | none => drawBegin
  let held := Held.migrate migrations { state := { db := {}, next := first.val } }
  let (runner, runnerCounts) ← Runtime.Runner.start {} (fun _ => counts.mapM (·.part)) fun _ => {}
  let listeners ← HeardRing.Listeners.new listeners_max "the store in memory"
  let base ← match liveBase with
    | some base => pure base
    | none => pure ((← Lanes.Clock.wallMs) * HeardRing.span)
  let ring : HeardRing := { base }
  return { held := ← IO.mkRef { held, ring }, runner, runnerCounts, counts, written := ← Hint.new,
           heard_max, listeners_max, listeners }

/-- Open an in-memory database with typed `Migration`s, matching `Sqlite.Database.openMigrations`
and `Postgres.Database.openMigrations`. -/
def openMigrations (migrations : List Migration) (counts : Option Counts := none)
    (begin : Option (Fin begin_max) := none) (heard_max : Nat := 1024)
    (listeners_max : Nat := 64) : IO Database :=
  new begin counts migrations heard_max listeners_max

/-- Apply migrations (including typed `Migration.ofOps`) to an existing in-memory database. -/
def migrate (db : Database) (ms : List Migration) : BaseIO Unit :=
  db.held.modify fun st => { st with held := Held.migrate ms st.held }

/-- Declare and verify `schema` against the store's tables (`Held.declare`). -/
def declareSchema (db : Database) (schema : Schema) : BaseIO (Except (List String) Unit) := do
  let problems ← db.held.modifyGet fun st =>
    let (problems, held) := Held.declare schema st.held
    (problems, { st with held })
  if problems.isEmpty then return .ok () else return .error problems

private def notifyIf (db : Database) (announced : Bool) : BaseIO Unit := do
  if announced then
    db.written.give
    db.listeners.wake

/-- Count the call's one attempt, if it was made, and its outcome, which `check` may refuse. -/
private def finish {E α : Type} (counts : Option Counts) (kind : String) (attempt : Option (Attempt E α))
    (check : Outcome E α → Outcome E α := id) : BaseIO (Outcome E α) := do
  let outcome := check (Retry.loop 1 0 attempt.toList)
  if let some c := counts then
    c.count kind Tally.called
    if let some a := attempt then c.count kind (Tally.attempted a)
    c.count kind (Tally.ended outcome)
  return outcome

private def runQuery (db : Database) {S E α : Type} [DbState S] (moment : Moment) (q : QueryM S E α)
    (kind : String) (counts : Option Counts) : BaseIO (Outcome E α) := do
  let st ← db.held.get
  finish counts kind (some (ended ((runDbMTracked false moment (fun _ => 0) q 0 st.held.state.db).map (·.1))))

/-- One `modifyGet` runs the transaction, takes its ids and keeps what listeners will hear. -/
private def runTxn (db : Database) {S E α : Type} [DbState S] (moment : Moment) (t : TxnM S E α)
    (kind : String) (liveTables : List String) (counts : Option Counts) : BaseIO (Outcome E α) := do
  let hasListeners := !(← db.listeners.isEmpty)
  let trackChanges := !liveTables.isEmpty || hasListeners
  let (attempt, didAnnounce) ← db.held.modifyGet fun ⟨held, ring⟩ =>
    let (attempt, cs, held) := held.txn trackChanges moment t
    let (didAnnounce, ring) := ring.record db.heard_max (announced liveTables cs)
    ((attempt, didAnnounce), ⟨held, ring⟩)
  let outcome ← finish counts kind (some attempt)
  db.notifyIf didAnnounce
  return outcome

private def watchQuery (db : Database) {S E α : Type} [DbState S] (moment : Moment) (q : QueryM S E α)
    (liveTables : List String) (kind : String) (counts : Option Counts) :
    BaseIO (Outcome E (α × Version × List Span)) := do
  let st ← db.held.get
  finish counts kind (some (watched q moment st.held.state.db (st.ring.number st.ring.commits))) (liveChecked liveTables)

/-- The store on `db`, of the tables `S`: a write to one of `liveTables` is announced. Call
`db.declareSchema` before serving. -/
def store (db : Database) (S E : Type) [DbState S] (liveTables : List String := []) : Store S E :=
  let driver (counts : Option Counts) :
      Driver S E (fun R => String × TxnM S E R) := {
    query := fun _ kind moment q onDone => do onDone (← db.runQuery moment q kind counts)
    watchQuery := some fun _ kind moment q onDone => do
      onDone (← db.watchQuery moment q liveTables kind counts)
    txn := fun _ moment (kind, t) onDone => do onDone (← db.runTxn moment t kind liveTables counts) }
  { backend := {
      State := Option Counts
      openCore := fun _ => db.counts.mapM (·.part)
      driver := driver }
    runner := db.runner
    onRunner := driver db.runnerCounts }

/-- Where this store's live versions begin (`HeardRing.base`). -/
def liveBase (db : Database) : BaseIO Nat := return (← db.held.get).ring.base

/-- Listen from the commit after `cursor`: tell `hear` each commit kept since, or `lost` when some
were let go. -/
def catchUp (db : Database) (hear : Heard → BaseIO Unit) (cursor : Nat) : BaseIO Nat :=
  HeardRing.catchUp (return (← db.held.get).ring) hear cursor

/-- Tell `hear` `lost` with the version now, then each commit after it; or refuse past
`listeners_max`. What it returns stops it. -/
def listen (db : Database) (hear : Heard → BaseIO Unit) : IO (BaseIO Unit) :=
  db.listeners.listen (return (← db.held.get).ring) hear

/-- Live commit announcements for `ServeOptions.announcements`. -/
def announcements (db : Database) : Announcements := { listen := db.listen }

/-- Store call metrics families for `ServeOptions.metrics`. -/
def metrics (db : Database) : BaseIO (List Metrics.Family) :=
  match db.counts with
  | some c => c.metrics
  | none => pure []

/-- Stop its runner and close all active live listeners, matching `Sqlite.Database.close` and
`Postgres.Database.close`. -/
def close (db : Database) : BaseIO Unit := do
  db.runner.stop
  db.listeners.close

end Database

end Lanes.Db.Memory
