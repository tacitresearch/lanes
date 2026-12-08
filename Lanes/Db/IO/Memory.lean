/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Memory
public import Lanes.Db.DbM
public import Lanes.Db.RawSql
public import Lanes.Db.Store
public import Lanes.Lib.Crypto.Random
public import Lanes.Lib.Log
public import Lanes.Runtime.IO.Clock
public import Lanes.Db.Backend
public import Lanes.Db.IO.Counts
public import Lanes.Lib.Net.IO.Hint

/-!
The store in memory as the store `main` chooses (`Http.WebStore`): `Db.Memory.Database`. What it
holds is one reference, and each call and each start of a program is one `modifyGet` of a pure
function of it (`Memory.Held.txn`, `Memory.Held.declare`, `DbM`). It decides nothing.

- `new` runs the migrations it is given as their functions (`Memory.Held.migrate`, including
  `Migration.ofOps`).
- `start` takes the program's tables as PostgreSQL's `start` compares them
  (`Memory.Held.declare`), and refuses a program whose calls take more ids than a block.
- `store` runs typed `DbM` programs directly via `SqlOp` + `decode` with lazy `freshId`, live
  change capture, and `Counts` tallies.
- Its calls run by its driver on each core's loop and on its runner's thread, each calling the
  same reference, at the moment the caller gives.
- Its calls are numbered from a beginning drawn at random below `Memory.begin_max`, unless a test
  gives one.
-/

public section

namespace Lanes.Db.Memory

open Std.Async

/-- What the store holds: its tables and calls, the commits that changed something, numbered, and
the last `Database.heard_max` of them in an O(1) ring buffer for listeners. -/
structure Stored where
  held : Held
  commits : Nat := 0
  heard : Array (Nat × List Change) := #[]
  heardHead : Nat := 0

private def pushHeard (heard : Array (Nat × List Change)) (head cap : Nat)
    (entry : Nat × List Change) : Array (Nat × List Change) × Nat :=
  if cap == 0 then (#[], 0)
  else if heard.size < cap then (heard.push entry, 0)
  else (heard.setIfInBounds head entry, (head + 1) % cap)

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
  /-- The most announcements kept for listeners behind; one further behind hears `lost`. -/
  heard_max : Nat
  /-- The most listeners at once; one more is refused. -/
  listeners_max : Nat
  /-- One for each listener, by its number, sent to after each commit that changed something. -/
  private listeners : IO.Ref (Array (Nat × Std.CloseableChannel Unit))
  private nextListener : IO.Ref Nat

namespace Database

/-- A beginning below `begin_max`, from 8 random bytes. -/
def drawBegin : IO (Fin begin_max) := do
  let n ← Random.randomNat 8
  return ⟨n % begin_max, Nat.mod_lt _ (by decide)⟩

/-- A store that holds the tables the migrations make, as their functions leave them
(`Memory.Held.migrate`), its calls numbered from `begin`, drawn at random unless given. -/
def new (begin : Option (Fin begin_max) := none)
    (counts : Option Counts := none) (migrations : List Migration := []) (heard_max : Nat := 1024)
    (listeners_max : Nat := 64) : IO Database := do
  let first ← match begin with
    | some b => pure b
    | none => drawBegin
  let held := Held.migrate migrations { state := { db := {}, next := first.val } }
  let (runner, runnerCounts) ← Runtime.Runner.start {} (fun _ => counts.mapM (·.part)) fun _ => {}
  return { held := ← IO.mkRef { held }, runner, runnerCounts, counts, written := ← Hint.new, heard_max, listeners_max
           listeners := ← IO.mkRef #[], nextListener := ← IO.mkRef 0 }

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
  if announced then db.written.give
  if announced then for (_, l) in ← db.listeners.get do discard <| l.trySend ()

/-- Count the call's one attempt, if it was made, and its outcome, which `check` may refuse. -/
private def finish {E α : Type} (counts : Option Counts) (kind : String) (attempt : Option (Attempt E α))
    (check : Outcome E α → Outcome E α := id) : BaseIO (Outcome E α) := do
  let outcome := check (Retry.loop 1 0 attempt.toList)
  if let some c := counts then
    c.count kind Tally.called
    if let some a := attempt then c.count kind (Tally.attempted a)
    c.count kind (Tally.ended outcome)
  return outcome

private def runQuery (db : Database) {S E α : Type} [Tables S] (moment : Moment) (q : QueryM S E α)
    (kind : String) (counts : Option Counts) : BaseIO (Outcome E α) := do
  let st ← db.held.get
  finish counts kind (some (ended ((runDbMTracked false moment (fun _ => 0) q 0 st.held.state.db).map (·.1))))

/-- One `modifyGet` runs the transaction, takes its ids and keeps what listeners will hear. -/
private def runTxn (db : Database) {S E α : Type} [Tables S] (moment : Moment) (t : TxnM S E α)
    (kind : String) (liveTables : List String) (counts : Option Counts) : BaseIO (Outcome E α) := do
  let trackChanges := !liveTables.isEmpty || !(← db.listeners.get).isEmpty
  let (attempt, announced) ← db.held.modifyGet fun ⟨held, commits, heard, heardHead⟩ =>
    let (attempt, cs, held) := held.txn trackChanges moment t
    let filteredCs := announced liveTables cs
    if filteredCs.isEmpty then ((attempt, false), ⟨held, commits, heard, heardHead⟩)
    else
      let k := commits + 1
      let (heard, heardHead) := pushHeard heard heardHead db.heard_max (k, filteredCs)
      ((attempt, true), ⟨held, k, heard, heardHead⟩)
  let outcome ← finish counts kind (some attempt)
  db.notifyIf announced
  return outcome

private def watchQuery (db : Database) {S E α : Type} [Tables S] (moment : Moment) (q : QueryM S E α)
    (liveTables : List String) (kind : String) (counts : Option Counts) :
    BaseIO (Outcome E (α × Version × List Span)) := do
  let st ← db.held.get
  finish counts kind (some (watched q moment st.held.state.db st.commits)) (liveChecked liveTables)

private def rawAttempt {S E α : Type} [FromRawDb S] (q : RawQuery S E α) (db : Db) : Attempt E α :=
  match FromRawDb.fromRaw? (Db := S) with
  | some decodeDb =>
    match q.spec (decodeDb db) with
    | .ok a => .committed a
    | .error e => .aborted e
  | none => .refused "runRawQuery on Memory requires a FromRawDb instance (generated by lanes_data schema)"

/-- Execute a standalone read-only `RawQuery` on the in-memory store by evaluating `q.spec` on the
decoded typed state (`FromRawDb S`, derived automatically by `lanes_data schema`). -/
def runRawQuery (db : Database) {S E α : Type} [FromRawDb S] (q : RawQuery S E α)
    (kind : String := "rawQuery") (counts : Option Counts := db.counts) : BaseIO (Outcome E α) := do
  let st ← db.held.get
  finish counts kind (some (rawAttempt q st.held.state.db))

/-- Watch a standalone read-only `RawQuery` on the in-memory store, checking its declared `tables`
footprint against `liveTables`; its rows and version come from one read of the store. -/
def watchRawQuery (db : Database) {S E α : Type} [FromRawDb S] (q : RawQuery S E α)
    (liveTables : List String) (kind : String := "watchRaw") :
    BaseIO (Outcome E (α × Version × List Span)) := do
  let st ← db.held.get
  let spans := q.tables.map Span.wholeTable
  let attempt := (rawAttempt q st.held.state.db).map fun a => (a, Version.ofCount st.commits, spans)
  finish db.counts kind (some attempt) (liveChecked liveTables)

/-- The store on `db`, of the tables `S`: a write to one of `liveTables` is announced. Call
`db.declareSchema` before serving. -/
def store (db : Database) (S E : Type) [Tables S] (liveTables : List String := []) : Store S E :=
  let driver (counts : Option Counts) :
      EffectDriver (Kinded (QueryM S E)) (fun R => String × TxnM S E R) E := {
    query := fun _ moment (kind, q) onDone => do onDone (← db.runQuery moment q kind counts)
    watchQuery := some fun _ moment (kind, q) onDone => do
      onDone (← db.watchQuery moment q liveTables kind counts)
    txn := fun _ moment (kind, t) onDone => do onDone (← db.runTxn moment t kind liveTables counts) }
  { backend := {
      State := Option Counts
      openCore := fun _ => db.counts.mapM (·.part)
      driver := fun counts => (driver counts).map (fun q => ("query", q)) id }
    runner := db.runner
    onRunner := driver db.runnerCounts }

/-- Listen from the commit after `cursor`: tell `hear` each commit kept since, or `lost` when some
were let go. -/
def catchUp (db : Database) (hear : Heard → BaseIO Unit) (cursor : Nat) : BaseIO Nat := do
  let target := (← db.held.get).commits
  let mut cursor := cursor
  for _ in [cursor:target] do
    let st ← db.held.get
    match st.heard[st.heardHead]? with
    | none => return max cursor st.commits
    | some (first, _) =>
      if cursor + 1 < first then
        hear (.lost (Version.ofCount st.commits))
        return st.commits
      let offset := cursor + 1 - first
      if offset < st.heard.size then
        match st.heard[(st.heardHead + offset) % st.heard.size]? with
        | none => return max cursor st.commits
        | some (k, cs) =>
          hear (.commit (Version.ofCount k) cs)
          cursor := k
      else return max cursor st.commits
  return cursor

/-- Tell `hear` `lost` with the version now, then each commit after it; or refuse past
`listeners_max`. What it returns stops it. -/
def listen (db : Database) (hear : Heard → BaseIO Unit) : IO (BaseIO Unit) := do
  let woken ← Std.CloseableChannel.new (some 1)
  let n ← db.nextListener.modifyGet fun n => (n, n + 1)
  let taken ← db.listeners.modifyGet fun ls =>
    if ls.size < db.listeners_max then (true, ls.push (n, woken)) else (false, ls)
  unless taken do throw (IO.userError s!"the store in memory has {db.listeners_max} listeners already")
  let start := (← db.held.get).commits
  hear (.lost (Version.ofCount start))
  let ready ← IO.Promise.new
  let run : IO Unit := do
    ready.resolve ()
    let mut cursor := start
    repeat
      let some () ← woken.sync.recv | break
      cursor ← db.catchUp hear cursor
  discard <| IO.asTask run (prio := .dedicated)
  discard <| IO.wait ready.result?
  return do
    db.listeners.modify (·.filter (·.1 != n))
    discard woken.close.toBaseIO

/-- Live commit announcements for `EffectOptions.announcements`. -/
def announcements (db : Database) : Announcements := { listen := db.listen }

/-- Store call metrics families for `EffectOptions.metrics`. -/
def metrics (db : Database) : BaseIO (List Metrics.Family) :=
  match db.counts with
  | some c => c.metrics
  | none => pure []

/-- Stop its runner and close all active live listeners, matching `Sqlite.Database.close` and
`Postgres.Database.close`; a process whose database is not closed does not end. -/
def close (db : Database) : BaseIO Unit := do
  db.runner.stop
  let ls ← db.listeners.modifyGet fun ls => (ls, #[])
  for (_, ch) in ls do discard ch.close.toBaseIO

end Database

end Lanes.Db.Memory
