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
public import Lanes.Web.IO.Cores
public import Lanes.Web.IO.Store
public import Lanes.Lib.Net.IO.Hint

/-!
The store in memory as the store `main` chooses (`Http.WebStore`): `Db.Memory.Database`. What it
holds is one reference, and each call and each start of a program is one `modifyGet` of a pure
function of it (`Memory.Held.call`, `Memory.Held.declare`, `DbM`). It decides nothing.

- `new` runs the migrations it is given as their functions (`Memory.Held.migrate`, including
  `Migration.ofOps`).
- `start` takes the program's tables as PostgreSQL's `start` compares them
  (`Memory.Held.declare`), and refuses a program whose calls take more ids than a block.
- `store` runs typed `DbM` programs directly via `SqlOp` + `decode` with lazy `freshId`, live
  change capture, and `Counts` tallies.
- Its calls run by its driver on loops, or on offload threads, each core calling the same reference.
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
  private moment : IO Moment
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

/-- Execute a `DbM` purely through `op.sql` + `op.decode` in one pass, capturing exact live
`Change`s and read `Span`s along with the number of `freshId`s consumed. -/
def runDbMTracked {eff : Effect} {S E α : Type} [Tables S] (trackChanges : Bool)
    (moment : Moment) (ids : Nat → Int64) :
    DbM eff S E α → Nat → Db → Except (SqlError E) (α × Db × Nat × List Change × List Span)
  | .pure a, i, db => .ok (a, db, i, [], [])
  | .abort e, _, _ => .error (.aborted e)
  | .moment k, i, db => runDbMTracked trackChanges moment ids (k moment) i db
  | .freshIdK _ k, i, db => runDbMTracked trackChanges moment ids (k (ids i)) (i + 1) db
  | .read op k, i, db =>
    match op.sql.exec db with
    | .error e => .error (.sql e)
    | .ok (res, _) =>
      match op.decode res with
      | .error e => .error (.sql e)
      | .ok v =>
        let sp := op.sql.spans
        (runDbMTracked trackChanges moment ids (k v) i db).map fun (a, db', i', cs, sps) =>
          (a, db', i', cs, sp ++ sps)
  | .write _ op k, i, db =>
    match op.sql.exec db with
    | .error e => .error (.sql e)
    | .ok (res, db') =>
      match op.decode res with
      | .error e => .error (.sql e)
      | .ok v =>
        let old (t : Table) (key : Row) := (t.only (db.rows t.name) key).map (Change.ofRow t)
        let cs0 := if trackChanges then op.sql.changes old res (op.sql.returned db) else []
        (runDbMTracked trackChanges moment ids (k v) i db').map fun (a, db'', i', cs, sps) =>
          (a, db'', i', cs0 ++ cs, sps)
  | .bothK _ l r k, i, db =>
    match runDbMTracked trackChanges moment ids l i db with
    | .error e => .error e
    | .ok (a, db₁, i₁, cs₁, sp₁) =>
      match runDbMTracked trackChanges moment ids r i₁ db₁ with
      | .error e => .error e
      | .ok (b, db₂, i₂, cs₂, sp₂) =>
        (runDbMTracked trackChanges moment ids (k (a, b)) i₂ db₂).map fun (c, db₃, i₃, cs₃, sp₃) =>
          (c, db₃, i₃, cs₁ ++ cs₂ ++ cs₃, sp₁ ++ sp₂ ++ sp₃)

/-- How an attempt on the store in memory ended: it is never tried again. -/
def ended {E α : Type} : Except (SqlError E) α → Attempt E α
  | .ok a => .committed a
  | .error (.aborted e) => .aborted e
  | .error (.sql why) => .refused why

namespace Database

/-- The moment of a call: the wall clock and 64 random bits. -/
def now : IO Moment := do
  return { now_ms := ← Clock.wallMs, seed := ← Random.randomUInt64 }

/-- A beginning below `begin_max`, from 8 random bytes. -/
def drawBegin : IO (Fin begin_max) := do
  let n ← Random.randomNat 8
  return ⟨n % begin_max, Nat.mod_lt _ (by decide)⟩

/-- A store that holds the tables the migrations make, as their functions leave them
(`Memory.Held.migrate`), its calls numbered from `begin`, drawn at random unless given, each at
the moment `moment` gives. A call whose moment cannot be read is answered `unavailable` and is
not stepped. -/
def new (begin : Option (Fin begin_max) := none) (moment : IO Moment := now)
    (counts : Option Counts := none) (migrations : List Migration := []) (heard_max : Nat := 1024)
    (listeners_max : Nat := 64) : IO Database := do
  let first ← match begin with
    | some b => pure b
    | none => drawBegin
  let held := Held.migrate migrations { state := { db := {}, next := first.val } }
  return { held := ← IO.mkRef { held }, moment, counts, written := ← Hint.new, heard_max, listeners_max
           listeners := ← IO.mkRef #[], nextListener := ← IO.mkRef 0 }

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

private def runQuery (db : Database) {S E α : Type} [Tables S] (q : QueryME S E α) (kind : String)
    (counts : Option Counts) : BaseIO (Outcome E α) := do
  let attempt ← match ← db.moment.toBaseIO with
    | .ok moment => do
      let st ← db.held.get
      pure (some (ended ((runDbMTracked false moment (fun _ => 0) q 0 st.held.state.db).map (·.1))))
    | .error _ => pure none
  finish counts kind attempt

/-- One `modifyGet` runs the transaction, takes its ids and keeps what listeners will hear. -/
private def runTxn (db : Database) {S E α : Type} [Tables S] (t : TxnME S E α) (kind : String)
    (liveTables : List String) (counts : Option Counts) : BaseIO (Outcome E α) := do
  let trackChanges := !liveTables.isEmpty || !(← db.listeners.get).isEmpty
  let (attempt, announced) ← match ← db.moment.toBaseIO with
    | .ok moment => db.held.modifyGet fun ⟨held, commits, heard, heardHead⟩ =>
        let s := held.state
        let idAt (idx : Nat) : Int64 := Int64.ofNat (first (s.next + idx / block) + idx % block)
        match runDbMTracked trackChanges moment idAt t 0 s.db with
        | .error e => ((some (ended (.error e)), false), ⟨held, commits, heard, heardHead⟩)
        | .ok (a, db', idsUsed, cs, _) =>
          let blocksUsed := if idsUsed == 0 then 0 else (idsUsed + block - 1) / block
          if s.next + blocksUsed ≤ next_max then
            let held' : Held := { held with state := { db := db', next := s.next + blocksUsed } }
            let filteredCs := if liveTables.isEmpty then cs else cs.filter fun ch => liveTables.contains ch.table
            if filteredCs.isEmpty then
              ((some (.committed a), false), ⟨held', commits, heard, heardHead⟩)
            else
              let k := commits + 1
              let (heard, heardHead) := pushHeard heard heardHead db.heard_max (k, filteredCs)
              ((some (.committed a), true), ⟨held', k, heard, heardHead⟩)
          else
            ((some .dropped, false), ⟨held, commits, heard, heardHead⟩)
    | .error _ => pure (none, false)
  let outcome ← finish counts kind attempt
  db.notifyIf announced
  return outcome

private def watchQuery (db : Database) {S E α : Type} [Tables S] (q : QueryME S E α)
    (liveTables : List String) (kind : String) : BaseIO (Outcome E (α × Version × List Span)) := do
  let attempt ← match ← db.moment.toBaseIO with
    | .ok moment => do
      let st ← db.held.get
      pure (some (ended ((runDbMTracked false moment (fun _ => 0) q 0 st.held.state.db).map
        fun (a, _, _, _, spans) => (a, Version.ofCount st.commits, spans))))
    | .error _ => pure none
  finish db.counts kind attempt (liveChecked liveTables)

/-- Execute a standalone read-only `RawQuery` on the in-memory store by evaluating `q.spec` on the
decoded typed state (`FromRawDb S`, derived automatically by `lanes_data schema`). -/
def runRawQuery (db : Database) {S E α : Type} [FromRawDb S] (q : RawQuery S E α)
    (kind : String := "rawQuery") (counts : Option Counts := db.counts) : BaseIO (Outcome E α) := do
  let st ← db.held.get
  let attempt : Attempt E α := match FromRawDb.fromRaw? (Db := S) with
    | some decodeDb =>
      match q.spec (decodeDb st.held.state.db) with
      | .ok a => .committed a
      | .error e => .aborted e
    | none => .refused "runRawQuery on Memory requires a FromRawDb instance (generated by lanes_data schema)"
  finish counts kind (some attempt)

/-- Watch a standalone read-only `RawQuery` on the in-memory store, checking its declared `tables`
footprint against `liveTables`. -/
def watchRawQuery (db : Database) {S E α : Type} [FromRawDb S] (q : RawQuery S E α)
    (liveTables : List String) (kind : String := "watchRaw") :
    BaseIO (Outcome E (α × Version × List Span)) := do
  let st ← db.held.get
  let spans := q.tables.map Span.wholeTable
  let res ← db.runRawQuery q kind
  return liveChecked liveTables (res.map fun a => (a, Version.ofCount st.commits, spans))

/-- The store on `db`, of the tables `S`: a write to one of `liveTables` is announced. Call
`db.declareSchema` before serving. -/
def store (db : Database) (S E : Type) [Tables S] (liveTables : List String := []) : Store S E where
  txn kind t := do db.runTxn t kind liveTables db.counts
  query kind q := do db.runQuery q kind db.counts
  watch kind q := do db.watchQuery q liveTables kind
  onCores := {
    State := Option Counts
    openCore := fun _ => db.counts.mapM (·.part)
    driver := fun counts => {
      query := fun _ _ q onDone => do onDone (← db.runQuery q "query" counts)
      watchQuery := some fun _ _ q onDone => do onDone (← db.watchQuery q liveTables "watch")
      txn := fun _ _ (kind, t) onDone => do onDone (← db.runTxn t kind liveTables counts) } }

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

end Database

end Lanes.Db.Memory
