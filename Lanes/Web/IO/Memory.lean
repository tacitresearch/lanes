/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Memory
public import Lanes.Db.DbM
public import Lanes.Lib.Crypto.Random
public import Lanes.Lib.Log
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
- `runQuery`, `runTxn`, `watchQuery`, and `typedStore` execute typed `DbM` programs directly via
  `SqlOp` + `decode` with lazy `freshId`, `RETURNING` live change capture, and `Counts` tallies.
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

/-- Map a finished `Result` to the single `Attempt` that produced it for `Tally.attempted`. -/
def attemptOf {A : Type} : Result A → Attempt A
  | .committed a => .committed a
  | .failed (.aborted why) => .aborted why
  | .failed .conflict => .conflict
  | .failed .unavailable => .dropped
  | .failed (.error code) => .error code
  | .unknown => .unknown

/-- Execute one legacy `Program` call in a single pass, returning `(result, nextHeld, changes)`
without evaluating write transactions twice. -/
def stepWithChanges {Q A : Type} (h : Handler Q A) (_fits : h.ids ≤ block) (queries : Queries h)
    (moment : Moment) (q : Q) (held : Held) (ordered : Q → Bool) (trackChanges : Bool) :
    Result A × Held × List Change :=
  let s := held.state
  if s.next < next_max then
    match queries q with
    | some r =>
      match r.val.run s.db with
      | .ok a => (.committed a, { held with state := { s with next := s.next + 1 } }, [])
      | .error why => (.failed (.aborted why), { held with state := { s with next := s.next + 1 } }, [])
    | none =>
      let txn := h.txnAt (context moment s.next h.ids (ordered q)) q
      if trackChanges then
        match txn.runChanges s.db with
        | .ok (a, db', cs) =>
          (.committed a, { held with state := { db := db', next := s.next + 1 } }, cs)
        | .error why =>
          (.failed (.aborted why), { held with state := { s with next := s.next + 1 } }, [])
      else
        match txn.run s.db with
        | .ok (a, db') =>
          (.committed a, { held with state := { db := db', next := s.next + 1 } }, [])
        | .error why =>
          (.failed (.aborted why), { held with state := { s with next := s.next + 1 } }, [])
  else
    (.failed .unavailable, { held with state := { s with next := s.next + 1 } }, [])

private def simpleSqlCond : SqlCond → Option Cond
  | .eq v => some (.eq v)
  | .gt v => some (.gt v)
  | .ge v => some (.ge v)
  | .lt v => some (.lt v)
  | .le v => some (.le v)
  | .anyOf vs => some (.mem vs)
  | .ne _ | .isNull | .isNotNull | .like _ | .ilike _ => none

private def simpleSqlWhere : SqlWhere → Option (List (Nat × Cond))
  | .true_ => some []
  | .atom n c => (simpleSqlCond c).map fun c' => [(n, c')]
  | .and a b => do return (← simpleSqlWhere a) ++ (← simpleSqlWhere b)
  | .or .. | .not _ => none

/-- Read footprint `Span` covered by a `SqlOp` (for live `DbM` watching). -/
def sqlOpSpan : SqlOp → Option Span
  | .get t k | .getForUpdate t k _ => some (.key t.name k)
  | .scan s | .count s =>
    match s.keyset, s.conds.mapM (fun (n, c) => (simpleSqlCond c).map (n, ·)), simpleSqlWhere s.where_ with
    | none, some cs1, some cs2 => some (.range s.table.name (cs1 ++ cs2))
    | some _, _, _ | none, none, _ | none, some _, none => some (.wholeTable s.table.name)
  | .exists_ s | .aggregate s _ _ => some (.wholeTable s.table.name)
  | .insert .. | .upsert .. | .update .. | .patch .. | .updateWhere ..
  | .delete .. | .deleteWhere .. | .rawRead .. => none

/-- Exact `Change`s produced by one `SqlOp` on pre-state `db` (using before/after rows). -/
def sqlOpChanges (db : Db) (o : SqlOp) (res : SqlResult) : List Change :=
  match o with
  | .get .. | .getForUpdate .. | .scan _ | .count _ | .exists_ _ | .aggregate .. | .rawRead .. => []
  | .insert t r =>
    match res with
    | .bool true => [Change.ofRow t r]
    | .bool false | .row _ | .rows _ | .count _ | .agg _ | .unit => []
  | .upsert t r =>
    match res with
    | .bool true =>
      let old := (t.only (db.rows t.name) (t.keyOf r)).map (Change.ofRow t)
      [Change.ofRow t r, Change.before t old (t.keyOf r)]
    | .bool false | .row _ | .rows _ | .count _ | .agg _ | .unit => []
  | .update t r _ =>
    match res with
    | .bool true | .row (some _) =>
      let old := (t.only (db.rows t.name) (t.keyOf r)).map (Change.ofRow t)
      [Change.ofRow t r, Change.before t old (t.keyOf r)]
    | .bool false | .row none | .rows _ | .count _ | .agg _ | .unit => []
  | .patch t k sets _ =>
    match res with
    | .bool true | .row (some _) =>
      match t.only (db.rows t.name) k with
      | some old => [Change.ofRow t (applySets old sets), Change.ofRow t old]
      | none => [Change.ofKey t k]
    | .bool false | .row none | .rows _ | .count _ | .agg _ | .unit => []
  | .updateWhere t conds sets _ extraWhere =>
    let wrote := match res with
      | .rows rs => !rs.isEmpty
      | .count n => n > 0
      | .row _ | .bool _ | .agg _ | .unit => false
    if wrote then
      let sc : RichScan := { table := t, conds, where_ := extraWhere }
      let matched := (db.rows t.name).filter sc.matches
      matched.map (fun r => Change.ofRow t (applySets r sets)) ++ matched.map (Change.ofRow t)
    else []
  | .delete t k _ =>
    match res with
    | .bool true | .row (some _) =>
      match t.only (db.rows t.name) k with
      | some old => [Change.ofRow t old]
      | none => [Change.ofKey t k]
    | .bool false | .row none | .rows _ | .count _ | .agg _ | .unit => []
  | .deleteWhere t conds _ extraWhere =>
    let sc : RichScan := { table := t, conds, where_ := extraWhere }
    ((db.rows t.name).filter sc.matches).map (Change.ofRow t)

/-- Execute a `DbM` purely through `op.sql` + `op.decode` in one pass, capturing exact live
`Change`s and read `Span`s along with the number of `freshId`s consumed. -/
def runDbMTracked {eff : Effect} {S α : Type} (trackChanges : Bool) (moment : Moment)
    (ids : Nat → Int64) :
    DbM eff S α → Nat → Db → Except String (α × Db × Nat × List Change × List Span)
  | .pure a, i, db => .ok (a, db, i, [], [])
  | .abort why, _, _ => .error why
  | .moment k, i, db => runDbMTracked trackChanges moment ids (k moment) i db
  | .freshIdK _ k, i, db => runDbMTracked trackChanges moment ids (k (ids i)) (i + 1) db
  | .read op k, i, db =>
    match op.sql.exec db with
    | .error e => .error e
    | .ok (res, _) =>
      match op.decode res with
      | .error e => .error e
      | .ok v =>
        let sp := (sqlOpSpan op.sql).toList
        (runDbMTracked trackChanges moment ids (k v) i db).map fun (a, db', i', cs, sps) =>
          (a, db', i', cs, sp ++ sps)
  | .write _ op k, i, db =>
    match op.sql.exec db with
    | .error e => .error e
    | .ok (res, db') =>
      match op.decode res with
      | .error e => .error e
      | .ok v =>
        let cs0 := if trackChanges then sqlOpChanges db op.sql res else []
        (runDbMTracked trackChanges moment ids (k v) i db').map fun (a, db'', i', cs, sps) =>
          (a, db'', i', cs0 ++ cs, sps)
  | .bothK l r k, i, db =>
    match runDbMTracked trackChanges moment ids l i db with
    | .error e => .error e
    | .ok (a, db₁, i₁, cs₁, sp₁) =>
      match runDbMTracked trackChanges moment ids r i₁ db₁ with
      | .error e => .error e
      | .ok (b, db₂, i₂, cs₂, sp₂) =>
        (runDbMTracked trackChanges moment ids (k (a, b)) i₂ db₂).map fun (c, db₃, i₃, cs₃, sp₃) =>
          (c, db₃, i₃, cs₁ ++ cs₂ ++ cs₃, sp₁ ++ sp₂ ++ sp₃)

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

def tooManyIds {Q A : Type} (p : Program Q A) : String :=
  s!"a call takes {p.handler.ids} ids, more than a block of the store gives: {block}"

private def notifyIf (db : Database) (announced : Bool) : BaseIO Unit := do
  if announced then db.written.give
  if announced then for (_, l) in ← db.listeners.get do discard <| l.trySend ()

def call (db : Database) {Q A : Type} (p : Program Q A) (fits : p.handler.ids ≤ block)
    (counts : Option Counts) (q : Q) : BaseIO (Result A) := do
  if let some c := counts then c.count (p.kind q) Tally.called
  let trackChanges := !p.liveTables.isEmpty || !(← db.listeners.get).isEmpty
  let (result, attempted, announced) ← match ← db.moment.toBaseIO with
    | .ok moment => db.held.modifyGet fun ⟨held, commits, heard, heardHead⟩ =>
        let (r, held, cs) := stepWithChanges p.handler fits p.queries moment q held p.ordered trackChanges
        if cs.isEmpty then ((r, true, false), ⟨held, commits, heard, heardHead⟩)
        else
          let k := commits + 1
          let (heard, heardHead) := pushHeard heard heardHead db.heard_max (k, cs)
          ((r, true, true), ⟨held, k, heard, heardHead⟩)
    | .error _ => pure (.failed .unavailable, false, false)
  if let some c := counts then
    if attempted then c.count (p.kind q) (Tally.attempted (attemptOf result))
    c.count (p.kind q) (Tally.ended result)
  db.notifyIf announced
  return result

/-- Execute a read-only `QueryM` directly via `op.sql` + `op.decode` on the in-memory store. -/
def runQuery (db : Database) {S α : Type} (q : QueryM S α) (kind : String := "query")
    (counts : Option Counts := db.counts) : BaseIO (Result α) := do
  if let some c := counts then c.count kind Tally.called
  let (result, attempted) ← match ← db.moment.toBaseIO with
    | .ok moment => do
      let st ← db.held.get
      let r := match runDbMTracked false moment (fun _ => 0) q 0 st.held.state.db with
        | .ok (a, _, _, _, _) => .committed a
        | .error why => .failed (.aborted why)
      pure (r, true)
    | .error _ => pure (.failed .unavailable, false)
  if let some c := counts then
    if attempted then c.count kind (Tally.attempted (attemptOf result))
    c.count kind (Tally.ended result)
  return result

/-- Execute a write `TxnM` atomically in one `modifyGet` via `op.sql` + `op.decode`, with lazy
`freshId` allocation and live announcement capture. -/
def runTxn (db : Database) {S α : Type} (t : TxnM S α) (kind : String := "txn")
    (liveTables : List String := []) (counts : Option Counts := db.counts) : BaseIO (Result α) := do
  if let some c := counts then c.count kind Tally.called
  let trackChanges := !liveTables.isEmpty || !(← db.listeners.get).isEmpty
  let (result, attempted, announced) ← match ← db.moment.toBaseIO with
    | .ok moment => db.held.modifyGet fun ⟨held, commits, heard, heardHead⟩ =>
        let s := held.state
        let idAt (idx : Nat) : Int64 := Int64.ofNat (first (s.next + idx / block) + idx % block)
        match runDbMTracked trackChanges moment idAt t 0 s.db with
        | .error why =>
          ((.failed (.aborted why), true, false), ⟨held, commits, heard, heardHead⟩)
        | .ok (a, db', idsUsed, cs, _) =>
          let blocksUsed := if idsUsed == 0 then 0 else (idsUsed + block - 1) / block
          if s.next + blocksUsed ≤ next_max then
            let held' : Held := { held with state := { db := db', next := s.next + blocksUsed } }
            let filteredCs := if liveTables.isEmpty then cs else cs.filter fun ch => liveTables.contains ch.table
            if filteredCs.isEmpty then
              ((.committed a, true, false), ⟨held', commits, heard, heardHead⟩)
            else
              let k := commits + 1
              let (heard, heardHead) := pushHeard heard heardHead db.heard_max (k, filteredCs)
              ((.committed a, true, true), ⟨held', k, heard, heardHead⟩)
          else
            ((.failed .unavailable, true, false), ⟨held, commits, heard, heardHead⟩)
    | .error _ => pure (.failed .unavailable, false, false)
  if let some c := counts then
    if attempted then c.count kind (Tally.attempted (attemptOf result))
    c.count kind (Tally.ended result)
  db.notifyIf announced
  return result

/-- Watch a live `QueryM`, answering with the commit version it read at and its footprint spans;
fails if the query reads any table not listed in `liveTables`. -/
def watchQuery (db : Database) {S α : Type} (q : QueryM S α) (liveTables : List String)
    (kind : String := "watch") : BaseIO (Result (α × Version × List Span)) := do
  if let some c := db.counts then c.count kind Tally.called
  let (result, attempted) ← match ← db.moment.toBaseIO with
    | .ok moment => do
      let st ← db.held.get
      let r := match runDbMTracked false moment (fun _ => 0) q 0 st.held.state.db with
        | .error why => .failed (.aborted why)
        | .ok (a, _, _, _, spans) => liveChecked liveTables (.committed (a, Version.ofCount st.commits, spans))
      pure (r, true)
    | .error _ => pure (.failed .unavailable, false)
  if let some c := db.counts then
    if attempted then c.count kind (Tally.attempted (attemptOf result))
    c.count kind (Tally.ended result)
  return result

/-- Build a typed `DbM` `TypedStore` backed by `db`. Call `db.declareSchema schema` at startup
to verify and create tables before serving. -/
def typedStore (db : Database) {S : Type} {Cmd : Type → Type}
    (handler : CmdHandler S Cmd) (liveTables : List String := [])
    (cmdKind : ∀ {R : Type}, Cmd R → String := fun _ => "cmd") :
    TypedStore S Cmd where
  lifetime := .process
  query q := db.runQuery q
  exec cmd := db.runTxn (handler.run cmd) (cmdKind cmd) liveTables

/-- A live query's answer, with the version it read at and its spans; it fails for a query the
program does not name live, or one that reads a table it does not name live. -/
def watch (db : Database) {Q A : Type} (p : Program Q A) (q : Q) : BaseIO (Result (A × Version × List Span)) := do
  match p.queries q with
  | none => return .failed (.aborted "a live route's request is not a query")
  | some r =>
    if !p.live q then return .failed (.aborted "the program does not name this query live")
    if let some c := db.counts then c.count (p.kind q) Tally.called
    let st ← db.held.get
    let result := match r.val.withReads.run st.held.state.db with
      | .error why => .failed (.aborted why)
      | .ok (a, spans) => liveChecked p.liveTables (.committed (a, Version.ofCount st.commits, spans))
    if let some c := db.counts then
      c.count (p.kind q) (Tally.attempted (attemptOf result))
      c.count (p.kind q) (Tally.ended result)
    return result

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

def start (db : Database) {Q A : Type} (p : Program Q A) : Async (Except (List String) (Calls p)) := do
  if fits : p.handler.ids ≤ block then
    let problems ← db.held.modifyGet fun st =>
      let (problems, held) := Held.declare p.schema st.held
      (problems, { st with held })
    unless problems.isEmpty do return .error problems
    return .ok { call := fun q => db.call p fits db.counts q, watch := some fun q => db.watch p q }
  else return .error [tooManyIds p]

/-- Each core calls the store on its own thread, counting in a part of its own. -/
def backend (db : Database) {Q A : Type} (p : Program Q A) (fits : p.handler.ids ≤ block) :
    Http.Cores.Backend Q A := fun seat => do
  let counts ← db.counts.mapM (·.part)
  return {
    call := fun c => do seat.reply { id := c.id, result := ← db.call p fits counts c.request }
    watch := some fun c => do seat.watched { id := c.id, result := ← db.watch p c.request }
    ready := fun _ _ => pure ()
    tick := pure ()
    wakeAt := pure none
    stop := pure () }

def loops (db : Database) {Q A : Type} (p : Program Q A) : Except String (Http.Loops p) :=
  if fits : p.handler.ids ≤ block then .ok { backend := db.backend p fits }
  else .error (tooManyIds p)

/-- Per-core on-loop `Http.Cores.EffectBackend` running `QueryM`, `watchQuery`, and `TxnM` directly
on each HTTP core's thread with zero offload hops. -/
def effectBackendTxnM (db : Database) (S : Type) (liveTables : List String := []) :
    Http.Cores.EffectBackend (QueryM S) (TxnM S) String where
  State := Option Counts
  openCore := fun _ => db.counts.mapM (·.part)
  driver := fun counts => {
    query := fun _ _ q onDone => do
      onDone (Outcome.ofStringResult (← db.runQuery q "query" counts))
    watchQuery := some fun _ _ q onDone => do
      onDone (Outcome.ofStringResult (← db.watchQuery q liveTables "watch"))
    txn := fun _ _ t onDone => do
      onDone (Outcome.ofStringResult (← db.runTxn t "txn" liveTables counts))
  }

/-- Per-core on-loop `Http.Cores.EffectBackend` running `QueryM`, `watchQuery`, and a `CmdHandler`
directly on each HTTP core's thread with zero offload hops. -/
def effectBackend (db : Database) {S : Type} {Cmd : Type → Type}
    (handler : CmdHandler S Cmd) (liveTables : List String := [])
    (cmdKind : ∀ {R : Type}, Cmd R → String := fun _ => "cmd") :
    Http.Cores.EffectBackend (QueryM S) Cmd String where
  State := Option Counts
  openCore := fun _ => db.counts.mapM (·.part)
  driver := fun counts => {
    query := fun _ _ q onDone => do
      onDone (Outcome.ofStringResult (← db.runQuery q "query" counts))
    watchQuery := some fun _ _ q onDone => do
      onDone (Outcome.ofStringResult (← db.watchQuery q liveTables "watch"))
    txn := fun _ _ cmd onDone => do
      onDone (Outcome.ofStringResult (← db.runTxn (handler.run cmd) (cmdKind cmd) liveTables counts))
  }

end Database

instance : Http.WebStore Database where
  lifetime _ := .process
  start db p := db.start p
  loops db p := db.loops p
  announcements db := some { listen := db.listen }
  metrics db := match db.counts with
    | some c => c.metrics
    | none => pure []

end Lanes.Db.Memory
