/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Memory
public import Lanes.Lib.Log
public import Lanes.Web.IO.Store
public import Lanes.Lib.Net.IO.Hint

/-!
The store in memory as the store `main` chooses (`Http.WebStore`): `Db.Memory.Database`. What it
holds is one reference, and each call and each start of a program is one `modifyGet` of a pure
function of it (`Memory.Held.call`, `Memory.Held.declare`). It decides nothing (rule 3.9).

- `new` runs the migrations it is given as their functions (`Memory.Held.migrate`).
- `start` takes the program's tables as PostgreSQL's `start` compares them
  (`Memory.Held.declare`), and refuses a program whose calls take more ids than a block.
- Its calls run by its driver on loops, or on offload threads, each core calling the same reference.
- Its calls are numbered from a beginning drawn at random below `Memory.begin_max`, unless a test
  gives one.
-/

public section

namespace Lanes.Db.Memory

open Std.Async

/-- The most announcements kept for listeners behind; one further behind hears `lost`. -/
def heard_max : Nat := 1024

/-- What the store holds: its tables and calls, the commits that changed something, numbered, and
the last `heard_max` of them for listeners. -/
structure Stored where
  held : Held
  commits : Nat := 0
  heard : Array (Nat × List Change) := #[]

/-- The store in memory. Every program started on it shares its tables, its numbers of calls
and its counts. What it holds ends with its process. -/
structure Database where
  private mk ::
  private held : IO.Ref Stored
  private moment : IO Moment
  /-- Where the calls of every program started on it are counted, if anywhere. -/
  counts : Option Counts
  /-- Given after each call that committed and is not a query. -/
  written : Hint
  /-- One for each listener, sent to after each commit that changed something. -/
  private listeners : IO.Ref (Array (Std.CloseableChannel Unit))

namespace Database

/-- The moment of a call: the wall clock and 64 random bits. -/
def now : IO Moment := do
  let b ← IO.getRandomBytes 8
  return { now_ms := ← Log.wallMs, seed := (b.foldl (fun n byte => 256 * n + byte.toNat) 0).toUInt64 }

/-- A beginning below `begin_max`, from 8 random bytes. -/
def drawBegin : IO (Fin begin_max) := do
  let b ← IO.getRandomBytes 8
  let n := b.foldl (fun n byte => 256 * n + byte.toNat) 0
  return ⟨n % begin_max, Nat.mod_lt _ (by decide)⟩

/-- A store that holds the tables the migrations make, as their functions leave them
(`Memory.Held.migrate`), its calls numbered from `begin`, drawn at random unless given, each at
the moment `moment` gives. A call whose moment cannot be read is answered `unavailable` and is
not stepped. -/
def new (begin : Option (Fin begin_max) := none) (moment : IO Moment := now)
    (counts : Option Counts := none) (migrations : List Migration := []) : IO Database := do
  let first ← match begin with
    | some b => pure b
    | none => drawBegin
  let held := Held.migrate migrations { state := { db := {}, next := first.val } }
  return { held := ← IO.mkRef { held }, moment, counts, written := ← Hint.new, listeners := ← IO.mkRef #[] }

def tooManyIds {Q A : Type} (p : Program Q A) : String :=
  s!"a call takes {p.handler.ids} ids, more than a block of the store gives: {block}"

def call (db : Database) {Q A : Type} (p : Program Q A) (fits : p.handler.ids ≤ block)
    (counts : Option Counts) (q : Q) : BaseIO (Result A) := do
  if let some c := counts then c.count (p.kind q) Tally.called
  let result ← match ← db.moment.toBaseIO with
    | .ok moment => db.held.modifyGet fun st =>
        let (r, held) := Held.call p.handler fits p.queries moment q st.held
        let cs := changes p.handler p.queries moment q st.held.state r
        if cs.isEmpty then ((r, false), { st with held })
        else
          let k := st.commits + 1
          ((r, true), { held, commits := k, heard := (st.heard.push (k, cs)).extract (st.heard.size + 1 - heard_max) })
    | .error _ => pure (.failed .unavailable, false)
  let (result, announced) := result
  if let some c := counts then c.count (p.kind q) (Tally.ended result)
  if (p.queries q).isNone && result matches .committed _ then db.written.give
  if announced then for l in ← db.listeners.get do discard <| l.trySend ()
  return result

/-- A live query's answer, with the version it read at and its spans; it fails when it reads a
table the program does not name live. -/
def watch (db : Database) {Q A : Type} (p : Program Q A) (q : Q) : BaseIO (Result (A × Version × List Span)) := do
  match p.queries q with
  | none => return .failed (.aborted "a live route's request is not a query")
  | some r =>
    let st ← db.held.get
    match r.val.withReads.run st.held.state.db with
    | .error why => return .failed (.aborted why)
    | .ok (a, spans) =>
      match spans.find? (fun sp => !p.liveTables.contains (Span.table sp)) with
      | some sp => return .failed (.aborted s!"a live query read {Span.table sp}, which the program does not name live")
      | none => return .committed (a, Version.ofCount st.commits, spans)

/-- Listen from the commit after `cursor`: tell `hear` each commit kept since, or `lost` when some
were let go. -/
def catchUp (db : Database) (hear : Heard → BaseIO Unit) (cursor : Nat) : BaseIO Nat := do
  let st ← db.held.get
  match st.heard[0]? with
  | some (first, _) =>
    if cursor + 1 < first then
      hear (.lost (Version.ofCount st.commits))
      return st.commits
    for (k, cs) in st.heard do
      if cursor < k then hear (.commit k cs)
    return max cursor st.commits
  | none => return max cursor st.commits

def listen (db : Database) (hear : Heard → BaseIO Unit) : IO (BaseIO Unit) := do
  let woken ← Std.CloseableChannel.new (some 1)
  db.listeners.modify (·.push woken)
  let start := (← db.held.get).commits
  hear (.lost (Version.ofCount start))
  let run : IO Unit := do
    let mut cursor := start
    repeat
      let some () ← woken.sync.recv | break
      cursor ← db.catchUp hear cursor
  discard <| IO.asTask run (prio := .dedicated)
  return discard woken.close.toBaseIO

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
    ready := fun _ _ => pure ()
    tick := pure ()
    wakeAt := pure none
    stop := pure () }

def loops (db : Database) {Q A : Type} (p : Program Q A) : Except String (Http.Loops p) :=
  if fits : p.handler.ids ≤ block then .ok { backend := db.backend p fits }
  else .error (tooManyIds p)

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
