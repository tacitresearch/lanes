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

/-- The store in memory. Every program started on it shares its tables, its numbers of calls
and its counts. What it holds ends with its process. -/
structure Database where
  private mk ::
  private held : IO.Ref Held
  private moment : IO Moment
  /-- Where the calls of every program started on it are counted, if anywhere. -/
  counts : Option Counts
  /-- Given after each call that committed and is not a query. -/
  written : Hint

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
  return { held := ← IO.mkRef held, moment, counts, written := ← Hint.new }

def tooManyIds {Q A : Type} (p : Program Q A) : String :=
  s!"a call takes {p.handler.ids} ids, more than a block of the store gives: {block}"

def call (db : Database) {Q A : Type} (p : Program Q A) (fits : p.handler.ids ≤ block)
    (counts : Option Counts) (q : Q) : BaseIO (Result A) := do
  if let some c := counts then c.count (p.kind q) Tally.called
  let result ← match ← db.moment.toBaseIO with
    | .ok moment => db.held.modifyGet (Held.call p.handler fits p.queries moment q)
    | .error _ => pure (.failed .unavailable)
  if let some c := counts then c.count (p.kind q) (Tally.ended result)
  if (p.queries q).isNone && result matches .committed _ then db.written.give
  return result

def start (db : Database) {Q A : Type} (p : Program Q A) : Async (Except (List String) (Calls p)) := do
  if fits : p.handler.ids ≤ block then
    let problems ← db.held.modifyGet (Held.declare p.schema)
    unless problems.isEmpty do return .error problems
    return .ok { call := fun q => db.call p fits db.counts q }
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
  metrics db := match db.counts with
    | some c => c.metrics
    | none => pure []

end Lanes.Db.Memory
