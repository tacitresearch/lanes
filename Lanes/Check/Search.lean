/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
public import Std.Data.HashSet
public import Lanes.Model.Spec
public import Lanes.Db.Invariant

/-!
# Explicit-state search

The model checker's engine: breadth-first search over a transition system given by an
executable successor function (`Check.Machine`).

The search stores full states and compares them exactly, so a state count is the true number of
distinct states and can be compared with other checkers. Because the search is breadth-first,
every reported trace is a shortest one.

The semantics of counting follow TLC and Veil so that counts line up: a successor that violates
the state constraint is dropped before it is counted or checked, and "distinct states" is the
number of states seen, including those not expanded because of a depth bound.

The search design follows the sequential engine of Veil (verse-lab/veil, Apache-2.0) at commit
`b1128cc`, simplified to store states instead of fingerprints.

The search is written to be proved, not as a loop: a `Check.Search` value is threaded through
`Search.start` (store the initial states), `Search.run` (expand one stored state per unit of
fuel) and `Search.report`. `Lanes.Check.SearchSound` proves what a report claims.

A state is hashed once, when it is produced: the search keeps it with its hash (`Hashed`), and
two states with different hashes are different without being compared.
-/

@[expose] public section

namespace Lanes.Check

/-- A transition system as the search sees it: its initial states and, from each state, the
transitions out of it with their labels. -/
structure Machine (S L : Type) where
  init : List S
  next : S → List (L × S)

/-- View an executable `Check.Machine` as a `Lanes.Model.Spec`. -/
def Machine.toSpec {S L : Type} (m : Machine S L) : Lanes.Model.Spec S L where
  init s := s ∈ m.init
  Tr s l s' := (l, s') ∈ m.next s

@[simp] theorem Machine.toSpec_init {S L : Type} (m : Machine S L) (s : S) :
    m.toSpec.init s ↔ s ∈ m.init := Iff.rfl

@[simp] theorem Machine.toSpec_Tr {S L : Type} (m : Machine S L) (s : S) (l : L) (s' : S) :
    m.toSpec.Tr s l s' ↔ (l, s') ∈ m.next s := Iff.rfl

/-- View an executable `Check.Machine` restricted to a state constraint as a `Lanes.Model.Spec`. -/
def Machine.constrainedSpec {S L : Type} (m : Machine S L) (constraint : S → Bool) : Lanes.Model.Spec S L where
  init s := s ∈ m.init ∧ constraint s = true
  Tr s l s' := (l, s') ∈ m.next s ∧ constraint s' = true

/-- What a check asks of the states: an `always` property of every reachable state, a
`sometimes` property of at least one. -/
inductive Property (S : Type) where
  | always (name : String) (p : S → Bool)
  /--
  `p` must hold in some reachable state. Paired with an invariant, this is its vacuity check:
  it shows the states the invariant talks about are actually reached.
  -/
  | sometimes (name : String) (p : S → Bool)

namespace Property

variable {S : Type}

def name : Property S → String
  | .always n _ | .sometimes n _ => n

def holds : Property S → S → Bool
  | .always _ p | .sometimes _ p => p

end Property

/-- The invariant of what `db` reads of each state, as an `always` property. -/
def _root_.Lanes.Db.Invariant.always {S T : Type} (inv : Db.Invariant S) (db : T → S) : Property T :=
  .always inv.name fun t => decide (inv.holds (db t))

/-- The property the invariant makes decides the invariant. -/
theorem _root_.Lanes.Db.Invariant.always_holds {S T : Type} (inv : Db.Invariant S) (db : T → S) (t : T) :
    (inv.always db).holds t = true ↔ inv.holds (db t) := by
  simp [Db.Invariant.always, Property.holds]

/-- The bounds and switches of a search. By default it explores up to ten million states, to
any depth, and does not report deadlocks. -/
structure Options (S : Type) where
  /-- States violating the constraint are dropped: neither counted, checked nor expanded. -/
  constraint : S → Bool := fun _ => true
  /-- States at this depth are not expanded. Initial states have depth 0. -/
  depth_max : Option Nat := none
  /-- Store at most this many distinct states. States found beyond the limit are left out and
  the report is marked incomplete. -/
  states_max : Nat := 10000000
  /-- Report a state with no successors as a deadlock, unless `terminal` holds of it. -/
  checkDeadlock : Bool := false
  terminal : S → Bool := fun _ => false

/-- A run of the model: the state it starts in, then each transition's label and the state
it leads to. -/
structure Trace (S L : Type) where
  init : S
  steps : List (L × S)

namespace Trace

variable {S L : Type}

def last (t : Trace S L) : S :=
  match t.steps.getLast? with
  | some (_, s) => s
  | none => t.init

def labels (t : Trace S L) : List L :=
  t.steps.map (·.1)

def map {S' : Type} (f : S → S') (t : Trace S L) : Trace S' L where
  init := f t.init
  steps := t.steps.map fun (l, s) => (l, f s)

def render (showState : S → String) (showLabel : L → String) (t : Trace S L) : String :=
  let steps := t.steps.zipIdx.map fun ((l, _), k) => s!"  {k + 1}. {showLabel l}"
  "\n".intercalate (steps ++ ["  state reached:", showState t.last])

end Trace

/-- A violation with a shortest trace, a deadlock when `Options.checkDeadlock` asks, or
`sometimes` properties without a witness. Missing witnesses establish a failure only
when the search completes. Use `Report.verdict` to distinguish a cutoff. -/
inductive Failure (S L : Type) where
  | violated (property : String) (trace : Trace S L)
  | deadlock (trace : Trace S L)
  | unreached (properties : List String)

/-- The limits that actually excluded work. A full queue alone is no evidence of a cutoff. -/
structure Cutoffs where
  states : Option Nat := none
  depth : Option Nat := none
  deriving DecidableEq, Repr

def Cutoffs.render (limits : Cutoffs) : String :=
  let reasons := (limits.states.map fun n => s!"states_max={n}").toList ++
    (limits.depth.map fun n => s!"depth_max={n}").toList
  if reasons.isEmpty then "INCOMPLETE: exploration or certification did not finish"
  else "INCOMPLETE: search stopped at " ++ ", ".intercalate reasons

/-- What a search found. A pass covers every reachable state only when `complete` is true
(`Check.search_sound`). -/
structure Report (S L : Type) where
  failure : Option (Failure S L)
  /-- A shortest trace to a witness of each `sometimes` property that was reached, in the order
  of the properties. -/
  witnesses : List (String × Trace S L)
  states : Nat
  /-- Transitions taken, counting those that lead to an already seen state. -/
  transitions : Nat
  depth : Nat
  /-- Whether every reachable state within the constraint was explored. If `false`, a bound
  cut the search short and a passing result covers only the part explored. -/
  complete : Bool
  cutoffs : Cutoffs := {}
  /-- How many transitions carried each label name, most frequent first. -/
  coverage : List (String × Nat)

/-- What a search's result says. Only `complete` is what the soundness theorems cover
(`Check.search_sound`, `Check.search_sound_of_lawful`). -/
inductive Verdict where
  /-- No property failed, and every reachable state within the constraint was explored. -/
  | complete
  /-- No property failed in the part explored, but a bound cut the search short: the rest of the
  instance is not covered. -/
  | bounded
  | failed
  deriving DecidableEq, Repr

namespace Verdict

/-- The exit code of a program that reports this verdict: a bounded pass is not a complete one,
so it does not exit 0. -/
def exitCode : Verdict → UInt32
  | .complete => 0
  | .failed => 1
  | .bounded => 2

end Verdict

namespace Report

variable {S L : Type}

def verdict (r : Report S L) : Verdict :=
  match r.failure with
  | some (.unreached _) => if r.complete then .failed else .bounded
  | some _ => .failed
  | none => if r.complete then .complete else .bounded

/-- A complete pass: no property failed and every reachable state was explored. -/
def ok (r : Report S L) : Bool :=
  r.verdict == .complete

/-- No failure was established. A bound can leave a `sometimes` witness undecided.
Use `ok` when the check must also be complete. -/
def passed (r : Report S L) : Bool :=
  r.verdict != .failed

theorem ok_iff (r : Report S L) :
    r.ok = true ↔ r.failure = none ∧ r.complete = true := by
  unfold ok verdict
  cases r.failure with
  | none => cases r.complete <;> simp
  | some f => cases f <;> cases r.complete <;> simp

theorem passed_iff (r : Report S L) :
    r.passed = true ↔ r.failure = none ∨
      (r.complete = false ∧ ∃ names, r.failure = some (.unreached names)) := by
  unfold passed verdict
  cases r.failure with
  | none => cases r.complete <;> simp
  | some f => cases f <;> cases r.complete <;> simp

theorem exitCode_eq_zero_iff (r : Report S L) : r.verdict.exitCode = 0 ↔ r.ok = true := by
  unfold ok
  cases r.verdict <;> simp [Verdict.exitCode]

def map {S' : Type} (f : S → S') (r : Report S L) : Report S' L :=
  { r with
    failure := r.failure.map fun
      | .violated p t => .violated p (t.map f)
      | .deadlock t => .deadlock (t.map f)
      | .unreached ps => .unreached ps
    witnesses := r.witnesses.map fun (n, t) => (n, t.map f) }

def render (showState : S → String) (showLabel : L → String) (r : Report S L) : String :=
  let verdict := match r.failure with
    | some (.violated p t) =>
      [s!"FAIL: \"{p}\" violated after {t.steps.length} steps", t.render showState showLabel]
    | some (.deadlock t) =>
      [s!"FAIL: deadlock after {t.steps.length} steps", t.render showState showLabel]
    | some (.unreached ps) =>
      let missing := ", ".intercalate (ps.map fun p => s!"\"{p}\"")
      if r.complete then [s!"FAIL: never reached: {missing}"]
      else [r.cutoffs.render, s!"  No witness yet for {missing}"]
    | none => if r.complete then ["PASS (complete)"] else [r.cutoffs.render]
  let stats := s!"states: {r.states}, transitions: {r.transitions}, depth: {r.depth}"
  "\n".intercalate (verdict ++ [stats])

end Report

/-- A trace under construction, newest step outermost, so that a successor's path shares its
parent's. -/
inductive Path (S L : Type) where
  | init (s : S)
  | step (parent : Path S L) (l : L) (s : S)

namespace Path

variable {S L : Type}

def last : Path S L → S
  | .init s | .step _ _ s => s

def toTraceAux : Path S L → List (L × S) → Trace S L
  | .init s, steps => { init := s, steps }
  | .step parent l s, steps => parent.toTraceAux ((l, s) :: steps)

def toTrace (p : Path S L) : Trace S L :=
  p.toTraceAux []

end Path

/-- The first `always` property that fails in the last state of `path`. -/
def violation {S L : Type} (props : List (Property S)) (path : Path S L) : Option (Failure S L) :=
  props.findSome? fun
    | .always name holds => if holds path.last then none else some (.violated name path.toTrace)
    | .sometimes .. => none

/-- The witness of `prop` once `path` has been seen, given the one `found` before. -/
def witnessFor {S L : Type} (path : Path S L) (prop : Property S) (found : Option (Path S L)) :
    Option (Path S L) :=
  match prop, found with
  | .sometimes _ holds, none => if holds path.last then some path else none
  | _, found => found

/-- Witnesses are kept one per property, in the order of `props`, and not by name: two
`sometimes` properties with the same name each need their own. -/
def witness {S L : Type} (props : List (Property S)) (path : Path S L)
    (witnesses : List (Option (Path S L))) : List (Option (Path S L)) :=
  List.zipWith (witnessFor path) props witnesses

def unwitnessed {S L : Type} (props : List (Property S))
    (witnesses : List (Option (Path S L))) : List (Property S) :=
  (props.zip witnesses).filterMap fun
    | (.sometimes name p, none) => some (.sometimes name p)
    | _ => none

/-- A stored state: the last state of `path`, first reached at `depth`. -/
structure Visited (S L : Type) where
  path : Path S L
  depth : Nat

/-- A state with its hash. -/
structure Hashed (S : Type) where
  state : S
  hash : UInt64

namespace Hashed

variable {S : Type}

def of [Hashable S] (s : S) : Hashed S :=
  ⟨s, Hashable.hash s⟩

instance [BEq S] : BEq (Hashed S) where
  beq a b := a.hash == b.hash && a.state == b.state

instance : Hashable (Hashed S) where
  hash a := a.hash

end Hashed

/-- The state of a search. `queue` holds every stored state in the order found; those before
`head` have been expanded. `witnesses` has one entry per property. -/
structure Search (S L : Type) [BEq S] [Hashable S] where
  queue : Array (Visited S L) := #[]
  seen : Std.HashSet (Hashed S) := {}
  head : Nat := 0
  failure : Option (Failure S L) := none
  witnesses : List (Option (Path S L))
  complete : Bool := true
  cutoffs : Cutoffs := {}
  transitions : Nat := 0
  depth : Nat := 0
  coverage : Std.HashMap String Nat := {}

namespace Search

variable {S L : Type} [BEq S] [Hashable S]

/-- Store the last state of `path`, whose hash is `hash`, if it is new and there is room, and
check the properties in it. Expects a search with no failure. -/
def add (props : List (Property S)) (opts : Options S) (path : Path S L) (hash : UInt64)
    (depth : Nat) (st : Search S L) : Search S L :=
  if st.seen.contains ⟨path.last, hash⟩ then st
  else if st.queue.size ≥ opts.states_max then
    { st with complete := false, cutoffs.states := some opts.states_max }
  else
    { st with
      queue := st.queue.push { path, depth }
      seen := st.seen.insert ⟨path.last, hash⟩
      depth := max st.depth depth
      failure := violation props path
      witnesses := witness props path st.witnesses }

/-- Whether a state equal to `s` is stored. -/
def contains (st : Search S L) (s : S) : Bool :=
  st.seen.contains (.of s)

def addInit (props : List (Property S)) (opts : Options S) (st : Search S L) (s : S) : Search S L :=
  if st.failure.isSome || !opts.constraint s then st
  else st.add props opts (.init s) (Hashable.hash s) 0

def start (m : Machine S L) (props : List (Property S)) (opts : Options S)
    (actions : List String) : Search S L :=
  m.init.foldl (addInit props opts)
    { witnesses := List.replicate props.length none
      coverage := actions.foldl (fun c a => c.insert a 0) {} }

/-- Take one transition from the last state of `parent`. -/
def visit (props : List (Property S)) (opts : Options S) (labelName : L → String)
    (parent : Path S L) (depth : Nat) (st : Search S L) (step : L × Hashed S) : Search S L :=
  if st.failure.isSome then st
  else
    let name := labelName step.1
    { st with
      transitions := st.transitions + 1
      coverage := st.coverage.insert name (st.coverage.getD name 0 + 1)
    }.add props opts (.step parent step.1 step.2.state) step.2.hash depth

/-- The transitions the search takes from `v`, each with the hash of its target. This is the
part of an expansion that does not depend on what has been stored, so it can be computed ahead
of its turn. -/
def successors (m : Machine S L) (opts : Options S) (v : Visited S L) : List (L × Hashed S) :=
  if opts.depth_max.any (v.depth ≥ ·) then []
  else (m.next v.path.last).filterMap fun step =>
    if opts.constraint step.2 then some (step.1, .of step.2) else none

/-- Expand the stored state `v`, which is the one at `head`, given its `successors`. -/
def expandGiven (props : List (Property S)) (opts : Options S) (labelName : L → String)
    (st : Search S L) (v : Visited S L) (succs : List (L × Hashed S)) : Search S L :=
  if opts.depth_max.any (v.depth ≥ ·) then
    { st with complete := false, cutoffs.depth := opts.depth_max, head := st.head + 1 }
  else if opts.checkDeadlock && succs.isEmpty && !opts.terminal v.path.last then
    { st with failure := some (.deadlock v.path.toTrace) }
  else
    let st := succs.foldl (visit props opts labelName v.path (v.depth + 1)) st
    { st with head := st.head + 1 }

/-- Expand the stored state `v`, which is the one at `head`. -/
def expand (m : Machine S L) (props : List (Property S)) (opts : Options S)
    (labelName : L → String) (st : Search S L) (v : Visited S L) : Search S L :=
  st.expandGiven props opts labelName v (successors m opts v)

/-- Expand stored states in order until none is left, a failure is found or `fuel` runs out. -/
def run (m : Machine S L) (props : List (Property S)) (opts : Options S) (labelName : L → String) :
    (fuel : Nat) → Search S L → Search S L
  | 0, st => st
  | fuel + 1, st =>
    if st.failure.isSome then st
    else
      match st.queue[st.head]? with
      | none => st
      | some v => run m props opts labelName fuel (st.expand m props opts labelName v)

def report (props : List (Property S)) (st : Search S L) : Report S L where
  failure :=
    match st.failure with
    | some failure => some failure
    | none =>
      let missing := unwitnessed props st.witnesses
      if missing.isEmpty then none else some (.unreached (missing.map (·.name)))
  witnesses := (props.zip st.witnesses).filterMap fun
    | (.sometimes name _, some path) => some (name, path.toTrace)
    | _ => none
  states := st.queue.size
  transitions := st.transitions
  depth := st.depth
  cutoffs := st.cutoffs
  complete := st.complete && (st.failure.isSome || st.head ≥ st.queue.size)
  coverage := st.coverage.toList.mergeSort fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 ≤ b.1)

end Search

variable {S L : Type} [BEq S] [Hashable S]

/--
Explore the model breadth-first and check the properties.

The search stops at the first violated `always` property or deadlock. `labelName` groups labels
for the coverage count; `actions` lists the label names expected to occur, so that names with a
zero count show up in the coverage.

`states_max` units of fuel are enough: each expands one stored state, and no more are stored.
-/
def search (m : Machine S L) (props : List (Property S)) (opts : Options S := {})
    (labelName : L → String := fun _ => "step") (actions : List String := []) : Report S L :=
  ((Search.start m props opts actions).run m props opts labelName opts.states_max).report
    props

end Lanes.Check
