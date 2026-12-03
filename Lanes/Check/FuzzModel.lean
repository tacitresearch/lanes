/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.Search

/-!
Seeded random runs of any finite-step `Check.Model`, for instances too large to explore
exhaustively. A failure names its seed and carries its trace; a pass is evidence, never a proof.
-/

@[expose] public section

namespace Lanes.Check

/-- The `always` property a random run violated, with the run's seed and its trace. -/
structure FuzzFailure (S L : Type) where
  seed : Nat
  property : String
  trace : Trace S L

/-- What `fuzzModel` found. It is `ok` when no run violated an `always` property and some run
reached each `sometimes` property. -/
structure FuzzReport (S L : Type) where
  runs : Nat
  steps : Nat
  failure : Option (FuzzFailure S L)
  /-- The `sometimes` properties no run reached. -/
  unreached : List String

def FuzzReport.ok {S L : Type} (r : FuzzReport S L) : Bool :=
  r.failure.isNone && r.unreached.isEmpty

def FuzzReport.map {S S' L : Type} (f : S → S') (r : FuzzReport S L) : FuzzReport S' L :=
  { r with
    failure := r.failure.map fun fail =>
      { fail with trace := { init := f fail.trace.init, steps := fail.trace.steps.map fun (l, s) => (l, f s) } } }

def FuzzReport.renderModel {S L : Type} (showState : S → String) (showLabel : L → String)
    (r : FuzzReport S L) : String :=
  let verdict := match r.failure with
    | some f =>
      [s!"FAIL: \"{f.property}\" is violated after {f.trace.steps.length} steps (seed {f.seed})",
       f.trace.render showState showLabel]
    | none =>
      if r.unreached.isEmpty then ["PASS (random runs, not a proof)"]
      else [s!"FAIL: never reached: {", ".intercalate (r.unreached.map fun p => s!"\"{p}\"")}"]
  "\n".intercalate (verdict ++ [s!"runs: {r.runs}, steps: {r.steps}"])

private def violated {S : Type} (props : List (Property S)) (s : S) : Option String :=
  props.findSome? fun
    | .always name p => if p s then none else some name
    | .sometimes .. => none

private def reach {S : Type} (props : List (Property S)) (s : S) (seen : List Bool) :
    List Bool :=
  List.zipWith (fun prop was =>
    was || match prop with
      | .sometimes _ p => p s
      | .always .. => true) props seen

private structure ModelWalk (S L : Type) where
  steps : Nat := 0
  seen : List Bool
  failure : Option (FuzzFailure S L) := none

private def runModel {S L : Type} (m : Model S L) (props : List (Property S))
    (maxSteps seed : Nat) (walk : ModelWalk S L) : ModelWalk S L := Id.run do
  if m.init.isEmpty then return walk
  let mut gen := mkStdGen seed
  let (i0, gen') := randNat gen 0 (m.init.length - 1)
  gen := gen'
  let some init := m.init[i0]? | return walk
  let mut s := init
  let mut path : Array (L × S) := #[]
  let mut seen := reach props s walk.seen
  if let some property := violated props s then
    return { walk with seen, failure := some { seed, property, trace := ⟨init, []⟩ } }
  for _ in [0:maxSteps] do
    let choices := m.next s
    if choices.isEmpty then break
    let (k, gen') := randNat gen 0 (choices.length - 1)
    gen := gen'
    let some (l, next) := choices[k]? | break
    s := next
    path := path.push (l, s)
    seen := reach props s seen
    if let some property := violated props s then
      return { steps := walk.steps + path.size, seen,
               failure := some { seed, property, trace := ⟨init, path.toList⟩ } }
  return { walk with steps := walk.steps + path.size, seen }

/-- `runs` random runs of `m` of at most `maxSteps` steps each, with seeds from `firstSeed` on.
Stops at the first run that violates an `always` property. -/
@[no_expose] def fuzzModel {S L : Type} (m : Model S L) (props : List (Property S))
    (runs : Nat := 1000) (maxSteps : Nat := 1000) (firstSeed : Nat := 0) :
    FuzzReport S L := Id.run do
  let mut walk : ModelWalk S L := { seen := props.map fun _ => false }
  let mut done := 0
  for k in [0:runs] do
    walk := runModel m props maxSteps (firstSeed + k) walk
    done := done + 1
    if walk.failure.isSome then break
  let unreached := (props.zip walk.seen).filterMap fun (prop, seen) =>
    if seen then none else some prop.name
  return { runs := done, steps := walk.steps, failure := walk.failure, unreached }

end Lanes.Check
