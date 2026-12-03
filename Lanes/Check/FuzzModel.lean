/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.Search

/-!
Seeded random runs of any finite-step `Check.Model`, for instances too large to explore
exhaustively. A failure names its seed and carries its trace; a pass is evidence, never a proof.
Soundness of reported failures and reached witnesses is proved in `Lanes/Check/FuzzModelSound.lean`.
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

def fuzzViolated {S : Type} (props : List (Property S)) (s : S) : Option String :=
  props.findSome? fun
    | .always name p => if p s then none else some name
    | .sometimes .. => none

def fuzzReach {S : Type} (props : List (Property S)) (s : S) (seen : List Bool) :
    List Bool :=
  List.zipWith (fun prop was =>
    was || match prop with
      | .sometimes _ p => p s
      | .always .. => true) props seen

structure ModelWalk (S L : Type) where
  steps : Nat := 0
  seen : List Bool
  failure : Option (FuzzFailure S L) := none

/-- Take up to `fuel` random transitions from `s`, accumulating reversed steps in `revPath`. -/
def walkSteps {S L : Type} (m : Model S L) (props : List (Property S)) (seed : Nat)
    (init : S) : Nat → StdGen → S → List (L × S) → Nat → List Bool → ModelWalk S L
  | 0, _, _, revPath, baseSteps, seen =>
    { steps := baseSteps + revPath.length, seen, failure := none }
  | fuel + 1, gen, s, revPath, baseSteps, seen =>
    let choices := m.next s
    if choices.isEmpty then
      { steps := baseSteps + revPath.length, seen, failure := none }
    else
      let (k, gen') := randNat gen 0 (choices.length - 1)
      match choices[k]? with
      | none => { steps := baseSteps + revPath.length, seen, failure := none }
      | some (l, next) =>
        let revPath' := (l, next) :: revPath
        let seen' := fuzzReach props next seen
        match fuzzViolated props next with
        | some property =>
          { steps := baseSteps + revPath'.length, seen := seen'
            failure := some { seed, property, trace := ⟨init, revPath'.reverse⟩ } }
        | none =>
          walkSteps m props seed init fuel gen' next revPath' baseSteps seen'

def runModel {S L : Type} (m : Model S L) (props : List (Property S))
    (maxSteps seed : Nat) (walk : ModelWalk S L) : ModelWalk S L :=
  if m.init.isEmpty then walk
  else
    let (i0, gen') := randNat (mkStdGen seed) 0 (m.init.length - 1)
    match m.init[i0]? with
    | none => walk
    | some init =>
      let seen := fuzzReach props init walk.seen
      match fuzzViolated props init with
      | some property =>
        { walk with seen, failure := some { seed, property, trace := ⟨init, []⟩ } }
      | none =>
        walkSteps m props seed init maxSteps gen' init [] walk.steps seen

def fuzzRuns {S L : Type} (m : Model S L) (props : List (Property S)) (maxSteps : Nat) :
    Nat → Nat → Nat → ModelWalk S L → Nat × ModelWalk S L
  | 0, _, done, walk => (done, walk)
  | rem + 1, seed, done, walk =>
    let walk' := runModel m props maxSteps seed walk
    let done' := done + 1
    if walk'.failure.isSome then (done', walk')
    else fuzzRuns m props maxSteps rem (seed + 1) done' walk'

/-- `runs` random runs of `m` of at most `maxSteps` steps each, with seeds from `firstSeed` on.
Stops at the first run that violates an `always` property. -/
def fuzzModel {S L : Type} (m : Model S L) (props : List (Property S))
    (runs : Nat := 1000) (maxSteps : Nat := 1000) (firstSeed : Nat := 0) :
    FuzzReport S L :=
  let initWalk : ModelWalk S L := { seen := props.map fun _ => false }
  let (done, walk) := fuzzRuns m props maxSteps runs firstSeed 0 initWalk
  let unreached := (props.zip walk.seen).filterMap fun (prop, seen) =>
    if seen then none else some prop.name
  { runs := done, steps := walk.steps, failure := walk.failure, unreached }

end Lanes.Check
