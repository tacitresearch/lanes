/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean
import Lanes.Proof.Gate

/-!
Tests of `lanes_gate` (`Lanes/Proof/Gate.lean`): accepts declarations with no axioms or any subset of
Lean's three standard axioms (single-line, multi-line, with or without a trailing comma), and
rejects nonexistent names, custom axioms, and declarations that depend on `sorryAx`.
Built by `lake build`, not linked into the test executable.
-/

namespace LanesTests.Gate

open Lean Elab Command

private theorem noAxioms : 1 + 1 = 2 := rfl

private theorem usesPropext : (True ∧ True) = True :=
  propext ⟨fun _ => trivial, fun _ => ⟨trivial, trivial⟩⟩

private theorem usesChoice : ∃ f : Nat → Nat, ∀ n, f n = n :=
  ⟨fun n => n, fun _ => rfl⟩

private theorem usesAllStandard :
    (∀ n : Nat, (Quot.mk (fun _ _ => True) n : Quot (fun _ _ : Nat => True)) =
      Quot.mk (fun _ _ => True) 0) ∧ (True ∧ True) = True ∧ Nonempty (Nat → Nat) := by
  refine ⟨fun n => Quot.sound trivial, usesPropext, ⟨Classical.choice ⟨id⟩⟩⟩

-- Register synthetic custom-axiom and sorry-bearing theorems without writing forbidden tokens.
/-- warning: declaration uses `sorry` -/
#guard_msgs (warning) in
run_cmd liftTermElabM do
  let axName := `LanesTests.Gate.customAx
  Lean.addDecl <| .axiomDecl {
    name := axName
    levelParams := []
    type := .const ``False []
    isUnsafe := false
  }
  Lean.addDecl <| .thmDecl {
    name := `LanesTests.Gate.usesCustomAx
    levelParams := []
    type := .const ``False []
    value := .const axName []
  }
  let s ← Meta.mkSorry (.const ``False []) (synthetic := false)
  Lean.addDecl <| .thmDecl {
    name := `LanesTests.Gate.usesIncomplete
    levelParams := []
    type := .const ``False []
    value := s
  }

  let propextExpr := Expr.const ``LanesTests.Gate.usesPropext []
  let propextTy ← Meta.inferType propextExpr
  Lean.addDecl <| .thmDecl {
    name := `LanesTests.Gate.usesMixed
    levelParams := []
    type := .const ``False []
    value := .letE `h propextTy propextExpr (.const axName []) false
  }

-- Single-line gates pass cleanly.
lanes_gate [LanesTests.Gate.noAxioms]
lanes_gate [LanesTests.Gate.noAxioms, LanesTests.Gate.usesPropext, LanesTests.Gate.usesChoice, LanesTests.Gate.usesAllStandard]

-- Multi-line gates pass with and without a trailing comma.
lanes_gate [
  LanesTests.Gate.noAxioms,
  LanesTests.Gate.usesPropext
]

lanes_gate [
  LanesTests.Gate.usesChoice,
  LanesTests.Gate.usesAllStandard,
]

/-- error: Unknown constant `LanesTests.Gate.doesNotExist` -/
#guard_msgs in
lanes_gate [LanesTests.Gate.doesNotExist]

/--
error: lanes_gate: `LanesTests.Gate.usesCustomAx` depends on disallowed axiom(s): [LanesTests.Gate.customAx] (actual axioms: [LanesTests.Gate.customAx])
-/
#guard_msgs in
lanes_gate [LanesTests.Gate.usesCustomAx]

/--
error: lanes_gate: `LanesTests.Gate.usesIncomplete` depends on disallowed axiom(s): [sorryAx] (actual axioms: [sorryAx])
-/
#guard_msgs in
lanes_gate [LanesTests.Gate.usesIncomplete]

/--
error: lanes_gate: `LanesTests.Gate.usesMixed` depends on disallowed axiom(s): [LanesTests.Gate.customAx] (actual axioms: [propext, LanesTests.Gate.customAx])
-/
#guard_msgs in
lanes_gate [LanesTests.Gate.usesMixed]

/--
error: lanes_gate: `noAxioms` resolved to `LanesTests.Gate.noAxioms`; write the fully qualified declaration name `LanesTests.Gate.noAxioms`
-/
#guard_msgs (error) in
lanes_gate [noAxioms]

namespace Wrapper

namespace Lanes
private theorem shadowed : True := trivial
end Lanes

/--
error: lanes_gate: `Lanes.shadowed` resolved to `LanesTests.Gate.Wrapper.Lanes.shadowed`; write the fully qualified declaration name `LanesTests.Gate.Wrapper.Lanes.shadowed`
-/
#guard_msgs (error) in
lanes_gate [Lanes.shadowed]

end Wrapper

end LanesTests.Gate
