/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Semantics

/-! The axiom gate (see `LanesTests/Axioms.lean`) for the theorems of `Lanes/Model/`. -/

-- Lanes.Model.Spec
/-- info: 'Lanes.Model.Spec.Invariant.of_inductive' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Model.Spec.Invariant.of_inductive

/-- info: 'Lanes.Model.Refines.of_map' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Model.Refines.of_map

/-- info: 'Lanes.Model.Refines.trans' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Model.Refines.trans

/-- info: 'Lanes.Model.Refines.preserves_invariant' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Model.Refines.preserves_invariant

/-- info: 'Lanes.Model.Spec.StepInvariant.of_under' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Model.Spec.StepInvariant.of_under

/-- info: 'Lanes.Model.Spec.StepInvariant.mtr' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Model.Spec.StepInvariant.mtr

/-- info: 'Lanes.Model.Refines.preserves_stepInvariant' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Model.Refines.preserves_stepInvariant

/-- info: 'Lanes.Model.LeadsTo.trans' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Model.LeadsTo.trans

/-- info: 'Lanes.Model.LeadsTo.ensures_of_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Model.LeadsTo.ensures_of_invariant

/-- info: 'Lanes.Model.LeadsTo.induction' depends on axioms: [Classical.choice] -/
#guard_msgs in #print axioms Lanes.Model.LeadsTo.induction

-- Lanes.Model.Rpc
/-- info: 'Lanes.Model.Rpc.Server.invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Model.Rpc.Server.invariant

/-- info: 'Lanes.Model.Rpc.Server.answered_le_called' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Model.Rpc.Server.answered_le_called
