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

/-- info: 'Lanes.Model.LeadsTo.trans' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Model.LeadsTo.trans

/-- info: 'Lanes.Model.LeadsTo.ensures_of_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Model.LeadsTo.ensures_of_invariant

/-- info: 'Lanes.Model.LeadsTo.induction' depends on axioms: [Classical.choice] -/
#guard_msgs in #print axioms Lanes.Model.LeadsTo.induction

-- Lanes.Model.Process
/-- info: 'Lanes.Model.Process.invariant_of_inductive' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Model.Process.invariant_of_inductive

/-- info: 'Lanes.Model.Process.lift_invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Model.Process.lift_invariant

/-- info: 'Lanes.Model.Process.par_refines_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Model.Process.par_refines_fst

/-- info: 'Lanes.Model.Process.par_refines_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Model.Process.par_refines_snd

/-- info: 'Lanes.Model.Process.model_tr_of_next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Model.Process.model_tr_of_next

-- Lanes.Model.Outside
/-- info: 'Lanes.Model.Outside.after_invariant' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Model.Outside.after_invariant

/-- info: 'Lanes.Model.Outside.after_both_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Model.Outside.after_both_iff

/-- info: 'Lanes.Model.Process.withOutside_refines_process' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Model.Process.withOutside_refines_process

/-- info: 'Lanes.Model.Process.withOutside_trace_accepted' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Model.Process.withOutside_trace_accepted

/-- info: 'Lanes.Model.Process.withOutside_heard' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Model.Process.withOutside_heard

-- Lanes.Check.BridgeSound
/-- info: 'Lanes.Model.Process.model_refines_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Model.Process.model_refines_spec

/-- info: 'Lanes.Model.Process.withOutsideModel_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Model.Process.withOutsideModel_refines

/-- info: 'Lanes.Model.Process.spec_refines_model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Model.Process.spec_refines_model

/-- info: 'Lanes.Model.Process.withOutside_refines_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Model.Process.withOutside_refines_model

/-- info: 'Lanes.Model.Process.withOutside_invariant_of_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Model.Process.withOutside_invariant_of_model

/-- info: 'Lanes.Model.Process.withOutside_invariant_of_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Model.Process.withOutside_invariant_of_search
