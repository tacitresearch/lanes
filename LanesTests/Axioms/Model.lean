/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Proofs

/-! The axiom gate (see `LanesTests/Axioms.lean`) for the theorems of `Lanes/Model/`. -/

-- Lanes.Model.Spec
lanes_gate [
  Lanes.Model.Spec.Invariant.of_inductive,
  Lanes.Model.Refines.of_map,
  Lanes.Model.Refines.trans,
  Lanes.Model.Refines.preserves_invariant,
  Lanes.Model.Spec.StepInvariant.of_under,
  Lanes.Model.Spec.StepInvariant.mtr,
  Lanes.Model.Refines.preserves_stepInvariant,
  Lanes.Model.LeadsTo.trans,
  Lanes.Model.LeadsTo.ensures_of_invariant,
  Lanes.Model.LeadsTo.induction
]

-- Lanes.Model.Mem
lanes_gate [
  Lanes.Mem.Preserves.invariant,
  Lanes.Mem.Preserves.left,
  Lanes.Mem.Preserves.right,
  Lanes.Mem.Preserves.both,
  Lanes.Mem.preserves_none
]

-- Lanes.Model.Rpc
lanes_gate [
  Lanes.Model.Rpc.Server.invariant,
  Lanes.Model.Rpc.Server.answered_le_called,
  Lanes.Model.Rpc.Server.fake_answer,
  Lanes.Model.Rpc.Server.fake_unknown,
  Lanes.Model.Rpc.Server.fake_chosen
]
