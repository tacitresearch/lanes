/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Semantics

/-! The axiom gate (rule 5.5, see `Tests/Axioms.lean`) for the theorems of `Lanes/Semantics/`. -/

-- Lanes.Semantics.JobContract
/-- info: 'Lanes.Db.Jobs.Contract.holds_seen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Contract.holds_seen

/-- info: 'Lanes.Db.Jobs.Contract.worker_atLeastOnce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Contract.worker_atLeastOnce

/-- info: 'Lanes.Db.Jobs.Contract.decided_attempted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Db.Jobs.Contract.decided_attempted

-- Lanes.Semantics.Liveness
/-- info: 'Lanes.System.LeadsTo.ensures_of_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.System.LeadsTo.ensures_of_invariant

/-- info: 'Lanes.System.LeadsTo.trans' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.System.LeadsTo.trans

/-- info: 'Lanes.System.Run.Fair.output_taken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.System.Run.Fair.output_taken

/-- info: 'Lanes.System.Run.Fair.delivered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.System.Run.Fair.delivered

/-- info: 'Lanes.System.Run.Fair.handled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.System.Run.Fair.handled

/-- info: 'Lanes.System.Run.Impatient.fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.System.Run.Impatient.fair

/-- info: 'Lanes.System.LeadsTo.induction' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.System.LeadsTo.induction

/-- info: 'Lanes.System.LeadsTo.exists_left' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.System.LeadsTo.exists_left

/-- info: 'Lanes.System.Run.beside_heard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.System.Run.beside_heard

-- Lanes.Semantics.Refinement
/-- info: 'Lanes.Refines.of_map' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Refines.of_map

/-- info: 'Lanes.Refines.trans' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Refines.trans

/-- info: 'Lanes.Refines.traces' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Refines.traces

-- Lanes.Semantics.System
/-- info: 'Lanes.System.reachable_iff' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Lanes.System.reachable_iff

/-- info: 'Lanes.System.Refines.traces_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.System.Refines.traces_of_run
