/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Testing.FindSound
import Lanes.Testing.FindActorSound
import Lanes.Testing.FindMigrationSound

/-! The axiom gate (rule 5.5, see `Tests/Axioms.lean`) for the theorems of `Lanes/Testing/`. -/

-- Lanes.Testing.FindSound
/-- info: 'Lanes.Find.Counterexample.refutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Find.Counterexample.refutes

/-- info: 'Lanes.Find.Problem.search_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Find.Problem.search_none

-- Lanes.Testing.FindMigrationSound
/-- info: 'Lanes.Find.Migration.Counterexample.refutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Find.Migration.Counterexample.refutes

/-- info: 'Lanes.Find.Migration.Problem.search_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Find.Migration.Problem.search_none

-- Lanes.Testing.FindActorSound
/-- info: 'Lanes.Find.Actor.Counterexample.refutes' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Find.Actor.Counterexample.refutes

/-- info: 'Lanes.Find.Actor.Problem.search_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Find.Actor.Problem.search_none
