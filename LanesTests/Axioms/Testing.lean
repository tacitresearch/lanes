/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Testing.FindSound
import Lanes.Testing.FindMigrationSound
import Lanes.Testing.Route
import Lanes.Testing.Run

/-! The axiom gate (see `LanesTests/Axioms.lean`) for the theorems of `Lanes/Testing/`. -/

-- Lanes.Testing.FindSound
/-- info: 'Lanes.Find.Typed.Counterexample.refutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Find.Typed.Counterexample.refutes

/-- info: 'Lanes.Find.Typed.Problem.search_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Find.Typed.Problem.search_none

-- Lanes.Testing.FindMigrationSound
/-- info: 'Lanes.Find.Migration.Counterexample.refutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Find.Migration.Counterexample.refutes

/-- info: 'Lanes.Find.Migration.Problem.search_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Find.Migration.Problem.search_none

-- Lanes.Testing.Run
/-- info: 'Lanes.Testing.exitCode_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Testing.exitCode_eq_zero_iff

/-- info: 'Lanes.Testing.exitCode_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Testing.exitCode_eq_one_iff

/-- info: 'Lanes.Testing.exitCode_eq_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Testing.exitCode_eq_two_iff

-- Lanes.Testing.Route
/-- info: 'Lanes.Http.TypedRoute.match?_request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Http.TypedRoute.match?_request
