/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Proof.Gate
import Lanes.Testing.FindSound
import Lanes.Testing.FindMigrationSound
import Lanes.Testing.Route
import Lanes.Testing.Run

/-! The axiom gate (see `LanesTests/Axioms.lean`) for the theorems of `Lanes/Testing/`. -/

-- Lanes.Testing.FindSound
lanes_gate [
  Lanes.Find.Db.Counterexample.refutes,
  Lanes.Find.Db.Problem.search_none
]

-- Lanes.Testing.FindMigrationSound
lanes_gate [
  Lanes.Find.Migration.Counterexample.refutes,
  Lanes.Find.Migration.Problem.search_none
]

-- Lanes.Testing.Run
lanes_gate [
  Lanes.Testing.exitCode_eq_zero_iff,
  Lanes.Testing.exitCode_eq_one_iff,
  Lanes.Testing.exitCode_eq_two_iff
]

-- Lanes.Testing.Route
lanes_gate [Lanes.Http.Route.match?_request]
