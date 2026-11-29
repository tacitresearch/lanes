/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Semantics

/-! The axiom gate (rule 5.5, see `Tests/Axioms.lean`) for the theorems of `Lanes/Data/`. -/

-- Lanes.Data.Fifo
/-- info: 'Lanes.Fifo.toList_push' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Fifo.toList_push

/-- info: 'Lanes.Fifo.pop?_eq_none' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Fifo.pop?_eq_none

/-- info: 'Lanes.Fifo.toList_of_pop?' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Fifo.toList_of_pop?

/-- info: 'Lanes.Fifo.length_toList' depends on axioms: [propext] -/
#guard_msgs in #print axioms Lanes.Fifo.length_toList

-- Lanes.Data.Secret
/-- info: 'Lanes.Secret.toString_eq' does not depend on any axioms -/
#guard_msgs in #print axioms Lanes.Secret.toString_eq
