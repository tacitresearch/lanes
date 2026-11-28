/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Expenses.Proofs

/-!
The axiom gate (Lanes rule 5.5): each headline theorem depends only on Lean's three standard
axioms, Mathlib's lemmas included. If a `sorry` or a new axiom reaches one, this file stops
compiling.
-/

/-- info: 'Expenses.balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Expenses.balanced

/-- info: 'Expenses.sum_share' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Expenses.sum_share

/-- info: 'Expenses.settle_plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Expenses.settle_plan

/-- info: 'Expenses.settles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Expenses.settles

/-- info: 'Expenses.length_plan_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Expenses.length_plan_le

/-- info: 'Lanes.Bag.toMultiset_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Lanes.Bag.toMultiset_le
