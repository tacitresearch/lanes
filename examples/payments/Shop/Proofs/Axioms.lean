/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Shop.Proofs.Charged

/-!
The axiom gate (Lanes rule 5.5): each headline theorem depends only on Lean's three standard
axioms. If a `sorry` or a new axiom reaches one, this file stops compiling.
-/

/-- info: 'Shop.charged_at_most_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.charged_at_most_once

/-- info: 'Shop.shop_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.shop_adds

/-- info: 'Shop.classify_fatal' depends on axioms: [propext] -/
#guard_msgs in #print axioms Shop.classify_fatal

/-- info: 'Shop.classify_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms Shop.classify_rejected

/-- info: 'Shop.hook?_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.hook?_create

/-- info: 'Shop.hook?_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.hook?_other

/-- info: 'Shop.hook?_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.hook?_named

/-- info: 'Shop.settle_amount' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Shop.settle_amount

/-- info: 'Shop.first_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.first_keeps

/-- info: 'Shop.runs_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.runs_keeps

/-- info: 'Shop.charged_at_least_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.charged_at_least_once

/-- info: 'Shop.charged_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.charged_preserves
