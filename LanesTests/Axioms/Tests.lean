/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesTests.Migration
import LanesTests.Oracle.Url

/-! The axiom gate (see `LanesTests/Axioms.lean`) for the theorems of `LanesTests/`, the fixtures included. -/

-- LanesTests.Migration
/-- info: 'LanesTests.Migration.addStars_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LanesTests.Migration.addStars_keeps

-- LanesTests.Oracle.Url
/-- info: 'LanesTests.Oracle.Url.resolve_examples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LanesTests.Oracle.Url.resolve_examples
