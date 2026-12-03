/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Migration
import Tests.Fixtures.TodoProofs
import Tests.Oracle.Url

/-! The axiom gate (rule 5.5, see `Tests/Axioms.lean`) for the theorems of `Tests/`, the fixtures included. -/

-- Tests.Fixtures.TodoProofs
/-- info: 'Tests.Fixtures.Todo.preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Tests.Fixtures.Todo.preserves

/-- info: 'Tests.Fixtures.Todo.unique_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Tests.Fixtures.Todo.unique_always

-- Tests.Migration
/-- info: 'Tests.Migration.addStars_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Tests.Migration.addStars_keeps

-- Tests.Oracle.Url
/-- info: 'Tests.Oracle.Url.resolve_examples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Tests.Oracle.Url.resolve_examples
