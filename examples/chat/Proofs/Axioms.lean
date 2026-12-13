import Proofs.Service

/-!
The axiom gate: each headline theorem depends only on Lean's three standard axioms.
If a `sorry` or a new axiom reaches one, this file stops compiling.
-/

/-- info: 'Chat.preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chat.preserves

/-- info: 'Chat.say_visible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chat.say_visible

/-- info: 'Chat.say_commits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chat.say_commits

/-- info: 'Chat.first_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chat.first_keeps

/-- info: 'Chat.valid_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chat.valid_always

/-- info: 'Chat.valid_served' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chat.valid_served

/-- info: 'Chat.valid_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chat.valid_live

/-- info: 'Chat.migration_0002_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chat.migration_0002_keeps

/-- info: 'Chat.parse_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chat.parse_ok

/-- info: 'Chat.nextLineId_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chat.nextLineId_above

/-- info: 'Chat.router_routesDisjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chat.router_routesDisjoint
