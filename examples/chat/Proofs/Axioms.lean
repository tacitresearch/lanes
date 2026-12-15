import Lanes.Proofs
import Proofs.Checked
import Proofs.Service
import Proofs.Web

/-!
The axiom gate: each headline theorem depends only on Lean's three standard axioms.
If a `sorry` or a new axiom reaches one, this file stops compiling.
-/

/-- info: 'Chat.cmd_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chat.cmd_preserves

/-- info: 'Chat.say_shrinks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chat.say_shrinks

/-- info: 'Chat.say_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chat.say_above

/-- info: 'Chat.nextLineId_some_of_empty_or_lt_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chat.nextLineId_some_of_empty_or_lt_max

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

/-- info: 'Chat.say_refused_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chat.say_refused_full

/-- info: 'Chat.parse_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chat.parse_ok

/-- info: 'Chat.Web.router_routesDisjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chat.Web.router_routesDisjoint

/-- info: 'Chat.Web.router_enforces_csrf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chat.Web.router_enforces_csrf

/-- info: 'Chat.Web.router_405_on_wrong_method' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chat.Web.router_405_on_wrong_method

/-- info: 'Chat.Web.home_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chat.Web.home_shows
