import Proofs.Checked
import Proofs.Web

/-!
The axiom gate: each headline theorem depends only on Lean's three standard
axioms. If a `sorry` or a new axiom reaches one, this file stops compiling.
-/

/-- info: 'Potluck.seated_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Potluck.seated_always

/-- info: 'Potluck.seated_served' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Potluck.seated_served

/-- info: 'Potluck.cmd_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Potluck.cmd_preserves

/-- info: 'Potluck.first_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Potluck.first_keeps

/-- info: 'Potluck.signUp_stores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Potluck.signUp_stores

/-- info: 'Potluck.signUp_refused_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Potluck.signUp_refused_full

/-- info: 'Potluck.Web.router_routesDisjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Potluck.Web.router_routesDisjoint

/-- info: 'Potluck.Web.router_enforces_csrf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Potluck.Web.router_enforces_csrf

/-- info: 'Potluck.Web.router_405_on_wrong_method' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Potluck.Web.router_405_on_wrong_method

/-- info: 'Potluck.Web.home_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Potluck.Web.home_shows
