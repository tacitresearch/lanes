import Lanes.Proofs
import Proofs.Web

/-!
The axiom gate: each headline theorem depends only on Lean's three standard
axioms. If a `sorry` or a new axiom reaches one, this file stops compiling.
-/

/-- info: 'Site.Web.router_routesDisjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Site.Web.router_routesDisjoint

/-- info: 'Site.Web.exportRouter_routesDisjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Site.Web.exportRouter_routesDisjoint

/-- info: 'Site.Web.router_enforces_csrf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Site.Web.router_enforces_csrf

/-- info: 'Site.Web.home_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Site.Web.home_shows

/-- info: 'Site.Web.router_405_on_wrong_method' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Site.Web.router_405_on_wrong_method

/-- info: 'Site.Web.theme_toggles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Site.Web.theme_toggles
