import Proofs.Domain

/-! Axiom gate for `Site.Web` theorems. -/

/-- info: 'Site.Web.prefs_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Site.Web.prefs_roundtrip

/-- info: 'Site.Web.router_routesDisjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Site.Web.router_routesDisjoint

/-- info: 'Site.Web.exportRouter_routesDisjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Site.Web.exportRouter_routesDisjoint

/-- info: 'Site.Web.router_enforces_csrf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Site.Web.router_enforces_csrf

/-- info: 'Site.Web.home_renders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Site.Web.home_renders
