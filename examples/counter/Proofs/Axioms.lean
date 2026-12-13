import Proofs.Domain

/-!
The axiom gate: each headline theorem depends only on Lean's three standard
axioms. If a `sorry` or a new axiom reaches one, this file stops compiling.
-/

/-- info: 'Counter.within_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Counter.within_always

/-- info: 'Counter.within_sql_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Counter.within_sql_always

/-- info: 'Counter.cmd_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Counter.cmd_preserves

/-- info: 'Counter.first_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Counter.first_keeps

/-- info: 'Counter.increment_commits_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Counter.increment_commits_below

/-- info: 'Counter.increment_adds_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Counter.increment_adds_one

/-- info: 'Counter.increment_aborts_at_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Counter.increment_aborts_at_limit

/-- info: 'Counter.Web.router_routesDisjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Counter.Web.router_routesDisjoint

/-- info: 'Counter.Web.router_enforces_csrf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Counter.Web.router_enforces_csrf

/-- info: 'Counter.Web.router_405_on_wrong_method' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Counter.Web.router_405_on_wrong_method

/-- info: 'Counter.Web.count_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Counter.Web.count_shows
