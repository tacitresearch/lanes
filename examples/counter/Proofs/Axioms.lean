import Proofs.Domain

/-!
The axiom gate: each headline theorem depends only on Lean's three standard
axioms. If a `sorry` or a new axiom reaches one, this file stops compiling.
-/

/-- info: 'Counter.preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Counter.preserves

/-- info: 'Counter.within_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Counter.within_always

/-- info: 'Counter.first_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Counter.first_keeps

/-- info: 'Counter.op_runViaSql_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Counter.op_runViaSql_preserves

/-- info: 'Counter.increment_aborts_at_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Counter.increment_aborts_at_limit

/-- info: 'Counter.Web.router_enforces_csrf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Counter.Web.router_enforces_csrf

/-- info: 'Counter.Web.router_method_not_allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Counter.Web.router_method_not_allowed
