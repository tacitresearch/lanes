import Lanes.Proofs
import Proofs.Checked
import Proofs.Web

/-!
The axiom gate: each headline theorem depends only on Lean's three standard
axioms. If a `sorry` or a new axiom reaches one, this file stops compiling.
-/

lanes_gate [
  Counter.within_always,
  Counter.within_served,
  Counter.cmd_preserves,
  Counter.first_keeps,
  Counter.increment_adds_one,
  Counter.increment_refused_at_limit,
  Counter.Web.router_routesDisjoint,
  Counter.Web.router_enforces_csrf,
  Counter.Web.router_405_on_wrong_method,
  Counter.Web.home_shows
]
