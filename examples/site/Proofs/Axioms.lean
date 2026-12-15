import Lanes.Proofs
import Proofs.Web

/-!
The axiom gate: each headline theorem depends only on Lean's three standard
axioms. If a `sorry` or a new axiom reaches one, this file stops compiling.
-/

lanes_gate [
  Site.Web.router_routesDisjoint,
  Site.Web.exportRouter_routesDisjoint,
  Site.Web.router_enforces_csrf,
  Site.Web.home_shows,
  Site.Web.router_405_on_wrong_method,
  Site.Web.theme_toggles
]
