import Lanes.Proofs
import Proofs.Checked
import Proofs.Service
import Proofs.Web

/-!
The axiom gate: each headline theorem depends only on Lean's three standard axioms.
If a `sorry` or a new axiom reaches one, this file stops compiling.
-/

lanes_gate [
  Chat.cmd_preserves,
  Chat.say_shrinks,
  Chat.say_above,
  Chat.nextLineId_some_of_empty_or_lt_max,
  Chat.say_commits,
  Chat.first_keeps,
  Chat.valid_always,
  Chat.valid_served,
  Chat.valid_live,
  Chat.migration_0002_keeps,
  Chat.say_refused_full,
  Chat.parse_ok,
  Chat.Web.router_routesDisjoint,
  Chat.Web.router_enforces_csrf,
  Chat.Web.router_405_on_wrong_method,
  Chat.Web.home_shows
]
