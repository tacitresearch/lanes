import Lanes.Proofs
import Proofs.Web

/-!
The axiom gate: each headline theorem depends only on Lean's three standard
axioms. If a `sorry` or a new axiom reaches one, this file stops compiling.
-/

lanes_gate [
  Mirror.Web.router_routesDisjoint,
  Mirror.Web.file_not_key,
  Mirror.Web.file_cached,
  Mirror.Web.file_refused_while_open,
  Mirror.Web.file_calls_when_allowed,
  Mirror.Web.file_answered,
  Mirror.Web.file_refused_by_bucket,
  Mirror.Web.file_unanswered_opens,
  Mirror.memory_preserves,
  Mirror.memory_bounded
]
