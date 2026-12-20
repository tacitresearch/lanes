import Lanes.Proofs
import Proofs.Domain
import Proofs.Expiry
import Proofs.Leases
import Proofs.Web
import Proofs.Writes

/-!
The axiom gate: each headline theorem depends only on Lean's three standard
axioms. If a `sorry` or a new axiom reaches one, this file stops compiling.
-/

lanes_gate [
  Shop.charged_at_most_once,
  Shop.shopInv_always,
  Shop.pruneTasks_preserve,
  Shop.cmd_preserves,
  Shop.writes_preserves,
  Shop.writes_stepPreserves_paid,
  Shop.paid_step_sql,
  Shop.paid_monotonic_sql,
  Shop.cmdHandler_safe,
  Shop.route_noCalls,
  Shop.classify_fatal,
  Shop.classify_rejected,
  Shop.hook?_create,
  Shop.hook?_other,
  Shop.hook?_named,
  Shop.settle_amount,
  Shop.first_keeps,
  Shop.placeOrder_idempotent,
  Shop.placeOrder_payload_mismatch,
  Shop.charges_oneLease,
  Shop.charges_doneAnswered,
  Shop.request_leaseKeeps,
  Shop.request_keeps,
  Shop.onChargeAnswered_fenced,
  Shop.onChargeAnswered_leases,
  Shop.stripe_records,
  Shop.shopInv_served,
  Shop.onChargeAnswered_saves,
  Shop.webhookTxn_pays,
  Shop.placeOrder_places,
  Shop.Expiry.charged_at_most_once,
  Shop.Expiry.attempt_charges,
  Shop.Expiry.send_within,
  Shop.Expiry.send_past,
  Shop.webhookTxn_declines,
  Shop.Expiry.kept_of_sent,
  Shop.placeOrder_refuses,
  Shop.Web.router_routesDisjoint,
  Shop.Web.api_anonymous,
  Shop.Web.router_webhook_signed,
  Shop.Web.router_405_on_wrong_method,
  Shop.Web.orderStatus_shows
]
