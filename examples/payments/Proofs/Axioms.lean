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

/-- info: 'Shop.charged_at_most_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.charged_at_most_once

/-- info: 'Shop.shopInv_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.shopInv_always

/-- info: 'Shop.pruneTasks_preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.pruneTasks_preserve

/-- info: 'Shop.cmd_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.cmd_preserves

/-- info: 'Shop.writes_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.writes_preserves

/-- info: 'Shop.writes_stepPreserves_paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.writes_stepPreserves_paid

/-- info: 'Shop.paid_step_sql' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.paid_step_sql

/-- info: 'Shop.paid_monotonic_sql' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.paid_monotonic_sql

/-- info: 'Shop.cmdHandler_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.cmdHandler_safe

/-- info: 'Shop.route_noCalls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.route_noCalls

/-- info: 'Shop.classify_fatal' depends on axioms: [propext] -/
#guard_msgs in #print axioms Shop.classify_fatal

/-- info: 'Shop.classify_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms Shop.classify_rejected

/-- info: 'Shop.hook?_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.hook?_create

/-- info: 'Shop.hook?_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.hook?_other

/-- info: 'Shop.hook?_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.hook?_named

/-- info: 'Shop.settle_amount' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms Shop.settle_amount

/-- info: 'Shop.first_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.first_keeps

/-- info: 'Shop.placeOrder_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.placeOrder_idempotent

/-- info: 'Shop.placeOrder_payload_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.placeOrder_payload_mismatch

/-- info: 'Shop.charges_oneLease' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.charges_oneLease

/-- info: 'Shop.charges_doneAnswered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.charges_doneAnswered

/-- info: 'Shop.request_leaseKeeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.request_leaseKeeps

/-- info: 'Shop.request_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.request_keeps

/-- info: 'Shop.onChargeAnswered_fenced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.onChargeAnswered_fenced

/-- info: 'Shop.onChargeAnswered_leases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.onChargeAnswered_leases

/-- info: 'Shop.stripe_records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.stripe_records

/-- info: 'Shop.shopInv_served' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.shopInv_served

/-- info: 'Shop.onChargeAnswered_saves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.onChargeAnswered_saves

/-- info: 'Shop.webhookTxn_pays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.webhookTxn_pays

/-- info: 'Shop.placeOrder_places' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.placeOrder_places

/-- info: 'Shop.Expiry.charged_at_most_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.Expiry.charged_at_most_once

/-- info: 'Shop.Expiry.attempt_charges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.Expiry.attempt_charges

/-- info: 'Shop.Expiry.send_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.Expiry.send_within

/-- info: 'Shop.Expiry.send_past' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.Expiry.send_past

/-- info: 'Shop.webhookTxn_declines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.webhookTxn_declines

/-- info: 'Shop.Expiry.kept_of_sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.Expiry.kept_of_sent

/-- info: 'Shop.placeOrder_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.placeOrder_refuses

/-- info: 'Shop.Web.router_routesDisjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.Web.router_routesDisjoint

/-- info: 'Shop.Web.router_webhook_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.Web.router_webhook_signed

/-- info: 'Shop.Web.router_405_on_wrong_method' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.Web.router_405_on_wrong_method

/-- info: 'Shop.Web.orderStatus_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.Web.orderStatus_shows
