/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Proofs.Domain
import Proofs.Expiry
import Proofs.Leases
import Proofs.Spec

/-!
The axiom gate: each headline theorem depends only on Lean's three standard
axioms. If a `sorry` or a new axiom reaches one, this file stops compiling.
-/

/-- info: 'Shop.charged_at_most_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.charged_at_most_once

/-- info: 'Shop.charged_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.charged_preserves

/-- info: 'Shop.charged_store_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.charged_store_always

/-- info: 'Shop.charged_sql_always' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.charged_sql_always

/-- info: 'Shop.pruneTasks_preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.pruneTasks_preserve

/-- info: 'Shop.spec_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.spec_preserves

/-- info: 'Shop.spec_stepPreserves_paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.spec_stepPreserves_paid

/-- info: 'Shop.paid_step_sql' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.paid_step_sql

/-- info: 'Shop.paid_monotonic_sql' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.paid_monotonic_sql

/-- info: 'Shop.scheduleWorker_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.scheduleWorker_preserves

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

/-- info: 'Shop.onChargeFinished_atomic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.onChargeFinished_atomic

/-- info: 'Shop.charges_oneLease' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.charges_oneLease

/-- info: 'Shop.charges_doneAnswered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.charges_doneAnswered

/-- info: 'Shop.request_leaseKeeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.request_leaseKeeps

/-- info: 'Shop.request_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.request_keeps

/-- info: 'Shop.onChargeFinished_leases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.onChargeFinished_leases

/-- info: 'Shop.onChargeAnswered_fenced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.onChargeAnswered_fenced

/-- info: 'Shop.onChargeAnswered_leases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.onChargeAnswered_leases

/-- info: 'Shop.stripe_records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.stripe_records

/-- info: 'Shop.shopInv_ofApp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.shopInv_ofApp

/-- info: 'Shop.onChargeAnswered_saves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.onChargeAnswered_saves

/-- info: 'Shop.onChargeFinished_saves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.onChargeFinished_saves

/-- info: 'Shop.webhookTxn_pays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.webhookTxn_pays

/-- info: 'Shop.placeOrder_places' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.placeOrder_places

/-- info: 'Shop.scheduleJob_schedules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.scheduleJob_schedules

/-- info: 'Shop.Expiry.charged_at_most_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.Expiry.charged_at_most_once

/-- info: 'Shop.Expiry.attempt_charges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.Expiry.attempt_charges

/-- info: 'Shop.Expiry.send_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.Expiry.send_within

/-- info: 'Shop.Expiry.send_past' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.Expiry.send_past

/-- info: 'Shop.scheduleJob_schedules_or_collides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.scheduleJob_schedules_or_collides

/-- info: 'Shop.scheduleJob_dedupes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.scheduleJob_dedupes

/-- info: 'Shop.webhookTxn_declines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.webhookTxn_declines

/-- info: 'Shop.Expiry.kept_of_sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.Expiry.kept_of_sent

/-- info: 'Shop.onChargeFinished_keeps_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.onChargeFinished_keeps_id

/-- info: 'Shop.placeOrder_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shop.placeOrder_refuses
