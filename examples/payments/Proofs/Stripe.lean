/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Proofs
import Shop.Services.Stripe

/-!
Abstract payment lifecycle model (`Effects.Lifecycle`) and theorems about Stripe's payment status
wire format and lifecycle for `examples/payments`. Lives under `Proofs/` so the serving `shop`
binary links zero `Outside`/`Model`/`Proof` modules.
-/

namespace Shop.Payments

open Lanes Lanes.Effects

/-- The moves Stripe makes a payment's status take. -/
def Status.next : Status → Status → Bool
  | .requiresPaymentMethod, .requiresConfirmation | .requiresPaymentMethod, .requiresAction
  | .requiresPaymentMethod, .processing | .requiresPaymentMethod, .succeeded
  | .requiresPaymentMethod, .canceled => true
  | .requiresConfirmation, .requiresPaymentMethod | .requiresConfirmation, .requiresAction
  | .requiresConfirmation, .processing | .requiresConfirmation, .succeeded
  | .requiresConfirmation, .canceled => true
  | .requiresAction, .requiresPaymentMethod | .requiresAction, .processing
  | .requiresAction, .succeeded | .requiresAction, .canceled => true
  | .processing, .requiresPaymentMethod | .processing, .succeeded => true
  | _, _ => false

/-- No status is final but `succeeded` and `canceled`. A payment that fails goes back to
`requiresPaymentMethod`, and the event says so (`payment_intent.payment_failed`). -/
def Status.phase : Status → Phase
  | .requiresPaymentMethod | .requiresConfirmation => .created
  | .requiresAction | .processing => .pending
  | .succeeded => .succeeded
  | .canceled => .canceled

/-- A payment just made may be in any status but `canceled`: declined (`requiresPaymentMethod`),
not yet confirmed, waiting for the customer, processing or already succeeded. -/
def lifecycle : Lifecycle Status where
  first st := st != .canceled
  next := Status.next
  phase := Status.phase
  reported st := (Status.event st).isSome

abbrev Answer (R : Type) : Type := Effects.Answer R Status

variable {In Out K R P : Type} [DecidableEq K] [DecidableEq R] [DecidableEq P]

/-- What a payment service may do, its webhooks each delivered at most `maxDeliveries` times. -/
def outside (port : Rpc.Port In Out (Idempotent.Keyed K P) (Answer R) (Report R Status P))
    (maxDeliveries : Nat) : Outside In Out (Rpc.State (Model K R Status P)) :=
  Effects.outside port lifecycle maxDeliveries

theorem Status.ofWire?_wire (st : Status) : Status.ofWire? (Status.wire st) = some st := by
  cases st <;> decide

theorem final : lifecycle.Final := by
  intro a b h
  cases a <;> cases b <;> simp_all [lifecycle, Status.next, Status.phase, Phase.final]

/-- A payment that succeeded stays so. -/
theorem succeeded_terminal : lifecycle.Terminal .succeeded := by
  intro x
  cases x <;> rfl

end Shop.Payments

namespace Shop.Stripe

open Lanes

def Answer.modelled : Answer → Rpc.Reply (Payments.Answer String)
  | .made id status => .answer (.made id status)
  | .refused .. => .answer .refused
  | .rejected .. => .unknown
  | .uncertain .. => .unknown

end Shop.Stripe
