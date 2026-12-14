import Lanes.Outside.Effects.Basic
import Shop.Services.Stripe

/-!
Stripe's payments as a lifecycle (`Outside.Resource.Lifecycle`): the moves of a payment's status,
and Stripe's answers read as the model's. The proofs and the tests both import it; `Main` does not.
-/

namespace Shop.Stripe

open Lanes Lanes.Outside.Resource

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

/-- An answer of the model's payment service: a payment made in a status, or a repeat refused. -/
abbrev ModelAnswer (R : Type) : Type := Outside.Resource.Answer R Status

/-- Stripe's answer as the model reads it. A rejection is a `4xx` in which this request made no
payment, but an earlier one under its key may have, so it is read as an uncertain answer is:
unknown, which keeps open that the payment was made. -/
def Answer.modelled : Answer → Rpc.Reply (ModelAnswer IntentId)
  | .made id status => .answer (.made id status)
  | .refused .. => .answer .refused
  | .rejected .. => .unknown
  | .uncertain .. => .unknown

end Shop.Stripe
