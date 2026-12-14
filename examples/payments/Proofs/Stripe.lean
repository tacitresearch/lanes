import Lanes.Proofs
import Shop.Model.Stripe

/-! Theorems about Stripe's payment status wire format and lifecycle (`Shop/Model/Stripe.lean`). -/

namespace Shop.Stripe

open Lanes Lanes.Outside.Resource

/-- Stripe's name for a status reads back as that status. -/
theorem Status.ofWire?_wire (st : Status) : Status.ofWire? (Status.wire st) = some st := by
  cases st <;> decide

/-- Only `succeeded` and `canceled` are final, and no move leaves them. -/
theorem final : lifecycle.Final := by
  intro a b h
  cases a <;> cases b <;> simp_all [lifecycle, Status.next, Status.phase, Phase.final]

/-- A payment that succeeded stays so. -/
theorem succeeded_terminal : lifecycle.Terminal .succeeded := by
  intro x
  cases x <;> rfl

end Shop.Stripe
