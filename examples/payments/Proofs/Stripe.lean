/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Proofs
import Shop.Model.Stripe

/-! Theorems about Stripe's payment status wire format and lifecycle (`Shop/Model/Stripe.lean`). -/

namespace Shop.Payments

open Lanes Lanes.Outside.Resource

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
