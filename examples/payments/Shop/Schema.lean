/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-! The shop's tables: its orders, the outbox of their charges, and the customers' idempotency keys. -/

namespace Shop

open Lanes Lanes.Db Lanes.Db.Jobs

abbrev IntentId := String

/-- An order's id as a request names it: never negative. Stored, it is the `Int64` key that its
row and its charge's job share. -/
abbrev OrderId := { i : Int64 // 0 ≤ i }

/-- An amount charged, in the currency's smallest unit: above zero. -/
abbrev Amount := { a : Int64 // 0 < a }

/-- The order `i` names, if it is not negative. -/
def OrderId.of? (i : Int64) : Option OrderId := if h : 0 ≤ i then some ⟨i, h⟩ else none

theorem OrderId.of?_val (o : OrderId) : OrderId.of? o.val = some o := by
  simp [OrderId.of?, o.property]

theorem OrderId.val_of? {i : Int64} {o : OrderId} (h : OrderId.of? i = some o) : o.val = i := by
  unfold OrderId.of? at h
  split at h <;> cases h
  rfl

/-- The amount `a`, if it is above zero. -/
def Amount.of? (a : Int64) : Option Amount := if h : 0 < a then some ⟨a, h⟩ else none

/-- The amount as Stripe takes it, a natural number: exact, since it is above zero. -/
def Amount.toNat (a : Amount) : Nat := a.val.toNatClampNeg

/-- The amount Stripe reports, if the shop charges such an amount: above zero and an `Int64`. -/
def Amount.ofNat? (n : Nat) : Option Amount :=
  (Amount.of? (Int64.ofNat n)).filter (·.toNat == n)

theorem Amount.ofNat?_toNat (a : Amount) : Amount.ofNat? a.toNat = some a := by
  have h : Int64.ofNat a.toNat = a.val := Int64.ofNat_toNatClampNeg _ (Int64.le_of_lt a.property)
  simp [Amount.ofNat?, Amount.of?, h, a.property]

lanes_data structure Charge where
  /-- The order's id, as its row and the charge's job are keyed. -/
  order : Int64
  amount : Amount
  /-- When the order was placed, in milliseconds since the epoch. -/
  placed_ms : Int64
  deriving DecidableEq, Repr, Hashable, ToJson, FromJson

lanes_data inductive Status where
  | placed
  | paid
  | declined
  deriving DecidableEq, Repr, Hashable, Scalar, TagName

lanes_data structure Order where
  id : Int64
  amount : Amount
  status : Status
  stripeChargeId : Option String := none
  deriving DecidableEq, Repr, Hashable
  table orders key id

lanes_data schema ShopDb where
  orders
  charges : (Jobs.JobRow.tableCodec "charges")
  placed : (IdempotencyKeys.Entry.tableCodec "placed")

end Shop
