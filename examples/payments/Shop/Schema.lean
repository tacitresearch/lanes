import Shop.Services.Stripe

/-! The shop's tables: its orders, the outbox of their charges, and the customers' idempotency
keys; and the refined types they hold. -/

namespace Shop

open Lanes Lanes.Db Lanes.Db.Jobs

/-- An order's id: never negative. It keys its row, and its charge's job has it as its id. -/
abbrev OrderId := { i : Int64 // 0 ≤ i }

/-- An amount charged, in the currency's smallest unit: above zero. -/
abbrev Amount := { a : Int64 // 0 < a }

/-- The order `i` names, if it is not negative. -/
def OrderId.of? (i : Int64) : Option OrderId := if h : 0 ≤ i then some ⟨i, h⟩ else none

/-- An order's id reads back as that id. -/
theorem OrderId.of?_val (o : OrderId) : OrderId.of? o.val = some o := by
  simp [OrderId.of?, o.property]

/-- An id `OrderId.of?` gives is the number it was given. -/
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

/-- An amount Stripe reports reads back as the amount the shop charged. -/
theorem Amount.ofNat?_toNat (a : Amount) : Amount.ofNat? a.toNat = some a := by
  have h : Int64.ofNat a.toNat = a.val := Int64.ofNat_toNatClampNeg _ (Int64.le_of_lt a.property)
  simp [Amount.ofNat?, Amount.of?, h, a.property]

/-- The work of an order's charge, as its job in the outbox holds it. -/
lanes_data structure Charge where
  order : OrderId
  amount : Amount
  /-- When the order was placed, in milliseconds since the epoch. -/
  placed_ms : Int64
  deriving DecidableEq, Repr, Hashable, ToJson, FromJson

/-- Where an order is: placed and not paid yet, paid, or declined and not paid yet. -/
lanes_data inductive Status where
  | placed
  | paid
  | declined
  deriving DecidableEq, Repr, Hashable, Scalar, TagName, ToJson, FromJson

/-- An order, and the PaymentIntent Stripe made for its charge once the shop knows it. -/
lanes_data structure Order where
  id : OrderId
  amount : Amount
  status : Status
  /-- The PaymentIntent Stripe made for the order's charge, once Stripe answered or a webhook
  named it. -/
  stripeChargeId : Option Stripe.IntentId := none
  deriving DecidableEq, Repr, Hashable
  table orders key id

/-- What placing an order answers, and what its idempotency key records. -/
lanes_data inductive Placed where
  /-- The order is placed, with its charge. -/
  | placed
  /-- The order was placed already, under another key. -/
  | refused
  deriving DecidableEq, Repr, Hashable, ToJson, FromJson

lanes_data schema ShopDb where
  orders
  charges : Queue Charge
  placed : IdempotencyKeys Placed

end Shop
