import Shop.Domain

/-! What the proofs say holds of the shop's tables: every order charged once under its own key,
and a paid order stays paid. -/

namespace Shop

open Lanes Lanes.Db Lanes.Db.Jobs

/-- The job is under its order's key, and runs once. -/
def Keyed (j : Job Charge) : Prop := j.key = chargeKey j.work.order ∧ j.every_ms = 0

instance : DecidablePred Keyed := fun _ => inferInstanceAs (Decidable (_ = _ ∧ _ = _))

/-- Every row in `ShopDb.charges` is stored under its own `r.id`, and every decoded job is under
its order's key, runs once, and carries its own order/table id. -/
def AllKeyed (db : ShopDb) : Prop :=
  ∀ id r, db.charges.get id = some r →
    r.id = id ∧ ∀ j, charges.decodeJobRow r = some j → Keyed j ∧ j.id = id ∧ j.work.order.val = id

/-- Every order in `ShopDb.orders` has its charge in `ShopDb.charges`, under the order's id. -/
def Charged (db : ShopDb) : Prop :=
  ∀ id o, db.orders.get id = some o →
    ∃ r j, db.charges.get id.val = some r ∧ charges.decodeJobRow r = some j ∧
      j.id = id.val ∧ j.work.order = id

/-- Every order in `ShopDb.orders` is stored under its own `o.id` (`TableRef.Keyed`). Every state a
database stores has it (`TableRef.keyed_of_stores`), but the preservation proofs quantify over
every typed state, so it is a conjunct of `ShopInv` until a preservation may assume a stored
pre-state (known-limit #1207). -/
def OrdersKeyed (db : ShopDb) : Prop := ShopDb.ordersRef.Keyed db

/-- `OrdersKeyed`, read order by order. -/
theorem ordersKeyed_iff {db : ShopDb} :
    OrdersKeyed db ↔ ∀ id o, db.orders.get id = some o → o.id = id := by
  unfold OrdersKeyed TableRef.Keyed
  rw [TableMap.everyEntry_iff_get]
  simp

/-- Once an order reaches `.paid`, no transaction ever deletes it, changes its `.paid` status, or
alters its `amount`. -/
def PaidMonotonic (db db' : ShopDb) : Prop :=
  ∀ id o, db.orders.get id = some o → o.status = .paid →
    ∃ o', db'.orders.get id = some o' ∧ o'.status = .paid ∧ o'.amount = o.amount

end Shop
