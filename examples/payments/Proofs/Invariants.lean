import Lanes.Proofs
import Shop.Domain

/-! The shop's invariant (`ShopInv`, in `Shop/Domain.lean`) read row by row, and what the proofs
say of two states: a paid order stays paid. -/

namespace Shop

open Lanes Lanes.Db Lanes.Db.Jobs

/-- `AllKeyed`, read row by row. -/
theorem allKeyed_iff {db : ShopDb} :
    AllKeyed db ↔ ∀ id r, db.charges.get id = some r →
      r.id = id ∧ ∀ j, charges.decodeJobRow r = some j → Keyed j ∧ j.id = id ∧ j.work.order.val = id := by
  unfold AllKeyed
  rw [TableMap.everyEntry_iff_get]
  rfl

/-- `Charged`, read order by order. -/
theorem charged_iff {db : ShopDb} :
    Charged db ↔ ∀ id o, db.orders.get id = some o →
      ∃ r j, db.charges.get id.val = some r ∧ charges.decodeJobRow r = some j ∧
        j.id = id.val ∧ j.work.order = id := by
  unfold Charged
  rw [TableMap.everyEntry_iff_get]
  simp only [Option.mem_def]
  exact ⟨fun h id o hg => let ⟨r, hr, j, hj, hid⟩ := h id o hg; ⟨r, j, hr, hj, hid⟩,
    fun h id o hg => let ⟨r, j, hr, hj, hid⟩ := h id o hg; ⟨r, hr, j, hj, hid⟩⟩

/-- `OrdersKeyed`, read order by order. -/
theorem ordersKeyed_iff {db : ShopDb} :
    OrdersKeyed db ↔ ∀ id o, db.orders.get id = some o → o.id = id := by
  unfold OrdersKeyed
  rw [TableRef.keyed_iff, TableMap.everyEntry_iff_get]
  simp

/-- Once an order reaches `.paid`, no transaction ever deletes it, changes its `.paid` status, or
alters its `amount`. -/
def PaidMonotonic (db db' : ShopDb) : Prop :=
  ∀ id o, db.orders.get id = some o → o.status = .paid →
    ∃ o', db'.orders.get id = some o' ∧ o'.status = .paid ∧ o'.amount = o.amount

end Shop
