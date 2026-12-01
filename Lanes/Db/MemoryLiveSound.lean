/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Memory
public import Lanes.Db.FootprintSound

/-! # The store in memory announces, of each call it steps, changes that cover every row the call changed -/

@[expose] public section

namespace Lanes.Db.Memory

variable {Q A : Type}

/-- A call's announced changes cover every row its step changed. -/
theorem step_changed (h : Handler Q A) (fits : h.ids ≤ block) (queries : Queries h) (moment : Moment)
    (q : Q) (s : State) :
    Db.Changed (changes h queries moment q s (step h fits queries moment q s).1) s.db
      (step h fits queries moment q s).2.db := by
  unfold step
  split
  · split
    · next r hq =>
      split <;> exact Db.Changed.refl _ _
    · next hq =>
      simp only [Handler.call]
      cases ht : (h.txnAt (context moment s.next h.ids) q).run s.db with
      | error why => exact Db.Changed.refl _ _
      | ok p =>
        obtain ⟨a, db'⟩ := p
        have hr := Txn.runChanges_run (h.txnAt (context moment s.next h.ids) q) s.db
        rw [ht] at hr
        cases hc : (h.txnAt (context moment s.next h.ids) q).runChanges s.db with
        | error e => rw [hc] at hr; cases hr
        | ok p' =>
          obtain ⟨a', db'', cs⟩ := p'
          rw [hc] at hr
          simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          simp only [changes, hq, hc]
          exact Txn.runChanges_changed _ hc
  · exact Db.Changed.refl _ _

end Lanes.Db.Memory
