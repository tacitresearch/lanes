/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Memory
public import Lanes.Db.DbMSound

/-! The store in memory runs `DbM.runViaSql`, and an attempt it does not commit changes nothing. -/

@[expose] public section

namespace Lanes.Db.Memory

open Lanes.Db.Sql

/-- The store's tracked run is `DbM.runViaSql` with the changes and the spans beside it. -/
theorem runDbMTracked_runViaSql {eff : Effect} {S E α : Type} [DbState S] (trackChanges : Bool)
    (moment : Moment) (ids : Nat → Int64) (t : DbM eff S E α) (i : Nat) (db : Sql.State) :
    (runDbMTracked trackChanges moment ids t i db).map (fun r => (r.1, r.2.1, r.2.2.1)) =
      t.runViaSql moment ids i db := by
  induction t generalizing i db with
  | pure a => rfl
  | abort e => rfl
  | moment k ih => exact ih moment i db
  | freshIdK _ k ih => exact ih (ids i) (i + 1) db
  | read op k ih =>
    simp only [runDbMTracked, DbM.runViaSql]
    cases op.sql.exec db with
    | error e => rfl
    | ok res =>
      obtain ⟨res, db₁⟩ := res
      dsimp only
      cases op.decode res with
      | error e => rfl
      | ok v =>
        dsimp only
        rw [← ih v i db]
        cases runDbMTracked trackChanges moment ids (k v) i db <;> rfl
  | readPure op f =>
    simp only [runDbMTracked, DbM.runViaSql]
    cases op.sql.exec db with
    | error e => rfl
    | ok res =>
      obtain ⟨res, db₁⟩ := res
      dsimp only
      cases op.decode res <;> rfl
  | write _ op k ih =>
    simp only [runDbMTracked, DbM.runViaSql]
    cases op.sql.exec db with
    | error e => rfl
    | ok res =>
      obtain ⟨res, db₁⟩ := res
      dsimp only
      cases op.decode res with
      | error e => rfl
      | ok v =>
        dsimp only
        rw [← ih v i db₁]
        cases runDbMTracked trackChanges moment ids (k v) i db₁ <;> rfl
  | writePure _ op f =>
    simp only [runDbMTracked, DbM.runViaSql]
    cases op.sql.exec db with
    | error e => rfl
    | ok res =>
      obtain ⟨res, db₁⟩ := res
      dsimp only
      cases op.decode res <;> rfl
  | bothK l r k ihl ihr ihk =>
    simp only [runDbMTracked, DbM.runViaSql]
    rw [← ihl i db]
    cases runDbMTracked trackChanges moment ids l i db with
    | error e => rfl
    | ok p =>
      obtain ⟨a, db₁, i₁, cs₁, sp₁⟩ := p
      simp only [Except.map]
      rw [← ihr i₁ db₁]
      cases runDbMTracked trackChanges moment ids r i₁ db₁ with
      | error e => rfl
      | ok p =>
        obtain ⟨b, db₂, i₂, cs₂, sp₂⟩ := p
        simp only [Except.map]
        rw [← ihk (a, b) i₂ db₂]
        cases runDbMTracked trackChanges moment ids (k (a, b)) i₂ db₂ <;> rfl
  | bothPure l r f ihl ihr =>
    simp only [runDbMTracked, DbM.runViaSql]
    rw [← ihl i db]
    cases runDbMTracked trackChanges moment ids l i db with
    | error e => rfl
    | ok p =>
      obtain ⟨a, db₁, i₁, cs₁, sp₁⟩ := p
      simp only [Except.map]
      rw [← ihr i₁ db₁]
      cases runDbMTracked trackChanges moment ids r i₁ db₁ with
      | error e => rfl
      | ok p => rfl

namespace Held

variable {S E α : Type} [DbState S] (trackChanges : Bool) (moment : Moment) (t : TxnM S E α)
  (h : Held)

/-- An attempt the store did not commit, a typed abort among them, leaves what the store holds
as it was and has no change to announce. -/
theorem txn_kept (hne : ∀ a, (h.txn trackChanges moment t).1 ≠ .committed a) :
    (h.txn trackChanges moment t).2 = ([], h) := by
  unfold txn at hne ⊢
  cases hrun : runDbMTracked trackChanges moment (idAt h.state.next) t 0 h.state.db with
  | error e => rfl
  | ok p =>
    obtain ⟨a, db', idsUsed, cs, sps⟩ := p
    simp only [hrun] at hne ⊢
    by_cases hfit : h.state.next + (idsUsed + block - 1) / block ≤ next_max
    · simp only [hfit, ↓reduceIte] at hne; exact absurd rfl (hne a)
    · simp only [hfit, ↓reduceIte]

/-- An attempt the store commits is a run of `DbM.runViaSql` from the tables held that ends with
its answer, and the store then holds the tables that run leaves. -/
theorem txn_committed {a : α} (hok : (h.txn trackChanges moment t).1 = .committed a) :
    ∃ i, t.runViaSql moment (idAt h.state.next) 0 h.state.db =
      .ok (a, (h.txn trackChanges moment t).2.2.state.db, i) := by
  rw [← runDbMTracked_runViaSql trackChanges]
  unfold txn at hok ⊢
  cases hrun : runDbMTracked trackChanges moment (idAt h.state.next) t 0 h.state.db with
  | error e =>
    simp only [hrun] at hok
    cases e <;> cases hok
  | ok p =>
    obtain ⟨a', db', idsUsed, cs, sps⟩ := p
    simp only [hrun] at hok ⊢
    by_cases hfit : h.state.next + (idsUsed + block - 1) / block ≤ next_max
    · simp only [hfit, ↓reduceIte, Attempt.committed.injEq] at hok ⊢
      subst hok
      exact ⟨idsUsed, rfl⟩
    · simp [hfit] at hok

/-- An attempt ends in a typed abort exactly when `DbM.runViaSql` from the tables held does. -/
theorem txn_aborted {e : E} :
    (h.txn trackChanges moment t).1 = .aborted e ↔
      t.runViaSql moment (idAt h.state.next) 0 h.state.db = .error (.aborted e) := by
  rw [← runDbMTracked_runViaSql trackChanges]
  unfold txn
  cases hrun : runDbMTracked trackChanges moment (idAt h.state.next) t 0 h.state.db with
  | error e' => cases e' <;> simp [ended, Except.map]
  | ok p =>
    obtain ⟨a', db', idsUsed, cs, sps⟩ := p
    by_cases hfit : h.state.next + (idsUsed + block - 1) / block ≤ next_max <;>
      simp [hfit, Except.map]

end Held

end Lanes.Db.Memory
