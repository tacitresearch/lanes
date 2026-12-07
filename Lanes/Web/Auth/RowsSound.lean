/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.DbMSound
public import Lanes.Web.Auth.Rows

/-!
What the `DbM` rows of `Lanes/Web/Auth/Rows.lean` keep:

- **Failed log-ins stay within their limit (`Failures.failedM_bounded`).**
- **A locked account unlocks automatically after `lockout_s` (`Failures.auto_unlock_after_window`).**
- **A closed session is refused (`Sessions.closeM_refuses`).**
-/

@[expose] public section

namespace Lanes.Auth.Rows

open Lanes.Db

namespace Failures

variable (cfg : Config)

theorem attempts_of {user : String} {a : Auth.Attempts} {lockedAt_s : Int64} (h : a.failures < 2 ^ 63) :
    (AttemptsRow.of user a lockedAt_s).attempts = a := by
  simp [AttemptsRow.of, AttemptsRow.attempts, Int64.toInt_ofNat_of_lt h]

theorem failRow_bounded (user : String) (r : AttemptsRow) (now_s : Int64) :
    Auth.Attempts.Bounded cfg.limit (failRow cfg user r now_s).attempts := by
  have hb := Auth.Attempts.bounded_fail cfg.limit (if r.locked && !isLocked cfg r now_s then {} else r.attempts)
  unfold failRow
  rw [attempts_of (by have := hb.1; have := cfg.limit_lt; omega)]
  exact hb

theorem succeedRow_bounded (user : String) (r : AttemptsRow) (now_s : Int64) :
    Auth.Attempts.Bounded cfg.limit (succeedRow cfg user r now_s).attempts := by
  unfold succeedRow
  split
  · have hb := Auth.Attempts.bounded_succeed cfg.limit r.attempts
    rw [attempts_of (by have := hb.1; have := cfg.limit_lt; omega)]
    exact hb
  · rw [attempts_of (by simp [Auth.Attempts.unlock])]
    simp [Auth.Attempts.Bounded, Auth.Attempts.unlock]
    exact Eq.symm

/-- **A locked account unlocks automatically once `lockout_s` seconds have elapsed.** -/
theorem auto_unlock_after_window (r : AttemptsRow) (now_s : Int64)
    (helapsed : r.lockedAt_s.toInt + cfg.lockout_s ≤ now_s.toInt) :
    isLocked cfg r now_s = false := by
  simp only [isLocked, Bool.and_eq_false_iff, decide_eq_false_iff_not, Int.not_lt]
  exact .inr helapsed

private theorem dbm_run_bind {eff : Effect} {S E α β : Type} [Tables S] :
    (t : DbM eff S E α) → (f : α → DbM eff S E β) → (m : Moment) → (ids : Nat → Int64) →
    (i : Nat) → (db : S) →
    (t.bind f).run m ids i db =
      match t.run m ids i db with
      | .error e => .error e
      | .ok (a, db', i') => (f a).run m ids i' db'
  | .pure _, _, _, _, _, _ => rfl
  | .abort _, _, _, _, _, _ => rfl
  | .moment k, f, m, ids, i, db => dbm_run_bind (k m) f m ids i db
  | .freshIdK _ k, f, m, ids, i, db => dbm_run_bind (k (ids i)) f m ids (i + 1) db
  | .read op k, f, m, ids, i, db => dbm_run_bind (k (op.eval db)) f m ids i db
  | .write _ op k, f, m, ids, i, db => dbm_run_bind (k (op.eval db).1) f m ids i (op.eval db).2
  | .bothK _ l r k, f, m, ids, i, db => by
    simp only [DbM.bind, DbM.run]
    cases hl : l.run m ids i db with
    | error e => rfl
    | ok resl =>
      rcases resl with ⟨a, db₁, i₁⟩
      simp only []
      cases hr' : r.run m ids i₁ db₁ with
      | error e => simp only []
      | ok resr =>
        rcases resr with ⟨b, db₂, i₂⟩
        exact dbm_run_bind (k (a, b)) f m ids i₂ db₂

/-- **Failed log-ins stay within their limit (`DbM`).** Every row in `ref.getMap db` satisfies
`Auth.Attempts.Bounded cfg.limit`. -/
def BoundedM {S : Type} [Tables S] (cfg : Config) (ref : TableRef S String AttemptsRow) (db : S) : Prop :=
  ∀ u r, (ref.getMap db).get u = some r → Auth.Attempts.Bounded cfg.limit r.attempts

private theorem run_discard_upsert {S E α : Type} [Tables S] (ref : TableRef S String AttemptsRow) (r : AttemptsRow)
    (k : Unit → TxnME S E α) (m : Moment) (ids : Nat → Int64) (i : Nat) (db : S) :
    ((discard (ref.upsert r) : TxnME S E Unit) >>= k).run m ids i db =
      (k ()).run m ids i ((ref.upsertOp r).eval db).2 := by
  rw [DbM.bind_eq, dbm_run_bind]
  change (match ((ref.upsert r).bind fun _ => DbM.pure ()).run m ids i db with
    | Except.error e => Except.error e
    | Except.ok (a, db', i') => (k a).run m ids i' db') = _
  rw [dbm_run_bind]
  rfl

theorem failedM_bounded {S E : Type} [Tables S] (cfg : Config) (ref : TableRef S String AttemptsRow)
    (hkey : ∀ r : AttemptsRow, ref.codec.key.keyOf r = r.user)
    (user : String) (now_s : Int64)
    (m : Moment) (ids : Nat → Int64) (i : Nat) {db db' : S} {a : Attempts} {i' : Nat}
    (hB : BoundedM cfg ref db)
    (hrun : (failedM (E := E) cfg ref user now_s).run m ids i db = .ok (a, db', i')) :
    BoundedM cfg ref db' := by
  unfold failedM readRowM at hrun
  rw [DbM.bind_eq, dbm_run_bind, DbM.bind_eq, dbm_run_bind] at hrun
  simp only [TableRef.get, TableRef.getOp, DbM.pure_eq, DbM.run] at hrun
  rw [run_discard_upsert] at hrun
  simp only [TableRef.upsertOp, DbM.run] at hrun
  split at hrun
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨-, rfl, -⟩ := hrun
    exact hB
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨-, rfl, -⟩ := hrun
    intro u r hu
    rw [TableRef.get_set, hkey, TableMap.get_upsert] at hu
    by_cases husr : u = user
    · subst husr
      simp only [failRow, AttemptsRow.of, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hu
      subst hu
      exact failRow_bounded cfg u _ now_s
    · simp only [failRow, AttemptsRow.of, beq_eq_false_iff_ne.mpr husr, Bool.false_eq_true,
        ↓reduceIte] at hu
      exact hB u r hu

end Failures

namespace Sessions

/-- **A closed session is refused (`DbM`).** After `closeM ref id` commits, `acceptsM` and
`holderM` both return `none` for `id` at any timestamp `now_s` and leave `db'` untouched. -/
theorem closeM_refuses {S E : Type} [Tables S] (cfg : Config) (ref : TableRef S Int64 SessionRow)
    (id now_s : Int64) (m m' : Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : S}
    (hclose : (closeM (E := E) ref id).run m ids i db = .ok ((), db', i')) :
    (acceptsM (E := E) cfg ref id now_s).run m' ids' i₂ db' = .ok (none, db', i₂) ∧
    (holderM (E := E) (eff := .read) cfg ref id now_s).run m' ids' i₂ db' = .ok (none, db', i₂) := by
  unfold closeM at hclose
  change ((ref.delete id).bind fun _ => DbM.pure ()).run m ids i db = _ at hclose
  rw [Failures.dbm_run_bind] at hclose
  simp only [TableRef.delete, TableRef.deleteOp, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hclose
  obtain ⟨-, rfl, -⟩ := hclose
  constructor
  · unfold acceptsM
    rw [DbM.bind_eq, Failures.dbm_run_bind]
    simp [TableRef.get, TableRef.getOp, DbM.pure_eq, DbM.run, TableRef.get_set]
  · unfold holderM
    rw [DbM.bind_eq, Failures.dbm_run_bind]
    simp [TableRef.get, TableRef.getOp, DbM.pure_eq, DbM.run, TableRef.get_set]

end Sessions

end Lanes.Auth.Rows
