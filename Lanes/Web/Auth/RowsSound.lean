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
    Auth.Attempts.Bounded cfg.limit.toInt.toNat (failRow cfg user r now_s).attempts := by
  have hb := Auth.Attempts.bounded_fail cfg.limit.toInt.toNat
    (if r.locked && !isLocked cfg r now_s then {} else r.attempts)
  unfold failRow
  rw [attempts_of (by have := hb.1; have := Int64.toInt_lt cfg.limit; omega)]
  exact hb

theorem succeedRow_bounded (user : String) (r : AttemptsRow) (now_s : Int64) :
    Auth.Attempts.Bounded cfg.limit.toInt.toNat (succeedRow cfg user r now_s).attempts := by
  unfold succeedRow
  split
  · have hb := Auth.Attempts.bounded_succeed cfg.limit.toInt.toNat r.attempts
    rw [attempts_of (by have := hb.1; have := Int64.toInt_lt cfg.limit; omega)]
    exact hb
  · rw [attempts_of (by simp [Auth.Attempts.unlock])]
    simp only [Auth.Attempts.Bounded, Auth.Attempts.unlock, Nat.zero_le, true_and, Bool.false_eq_true]
    exact fun h hpos => by omega

/-- **A locked account unlocks automatically once `lockout_s` seconds have elapsed.** -/
theorem auto_unlock_after_window (r : AttemptsRow) (now_s : Int64)
    (helapsed : r.lockedAt_s.toInt + cfg.lockout_s ≤ now_s.toInt) :
    isLocked cfg r now_s = false := by
  simp only [isLocked, Bool.and_eq_false_iff, decide_eq_false_iff_not, Int.not_lt]
  exact .inr helapsed

/-- **Failed log-ins stay within their limit (`DbM`).** Every row in `ref.getMap db` satisfies
`Auth.Attempts.Bounded cfg.limit.toInt.toNat`. -/
def BoundedM {S : Type} [Tables S] (cfg : Config) (ref : TableRef S String AttemptsRow) (db : S) : Prop :=
  ∀ u r, (ref.getMap db).get u = some r → Auth.Attempts.Bounded cfg.limit.toInt.toNat r.attempts

theorem wp_readRowM {S E : Type} [Tables S] {eff : Effect} (ref : TableRef S String AttemptsRow)
    (user : String) (post : AttemptsRow → S → Prop) (m : Moment) (db : S) :
    (readRowM (E := E) (eff := eff) ref user).wp post m db ↔
      post ((((ref.getMap db).get user).map fun r => { r with user }).getD (AttemptsRow.of user {})) db := by
  unfold readRowM
  db_wp

theorem wp_lockedM {S E : Type} [Tables S] {eff : Effect} (cfg : Config)
    (ref : TableRef S String AttemptsRow) (user : String) (now_s : Int64)
    (post : Bool → S → Prop) (m : Moment) (db : S) :
    (lockedM (E := E) (eff := eff) cfg ref user now_s).wp post m db ↔
      post (isLocked cfg ((((ref.getMap db).get user).map fun r => { r with user }).getD
        (AttemptsRow.of user {})) now_s) db := by
  unfold lockedM
  rw [DbM.bind_eq, DbM.wp_bind, wp_readRowM]
  rfl

theorem wp_failedM {S E : Type} [Tables S] (cfg : Config) (ref : TableRef S String AttemptsRow)
    (user : String) (now_s : Int64) (post : Attempts → S → Prop) (m : Moment) (db : S) :
    (failedM (E := E) cfg ref user now_s).wp post m db ↔
      let cur := (((ref.getMap db).get user).map fun r => { r with user }).getD (AttemptsRow.of user {})
      let next := failRow cfg user cur now_s
      if ref.clashes (ref.getMap db) next then post next.attempts db
      else post next.attempts (ref.setMap db ((ref.getMap db).upsert (ref.codec.keyOf next) next)) := by
  unfold failedM
  rw [DbM.bind_eq, DbM.wp_bind, wp_readRowM]
  db_wp

theorem wp_succeededM {S E : Type} [Tables S] (cfg : Config) (ref : TableRef S String AttemptsRow)
    (user : String) (now_s : Int64) (post : Unit → S → Prop) (m : Moment) (db : S) :
    (succeededM (E := E) cfg ref user now_s).wp post m db ↔
      let cur := (((ref.getMap db).get user).map fun r => { r with user }).getD (AttemptsRow.of user {})
      let next := succeedRow cfg user cur now_s
      if cur != next then
        if ref.clashes (ref.getMap db) next then post () db
        else post () (ref.setMap db ((ref.getMap db).upsert (ref.codec.keyOf next) next))
      else post () db := by
  unfold succeededM
  rw [DbM.bind_eq, DbM.wp_bind, wp_readRowM]
  dsimp only
  split <;> db_wp

theorem wp_unlockM {S E : Type} [Tables S] (ref : TableRef S String AttemptsRow) (user : String)
    (post : Unit → S → Prop) (m : Moment) (db : S) :
    (unlockM (E := E) ref user).wp post m db ↔
      let next := AttemptsRow.of user Auth.Attempts.unlock
      if ref.clashes (ref.getMap db) next then post () db
      else post () (ref.setMap db ((ref.getMap db).upsert (ref.codec.keyOf next) next)) := by
  unfold unlockM
  db_wp

private theorem run_discard_upsert {S E α : Type} [Tables S] (ref : TableRef S String AttemptsRow) (r : AttemptsRow)
    (k : Unit → TxnM S E α) (m : Moment) (ids : Nat → Int64) (i : Nat) (db : S) :
    ((discard (ref.upsert r) : TxnM S E Unit) >>= k).run m ids i db =
      (k ()).run m ids i ((ref.upsertOp r).eval db).2 := by
  rw [DbM.bind_eq, DbM.run_bind]
  change (match ((ref.upsert r).bind fun _ => DbM.pure ()).run m ids i db with
    | Except.error e => Except.error e
    | Except.ok (a, db', i') => (k a).run m ids i' db') = _
  rw [DbM.run_bind]
  rfl

theorem failedM_bounded {S E : Type} [Tables S] (cfg : Config) (ref : TableRef S String AttemptsRow)
    (hkey : ∀ r : AttemptsRow, ref.codec.keyOf r = r.user)
    (user : String) (now_s : Int64)
    (m : Moment) (ids : Nat → Int64) (i : Nat) {db db' : S} {a : Attempts} {i' : Nat}
    (hB : BoundedM cfg ref db)
    (hrun : (failedM (E := E) cfg ref user now_s).run m ids i db = .ok (a, db', i')) :
    BoundedM cfg ref db' := by
  unfold failedM readRowM at hrun
  rw [DbM.bind_eq, DbM.run_bind, DbM.bind_eq, DbM.run_bind] at hrun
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

theorem wp_openM {S E : Type} [Tables S] (ref : TableRef S Int64 SessionRow)
    (id : Int64) (user : String) (now_s : Int64)
    (post : Bool → S → Prop) (m : Moment) (db : S) :
    (openM (E := E) ref id user now_s).wp post m db ↔
      let row : SessionRow := { id, user, started_s := now_s, used_s := now_s }
      if ref.clashes (ref.getMap db) row then post false db
      else post ((ref.getMap db).insert (ref.codec.keyOf row) row).1
        (ref.setMap db ((ref.getMap db).insert (ref.codec.keyOf row) row).2) :=
  TableRef.wp_insert _ _ _ _ _

theorem wp_closeM {S E : Type} [Tables S] (ref : TableRef S Int64 SessionRow) (id : Int64)
    (post : Unit → S → Prop) (m : Moment) (db : S) :
    (closeM (E := E) ref id).wp post m db ↔
      post () (ref.setMap db ((ref.getMap db).deleteReturning id).2) := by
  unfold closeM
  db_wp

/-- Composable weakest precondition for `Sessions.acceptsM`: every path either leaves `db`
unchanged, updates only the session table via `ref.setMap`, or closes the expired session via
`ref.setMap`. -/
theorem wp_acceptsM {S E : Type} [Tables S] (cfg : Config) (ref : TableRef S Int64 SessionRow)
    (id now_s : Int64) (post : Option String → S → Prop) (m : Moment) (db : S)
    (hnone : (ref.getMap db).get id = none → post none db)
    (hlive : ∀ r, (ref.getMap db).get id = some r →
      SessionRow.live cfg r (max now_s r.used_s) = true →
      post (some r.user) db ∧
      (let r' := { r with used_s := max now_s r.used_s }
       ref.clashes (ref.getMap db) r' = false →
       post (some r.user) (ref.setMap db ((ref.getMap db).update (ref.codec.keyOf r') (fun _ => r')).2)))
    (hexpired : ∀ r, (ref.getMap db).get id = some r →
      SessionRow.live cfg r (max now_s r.used_s) = false →
      post none (ref.setMap db ((ref.getMap db).deleteReturning id).2)) :
    (acceptsM (E := E) cfg ref id now_s).wp post m db := by
  unfold acceptsM
  rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_get]
  cases hget : (ref.getMap db).get id with
  | none => exact hnone hget
  | some r =>
    dsimp only
    cases hlv : SessionRow.live cfg r (max now_s r.used_s) with
    | true =>
      simp only [↓reduceIte]
      split
      · rw [DbM.bind_eq, DbM.wp_bind, DbM.wp_discard, TableRef.wp_replace]
        split
        · exact (hlive r hget hlv).1
        · next hcl =>
          exact (hlive r hget hlv).2 (Bool.eq_false_iff.mpr hcl)
      · exact (hlive r hget hlv).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, DbM.bind_eq, DbM.wp_bind, wp_closeM,
        DbM.pure_eq, DbM.wp_pure]
      exact hexpired r hget hlv

theorem wp_holderM {S E : Type} [Tables S] {eff : Effect} (cfg : Config)
    (ref : TableRef S Int64 SessionRow) (id now_s : Int64)
    (post : Option String → S → Prop) (m : Moment) (db : S) :
    (holderM (E := E) (eff := eff) cfg ref id now_s).wp post m db ↔
      match (ref.getMap db).get id with
      | some r => post (if SessionRow.live cfg r (max now_s r.used_s) then some r.user else none) db
      | none => post none db := by
  unfold holderM
  db_wp
  cases (ref.getMap db).get id <;> rfl

theorem wp_ofUserM {S E : Type} [Tables S] {eff : Effect} (ref : TableRef S Int64 SessionRow)
    (user : String) (limit : Nat)
    (hget : ∀ s, (ref.codec.toRow s).getD 1 .null = .text s.user := by intro s; rfl)
    (hset : ∀ s u, (ref.codec.toRow s).set 1 (.text u) =
      ref.codec.toRow { s with user := u } := by intro s u; rfl)
    (hvalid : 1 < ref.table.columns.length := by decide)
    (post : List SessionRow → S → Prop) (m : Moment) (db : S) :
    (ofUserM (E := E) (eff := eff) ref user limit hget hset hvalid).wp post m db ↔
      post ((ref.getMap db).scanInOrder ((colUser hget hset hvalid).eq user).eval
        (OrderBy.pk (t := ref.codec)).before limit) db :=
  TableRef.wp_scanWhere _ _ _ _ _ _ _

/-- **A closed session is refused (`DbM`).** After `closeM ref id` commits, `acceptsM` and
`holderM` both return `none` for `id` at any timestamp `now_s` and leave `db'` untouched. -/
theorem closeM_refuses {S E : Type} [Tables S] (cfg : Config) (ref : TableRef S Int64 SessionRow)
    (id now_s : Int64) (m m' : Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : S}
    (hclose : (closeM (E := E) ref id).run m ids i db = .ok ((), db', i')) :
    (acceptsM (E := E) cfg ref id now_s).run m' ids' i₂ db' = .ok (none, db', i₂) ∧
    (holderM (E := E) (eff := .read) cfg ref id now_s).run m' ids' i₂ db' = .ok (none, db', i₂) := by
  unfold closeM at hclose
  change ((ref.delete id).bind fun _ => DbM.pure ()).run m ids i db = _ at hclose
  rw [DbM.run_bind] at hclose
  simp only [TableRef.delete, TableRef.deleteOp, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hclose
  obtain ⟨-, rfl, -⟩ := hclose
  constructor
  · unfold acceptsM
    rw [DbM.bind_eq, DbM.run_bind]
    simp [TableRef.get, TableRef.getOp, DbM.pure_eq, DbM.run, TableRef.get_set]
  · unfold holderM
    rw [DbM.bind_eq, DbM.run_bind]
    simp [TableRef.get, TableRef.getOp, DbM.pure_eq, DbM.run, TableRef.get_set]

end Sessions

end Lanes.Auth.Rows
