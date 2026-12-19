/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.DbMSound
public import Lanes.Web.Auth.Rows

/-!
What the `DbM` rows of `Lanes/Web/Auth/Rows.lean` keep:

- **Failed log-ins stay within their limit (`Failures.failed_bounded`).**
- **A locked account unlocks automatically after `lockout_s` (`Failures.auto_unlock_after_window`).**
- **A closed session is refused (`Sessions.close_refuses`).**
- **An OAuth state claimed once is refused on every subsequent claim (`OAuthStates.claim_once`).**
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
def Bounded {S : Type} [DbState S] (cfg : Config) (ref : TableRef S String AttemptsRow) (db : S) : Prop :=
  ∀ u r, (ref.getMap db).get u = some r → Auth.Attempts.Bounded cfg.limit.toInt.toNat r.attempts

theorem wpGen_readRow {S E : Type} [DbState S] {eff : Effect} (fresh : Int64 → S → Prop)
    (ref : TableRef S String AttemptsRow) (user : String)
    (postOk : AttemptsRow → S → Prop) (postErr : E → Prop) (m : Moment) (db : S) :
    (readRow (E := E) (eff := eff) ref user).wpGen fresh postOk postErr m db ↔
      postOk ((((ref.getMap db).get user).map fun r => { r with user }).getD (AttemptsRow.of user {})) db := by
  unfold readRow
  db_wp

theorem wpGen_locked {S E : Type} [DbState S] {eff : Effect} (fresh : Int64 → S → Prop)
    (cfg : Config) (ref : TableRef S String AttemptsRow) (user : String) (now_s : Int64)
    (postOk : Bool → S → Prop) (postErr : E → Prop) (m : Moment) (db : S) :
    (locked (E := E) (eff := eff) cfg ref user now_s).wpGen fresh postOk postErr m db ↔
      postOk (isLocked cfg ((((ref.getMap db).get user).map fun r => { r with user }).getD
        (AttemptsRow.of user {})) now_s) db := by
  unfold locked
  rw [DbM.bind_eq, DbM.wpGen_bind, wpGen_readRow]
  rfl

theorem wpGen_failed {S E : Type} [DbState S] (fresh : Int64 → S → Prop) (cfg : Config)
    (ref : TableRef S String AttemptsRow) (user : String) (now_s : Int64)
    (postOk : Attempts → S → Prop) (postErr : E → Prop) (m : Moment) (db : S) :
    (failed (E := E) cfg ref user now_s).wpGen fresh postOk postErr m db ↔
      let cur := (((ref.getMap db).get user).map fun r => { r with user }).getD (AttemptsRow.of user {})
      let next := failRow cfg user cur now_s
      if ref.clashes (ref.getMap db) next then postOk next.attempts db
      else postOk next.attempts (ref.setMap db ((ref.getMap db).upsert (ref.codec.keyOf next) next)) := by
  unfold failed
  rw [DbM.bind_eq, DbM.wpGen_bind, wpGen_readRow]
  db_wp

theorem wpGen_succeeded {S E : Type} [DbState S] (fresh : Int64 → S → Prop) (cfg : Config)
    (ref : TableRef S String AttemptsRow) (user : String) (now_s : Int64)
    (postOk : Unit → S → Prop) (postErr : E → Prop) (m : Moment) (db : S) :
    (succeeded (E := E) cfg ref user now_s).wpGen fresh postOk postErr m db ↔
      let cur := (((ref.getMap db).get user).map fun r => { r with user }).getD (AttemptsRow.of user {})
      let next := succeedRow cfg user cur now_s
      if cur != next then
        if ref.clashes (ref.getMap db) next then postOk () db
        else postOk () (ref.setMap db ((ref.getMap db).upsert (ref.codec.keyOf next) next))
      else postOk () db := by
  unfold succeeded
  rw [DbM.bind_eq, DbM.wpGen_bind, wpGen_readRow]
  dsimp only
  split <;> db_wp

theorem wpGen_unlock {S E : Type} [DbState S] (fresh : Int64 → S → Prop)
    (ref : TableRef S String AttemptsRow) (user : String)
    (postOk : Unit → S → Prop) (postErr : E → Prop) (m : Moment) (db : S) :
    (unlock (E := E) ref user).wpGen fresh postOk postErr m db ↔
      let next := AttemptsRow.of user Auth.Attempts.unlock
      if ref.clashes (ref.getMap db) next then postOk () db
      else postOk () (ref.setMap db ((ref.getMap db).upsert (ref.codec.keyOf next) next)) := by
  unfold unlock
  db_wp

theorem wpTotal_readRow {S E : Type} [DbState S] {eff : Effect} (ref : TableRef S String AttemptsRow)
    (user : String) (post : AttemptsRow → S → Prop) (m : Moment) (db : S) :
    (readRow (E := E) (eff := eff) ref user).wpTotal post m db ↔
      post ((((ref.getMap db).get user).map fun r => { r with user }).getD (AttemptsRow.of user {})) db :=
  wpGen_readRow _ ref user post _ m db

theorem wpTotal_locked {S E : Type} [DbState S] {eff : Effect} (cfg : Config)
    (ref : TableRef S String AttemptsRow) (user : String) (now_s : Int64)
    (post : Bool → S → Prop) (m : Moment) (db : S) :
    (locked (E := E) (eff := eff) cfg ref user now_s).wpTotal post m db ↔
      post (isLocked cfg ((((ref.getMap db).get user).map fun r => { r with user }).getD
        (AttemptsRow.of user {})) now_s) db :=
  wpGen_locked _ cfg ref user now_s post _ m db

theorem wpTotal_failed {S E : Type} [DbState S] (cfg : Config) (ref : TableRef S String AttemptsRow)
    (user : String) (now_s : Int64) (post : Attempts → S → Prop) (m : Moment) (db : S) :
    (failed (E := E) cfg ref user now_s).wpTotal post m db ↔
      let cur := (((ref.getMap db).get user).map fun r => { r with user }).getD (AttemptsRow.of user {})
      let next := failRow cfg user cur now_s
      if ref.clashes (ref.getMap db) next then post next.attempts db
      else post next.attempts (ref.setMap db ((ref.getMap db).upsert (ref.codec.keyOf next) next)) :=
  wpGen_failed _ cfg ref user now_s post _ m db

theorem wpTotal_succeeded {S E : Type} [DbState S] (cfg : Config) (ref : TableRef S String AttemptsRow)
    (user : String) (now_s : Int64) (post : Unit → S → Prop) (m : Moment) (db : S) :
    (succeeded (E := E) cfg ref user now_s).wpTotal post m db ↔
      let cur := (((ref.getMap db).get user).map fun r => { r with user }).getD (AttemptsRow.of user {})
      let next := succeedRow cfg user cur now_s
      if cur != next then
        if ref.clashes (ref.getMap db) next then post () db
        else post () (ref.setMap db ((ref.getMap db).upsert (ref.codec.keyOf next) next))
      else post () db :=
  wpGen_succeeded _ cfg ref user now_s post _ m db

theorem wpTotal_unlock {S E : Type} [DbState S] (ref : TableRef S String AttemptsRow) (user : String)
    (post : Unit → S → Prop) (m : Moment) (db : S) :
    (unlock (E := E) ref user).wpTotal post m db ↔
      let next := AttemptsRow.of user Auth.Attempts.unlock
      if ref.clashes (ref.getMap db) next then post () db
      else post () (ref.setMap db ((ref.getMap db).upsert (ref.codec.keyOf next) next)) :=
  wpGen_unlock _ ref user post _ m db

private theorem run_discard_upsert {S E α : Type} [DbState S] (ref : TableRef S String AttemptsRow) (r : AttemptsRow)
    (k : Unit → TxnM S E α) (m : Moment) (ids : Nat → Int64) (i : Nat) (db : S) :
    ((discard (ref.upsert r) : TxnM S E Unit) >>= k).run m ids i db =
      (k ()).run m ids i ((ref.upsertOp r).eval db).2 := by
  rw [DbM.bind_eq, DbM.run_bind]
  change (match ((ref.upsert r).bind fun _ => DbM.pure ()).run m ids i db with
    | Except.error e => Except.error e
    | Except.ok (a, db', i') => (k a).run m ids i' db') = _
  rw [DbM.run_bind]
  rfl

theorem failed_bounded {S E : Type} [DbState S] (cfg : Config) (ref : TableRef S String AttemptsRow)
    (hkey : ∀ r : AttemptsRow, ref.codec.keyOf r = r.user)
    (user : String) (now_s : Int64)
    (m : Moment) (ids : Nat → Int64) (i : Nat) {db db' : S} {a : Attempts} {i' : Nat}
    (hB : Bounded cfg ref db)
    (hrun : (failed (E := E) cfg ref user now_s).run m ids i db = .ok (a, db', i')) :
    Bounded cfg ref db' := by
  unfold failed readRow at hrun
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

theorem wpGen_create {S E : Type} [DbState S] (fresh : Int64 → S → Prop)
    (ref : TableRef S Int64 SessionRow) (id : Int64) (user : String) (now_s : Int64)
    (postOk : Bool → S → Prop) (postErr : E → Prop) (m : Moment) (db : S) :
    (create (E := E) ref id user now_s).wpGen fresh postOk postErr m db ↔
      let row : SessionRow := { id, user, started_s := now_s, used_s := now_s }
      if ref.clashes (ref.getMap db) row then postOk false db
      else postOk ((ref.getMap db).insert (ref.codec.keyOf row) row).1
        (ref.setMap db ((ref.getMap db).insert (ref.codec.keyOf row) row).2) :=
  TableRef.wpGen_insert _ _ _ _ _ _ _

theorem wpGen_createFresh {S E : Type} [DbState S] (fresh : Int64 → S → Prop)
    (ref : TableRef S Int64 SessionRow) (user : String) (now_s : Int64)
    (postOk : Option Int64 → S → Prop) (postErr : E → Prop) (m : Moment) (db : S) :
    (createFresh (E := E) ref user now_s).wpGen fresh postOk postErr m db ↔
      ∀ id : Int64, fresh id db →
        let row : SessionRow := { id, user, started_s := now_s, used_s := now_s }
        if ref.clashes (ref.getMap db) row then postOk none db
        else
          let ins := (ref.getMap db).insert (ref.codec.keyOf row) row
          postOk (if ins.1 then some id else none) (ref.setMap db ins.2) :=
  TableRef.wpGen_insertFresh _ _ _ _ _ _ _

theorem wpGen_close {S E : Type} [DbState S] (fresh : Int64 → S → Prop)
    (ref : TableRef S Int64 SessionRow) (id : Int64)
    (postOk : Unit → S → Prop) (postErr : E → Prop) (m : Moment) (db : S) :
    (close (E := E) ref id).wpGen fresh postOk postErr m db ↔
      postOk () (ref.setMap db ((ref.getMap db).deleteReturning id).2) := by
  unfold close
  db_wp

/-- Composable weakest precondition for `Sessions.accepts`: every path either leaves `db`
unchanged, updates only the session table via `ref.setMap`, or closes the expired session via
`ref.setMap`. -/
theorem wpGen_accepts {S E : Type} [DbState S] (fresh : Int64 → S → Prop)
    (cfg : Config) (ref : TableRef S Int64 SessionRow)
    (id now_s : Int64) (postOk : Option String → S → Prop) (postErr : E → Prop) (m : Moment) (db : S)
    (hnone : (ref.getMap db).get id = none → postOk none db)
    (hlive : ∀ r, (ref.getMap db).get id = some r →
      SessionRow.live cfg r (max now_s r.used_s) = true →
      postOk (some r.user) db ∧
      (let r' := { r with used_s := max now_s r.used_s }
       ref.clashes (ref.getMap db) r' = false →
       postOk (some r.user) (ref.setMap db ((ref.getMap db).update (ref.codec.keyOf r') (fun _ => r')).2)))
    (hexpired : ∀ r, (ref.getMap db).get id = some r →
      SessionRow.live cfg r (max now_s r.used_s) = false →
      postOk none (ref.setMap db ((ref.getMap db).deleteReturning id).2)) :
    (accepts (E := E) cfg ref id now_s).wpGen fresh postOk postErr m db := by
  unfold accepts
  rw [DbM.bind_eq, DbM.wpGen_bind, TableRef.wpGen_get]
  cases hget : (ref.getMap db).get id with
  | none => exact hnone hget
  | some r =>
    dsimp only
    cases hlv : SessionRow.live cfg r (max now_s r.used_s) with
    | true =>
      simp only [↓reduceIte]
      split
      · rw [DbM.bind_eq, DbM.wpGen_bind, DbM.wpGen_discard, TableRef.wpGen_replace]
        split
        · exact (hlive r hget hlv).1
        · next hcl =>
          exact (hlive r hget hlv).2 (Bool.eq_false_iff.mpr hcl)
      · exact (hlive r hget hlv).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, DbM.bind_eq, DbM.wpGen_bind, wpGen_close,
        DbM.pure_eq, DbM.wpGen_pure]
      exact hexpired r hget hlv

theorem wp_close {S E : Type} [DbState S] (ref : TableRef S Int64 SessionRow) (id : Int64)
    (post : Unit → S → Prop) (m : Moment) (db : S) :
    (close (E := E) ref id).wp post m db ↔
      post () (ref.setMap db ((ref.getMap db).deleteReturning id).2) :=
  wpGen_close _ ref id post _ m db

theorem wp_accepts {S E : Type} [DbState S] (cfg : Config) (ref : TableRef S Int64 SessionRow)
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
    (accepts (E := E) cfg ref id now_s).wp post m db :=
  wpGen_accepts _ cfg ref id now_s post _ m db hnone hlive hexpired

theorem wpTotal_create {S E : Type} [DbState S] (ref : TableRef S Int64 SessionRow)
    (id : Int64) (user : String) (now_s : Int64)
    (post : Bool → S → Prop) (m : Moment) (db : S) :
    (create (E := E) ref id user now_s).wpTotal post m db ↔
      let row : SessionRow := { id, user, started_s := now_s, used_s := now_s }
      if ref.clashes (ref.getMap db) row then post false db
      else post ((ref.getMap db).insert (ref.codec.keyOf row) row).1
        (ref.setMap db ((ref.getMap db).insert (ref.codec.keyOf row) row).2) :=
  wpGen_create _ ref id user now_s post _ m db

theorem wpTotalFresh_createFresh {S E : Type} [DbState S] (ref : TableRef S Int64 SessionRow)
    (user : String) (now_s : Int64) (fresh : Int64 → S → Prop)
    (post : Option Int64 → S → Prop) (m : Moment) (db : S) :
    (createFresh (E := E) ref user now_s).wpTotalFresh fresh post m db ↔
      ∀ id : Int64, fresh id db →
        let row : SessionRow := { id, user, started_s := now_s, used_s := now_s }
        if ref.clashes (ref.getMap db) row then post none db
        else
          let ins := (ref.getMap db).insert (ref.codec.keyOf row) row
          post (if ins.1 then some id else none) (ref.setMap db ins.2) :=
  wpGen_createFresh fresh ref user now_s post _ m db

theorem wpTotal_close {S E : Type} [DbState S] (ref : TableRef S Int64 SessionRow) (id : Int64)
    (post : Unit → S → Prop) (m : Moment) (db : S) :
    (close (E := E) ref id).wpTotal post m db ↔
      post () (ref.setMap db ((ref.getMap db).deleteReturning id).2) :=
  wpGen_close _ ref id post _ m db

theorem wpTotal_accepts {S E : Type} [DbState S] (cfg : Config) (ref : TableRef S Int64 SessionRow)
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
    (accepts (E := E) cfg ref id now_s).wpTotal post m db :=
  wpGen_accepts _ cfg ref id now_s post _ m db hnone hlive hexpired

theorem wp_holder {S E : Type} [DbState S] {eff : Effect} (cfg : Config)
    (ref : TableRef S Int64 SessionRow) (id now_s : Int64)
    (post : Option String → S → Prop) (m : Moment) (db : S) :
    (holder (E := E) (eff := eff) cfg ref id now_s).wp post m db ↔
      match (ref.getMap db).get id with
      | some r => post (if SessionRow.live cfg r (max now_s r.used_s) then some r.user else none) db
      | none => post none db := by
  unfold holder
  db_wp
  cases (ref.getMap db).get id <;> rfl

/-- Whether a session is held reads its row alone: two databases with the same row for `id` answer
`holder` alike. -/
theorem holder_runQuery_congr {S E : Type} [DbState S] (cfg : Config)
    (ref : TableRef S Int64 SessionRow) (id now_s : Int64) (m : Moment) {db₁ db₂ : S}
    (h : (ref.getMap db₁).get id = (ref.getMap db₂).get id) :
    (holder (eff := .read) (E := E) cfg ref id now_s).runQuery m db₁ =
      (holder (eff := .read) (E := E) cfg ref id now_s).runQuery m db₂ :=
  DbM.bind_runQuery_congr (TableRef.get_congr ref id m h) fun r _ => by cases r <;> rfl

/-- Whom a session's row holds: its user while the row is live at the later of `now_s` and its
last use, and no one when there is no row or it is not live. -/
theorem holder_runQuery {S E : Type} [DbState S] (cfg : Config)
    (ref : TableRef S Int64 SessionRow) (id now_s : Int64) (m : Moment) (db : S) :
    (holder (eff := .read) (E := E) cfg ref id now_s).runQuery m db =
      .ok (((ref.getMap db).get id).bind fun r =>
        if SessionRow.live cfg r (max now_s r.used_s) then some r.user else none) := by
  unfold holder
  rw [DbM.runQuery_bind, TableRef.get_runQuery]
  cases (ref.getMap db).get id <;> rfl

theorem wp_ofUser {S E : Type} [DbState S] {eff : Effect} (ref : TableRef S Int64 SessionRow)
    (user : String) (limit : Nat)
    (hget : ∀ s, (ref.codec.toRow s).getD 1 .null = .text s.user := by intro s; rfl)
    (hset : ∀ s u, (ref.codec.toRow s).set 1 (.text u) =
      ref.codec.toRow { s with user := u } := by intro s u; rfl)
    (hvalid : 1 < ref.table.columns.length := by decide)
    (post : List SessionRow → S → Prop) (m : Moment) (db : S) :
    (ofUser (E := E) (eff := eff) ref user limit hget hset hvalid).wp post m db ↔
      post ((ref.getMap db).scanInOrder ((colUser hget hset hvalid).eq user).eval
        (OrderBy.pk (t := ref.codec)).before limit) db :=
  TableRef.wp_scanWhere _ _ _ _ _ _ _

-- `ofUser` is the scan it names: `db_wp` reads it through the scan's lemmas.
attribute [db_wp_simps] ofUser

/-- **A closed session is refused (`DbM`).** After `close ref id` commits, `accepts` and
`holder` both return `none` for `id` at any timestamp `now_s` and leave `db'` untouched. -/
theorem close_refuses {S E : Type} [DbState S] (cfg : Config) (ref : TableRef S Int64 SessionRow)
    (id now_s : Int64) (m m' : Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : S}
    (hclose : (close (E := E) ref id).run m ids i db = .ok ((), db', i')) :
    (accepts (E := E) cfg ref id now_s).run m' ids' i₂ db' = .ok (none, db', i₂) ∧
    (holder (E := E) (eff := .read) cfg ref id now_s).run m' ids' i₂ db' = .ok (none, db', i₂) := by
  unfold close at hclose
  change (((fun _ => ()) <$> ref.delete id)).run m ids i db = _ at hclose
  rw [DbM.run_map] at hclose
  simp only [TableRef.delete, TableRef.deleteOp, DbM.run, Except.map, Except.ok.injEq,
    Prod.mk.injEq] at hclose
  obtain ⟨-, rfl, -⟩ := hclose
  constructor
  · unfold accepts
    rw [DbM.bind_eq, DbM.run_bind]
    simp [TableRef.get, TableRef.getOp, DbM.pure_eq, DbM.run, TableRef.get_set]
  · unfold holder
    rw [DbM.bind_eq, DbM.run_bind]
    simp [TableRef.get, TableRef.getOp, DbM.pure_eq, DbM.run, TableRef.get_set]

/-- The prune's weakest precondition, by a session's `started_s`: what it deletes is the sessions
begun before `cutoff_s`. -/
theorem wpGen_pruneBefore {S E : Type} [DbState S] (fresh : Int64 → S → Prop)
    (ref : TableRef S Int64 SessionRow) (cutoff_s : Int64)
    (hget : ∀ s, (ref.codec.toRow s).getD 2 .null = .int s.started_s := by intro s; rfl)
    (hset : ∀ s v, (ref.codec.toRow s).set 2 (.int v) =
      ref.codec.toRow { s with started_s := v } := by intro s v; rfl)
    (hvalid : 2 < ref.table.columns.length := by decide)
    (postOk : Nat → S → Prop) (postErr : E → Prop) (m : Moment) (db : S) :
    (pruneBefore (E := E) ref cutoff_s hget hset hvalid).wpGen fresh postOk postErr m db ↔
      postOk ((ref.getMap db).deleteWhere (fun r => decide (r.started_s < cutoff_s))).1.length
        (ref.setMap db
          ((ref.getMap db).deleteWhere (fun r => decide (r.started_s < cutoff_s))).2) :=
  TableRef.wpGen_deleteWhereCount _ _ _ _ _ _ _

theorem wpTotal_pruneBefore {S E : Type} [DbState S] (ref : TableRef S Int64 SessionRow)
    (cutoff_s : Int64)
    (hget : ∀ s, (ref.codec.toRow s).getD 2 .null = .int s.started_s := by intro s; rfl)
    (hset : ∀ s v, (ref.codec.toRow s).set 2 (.int v) =
      ref.codec.toRow { s with started_s := v } := by intro s v; rfl)
    (hvalid : 2 < ref.table.columns.length := by decide)
    (post : Nat → S → Prop) (m : Moment) (db : S) :
    (pruneBefore (E := E) ref cutoff_s hget hset hvalid).wpTotal post m db ↔
      post ((ref.getMap db).deleteWhere (fun r => decide (r.started_s < cutoff_s))).1.length
        (ref.setMap db
          ((ref.getMap db).deleteWhere (fun r => decide (r.started_s < cutoff_s))).2) :=
  wpGen_pruneBefore _ ref cutoff_s hget hset hvalid post _ m db

/-- A session begun `cfg.absolute_s` or more before `now_s` lets no one in at `now_s`. -/
theorem SessionRow.live_eq_false_of_ended (cfg : Config) (r : SessionRow) {now_s : Int64}
    (h : r.started_s.toInt + cfg.absolute_s ≤ now_s.toInt) : SessionRow.live cfg r now_s = false := by
  simp only [SessionRow.live, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  right
  omega

/-- **The prune takes only sessions that have ended.** With `cutoff_s` at least `cfg.absolute_s`
before `now_s`, every session begun before `cutoff_s`, which `pruneBefore` deletes, lets no one in
at `now_s`, nor after it. -/
theorem pruneBefore_takes_ended (cfg : Config) {cutoff_s now_s : Int64}
    (hcut : cutoff_s.toInt + cfg.absolute_s ≤ now_s.toInt) {r : SessionRow}
    (hpruned : r.started_s < cutoff_s) : SessionRow.live cfg r now_s = false := by
  have h := Int64.lt_iff_toInt_lt.mp hpruned
  exact SessionRow.live_eq_false_of_ended cfg r (by omega)

/-- **Sessions begun at or after the cutoff survive pruning (`DbM`).** -/
theorem pruneBefore_preserves_started {S E : Type} [DbState S]
    (ref : TableRef S Int64 SessionRow) (cutoff_s : Int64)
    (hget : ∀ s, (ref.codec.toRow s).getD 2 .null = .int s.started_s := by intro s; rfl)
    (hset : ∀ s v, (ref.codec.toRow s).set 2 (.int v) =
      ref.codec.toRow { s with started_s := v } := by intro s v; rfl)
    (hvalid : 2 < ref.table.columns.length := by decide)
    (m : Moment) (ids : Nat → Int64) (i : Nat) {db db' : S} {n : Nat} {i' : Nat}
    {id : Int64} {row : SessionRow}
    (hrow : (ref.getMap db).get id = some row)
    (hkept : cutoff_s ≤ row.started_s)
    (hrun : (pruneBefore (E := E) ref cutoff_s hget hset hvalid).run m ids i db =
      .ok (n, db', i')) :
    (ref.getMap db').get id = some row := by
  simp only [pruneBefore, TableRef.deleteWhereCount, TableRef.deleteWhereCountOp,
    DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl, -⟩ := hrun
  rw [TableRef.get_set, TableMap.get_deleteWhere_snd, hrow]
  have hnotlt : ¬ (row.started_s < cutoff_s) := Int64.not_lt.mpr hkept
  simp [Column.lt, colStarted, Column.of, hnotlt]

/-- `Sessions.pruneBefore` writes only through `ref`, so it leaves every disjoint table unchanged
(`DbM.wp_preserves_disjoint_one`). -/
theorem pruneBefore_writesOnly {S E : Type} [DbState S] (ref : TableRef S Int64 SessionRow)
    (cutoff_s : Int64)
    (hget : ∀ s, (ref.codec.toRow s).getD 2 .null = .int s.started_s := by intro s; rfl)
    (hset : ∀ s v, (ref.codec.toRow s).set 2 (.int v) =
      ref.codec.toRow { s with started_s := v } := by intro s v; rfl)
    (hvalid : 2 < ref.table.columns.length := by decide) :
    (pruneBefore (E := E) ref cutoff_s hget hset hvalid).WritesOnly [⟨ref⟩] :=
  TableRef.writesOnly_deleteWhereCount ref _

/-- **The session prune keeps `Config.absolute_s`**, as built: the pruner's cutoff is that before
now, so each session it takes has ended under that `Config` (`pruneTask_takes_ended`). -/
@[simp] theorem pruneTask_retention {S E : Type} [DbState S] (cfg : Config)
    (ref : TableRef S Int64 SessionRow) (name : String) (interval_ms : Nat) (hget hset hvalid) :
    (pruneTask (E := E) cfg ref name interval_ms hget hset hvalid).retention_ms =
      cfg.absolute_s * 1000 := rfl

/-- **The session pruner takes only ended sessions**: at the cutoff its task gives for a clock
reading `now_ms` (`PruneTask.cutoff?`), each session it deletes lets no one in at any time from
`now_ms / 1000` on. -/
theorem pruneTask_takes_ended {S E : Type} [DbState S] (cfg : Config)
    (ref : TableRef S Int64 SessionRow) (name : String) (interval_ms : Nat) (hget hset hvalid)
    {now_ms : Nat} {c : Int64}
    (hc : (pruneTask (E := E) cfg ref name interval_ms hget hset hvalid).cutoff? now_ms = some c)
    {r : SessionRow} (hr : r.started_s < c / 1000) {now_s : Int64}
    (hnow : ((now_ms / 1000 : Nat) : Int) ≤ now_s.toInt) : SessionRow.live cfg r now_s = false := by
  obtain ⟨hpos, heq⟩ := PruneTask.cutoff?_eq_some hc
  rw [pruneTask_retention] at heq
  apply pruneBefore_takes_ended cfg (cutoff_s := c / 1000) _ hr
  have h1000 : (1000 : Int64).toInt = 1000 := by decide
  rw [Int64.toInt_div_of_ne_right _ _ (by decide), h1000, Int.tdiv_eq_ediv_of_nonneg hpos]
  omega

end Sessions

namespace OAuthStates

theorem wpGen_claim {S E : Type} [DbState S] (fresh : Int64 → S → Prop)
    (ref : TableRef S String OAuthStateRow) (state : String) (expires_ms : Int64)
    (postOk : Bool → S → Prop) (postErr : E → Prop) (m : Moment) (db : S) :
    (claim (E := E) ref state expires_ms).wpGen fresh postOk postErr m db ↔
      let row : OAuthStateRow := { state, expires_ms }
      if ref.clashes (ref.getMap db) row then postOk false db
      else postOk ((ref.getMap db).insert (ref.codec.keyOf row) row).1
        (ref.setMap db ((ref.getMap db).insert (ref.codec.keyOf row) row).2) :=
  TableRef.wpGen_insert _ _ _ _ _ _ _

theorem wpGen_pruneBefore {S E : Type} [DbState S] (fresh : Int64 → S → Prop)
    (ref : TableRef S String OAuthStateRow) (cutoff_ms : Int64)
    (hget : ∀ r, (ref.codec.toRow r).getD 1 .null = .int r.expires_ms := by intro r; rfl)
    (hset : ∀ r ms, (ref.codec.toRow r).set 1 (.int ms) =
      ref.codec.toRow { r with expires_ms := ms } := by intro r ms; rfl)
    (hvalid : 1 < ref.table.columns.length := by decide)
    (postOk : Nat → S → Prop) (postErr : E → Prop) (m : Moment) (db : S) :
    (pruneBefore (E := E) ref cutoff_ms hget hset hvalid).wpGen fresh postOk postErr m db ↔
      postOk ((ref.getMap db).deleteWhere ((colExpires hget hset hvalid).lt cutoff_ms).eval).1.length
        (ref.setMap db
          ((ref.getMap db).deleteWhere ((colExpires hget hset hvalid).lt cutoff_ms).eval).2) :=
  TableRef.wpGen_deleteWhereCount _ _ _ _ _ _ _

theorem wpTotal_pruneBefore {S E : Type} [DbState S] (ref : TableRef S String OAuthStateRow)
    (cutoff_ms : Int64)
    (hget : ∀ r, (ref.codec.toRow r).getD 1 .null = .int r.expires_ms := by intro r; rfl)
    (hset : ∀ r ms, (ref.codec.toRow r).set 1 (.int ms) =
      ref.codec.toRow { r with expires_ms := ms } := by intro r ms; rfl)
    (hvalid : 1 < ref.table.columns.length := by decide)
    (post : Nat → S → Prop) (m : Moment) (db : S) :
    (pruneBefore (E := E) ref cutoff_ms hget hset hvalid).wpTotal post m db ↔
      post ((ref.getMap db).deleteWhere ((colExpires hget hset hvalid).lt cutoff_ms).eval).1.length
        (ref.setMap db
          ((ref.getMap db).deleteWhere ((colExpires hget hset hvalid).lt cutoff_ms).eval).2) :=
  wpGen_pruneBefore _ ref cutoff_ms hget hset hvalid post _ m db

/-- A row of failed log-ins is stored under its user. -/
@[simp, db_wp_simps] theorem Failures.keyOf_tableCodec (cfg : Failures.Config) (r : AttemptsRow) :
    (Failures.tableCodec cfg).keyOf r = r.user := rfl

/-- The row after a failed log-in is the user's. -/
@[simp, db_wp_simps] theorem Failures.failRow_user (cfg : Failures.Config) (user : String)
    (r : AttemptsRow) (now_s : Int64) : (Failures.failRow cfg user r now_s).user = user := rfl

/-- The row after a log-in is the user's. -/
@[simp, db_wp_simps] theorem Failures.succeedRow_user (cfg : Failures.Config) (user : String)
    (r : AttemptsRow) (now_s : Int64) : (Failures.succeedRow cfg user r now_s).user = user := by
  unfold Failures.succeedRow; split <;> rfl

/-- A session row is stored under its id. -/
@[simp, db_wp_simps] theorem Sessions.keyOf_tableCodec (cfg : Sessions.Config) (r : SessionRow) :
    (Sessions.tableCodec cfg).keyOf r = r.id := rfl

/-- An OAuth state row is stored under its state. -/
@[simp, db_wp_simps] theorem OAuthStates.keyOf_tableCodec (cfg : OAuthStates.Config)
    (r : OAuthStateRow) : (OAuthStates.tableCodec cfg).keyOf r = r.state := rfl

attribute [db_wp_simps]
  Failures.wpGen_readRow Failures.wpGen_locked Failures.wpGen_failed Failures.wpGen_succeeded
  Failures.wpGen_unlock
  Sessions.wpGen_create Sessions.wpGen_createFresh Sessions.wpGen_close
  Sessions.wp_holder Sessions.wp_ofUser Sessions.wpGen_pruneBefore
  OAuthStates.wpGen_claim OAuthStates.wpGen_pruneBefore

/-- Any `claim` for a `state` already present in `ref.getMap db` returns `false` and leaves `db`
unchanged. -/
theorem claim_refuses_of_contains {S E : Type} [DbState S]
    (ref : TableRef S String OAuthStateRow)
    (hkey : ∀ r : OAuthStateRow, ref.codec.keyOf r = r.state := by intro r; rfl)
    (state : String) (expires_ms : Int64)
    (m : Moment) (ids : Nat → Int64) (i : Nat) {db : S}
    (hhas : (ref.getMap db).contains state = true) :
    (claim (E := E) ref state expires_ms).run m ids i db = .ok (false, db, i) := by
  simp only [claim, TableRef.insert, TableRef.insertOp, DbM.run]
  split
  · simp
  · rw [hkey]
    simp [TableMap.insert, hhas, TableRef.set_get]

/-- **Durable OAuth state replay protection (`DbM`).** When `claim ref state expires_ms` commits
with `true`, `state` was previously unclaimed (`contains state = false`), is now recorded in `db'`
(`get state = some { state, expires_ms }`), and any subsequent `claim` for `state` returns `false`
without mutating `db'`. -/
theorem claim_once {S E : Type} [DbState S] (ref : TableRef S String OAuthStateRow)
    (hkey : ∀ r : OAuthStateRow, ref.codec.keyOf r = r.state := by intro r; rfl)
    (state : String) (expires_ms expires_ms' : Int64)
    (m m' : Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : S}
    (hclaim : (claim (E := E) ref state expires_ms).run m ids i db = .ok (true, db', i')) :
    (ref.getMap db).contains state = false ∧
    (ref.getMap db').get state = some { state, expires_ms } ∧
    (claim (E := E) ref state expires_ms').run m' ids' i₂ db' = .ok (false, db', i₂) := by
  simp only [claim, TableRef.insert, TableRef.insertOp, DbM.run] at hclaim
  split at hclaim
  · simp at hclaim
  · rw [hkey] at hclaim
    cases hc : (ref.getMap db).contains state with
    | true => simp [TableMap.insert, hc] at hclaim
    | false =>
      simp only [TableMap.insert, hc, Bool.false_eq_true, ↓reduceIte,
        Except.ok.injEq, Prod.mk.injEq] at hclaim
      obtain ⟨-, rfl, -⟩ := hclaim
      have hget' :
          (ref.getMap (ref.setMap db ((ref.getMap db).upsert state { state, expires_ms }))).get state =
            some { state, expires_ms } := by
        simp [TableRef.get_set, TableMap.get_upsert]
      have hhas' :
          (ref.getMap (ref.setMap db ((ref.getMap db).upsert state { state, expires_ms }))).contains state =
            true := by
        rw [TableMap.contains_eq_isSome, hget']
        rfl
      exact ⟨rfl, hget',
        claim_refuses_of_contains ref hkey state expires_ms' m' ids' i₂ hhas'⟩

/-- **Unexpired OAuth states survive pruning (`DbM`).** `pruneBefore ref cutoff_ms` preserves
every claimed state whose `expires_ms ≥ cutoff_ms`. -/
theorem pruneBefore_preserves_unexpired {S E : Type} [DbState S]
    (ref : TableRef S String OAuthStateRow) (cutoff_ms : Int64)
    (hget : ∀ r, (ref.codec.toRow r).getD 1 .null = .int r.expires_ms := by intro r; rfl)
    (hset : ∀ r ms, (ref.codec.toRow r).set 1 (.int ms) =
      ref.codec.toRow { r with expires_ms := ms } := by intro r ms; rfl)
    (hvalid : 1 < ref.table.columns.length := by decide)
    (m : Moment) (ids : Nat → Int64) (i : Nat) {db db' : S} {n : Nat} {i' : Nat}
    {state : String} {row : OAuthStateRow}
    (hrow : (ref.getMap db).get state = some row)
    (hfresh : cutoff_ms ≤ row.expires_ms)
    (hrun : (pruneBefore (E := E) ref cutoff_ms hget hset hvalid).run m ids i db =
      .ok (n, db', i')) :
    (ref.getMap db').get state = some row := by
  simp only [pruneBefore, TableRef.deleteWhereCount, TableRef.deleteWhereCountOp,
    DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl, -⟩ := hrun
  rw [TableRef.get_set, TableMap.get_deleteWhere_snd, hrow]
  have hnotlt : ¬ (row.expires_ms < cutoff_ms) := Int64.not_lt.mpr hfresh
  simp [Column.lt, colExpires, Column.of, hnotlt]

/-- `OAuthStates.claim` writes only through `ref`, so it leaves every disjoint table unchanged
(`DbM.wp_preserves_disjoint_one`). -/
theorem claim_writesOnly {S E : Type} [DbState S] (ref : TableRef S String OAuthStateRow)
    (state : String) (expires_ms : Int64) :
    (claim (E := E) ref state expires_ms).WritesOnly [⟨ref⟩] :=
  TableRef.writesOnly_insert ref { state, expires_ms }

/-- `OAuthStates.pruneBefore` writes only through `ref`, so it leaves every disjoint table unchanged
(`DbM.wp_preserves_disjoint_one`). -/
theorem pruneBefore_writesOnly {S E : Type} [DbState S] (ref : TableRef S String OAuthStateRow)
    (cutoff_ms : Int64)
    (hget : ∀ r, (ref.codec.toRow r).getD 1 .null = .int r.expires_ms := by intro r; rfl)
    (hset : ∀ r ms, (ref.codec.toRow r).set 1 (.int ms) =
      ref.codec.toRow { r with expires_ms := ms } := by intro r ms; rfl)
    (hvalid : 1 < ref.table.columns.length := by decide) :
    (pruneBefore (E := E) ref cutoff_ms hget hset hvalid).WritesOnly [⟨ref⟩] :=
  TableRef.writesOnly_deleteWhereCount ref _

end OAuthStates

namespace SingleUseTokens

/-- A single-use token row is stored under its `tokenHash`. -/
@[simp, db_wp_simps] theorem keyOf_tableCodec (cfg : Config) (r : SingleUseTokenRow) :
    (tableCodec cfg).keyOf r = r.tokenHash := rfl

theorem wpGen_issue {S E : Type} [DbState S] (fresh : Int64 → S → Prop)
    (ref : TableRef S String SingleUseTokenRow)
    (tokenHash purpose subject : String) (expiresAt_s : Int64) (payload : Option String := none)
    (postOk : Bool → S → Prop) (postErr : E → Prop) (m : Moment) (db : S) :
    (issue (E := E) ref tokenHash purpose subject expiresAt_s payload).wpGen fresh postOk postErr m db ↔
      let row : SingleUseTokenRow := { tokenHash, purpose, subject, payload, expiresAt_s }
      if ref.clashes (ref.getMap db) row then postOk false db
      else postOk ((ref.getMap db).insert (ref.codec.keyOf row) row).1
        (ref.setMap db ((ref.getMap db).insert (ref.codec.keyOf row) row).2) :=
  TableRef.wpGen_insert _ _ _ _ _ _ _

theorem wpGen_claim {S E : Type} [DbState S] (fresh : Int64 → S → Prop)
    (ref : TableRef S String SingleUseTokenRow)
    (tokenHash purpose : String) (now_s : Int64)
    (postOk : Option SingleUseTokenRow → S → Prop) (postErr : E → Prop) (m : Moment) (db : S) :
    (claim (E := E) ref tokenHash purpose now_s).wpGen fresh postOk postErr m db ↔
      match (ref.getMap db).get tokenHash with
      | none => postOk none db
      | some r =>
        if r.purpose != purpose then postOk none db
        else if now_s < r.expiresAt_s then
          postOk (some r) (ref.setMap db ((ref.getMap db).deleteReturning tokenHash).2)
        else
          postOk none (ref.setMap db ((ref.getMap db).deleteReturning tokenHash).2) := by
  unfold claim
  rw [DbM.bind_eq, DbM.wpGen_bind, TableRef.wpGen_get]
  cases (ref.getMap db).get tokenHash with
  | none => rfl
  | some r =>
    dsimp only
    split
    · rfl
    · split <;> db_wp

theorem wpGen_pruneBefore {S E : Type} [DbState S] (fresh : Int64 → S → Prop)
    (ref : TableRef S String SingleUseTokenRow) (cutoff_s : Int64)
    (hget : ∀ r, (ref.codec.toRow r).getD 4 .null = .int r.expiresAt_s := by intro r; rfl)
    (hset : ∀ r s, (ref.codec.toRow r).set 4 (.int s) =
      ref.codec.toRow { r with expiresAt_s := s } := by intro r s; rfl)
    (hvalid : 4 < ref.table.columns.length := by decide)
    (postOk : Nat → S → Prop) (postErr : E → Prop) (m : Moment) (db : S) :
    (pruneBefore (E := E) ref cutoff_s hget hset hvalid).wpGen fresh postOk postErr m db ↔
      postOk ((ref.getMap db).deleteWhere ((colExpires hget hset hvalid).lt cutoff_s).eval).1.length
        (ref.setMap db
          ((ref.getMap db).deleteWhere ((colExpires hget hset hvalid).lt cutoff_s).eval).2) :=
  TableRef.wpGen_deleteWhereCount _ _ _ _ _ _ _

attribute [db_wp_simps]
  wpGen_issue wpGen_claim wpGen_pruneBefore

/-- **Atomic single-use claim (`DbM`).** When `claim ref tokenHash purpose now_s` commits with
`some r`, the row was present with matching `purpose` and `now_s < r.expiresAt_s`, the row is
deleted in `db'`, and any subsequent `claim` for `tokenHash` (for any purpose and at any time)
returns `none` without mutating `db'`. -/
theorem claim_once {S E : Type} [DbState S] (ref : TableRef S String SingleUseTokenRow)
    (tokenHash purpose purpose' : String) (now_s now_s' : Int64)
    (m m' : Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : S} {r : SingleUseTokenRow}
    (hclaim : (claim (E := E) ref tokenHash purpose now_s).run m ids i db = .ok (some r, db', i')) :
    (ref.getMap db).get tokenHash = some r ∧
    r.purpose = purpose ∧
    now_s < r.expiresAt_s ∧
    (ref.getMap db').get tokenHash = none ∧
    (claim (E := E) ref tokenHash purpose' now_s').run m' ids' i₂ db' = .ok (none, db', i₂) := by
  unfold claim at hclaim
  rw [DbM.bind_eq, DbM.run_bind] at hclaim
  simp only [TableRef.get, TableRef.getOp, DbM.run] at hclaim
  cases hget : (ref.getMap db).get tokenHash with
  | none =>
    simp [hget, DbM.pure_eq, DbM.run] at hclaim
  | some row =>
    simp only [hget] at hclaim
    by_cases hpurp : row.purpose = purpose
    · simp only [hpurp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hclaim
      by_cases hlt : now_s < row.expiresAt_s
      · simp only [hlt, ↓reduceIte] at hclaim
        change ((((fun _ => ()) <$> ref.delete tokenHash)).bind
          fun _ => DbM.pure (some row)).run m ids i db = _ at hclaim
        rw [DbM.run_bind, DbM.run_map] at hclaim
        simp only [TableRef.delete, TableRef.deleteOp, DbM.run, Except.map, Except.ok.injEq,
          Prod.mk.injEq, Option.some.injEq] at hclaim
        obtain ⟨rfl, rfl, -⟩ := hclaim
        have hgone :
            (ref.getMap (ref.setMap db ((ref.getMap db).deleteReturning tokenHash).2)).get tokenHash =
              none := by
          simp [TableRef.get_set]
        refine ⟨rfl, hpurp, hlt, hgone, ?_⟩
        unfold claim
        rw [DbM.bind_eq, DbM.run_bind]
        simp [TableRef.get, TableRef.getOp, TableRef.get_set, DbM.pure_eq, DbM.run]
      · simp only [hlt, ↓reduceIte] at hclaim
        change ((((fun _ => ()) <$> ref.delete tokenHash)).bind
          fun _ => DbM.pure none).run m ids i db = _ at hclaim
        rw [DbM.run_bind, DbM.run_map] at hclaim
        simp [TableRef.delete, TableRef.deleteOp, DbM.run, Except.map] at hclaim
    · simp [bne_iff_ne, hpurp, DbM.pure_eq, DbM.run] at hclaim

/-- **Expired single-use tokens cannot be claimed (`DbM`).** When `tokenHash` is stored with
`r.expiresAt_s ≤ now_s`, `claim` commits with `none`. -/
theorem claim_expired {S E : Type} [DbState S] (ref : TableRef S String SingleUseTokenRow)
    (tokenHash purpose : String) (now_s : Int64)
    (m : Moment) (ids : Nat → Int64) (i : Nat) {db : S} {r : SingleUseTokenRow}
    (hrow : (ref.getMap db).get tokenHash = some r)
    (hexp : r.expiresAt_s ≤ now_s) :
    ∃ db', (claim (E := E) ref tokenHash purpose now_s).run m ids i db = .ok (none, db', i) := by
  unfold claim
  rw [DbM.bind_eq, DbM.run_bind]
  simp only [TableRef.get, TableRef.getOp, DbM.run, hrow]
  have hnotlt : ¬ (now_s < r.expiresAt_s) := Int64.not_lt.mpr hexp
  by_cases hpurp : (r.purpose != purpose) = true
  · refine ⟨db, ?_⟩
    simp [hpurp, DbM.pure_eq, DbM.run]
  · refine ⟨ref.setMap db ((ref.getMap db).deleteReturning tokenHash).2, ?_⟩
    simp only [hpurp, hnotlt, ↓reduceIte, Bool.false_eq_true]
    change ((((fun _ => ()) <$> ref.delete tokenHash)).bind
      fun _ => DbM.pure none).run m ids i db = _
    rw [DbM.run_bind, DbM.run_map]
    simp [TableRef.delete, TableRef.deleteOp, DbM.run, Except.map]

/-- **Unexpired single-use tokens survive pruning (`DbM`).** `pruneBefore ref cutoff_s` preserves
every row with `cutoff_s ≤ row.expiresAt_s`. -/
theorem pruneBefore_preserves_unexpired {S E : Type} [DbState S]
    (ref : TableRef S String SingleUseTokenRow) (cutoff_s : Int64)
    (hget : ∀ r, (ref.codec.toRow r).getD 4 .null = .int r.expiresAt_s := by intro r; rfl)
    (hset : ∀ r s, (ref.codec.toRow r).set 4 (.int s) =
      ref.codec.toRow { r with expiresAt_s := s } := by intro r s; rfl)
    (hvalid : 4 < ref.table.columns.length := by decide)
    (m : Moment) (ids : Nat → Int64) (i : Nat) {db db' : S} {n : Nat} {i' : Nat}
    {tokenHash : String} {row : SingleUseTokenRow}
    (hrow : (ref.getMap db).get tokenHash = some row)
    (hfresh : cutoff_s ≤ row.expiresAt_s)
    (hrun : (pruneBefore (E := E) ref cutoff_s hget hset hvalid).run m ids i db =
      .ok (n, db', i')) :
    (ref.getMap db').get tokenHash = some row := by
  simp only [pruneBefore, TableRef.deleteWhereCount, TableRef.deleteWhereCountOp,
    DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl, -⟩ := hrun
  rw [TableRef.get_set, TableMap.get_deleteWhere_snd, hrow]
  have hnotlt : ¬ (row.expiresAt_s < cutoff_s) := Int64.not_lt.mpr hfresh
  simp [Column.lt, colExpires, Column.of, hnotlt]

/-- `SingleUseTokens.issue` writes only through `ref`, leaving every disjoint table unchanged. -/
theorem issue_writesOnly {S E : Type} [DbState S] (ref : TableRef S String SingleUseTokenRow)
    (tokenHash purpose subject : String) (expiresAt_s : Int64) (payload : Option String := none) :
    (issue (E := E) ref tokenHash purpose subject expiresAt_s payload).WritesOnly [⟨ref⟩] :=
  TableRef.writesOnly_insert ref { tokenHash, purpose, subject, payload, expiresAt_s }

/-- `SingleUseTokens.claim` writes only through `ref`, leaving every disjoint table unchanged. -/
theorem claim_writesOnly {S E : Type} [DbState S] (ref : TableRef S String SingleUseTokenRow)
    (tokenHash purpose : String) (now_s : Int64) :
    (claim (E := E) ref tokenHash purpose now_s).WritesOnly [⟨ref⟩] := by
  unfold claim
  refine DbM.writesOnly_bind (TableRef.writesOnly_readPure _ _ _) ?_
  intro r
  cases r with
  | none => exact DbM.writesOnly_pure _ _
  | some row =>
    dsimp only
    split
    · exact DbM.writesOnly_pure _ _
    · split
      · exact DbM.writesOnly_bind (DbM.writesOnly_map _ (TableRef.writesOnly_delete ref tokenHash))
          (fun _ => DbM.writesOnly_pure _ _)
      · exact DbM.writesOnly_bind (DbM.writesOnly_map _ (TableRef.writesOnly_delete ref tokenHash))
          (fun _ => DbM.writesOnly_pure _ _)

/-- `SingleUseTokens.pruneBefore` writes only through `ref`, leaving every disjoint table unchanged. -/
theorem pruneBefore_writesOnly {S E : Type} [DbState S] (ref : TableRef S String SingleUseTokenRow)
    (cutoff_s : Int64)
    (hget : ∀ r, (ref.codec.toRow r).getD 4 .null = .int r.expiresAt_s := by intro r; rfl)
    (hset : ∀ r s, (ref.codec.toRow r).set 4 (.int s) =
      ref.codec.toRow { r with expiresAt_s := s } := by intro r s; rfl)
    (hvalid : 4 < ref.table.columns.length := by decide) :
    (pruneBefore (E := E) ref cutoff_s hget hset hvalid).WritesOnly [⟨ref⟩] :=
  TableRef.writesOnly_deleteWhereCount ref _

end SingleUseTokens

/-! ## Encrypted OAuth grants (`OAuthTokens`) -/

namespace OAuthTokens

theorem wp_store {S E : Type} [DbState S] (ref : TableRef S (String × String) OAuthTokenRow)
    (provider subject refreshTokenEnc : String)
    (accessTokenEnc : Option String) (expiresAt_s : Int64)
    (scope : Option String) (now_s : Int64)
    (post : Unit → S → Prop) (m : Moment) (db : S) :
    (store (E := E) ref provider subject refreshTokenEnc accessTokenEnc expiresAt_s scope now_s).wp
      post m db ↔
      let nextVersion := match (ref.getMap db).get (provider, subject) with
        | some prev => prev.version + 1
        | none => 0
      let row : OAuthTokenRow := {
        provider, subject, refreshTokenEnc, accessTokenEnc, expiresAt_s, scope,
        state := .active, updatedAt_s := now_s, version := nextVersion,
        refreshLeaseUntil_s := 0
      }
      if ref.clashes (ref.getMap db) row then post () db
      else post () (ref.setMap db ((ref.getMap db).upsert (ref.codec.keyOf row) row)) := by
  unfold store
  db_wp
  cases (ref.getMap db).get (provider, subject) <;> db_wp

theorem wpTotal_store {S E : Type} [DbState S] (ref : TableRef S (String × String) OAuthTokenRow)
    (provider subject refreshTokenEnc : String)
    (accessTokenEnc : Option String) (expiresAt_s : Int64)
    (scope : Option String) (now_s : Int64)
    (post : Unit → S → Prop) (m : Moment) (db : S) :
    (store (E := E) ref provider subject refreshTokenEnc accessTokenEnc expiresAt_s scope now_s).wpTotal
      post m db ↔
      let nextVersion := match (ref.getMap db).get (provider, subject) with
        | some prev => prev.version + 1
        | none => 0
      let row : OAuthTokenRow := {
        provider, subject, refreshTokenEnc, accessTokenEnc, expiresAt_s, scope,
        state := .active, updatedAt_s := now_s, version := nextVersion,
        refreshLeaseUntil_s := 0
      }
      if ref.clashes (ref.getMap db) row then post () db
      else post () (ref.setMap db ((ref.getMap db).upsert (ref.codec.keyOf row) row)) := by
  unfold store
  db_wp
  cases (ref.getMap db).get (provider, subject) <;> db_wp

theorem wp_get {S E : Type} [DbState S] {eff : Effect}
    (ref : TableRef S (String × String) OAuthTokenRow)
    (provider subject : String) (post : Option OAuthTokenRow → S → Prop) (m : Moment) (db : S) :
    (get (E := E) (eff := eff) ref provider subject).wp post m db ↔
      post ((ref.getMap db).get (provider, subject)) db := by
  unfold get
  db_wp

theorem wp_getActive {S E : Type} [DbState S] {eff : Effect}
    (ref : TableRef S (String × String) OAuthTokenRow)
    (provider subject : String) (post : Option OAuthTokenRow → S → Prop) (m : Moment) (db : S) :
    (getActive (E := E) (eff := eff) ref provider subject).wp post m db ↔
      match (ref.getMap db).get (provider, subject) with
      | some r => post (if r.state == .active then some r else none) db
      | none => post none db := by
  unfold getActive
  db_wp
  cases h : (ref.getMap db).get (provider, subject) <;> db_wp

theorem wp_claimRefresh {S E : Type} [DbState S] (ref : TableRef S (String × String) OAuthTokenRow)
    (provider subject : String) (now_s lease_s : Int64)
    (post : ClaimRefreshResult → S → Prop) (m : Moment) (db : S) :
    (claimRefresh (E := E) ref provider subject now_s lease_s).wp post m db ↔
      match (ref.getMap db).get (provider, subject) with
      | none => post .absent db
      | some r =>
        if r.state != .active then post .revoked db
        else if now_s < r.refreshLeaseUntil_s then post (.inFlight r.refreshLeaseUntil_s) db
        else
          let next : OAuthTokenRow := {
            r with
            refreshLeaseUntil_s := now_s + lease_s
            version := r.version + 1
          }
          if ref.clashes (ref.getMap db) next then post (.claimed next) db
          else post (.claimed next)
            (ref.setMap db ((ref.getMap db).update (ref.codec.keyOf next) (fun _ => next)).2) := by
  unfold claimRefresh
  db_wp
  cases h : (ref.getMap db).get (provider, subject) with
  | none => db_wp
  | some r =>
    dsimp only
    split
    · db_wp
    · split <;> db_wp

theorem wp_releaseRefreshLease {S E : Type} [DbState S]
    (ref : TableRef S (String × String) OAuthTokenRow)
    (provider subject : String) (expectedVersion : Int64)
    (post : CasResult → S → Prop) (m : Moment) (db : S) :
    (releaseRefreshLease (E := E) ref provider subject expectedVersion).wp post m db ↔
      match (ref.getMap db).get (provider, subject) with
      | none => post .absent db
      | some r =>
        if r.state != .active then post .revoked db
        else if r.version != expectedVersion then post .stale db
        else
          let next : OAuthTokenRow := {
            r with
            refreshLeaseUntil_s := 0
            version := r.version + 1
          }
          if ref.clashes (ref.getMap db) next then post .applied db
          else post .applied
            (ref.setMap db ((ref.getMap db).update (ref.codec.keyOf next) (fun _ => next)).2) := by
  unfold releaseRefreshLease
  db_wp
  cases h : (ref.getMap db).get (provider, subject) with
  | none => db_wp
  | some r =>
    dsimp only
    split
    · db_wp
    · split <;> db_wp

theorem wp_rotate {S E : Type} [DbState S] (ref : TableRef S (String × String) OAuthTokenRow)
    (provider subject : String) (expectedVersion : Int64)
    (newAccessTokenEnc : String) (newExpiresAt_s : Int64)
    (rotatedRefreshTokenEnc : Option String) (newScope : Option String) (now_s : Int64)
    (post : CasResult → S → Prop) (m : Moment) (db : S) :
    (rotate (E := E) ref provider subject expectedVersion newAccessTokenEnc newExpiresAt_s
      rotatedRefreshTokenEnc newScope now_s).wp post m db ↔
      match (ref.getMap db).get (provider, subject) with
      | none => post .absent db
      | some r =>
        if r.state != .active then post .revoked db
        else if r.version != expectedVersion then post .stale db
        else
          let next : OAuthTokenRow := {
            r with
            refreshTokenEnc := rotatedRefreshTokenEnc.getD r.refreshTokenEnc
            accessTokenEnc := some newAccessTokenEnc
            expiresAt_s := newExpiresAt_s
            scope := newScope.orElse (fun _ => r.scope)
            updatedAt_s := now_s
            version := r.version + 1
            refreshLeaseUntil_s := 0
          }
          if ref.clashes (ref.getMap db) next then post .applied db
          else post .applied (ref.setMap db ((ref.getMap db).update (ref.codec.keyOf next) (fun _ => next)).2) := by
  unfold rotate
  db_wp
  cases h : (ref.getMap db).get (provider, subject) with
  | none => db_wp
  | some r =>
    dsimp only
    split
    · db_wp
    · split <;> db_wp

theorem wp_revoke {S E : Type} [DbState S] (ref : TableRef S (String × String) OAuthTokenRow)
    (provider subject : String) (expectedVersion : Int64) (now_s : Int64)
    (post : CasResult → S → Prop) (m : Moment) (db : S) :
    (revoke (E := E) ref provider subject expectedVersion now_s).wp post m db ↔
      match (ref.getMap db).get (provider, subject) with
      | none => post .absent db
      | some r =>
        if r.state != .active then post .revoked db
        else if r.version != expectedVersion then post .stale db
        else
          let next : OAuthTokenRow := {
            r with
            refreshTokenEnc := ""
            accessTokenEnc := none
            expiresAt_s := 0
            state := .revoked
            updatedAt_s := now_s
            version := r.version + 1
            refreshLeaseUntil_s := 0
          }
          if ref.clashes (ref.getMap db) next then post .applied db
          else post .applied (ref.setMap db ((ref.getMap db).update (ref.codec.keyOf next) (fun _ => next)).2) := by
  unfold revoke
  db_wp
  cases h : (ref.getMap db).get (provider, subject) with
  | none => db_wp
  | some r =>
    dsimp only
    split
    · db_wp
    · split <;> db_wp

theorem wp_delete {S E : Type} [DbState S] (ref : TableRef S (String × String) OAuthTokenRow)
    (provider subject : String) (post : Bool → S → Prop) (m : Moment) (db : S) :
    (delete (E := E) ref provider subject).wp post m db ↔
      let res := (ref.getMap db).deleteReturning (provider, subject)
      post res.1.isSome (ref.setMap db res.2) := by
  unfold delete
  db_wp

/-- **An active refresh lease blocks concurrent claims without mutating the row:** when
`r.state = .active` and `now_s < r.refreshLeaseUntil_s`, `OAuthTokens.claimRefresh` returns
`.inFlight r.refreshLeaseUntil_s` and leaves `db` untouched. -/
theorem claimRefresh_inFlight_preserves {S E : Type} [DbState S]
    (ref : TableRef S (String × String) OAuthTokenRow)
    (provider subject : String) (now_s lease_s : Int64)
    (m : Moment) (ids : Nat → Int64) (i : Nat) {db : S} {r : OAuthTokenRow}
    (hrow : (ref.getMap db).get (provider, subject) = some r)
    (hact : r.state = .active)
    (hlease : now_s < r.refreshLeaseUntil_s) :
    (claimRefresh (E := E) ref provider subject now_s lease_s).run m ids i db =
      .ok (.inFlight r.refreshLeaseUntil_s, db, i) := by
  unfold claimRefresh
  rw [DbM.bind_eq, DbM.run_bind]
  simp [TableRef.get, TableRef.getOp, DbM.run, DbM.pure_eq, hrow, hact, hlease]

/-- **Claiming a refresh lease on a revoked grant returns `.revoked` without modifying `db`.** -/
theorem claimRefresh_preserves_revoked {S E : Type} [DbState S]
    (ref : TableRef S (String × String) OAuthTokenRow)
    (provider subject : String) (now_s lease_s : Int64)
    (m : Moment) (ids : Nat → Int64) (i : Nat) {db : S} {r : OAuthTokenRow}
    (hrow : (ref.getMap db).get (provider, subject) = some r)
    (hrev : r.state = .revoked) :
    (claimRefresh (E := E) ref provider subject now_s lease_s).run m ids i db =
      .ok (.revoked, db, i) := by
  unfold claimRefresh
  rw [DbM.bind_eq, DbM.run_bind]
  simp [TableRef.get, TableRef.getOp, DbM.run, DbM.pure_eq, hrow, hrev]

/-- **A stale `releaseRefreshLease` leaves a concurrently updated grant untouched:** when
`r.state = .active` and `r.version ≠ expectedVersion`, `OAuthTokens.releaseRefreshLease` returns
`.stale` without modifying `db`. -/
theorem releaseRefreshLease_stale_preserves {S E : Type} [DbState S]
    (ref : TableRef S (String × String) OAuthTokenRow)
    (provider subject : String) (expectedVersion : Int64)
    (m : Moment) (ids : Nat → Int64) (i : Nat) {db : S} {r : OAuthTokenRow}
    (hrow : (ref.getMap db).get (provider, subject) = some r)
    (hact : r.state = .active)
    (hstale : r.version ≠ expectedVersion) :
    (releaseRefreshLease (E := E) ref provider subject expectedVersion).run m ids i db =
      .ok (.stale, db, i) := by
  unfold releaseRefreshLease
  rw [DbM.bind_eq, DbM.run_bind]
  simp [TableRef.get, TableRef.getOp, DbM.run, DbM.pure_eq, hrow, hact, hstale]

/-- **Rotating a revoked grant never resurrects it:** if the stored grant for `(provider, subject)`
has `state = .revoked`, `OAuthTokens.rotate` returns `.revoked` and leaves the database unchanged. -/
theorem rotate_preserves_revoked {S E : Type} [DbState S]
    (ref : TableRef S (String × String) OAuthTokenRow)
    (provider subject : String) (expectedVersion : Int64)
    (newAccessTokenEnc : String) (newExpiresAt_s : Int64)
    (rotatedRefreshTokenEnc : Option String) (newScope : Option String) (now_s : Int64)
    (m : Moment) (ids : Nat → Int64) (i : Nat) {db : S} {r : OAuthTokenRow}
    (hrow : (ref.getMap db).get (provider, subject) = some r)
    (hrev : r.state = .revoked) :
    (rotate (E := E) ref provider subject expectedVersion newAccessTokenEnc newExpiresAt_s
      rotatedRefreshTokenEnc newScope now_s).run m ids i db = .ok (.revoked, db, i) := by
  unfold rotate
  rw [DbM.bind_eq, DbM.run_bind]
  simp [TableRef.get, TableRef.getOp, DbM.run, DbM.pure_eq, hrow, hrev]

/-- **A stale `rotate` leaves a concurrently updated grant untouched:** when `r.state = .active`
and `r.version ≠ expectedVersion`, `OAuthTokens.rotate` returns `.stale` without modifying `db`. -/
theorem rotate_stale_preserves {S E : Type} [DbState S]
    (ref : TableRef S (String × String) OAuthTokenRow)
    (provider subject : String) (expectedVersion : Int64)
    (newAccessTokenEnc : String) (newExpiresAt_s : Int64)
    (rotatedRefreshTokenEnc : Option String) (newScope : Option String) (now_s : Int64)
    (m : Moment) (ids : Nat → Int64) (i : Nat) {db : S} {r : OAuthTokenRow}
    (hrow : (ref.getMap db).get (provider, subject) = some r)
    (hact : r.state = .active)
    (hstale : r.version ≠ expectedVersion) :
    (rotate (E := E) ref provider subject expectedVersion newAccessTokenEnc newExpiresAt_s
      rotatedRefreshTokenEnc newScope now_s).run m ids i db = .ok (.stale, db, i) := by
  unfold rotate
  rw [DbM.bind_eq, DbM.run_bind]
  simp [TableRef.get, TableRef.getOp, DbM.run, DbM.pure_eq, hrow, hact, hstale]

/-- **A stale `revoke` never revokes a concurrently rotated grant:** when `r.state = .active` and
`r.version ≠ expectedVersion`, `OAuthTokens.revoke` returns `.stale` without modifying `db`. -/
theorem revoke_stale_preserves {S E : Type} [DbState S]
    (ref : TableRef S (String × String) OAuthTokenRow)
    (provider subject : String) (expectedVersion : Int64) (now_s : Int64)
    (m : Moment) (ids : Nat → Int64) (i : Nat) {db : S} {r : OAuthTokenRow}
    (hrow : (ref.getMap db).get (provider, subject) = some r)
    (hact : r.state = .active)
    (hstale : r.version ≠ expectedVersion) :
    (revoke (E := E) ref provider subject expectedVersion now_s).run m ids i db = .ok (.stale, db, i) := by
  unfold revoke
  rw [DbM.bind_eq, DbM.run_bind]
  simp [TableRef.get, TableRef.getOp, DbM.run, DbM.pure_eq, hrow, hact, hstale]

def revokedRow (r : OAuthTokenRow) (now_s : Int64) : OAuthTokenRow :=
  { r with
    refreshTokenEnc := ""
    accessTokenEnc := none
    expiresAt_s := 0
    state := .revoked
    updatedAt_s := now_s
    version := r.version + 1
    refreshLeaseUntil_s := 0 }

/-- **Revoking a matching active grant clears its tokens and marks it `.revoked`:** when the row is
`.active`, matches `expectedVersion`, its key matches `(provider, subject)`, and there is no
secondary unique clash, `revoke` returns `.applied` and transitions the row to `state = .revoked`,
`refreshTokenEnc = ""`, `accessTokenEnc = none`, `expiresAt_s = 0`, `version = r.version + 1`. -/
theorem revoke_clears_tokens {S E : Type} [DbState S]
    (ref : TableRef S (String × String) OAuthTokenRow)
    (provider subject : String) (expectedVersion : Int64) (now_s : Int64)
    (m : Moment) (ids : Nat → Int64) (i : Nat) {db db' : S} {res : CasResult} {i' : Nat}
    {r : OAuthTokenRow}
    (hrow : (ref.getMap db).get (provider, subject) = some r)
    (hact : r.state = .active)
    (hver : r.version = expectedVersion)
    (hkey : ref.codec.keyOf (revokedRow r now_s) = (provider, subject))
    (hnoClash : ref.clashes (ref.getMap db) (revokedRow r now_s) = false)
    (hrun : (revoke (E := E) ref provider subject expectedVersion now_s).run m ids i db =
      .ok (res, db', i')) :
    res = .applied ∧
      ∃ r', (ref.getMap db').get (provider, subject) = some r' ∧
        r'.state = .revoked ∧ r'.refreshTokenEnc = "" ∧ r'.accessTokenEnc = none ∧
        r'.version = r.version + 1 := by
  subst hver
  have hwp := (wp_revoke (E := E) ref provider subject r.version now_s
    (fun out s => out = .applied ∧ ∃ r', (ref.getMap s).get (provider, subject) = some r' ∧
      r'.state = .revoked ∧ r'.refreshTokenEnc = "" ∧ r'.accessTokenEnc = none ∧
      r'.version = r.version + 1) m db).mpr
    (by
      rw [hrow]
      dsimp only
      simp only [hact, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      change (if ref.clashes (ref.getMap db) (revokedRow r now_s) then _ else _)
      rw [hnoClash]
      simp only [Bool.false_eq_true, ↓reduceIte, true_and]
      refine ⟨revokedRow r now_s, ?_, rfl, rfl, rfl, rfl⟩
      rw [TableRef.get_set]
      change ((ref.getMap db).update (ref.codec.keyOf (revokedRow r now_s))
        (fun _ => revokedRow r now_s)).2.get (provider, subject) = some (revokedRow r now_s)
      rw [hkey, TableMap.get_update_snd, hrow]
      simp)
  exact DbM.wp_sound _ _ m db hwp ids i res db' i' hrun

theorem store_writesOnly {S E : Type} [DbState S] (ref : TableRef S (String × String) OAuthTokenRow)
    (provider subject refreshTokenEnc : String)
    (accessTokenEnc : Option String) (expiresAt_s : Int64)
    (scope : Option String) (now_s : Int64) :
    (store (E := E) ref provider subject refreshTokenEnc accessTokenEnc expiresAt_s scope now_s).WritesOnly [⟨ref⟩] := by
  unfold store
  refine DbM.writesOnly_bind (TableRef.writesOnly_readPure _ _ _) ?_
  intro prev
  exact DbM.writesOnly_map _ (TableRef.writesOnly_upsert ref _)

theorem claimRefresh_writesOnly {S E : Type} [DbState S]
    (ref : TableRef S (String × String) OAuthTokenRow)
    (provider subject : String) (now_s lease_s : Int64) :
    (claimRefresh (E := E) ref provider subject now_s lease_s).WritesOnly [⟨ref⟩] := by
  unfold claimRefresh
  refine DbM.writesOnly_bind (TableRef.writesOnly_readPure _ _ _) ?_
  intro r
  cases r with
  | none => exact DbM.writesOnly_pure _ _
  | some row =>
    dsimp only
    split
    · exact DbM.writesOnly_pure _ _
    · split
      · exact DbM.writesOnly_pure _ _
      · exact DbM.writesOnly_bind (DbM.writesOnly_map _ (TableRef.writesOnly_replace ref _))
          (fun _ => DbM.writesOnly_pure _ _)

theorem releaseRefreshLease_writesOnly {S E : Type} [DbState S]
    (ref : TableRef S (String × String) OAuthTokenRow)
    (provider subject : String) (expectedVersion : Int64) :
    (releaseRefreshLease (E := E) ref provider subject expectedVersion).WritesOnly [⟨ref⟩] := by
  unfold releaseRefreshLease
  refine DbM.writesOnly_bind (TableRef.writesOnly_readPure _ _ _) ?_
  intro r
  cases r with
  | none => exact DbM.writesOnly_pure _ _
  | some row =>
    dsimp only
    split
    · exact DbM.writesOnly_pure _ _
    · split
      · exact DbM.writesOnly_pure _ _
      · exact DbM.writesOnly_bind (DbM.writesOnly_map _ (TableRef.writesOnly_replace ref _))
          (fun _ => DbM.writesOnly_pure _ _)

theorem rotate_writesOnly {S E : Type} [DbState S] (ref : TableRef S (String × String) OAuthTokenRow)
    (provider subject : String) (expectedVersion : Int64)
    (newAccessTokenEnc : String) (newExpiresAt_s : Int64)
    (rotatedRefreshTokenEnc : Option String) (newScope : Option String) (now_s : Int64) :
    (rotate (E := E) ref provider subject expectedVersion newAccessTokenEnc newExpiresAt_s
      rotatedRefreshTokenEnc newScope now_s).WritesOnly [⟨ref⟩] := by
  unfold rotate
  refine DbM.writesOnly_bind (TableRef.writesOnly_readPure _ _ _) ?_
  intro r
  cases r with
  | none => exact DbM.writesOnly_pure _ _
  | some row =>
    dsimp only
    split
    · exact DbM.writesOnly_pure _ _
    · split
      · exact DbM.writesOnly_pure _ _
      · exact DbM.writesOnly_bind (DbM.writesOnly_map _ (TableRef.writesOnly_replace ref _))
          (fun _ => DbM.writesOnly_pure _ _)

theorem revoke_writesOnly {S E : Type} [DbState S] (ref : TableRef S (String × String) OAuthTokenRow)
    (provider subject : String) (expectedVersion : Int64) (now_s : Int64) :
    (revoke (E := E) ref provider subject expectedVersion now_s).WritesOnly [⟨ref⟩] := by
  unfold revoke
  refine DbM.writesOnly_bind (TableRef.writesOnly_readPure _ _ _) ?_
  intro r
  cases r with
  | none => exact DbM.writesOnly_pure _ _
  | some row =>
    dsimp only
    split
    · exact DbM.writesOnly_pure _ _
    · split
      · exact DbM.writesOnly_pure _ _
      · exact DbM.writesOnly_bind (DbM.writesOnly_map _ (TableRef.writesOnly_replace ref _))
          (fun _ => DbM.writesOnly_pure _ _)

theorem delete_writesOnly {S E : Type} [DbState S] (ref : TableRef S (String × String) OAuthTokenRow)
    (provider subject : String) :
    (delete (E := E) ref provider subject).WritesOnly [⟨ref⟩] :=
  TableRef.writesOnly_delete ref (provider, subject)

end OAuthTokens

end Lanes.Auth.Rows
