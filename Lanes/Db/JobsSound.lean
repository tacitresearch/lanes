/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Jobs
public import Lanes.Db.DbMSound
public import Lanes.Db.DbMStoreSound
public import Lanes.Lib.Encoding.Json.PlainSound

/-!
Soundness theorems for `Lanes/Db/Jobs.lean` over `DbM` and `TableRef S Int64 JobRow`:

- A JSON payload of a plain type reads back what it wrote (`Payload.json_lawful`).
- Pure overflow-safe lease/retry arithmetic (`clampMs_nonneg`, `addMsSat_ge`, `addMsSat_gt`,
  `spent_zero_attempts_false`, `claimed_no_wrap`, `finished_no_wrap`,
  `claimed_same`, `finished_same`).
- Per-operation `DbM` safety (`claimM_deadLetters_poison`, `claimM_stale`, `claimM_leases_no_wrap`,
  `finishWithM_abort`, `finishM_once`, `pruneTerminalBeforeM_preserves_pending`).
- Monotonic job preservation (`handlerM_keeps`, `claimM_has`, `handlerM_fixed_once`) and
  multi-worker lease uniqueness (`claims_nodup`) over `DbM.Store.outside`.
-/

@[expose] public section

namespace Lanes.Db.Jobs

/-- A JSON payload of a plain type reads back what it wrote. -/
instance Payload.json_lawful {W : Type} [ToJson W] [FromJson W] [LawfulJson W] [PlainJson W] :
    (Payload.json : Payload W).Lawful :=
  ⟨fun w => by
    simp [Payload.json, Json.parse_compress_plain (toJson_plain w), Except.toOption,
      fromJson?_toJson]⟩

variable {W : Type} (q : Queue W)

namespace Queue

/-! ## Pure hardening theorems -/

private theorem int64_le_add_one {x : Int64} (h : x < Int64.maxValue) : x ≤ x + 1 := by
  have hlt := Int64.lt_iff_toInt_lt.mp h
  have hmax : Int64.maxValue.toInt = 2 ^ 63 - 1 := rfl
  have hmin := x.le_toInt
  have h1 : (1 : Int64).toInt = 1 := by decide
  rw [Int64.le_iff_toInt_le, Int64.toInt_add, h1, Int.bmod_eq_of_le (by omega) (by omega)]
  omega

theorem clampMs_nonneg (n : Nat) : 0 ≤ (Config.clampMs n).toInt := by
  unfold Config.clampMs
  have hmax : Int64.maxValue.toInt.toNat = 2 ^ 63 - 1 := rfl
  rw [hmax]
  have hle : min n (2 ^ 63 - 1) ≤ 2 ^ 63 - 1 := Nat.min_le_right _ _
  change 0 ≤ (BitVec.ofNat 64 (min n (2 ^ 63 - 1))).toInt
  simp only [BitVec.toInt, BitVec.toNat_ofNat]
  split <;> omega

theorem addMsSat_ge (now delta : Int64) (h : 0 ≤ delta.toInt) :
    now.toInt ≤ (Config.addMsSat now delta).toInt := by
  unfold Config.addMsSat
  have hmax : Int64.maxValue.toInt = 2 ^ 63 - 1 := rfl
  have hnow_lt := now.toInt_lt
  have hnow_ge := now.le_toInt
  split
  · omega
  · next hcond =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Int.not_lt] at hcond
    have hsum_le : now.toInt + delta.toInt ≤ 2 ^ 63 - 1 := by
      by_cases hpos : 0 < delta.toInt
      · have := hcond hpos; omega
      · omega
    rw [Int64.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]
    omega

theorem addMsSat_gt (now delta : Int64) (h : 0 < delta.toInt)
    (hlt : now.toInt < Int64.maxValue.toInt) :
    now.toInt < (Config.addMsSat now delta).toInt := by
  unfold Config.addMsSat
  have hmax : Int64.maxValue.toInt = 2 ^ 63 - 1 := rfl
  have hnow_ge := now.le_toInt
  split
  · exact hlt
  · next hcond =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Int.not_lt] at hcond
    have hle := hcond h
    rw [Int64.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]
    omega

/-- A fresh job with `0` attempts is never considered spent, even if `attempts_max := 0`. -/
theorem spent_zero_attempts_false (cfg : Config) (j : Job W) (h : j.attempts = 0) :
    cfg.spent j = false := by
  simp only [Config.spent, Config.attemptsMax, h, decide_eq_false_iff_not, not_or]
  have h0 : (0 : Int64).toInt = 0 := rfl
  rw [h0]
  omega

/-- Overflow-safe `claimed` never wraps `due_ms` behind `now`. -/
theorem claimed_no_wrap (cfg : Config) (now : Int64) (j : Job W)
    (h : (cfg.claimed now j).status = .pending) :
    now.toInt ≤ (cfg.claimed now j).due_ms.toInt := by
  unfold Config.claimed at h ⊢
  split at h
  · simp at h
  · next hs =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    exact addMsSat_ge now (Config.clampMs cfg.lease_ms) (clampMs_nonneg cfg.lease_ms)

/-- Overflow-safe `finished` never wraps a rescheduled job's `due_ms` behind `now`. -/
theorem finished_no_wrap (cfg : Config) (now : Int64) (j : Job W) (v : Verdict)
    (h : (cfg.finished now j v).status = .pending) :
    now.toInt ≤ (cfg.finished now j v).due_ms.toInt := by
  cases v with
  | ok =>
    unfold Config.finished at h ⊢
    dsimp only at h ⊢
    split at h
    · next hev =>
      split at h
      · next hlt =>
        rw [ite_eq_left hev, ite_eq_left hlt]
        have hpos : (0 : Int64).toInt < j.every_ms.toInt := Int64.lt_iff_toInt_lt.mp hev
        have h0 : (0 : Int64).toInt = 0 := rfl
        exact addMsSat_ge now j.every_ms (by omega)
      · simp at h
    · simp at h
  | fatal _ =>
    simp [Config.finished] at h
  | retry _ =>
    unfold Config.finished at h ⊢
    dsimp only at h ⊢
    split at h
    · simp at h
    · next hs =>
      rw [ite_eq_right hs]
      exact addMsSat_ge now (cfg.backoff j.attempts) (clampMs_nonneg _)

theorem claimed_same (cfg : Config) (now : Int64) (j : Job W) :
    j.Same (cfg.claimed now j) := by
  unfold Config.claimed
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, Int64.le_refl _, fun _ => rfl⟩

theorem finished_same (cfg : Config) (now : Int64) (j : Job W) (v : Verdict) :
    j.Same (cfg.finished now j v) := by
  unfold Config.finished
  split
  · split
    · split
      · next hlt => exact ⟨rfl, rfl, rfl, rfl, rfl, int64_le_add_one hlt, fun h => absurd ‹_› h⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl, Int64.le_refl _, fun _ => rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, Int64.le_refl _, fun _ => rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, Int64.le_refl _, fun _ => rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, Int64.le_refl _, fun _ => rfl⟩

/-- A job that runs once (`every_ms = 0`). -/
def Once (j : Job W) : Prop := j.every_ms = 0

/-! ## `DbM` / `TableRef` Jobs safety theorems -/

theorem dbm_run_bind {eff : Effect} {S E α β : Type} [Tables S] :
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

theorem dbm_run_map {eff : Effect} {S E α β : Type} [Tables S] (f : α → β) (t : DbM eff S E α)
    (m : Moment) (ids : Nat → Int64) (i : Nat) (db : S) :
    (f <$> t).run m ids i db = (t.run m ids i db).map fun (a, db', i') => (f a, db', i') := by
  change (t.bind fun a => DbM.pure (f a)).run m ids i db = _
  rw [dbm_run_bind]
  cases t.run m ids i db <;> rfl

private theorem run_discard_replace {S E α : Type} [Tables S] (ref : TableRef S Int64 JobRow) (r : JobRow)
    (k : Unit → TxnME S E α) (m : Moment) (ids : Nat → Int64) (i : Nat) (db : S) :
    ((discard (ref.replace r) : TxnME S E Unit) >>= k).run m ids i db =
      (k ()).run m ids i ((ref.replaceOp r).eval db).2 := by
  rw [DbM.bind_eq, dbm_run_bind]
  change (match ((ref.replace r).bind fun _ => DbM.pure ()).run m ids i db with
    | Except.error e => Except.error e
    | Except.ok (a, db', i') => (k a).run m ids i' db') = _
  rw [dbm_run_bind]
  rfl

/-- **Poison-pill dead-lettering (`DbM`).** Claiming a pending due row whose payload fails to
decode (`decodeJobRow raw = none`) dead-letters it (`.failed`, `lease + 1`) and returns `none`
without aborting the transaction or starving the queue. -/
theorem claimM_deadLetters_poison {S E : Type} [Tables S] (ref : TableRef S Int64 JobRow)
    (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    (cfg : Config) (id now_ms : Int64) (m : Moment) (ids : Nat → Int64) (i : Nat) (db : S)
    {raw : JobRow}
    (hget : (ref.getMap db).get id = some raw)
    (hid : raw.id = id)
    (hbad : q.decodeJobRow raw = none)
    (hpend : raw.status = Status.pending.code ∧ raw.due_ms ≤ now_ms)
    (hadmit : q.table.admits (JobRow.toRow { raw with
      status := Status.failed.code, lease := raw.lease + 1,
      note := cfg.clean "unreadable job payload" }) = true)
    (hclash : ref.clashes (ref.getMap db) { raw with
      status := Status.failed.code, lease := raw.lease + 1,
      note := cfg.clean "unreadable job payload" } = false) :
    ∃ db', (q.claimM (E := E) ref cfg id now_ms).run m ids i db = .ok (none, db', i) ∧
      ∃ dl, (ref.getMap db').get id = some dl ∧
        dl.status = Status.failed.code ∧ dl.lease = raw.lease + 1 := by
  let dl : JobRow := { raw with status := Status.failed.code, lease := raw.lease + 1,
                                note := cfg.clean "unreadable job payload" }
  have hdlKey : ref.codec.key.keyOf dl = id := by rw [hkey]; exact hid
  refine ⟨ref.setMap db ((ref.getMap db).update id (fun _ => dl)).2, ?_, dl, ?_, rfl, rfl⟩
  · unfold claimM
    rw [DbM.bind_eq, dbm_run_bind]
    simp only [TableRef.get, TableRef.getOp, DbM.run, hget, hbad, hpend, and_self, ↓reduceIte]
    have hstep : (if q.table.admits (JobRow.toRow dl) = true then
        (discard (ref.replace dl) : TxnME S E Unit) >>= fun _ => (pure none : TxnME S E (Option (Job W)))
      else
        let dlBare := { dl with note := "" }
        if q.table.admits (JobRow.toRow dlBare) = true then
          (discard (ref.replace dlBare) : TxnME S E Unit) >>= fun _ => (pure none : TxnME S E (Option (Job W)))
        else pure none).run m ids i db =
        .ok (none, ref.setMap db ((ref.getMap db).update id (fun _ => dl)).2, i) := by
      have had : q.table.admits (JobRow.toRow dl) = true := hadmit
      have hcl : ref.clashes (ref.getMap db) dl = false := hclash
      simp only [had, ↓reduceIte]
      rw [run_discard_replace]
      simp only [TableRef.replaceOp, hcl, Bool.false_eq_true, ↓reduceIte, hdlKey, DbM.pure_eq, DbM.run]
    exact hstep
  · simp [TableRef.get_set, TableMap.get_update_snd, hget]

/-- **Stale claims are no-ops (`DbM`).** Claiming a missing id, or a decodable job that is not
`.pending` or not yet due (`now_ms < j.due_ms`), commits returning `none` and leaves `db`
untouched. -/
theorem claimM_stale {S E : Type} [Tables S] (ref : TableRef S Int64 JobRow)
    (cfg : Config) (id now_ms : Int64) (m : Moment) (ids : Nat → Int64) (i : Nat) (db : S)
    (h : (ref.getMap db).get id = none ∨
         ∃ raw j, (ref.getMap db).get id = some raw ∧ q.decodeJobRow raw = some j ∧
           ¬ (j.status = .pending ∧ j.due_ms ≤ now_ms)) :
    (q.claimM (E := E) ref cfg id now_ms).run m ids i db = .ok (none, db, i) := by
  rcases h with hnone | ⟨raw, j, hget, hdec, hnot⟩
  · simp [claimM, TableRef.get, TableRef.getOp, DbM.bind_eq, DbM.pure_eq, DbM.bind, DbM.run, hnone]
  · simp [claimM, TableRef.get, TableRef.getOp, DbM.bind_eq, DbM.pure_eq, DbM.bind, DbM.run,
      hget, hdec, hnot]

/-- **Safe lease clamping and attempt bound (`DbM`).** Whenever `claimM` returns `some j'`, the
claimed job is still `.pending`, its `attempts` stay within `cfg.attemptsMax`, and its new
`due_ms` uses saturating addition `Config.addMsSat now_ms (Config.clampMs cfg.lease_ms)`. -/
theorem claimM_leases_no_wrap {S E : Type} [Tables S] (ref : TableRef S Int64 JobRow)
    (cfg : Config) (id now_ms : Int64) (m : Moment) (ids : Nat → Int64) (i : Nat)
    {db db' : S} {j' : Job W} {i' : Nat}
    (h : (q.claimM (E := E) ref cfg id now_ms).run m ids i db = .ok (some j', db', i')) :
    j'.status = .pending ∧ j'.attempts.toInt ≤ cfg.attemptsMax ∧
      j'.due_ms = Config.addMsSat now_ms (Config.clampMs cfg.lease_ms) := by
  have hextract : ∀ (j : Job W) (note_opt : Option String) (r : JobRow),
      let j1 := match note_opt with | none => cfg.claimed now_ms j | some n => { cfg.claimed now_ms j with note := n }
      ((discard (ref.replace r) : TxnME S E Unit) >>= fun _ =>
        (pure (if j1.status = .pending then some j1 else none) : TxnME S E (Option (Job W)))).run m ids i db =
        .ok (some j', db', i') →
      j'.status = .pending ∧ j'.attempts.toInt ≤ cfg.attemptsMax ∧
        j'.due_ms = Config.addMsSat now_ms (Config.clampMs cfg.lease_ms) := by
    intro j note_opt r j1 hstep
    rw [run_discard_replace] at hstep
    simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hstep
    rcases hstep with ⟨hopt, -, -⟩
    split at hopt
    · next hp =>
      have hj'eq : j' = j1 := (Option.some.inj hopt).symm
      subst hj'eq
      have hst : (cfg.claimed now_ms j).status = .pending := by
        cases note_opt <;> exact hp
      have hnotSpent : ¬ cfg.spent j := by
        intro hsp
        simp [Config.claimed, hsp] at hst
      refine ⟨hp, ?_, ?_⟩
      · have hle : (cfg.claimed now_ms j).attempts.toInt ≤ cfg.attemptsMax := by
          have hspF : cfg.spent j = false := Bool.eq_false_iff.mpr hnotSpent
          simp only [Config.claimed, hspF, Bool.false_eq_true, ↓reduceIte]
          have hsp := hnotSpent
          unfold Config.spent at hsp
          simp only [decide_eq_true_eq, not_or] at hsp
          have hnonneg : 0 ≤ j.attempts.toInt := by omega
          have hltNat : j.attempts.toInt.toNat < cfg.attemptsMax := by omega
          have hltInt : j.attempts.toInt < (cfg.attemptsMax : Int) := by omega
          have hbound : (j.attempts + 1).toInt < 2 ^ 63 := Int64.toInt_lt (j.attempts + 1)
          by_cases hwrap : j.attempts.toInt + 1 < 2 ^ 63
          · have h1 : (j.attempts + 1).toInt = j.attempts.toInt + 1 := by
              rw [Int64.toInt_add]
              have h1i : (1 : Int64).toInt = 1 := rfl
              rw [h1i]
              exact Int.bmod_eq_of_le (by omega) (by omega)
            omega
          · omega
        cases note_opt <;> exact hle
      · have hdue : (cfg.claimed now_ms j).due_ms = Config.addMsSat now_ms (Config.clampMs cfg.lease_ms) := by
          simp [Config.claimed, hnotSpent]
        cases note_opt <;> exact hdue
    · cases hopt
  unfold claimM at h
  rw [DbM.bind_eq, dbm_run_bind] at h
  simp only [TableRef.get, TableRef.getOp, DbM.run] at h
  cases hget : (ref.getMap db).get id with
  | none => simp [hget, DbM.pure_eq, DbM.run] at h
  | some raw =>
    simp only [hget] at h
    cases hdec : q.decodeJobRow raw with
    | none =>
      simp only [hdec] at h
      split at h
      · split at h
        · rw [run_discard_replace] at h; simp [DbM.pure_eq, DbM.run] at h
        · split at h
          · rw [run_discard_replace] at h; simp [DbM.pure_eq, DbM.run] at h
          · simp [DbM.pure_eq, DbM.run] at h
      · simp [DbM.pure_eq, DbM.run] at h
    | some j =>
      simp only [hdec] at h
      split at h
      · split at h
        · exact hextract j none _ h
        · split at h
          · exact hextract j (some "") _ h
          · simp [DbM.pure_eq, DbM.run] at h
      · simp [DbM.pure_eq, DbM.run] at h

/-- **Atomic `onFinish` abort rollback (`DbM`).** If the `onFinish` transaction hook aborts with
`e` after the job row update, the enclosing `finishWithM` transaction aborts with `e` (so no
partial job-row mutation commits). -/
theorem finishWithM_abort {S E : Type} [Tables S] (ref : TableRef S Int64 JobRow)
    (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    (cfg : Config) (onFinish : Job W → Verdict → TxnME S E Unit)
    (id lease now_ms : Int64) (v : Verdict) (m : Moment) (ids : Nat → Int64) (i : Nat)
    (db : S) {raw : JobRow} {j : Job W} {e : E}
    (hget : (ref.getMap db).get id = some raw)
    (hdec : q.decodeJobRow raw = some j)
    (hmatch : j.status = .pending ∧ j.lease = lease)
    (hid : j.id = id)
    (hadmit : q.table.admits (JobRow.toRow (q.encodeJobRow (cfg.finished now_ms j v))) = true)
    (hclash : ref.clashes (ref.getMap db) (q.encodeJobRow (cfg.finished now_ms j v)) = false)
    (habort : (onFinish j v).run m ids i
      (ref.setMap db ((ref.getMap db).update id (fun _ => q.encodeJobRow (cfg.finished now_ms j v))).2) =
      .error e) :
    (q.finishWithM ref cfg onFinish id lease now_ms v).run m ids i db = .error e := by
  have hfinId : (cfg.finished now_ms j v).id = id := by
    unfold Config.finished
    cases v with
    | ok =>
      by_cases he : 0 < j.every_ms
      · simp only [he, ↓reduceIte]
        by_cases hr : j.runs < Int64.maxValue <;> simp [hr, hid]
      · simp [he, hid]
    | retry _ =>
      by_cases hs : cfg.spent j <;> simp [hs, hid]
    | fatal _ => simp [hid]
  have hrfKey : ref.codec.key.keyOf (q.encodeJobRow (cfg.finished now_ms j v)) = id := by
    rw [hkey]; exact hfinId
  have hupdFst : ((ref.getMap db).update id (fun _ => q.encodeJobRow (cfg.finished now_ms j v))).1 = true := by
    simp [TableMap.update, TableMap.updateReturning, hget]
  unfold finishWithM
  rw [DbM.bind_eq, dbm_run_bind]
  simp only [TableRef.get, TableRef.getOp, DbM.run, hget, hdec, hmatch, and_self, ↓reduceIte, hadmit]
  rw [DbM.bind_eq, dbm_run_bind]
  simp only [TableRef.replace, TableRef.replaceOp, DbM.run, hclash, Bool.false_eq_true, ↓reduceIte,
    hrfKey, hupdFst, DbM.bind_eq, dbm_run_bind, habort]

/-- **Only the current attempt counts (`DbM`).** Once `finishM` commits returning `true` on a
key-consistent row (`raw.id = id`), a second `finishM` with the same `(id, lease)` commits
returning `false` and leaves `db'` unchanged. -/
theorem finishM_once [q.payload.Lawful] {S E : Type} [Tables S] (ref : TableRef S Int64 JobRow)
    (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    (cfg : Config) (id lease now_ms now_ms' : Int64) (v v' : Verdict)
    (m m' : Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : S}
    (hwell : ∀ r, (ref.getMap db).get id = some r → r.id = id)
    (h1 : (q.finishM (E := E) ref cfg id lease now_ms v).run m ids i db = .ok (true, db', i')) :
    (q.finishM (E := E) ref cfg id lease now_ms' v').run m' ids' i₂ db' = .ok (false, db', i₂) := by
  have hfinished_ne : ∀ (j : Job W), j.lease = lease →
      (cfg.finished now_ms j v).lease ≠ lease := by
    intro j hj
    unfold Config.finished
    cases v with
    | ok =>
      by_cases he : 0 < j.every_ms
      · simp only [he, ↓reduceIte]
        by_cases hr : j.runs < Int64.maxValue <;> simp [hr, hj]
      · simp [he, hj]
    | retry _ =>
      by_cases hs : cfg.spent j <;> simp [hs, hj]
    | fatal _ => simp [hj]
  have hfinished_id : ∀ (j : Job W), (cfg.finished now_ms j v).id = j.id := by
    intro j; unfold Config.finished
    cases v with
    | ok =>
      by_cases he : 0 < j.every_ms
      · simp only [he, ↓reduceIte]
        by_cases hr : j.runs < Int64.maxValue <;> simp [hr]
      · simp [he]
    | retry _ =>
      by_cases hs : cfg.spent j <;> simp [hs]
    | fatal _ => rfl
  unfold finishM finishWithM at h1 ⊢
  rw [DbM.bind_eq, dbm_run_bind] at h1 ⊢
  simp only [TableRef.get, TableRef.getOp, DbM.run] at h1 ⊢
  cases hget : (ref.getMap db).get id with
  | none => simp [hget, DbM.pure_eq, DbM.run] at h1
  | some raw =>
    simp only [hget] at h1
    have hrawId : raw.id = id := hwell raw hget
    cases hdec : q.decodeJobRow raw with
    | none => simp [hdec, DbM.pure_eq, DbM.run] at h1
    | some j =>
      simp only [hdec] at h1
      have hjId : j.id = id := by
        unfold decodeJobRow at hdec
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hdec
        obtain ⟨_, _, _, _, rfl⟩ := hdec
        exact hrawId
      split at h1
      · next hmatch =>
        have hstep : ∀ (jnext : Job W), jnext.id = id → jnext.lease ≠ lease →
            ((ref.replace (E := E) (q.encodeJobRow jnext)) >>= fun ok =>
              if ok = true then (pure () : TxnME S E Unit) >>= fun _ => pure ok else pure ok).run m ids i db =
              .ok (true, db', i') →
            (ref.getMap db').get id = some (q.encodeJobRow jnext) := by
          intro jnext hnid hnlease hrep
          rw [DbM.bind_eq, dbm_run_bind] at hrep
          simp only [TableRef.replace, TableRef.replaceOp, DbM.run] at hrep
          split at hrep
          · simp [DbM.pure_eq, DbM.run] at hrep
          · simp only [DbM.bind_eq, DbM.pure_eq, DbM.bind, DbM.run, ite_self,
              Except.ok.injEq, Prod.mk.injEq] at hrep
            obtain ⟨-, rfl, -⟩ := hrep
            have hk : ref.codec.key.keyOf (q.encodeJobRow jnext) = id := by
              rw [hkey]; exact hnid
            rw [TableRef.get_set, hk, TableMap.get_update_snd, hget]
            simp
        have hex : ∃ jnext : Job W, jnext.lease ≠ lease ∧
            (ref.getMap db').get id = some (q.encodeJobRow jnext) := by
          by_cases ha1 : q.table.admits (JobRow.toRow (q.encodeJobRow (cfg.finished now_ms j v))) = true
          · simp only [ha1, ↓reduceIte] at h1
            exact ⟨cfg.finished now_ms j v, hfinished_ne j hmatch.2,
              hstep _ (by rw [hfinished_id, hjId]) (hfinished_ne j hmatch.2) h1⟩
          · simp only [ha1, Bool.false_eq_true, ↓reduceIte] at h1
            by_cases ha2 : q.table.admits (JobRow.toRow (q.encodeJobRow { cfg.finished now_ms j v with note := "" })) = true
            · simp only [ha2, ↓reduceIte] at h1
              exact ⟨{ cfg.finished now_ms j v with note := "" },
                by simpa using hfinished_ne j hmatch.2,
                hstep _ (by simp [hfinished_id, hjId]) (by simpa using hfinished_ne j hmatch.2) h1⟩
            · simp [ha2, DbM.pure_eq, DbM.run] at h1
        obtain ⟨jnext, hnlease, hget'⟩ := hex
        simp [hget', q.decodeJobRow_encodeJobRow, hnlease, DbM.pure_eq, DbM.run]
      · simp [DbM.pure_eq, DbM.run] at h1

/-- **Pending jobs survive terminal pruning (`DbM`).** `pruneTerminalBeforeM` leaves every
`.pending` job row in `ref.getMap db` intact. -/
theorem pruneTerminalBeforeM_preserves_pending {S E : Type} [Tables S] (ref : TableRef S Int64 JobRow)
    (cutoff_ms : Int64)
    (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms)
    (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) =
      ref.codec.of.toRow { r with due_ms := d })
    (hdueValid : 3 < ref.table.columns.length)
    (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status)
    (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) =
      ref.codec.of.toRow { r with status := s })
    (hstValid : 4 < ref.table.columns.length)
    (m : Moment) (ids : Nat → Int64) (i : Nat) {db db' : S} {n : Nat} {i' : Nat}
    {id : Int64} {r : JobRow}
    (hget : (ref.getMap db).get id = some r)
    (hpend : r.status = Status.pending.code)
    (hrun : (q.pruneTerminalBeforeM (E := E) ref cutoff_ms hdueGet hdueSet hdueValid
      hstGet hstSet hstValid).run m ids i db = .ok (n, db', i')) :
    (ref.getMap db').get id = some r := by
  simp only [pruneTerminalBeforeM, TableRef.deleteWhereCount, TableRef.deleteWhereCountOp,
    DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl, -⟩ := hrun
  rw [TableRef.get_set, TableMap.get_deleteWhere_snd, hget]
  simp [WhereClause.and, ColOf.ne, ColOf.lt, JobRow.colStatus, JobRow.colDueMs, ColOf.of, hpend]

/-! ## `DbM` job preservation and multi-worker lease uniqueness (`WorkerSound`) -/

/-- Every stored `JobRow` has its `id` field matching its primary key in `ref`. -/
def IdWell {S : Type} [Tables S] (ref : TableRef S Int64 JobRow) (db : S) : Prop :=
  ∀ id raw, (ref.getMap db).get id = some raw → raw.id = id

/-- The table holds a decodable job for `run` with `work`, at run number ≥ `run.number`
(and equal if `every_ms ≤ 0`). -/
def HasM {S : Type} [Tables S] (ref : TableRef S Int64 JobRow) (db : S) (run : Run) (w : W) : Prop :=
  ∃ raw j, (ref.getMap db).get run.job = some raw ∧ q.decodeJobRow raw = some j ∧
    j.id = run.job ∧ j.work = w ∧ run.number ≤ j.runs ∧ (¬ 0 < j.every_ms → j.runs = run.number)

/-- A `DbM` transaction preserves `IdWell` and every `HasM` job in `ref`. -/
def KeepsM {S E α : Type} [Tables S] (ref : TableRef S Int64 JobRow) (t : TxnME S E α) : Prop :=
  ∀ m ids i db a db' i', IdWell ref db → t.run m ids i db = .ok (a, db', i') →
    IdWell ref db' ∧ ∀ run w, q.HasM ref db run w → q.HasM ref db' run w

/-- Every decodable job in `ref` satisfies `P`. -/
def FixedM {S : Type} [Tables S] (ref : TableRef S Int64 JobRow) (P : Job W → Prop) (db : S) : Prop :=
  ∀ id raw j, (ref.getMap db).get id = some raw → q.decodeJobRow raw = some j → P j

/-- A `DbM` transaction preserves `FixedM ref P`. -/
def KeepsFixedM {S E α : Type} [Tables S] (ref : TableRef S Int64 JobRow) (P : Job W → Prop)
    (t : TxnME S E α) : Prop :=
  ∀ m ids i db a db' i', q.FixedM ref P db → t.run m ids i db = .ok (a, db', i') →
    q.FixedM ref P db'

private theorem decodeJobRow_id {raw : JobRow} {j : Job W} (h : q.decodeJobRow raw = some j) :
    j.id = raw.id := by
  unfold decodeJobRow at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  rfl

private theorem decodeJobRow_deadLetter_none {raw : JobRow} (hbad : q.decodeJobRow raw = none)
    (hst : raw.status = Status.pending.code) (lease' : Int64) (note' : String) :
    q.decodeJobRow { raw with status := Status.failed.code, lease := lease', note := note' } = none := by
  have hdec : q.payload.decode raw.work = none := by
    cases hd : q.payload.decode raw.work with
    | none => rfl
    | some w =>
      have : Status.ofCode Status.pending.code = some .pending := rfl
      simp [decodeJobRow, hst, this, hd] at hbad
  simp [decodeJobRow, hdec]

private theorem replace_same_keeps [q.payload.Lawful] {S : Type} [Tables S] (ref : TableRef S Int64 JobRow)
    (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    {db : S} {id : Int64} {raw : JobRow} {j j' : Job W}
    (hwell : IdWell ref db)
    (hget : (ref.getMap db).get id = some raw)
    (hdec : q.decodeJobRow raw = some j)
    (hsame : j.Same j') :
    let db' := ((ref.replaceOp (q.encodeJobRow j')).eval db).2
    IdWell ref db' ∧ (∀ run w, q.HasM ref db run w → q.HasM ref db' run w) := by
  have hjid : j.id = id := (q.decodeJobRow_id hdec).trans (hwell id raw hget)
  have hj'id : j'.id = id := hsame.1.trans hjid
  have hrk : ref.codec.key.keyOf (q.encodeJobRow j') = id := by rw [hkey]; exact hj'id
  simp only [TableRef.replaceOp]
  split
  · exact ⟨hwell, fun _ _ h => h⟩
  · constructor
    · intro k r hr
      rw [TableRef.get_set, hrk, TableMap.get_update_snd] at hr
      by_cases hkid : k = id
      · subst hkid
        simp only [beq_self_eq_true, ↓reduceIte, hget, Option.map_some, Option.some.injEq] at hr
        subst hr
        exact hj'id
      · have hne : (k == id) = false := beq_eq_false_iff_ne.mpr hkid
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hr
        exact hwell k r hr
    · intro run w ⟨raw₀, j₀, hg₀, hd₀, hid₀, hw₀, hruns₀, honce₀⟩
      by_cases hrid : run.job = id
      · rw [hrid] at hg₀
        rw [hget, Option.some.injEq] at hg₀; subst hg₀
        rw [hdec, Option.some.injEq] at hd₀; subst hd₀
        refine ⟨q.encodeJobRow j', j', ?_, q.decodeJobRow_encodeJobRow j', hrid.symm ▸ hj'id,
          hsame.2.2.1.trans hw₀, Int64.le_trans hruns₀ hsame.2.2.2.2.2.1, fun hne => ?_⟩
        · simp only [TableRef.get_set, hrk, TableMap.get_update_snd, hrid, beq_self_eq_true, ↓reduceIte, hget]
          rfl
        · have hne₀ : ¬ 0 < j.every_ms := hsame.2.2.2.1 ▸ hne
          rw [hsame.2.2.2.2.2.2 hne₀, honce₀ hne₀]
      · refine ⟨raw₀, j₀, ?_, hd₀, hid₀, hw₀, hruns₀, honce₀⟩
        have hne : (run.job == id) = false := beq_eq_false_iff_ne.mpr hrid
        rw [TableRef.get_set, hrk, TableMap.get_update_snd, hne]
        exact hg₀

private theorem replace_deadLetter_keeps {S : Type} [Tables S] (ref : TableRef S Int64 JobRow)
    (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    {db : S} {id : Int64} {raw : JobRow} {lease' : Int64} {note' : String}
    (hwell : IdWell ref db)
    (hget : (ref.getMap db).get id = some raw)
    (hbad : q.decodeJobRow raw = none) :
    let dl : JobRow := { raw with status := Status.failed.code, lease := lease', note := note' }
    let db' := ((ref.replaceOp dl).eval db).2
    IdWell ref db' ∧ (∀ run w, q.HasM ref db run w → q.HasM ref db' run w) := by
  have hrid : raw.id = id := hwell id raw hget
  let dl : JobRow := { raw with status := Status.failed.code, lease := lease', note := note' }
  have hrk : ref.codec.key.keyOf dl = id := by rw [hkey]; exact hrid
  simp only [TableRef.replaceOp]
  split
  · exact ⟨hwell, fun _ _ h => h⟩
  · constructor
    · intro k r hr
      rw [TableRef.get_set, hrk, TableMap.get_update_snd] at hr
      by_cases hkid : k = id
      · subst hkid
        simp only [beq_self_eq_true, ↓reduceIte, hget, Option.map_some, Option.some.injEq] at hr
        subst hr; exact hrid
      · have hne : (k == id) = false := beq_eq_false_iff_ne.mpr hkid
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hr
        exact hwell k r hr
    · intro run w ⟨raw₀, j₀, hg₀, hd₀, hid₀, hw₀, hruns₀, honce₀⟩
      by_cases hkeq : run.job = id
      · rw [hkeq] at hg₀
        rw [hget, Option.some.injEq] at hg₀; subst hg₀
        rw [hbad] at hd₀; cases hd₀
      · refine ⟨raw₀, j₀, ?_, hd₀, hid₀, hw₀, hruns₀, honce₀⟩
        have hne : (run.job == id) = false := beq_eq_false_iff_ne.mpr hkeq
        rw [TableRef.get_set, hrk, TableMap.get_update_snd, hne]
        exact hg₀

theorem listDueM_keeps {S E : Type} [Tables S] (ref : TableRef S Int64 JobRow) (now_ms : Int64) (limit : Nat)
    (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms)
    (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) = ref.codec.of.toRow { r with due_ms := d })
    (hdueValid : 3 < ref.table.columns.length)
    (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status)
    (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) = ref.codec.of.toRow { r with status := s })
    (hstValid : 4 < ref.table.columns.length) :
    q.KeepsM ref (q.listDueM (eff := .write) (E := E) ref now_ms limit
      hdueGet hdueSet hdueValid hstGet hstSet hstValid) := by
  intro m ids i db a db' i' hwell hrun
  unfold listDueM at hrun
  rw [DbM.bind_eq, dbm_run_bind] at hrun
  simp only [TableRef.scanWhere, TableRef.scanWhereOp, DbM.pure_eq, DbM.run,
    Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl, -⟩ := hrun
  exact ⟨hwell, fun _ _ h => h⟩

theorem claimM_keeps [q.payload.Lawful] {S E : Type} [Tables S] (ref : TableRef S Int64 JobRow)
    (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    (cfg : Config) (id now_ms : Int64) :
    q.KeepsM ref (q.claimM (E := E) ref cfg id now_ms) := by
  intro m ids i db a db' i' hwell hrun
  unfold claimM at hrun
  rw [DbM.bind_eq, dbm_run_bind] at hrun
  simp only [TableRef.get, TableRef.getOp, DbM.run] at hrun
  cases hget : (ref.getMap db).get id with
  | none =>
    simp only [hget, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨-, rfl, -⟩ := hrun
    exact ⟨hwell, fun _ _ h => h⟩
  | some raw =>
    simp only [hget] at hrun
    cases hdec : q.decodeJobRow raw with
    | some j =>
      simp only [hdec] at hrun
      split at hrun
      · split at hrun
        · rw [run_discard_replace] at hrun
          simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
          obtain ⟨-, rfl, -⟩ := hrun
          exact q.replace_same_keeps ref hkey hwell hget hdec (claimed_same cfg now_ms j)
        · split at hrun
          · rw [run_discard_replace] at hrun
            simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
            obtain ⟨-, rfl, -⟩ := hrun
            have hs : j.Same { cfg.claimed now_ms j with note := "" } := by
              have h := claimed_same cfg now_ms j
              exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
            exact q.replace_same_keeps ref hkey hwell hget hdec hs
          · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
            obtain ⟨-, rfl, -⟩ := hrun
            exact ⟨hwell, fun _ _ h => h⟩
      · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
        obtain ⟨-, rfl, -⟩ := hrun
        exact ⟨hwell, fun _ _ h => h⟩
    | none =>
      simp only [hdec] at hrun
      split at hrun
      · split at hrun
        · rw [run_discard_replace] at hrun
          simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
          obtain ⟨-, rfl, -⟩ := hrun
          exact q.replace_deadLetter_keeps ref hkey hwell hget hdec
        · split at hrun
          · rw [run_discard_replace] at hrun
            simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
            obtain ⟨-, rfl, -⟩ := hrun
            exact q.replace_deadLetter_keeps ref hkey hwell hget hdec
          · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
            obtain ⟨-, rfl, -⟩ := hrun
            exact ⟨hwell, fun _ _ h => h⟩
      · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
        obtain ⟨-, rfl, -⟩ := hrun
        exact ⟨hwell, fun _ _ h => h⟩

theorem finishM_keeps [q.payload.Lawful] {S E : Type} [Tables S] (ref : TableRef S Int64 JobRow)
    (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    (cfg : Config) (id lease now_ms : Int64) (v : Verdict) :
    q.KeepsM ref (q.finishM (E := E) ref cfg id lease now_ms v) := by
  intro m ids i db a db' i' hwell hrun
  unfold finishM finishWithM at hrun
  rw [DbM.bind_eq, dbm_run_bind] at hrun
  simp only [TableRef.get, TableRef.getOp, DbM.run] at hrun
  cases hget : (ref.getMap db).get id with
  | none =>
    simp only [hget, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨-, rfl, -⟩ := hrun
    exact ⟨hwell, fun _ _ h => h⟩
  | some raw =>
    simp only [hget] at hrun
    cases hdec : q.decodeJobRow raw with
    | none =>
      simp only [hdec, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨-, rfl, -⟩ := hrun
      exact ⟨hwell, fun _ _ h => h⟩
    | some j =>
      simp only [hdec] at hrun
      split at hrun
      · have hrunRep : ∀ (jnext : Job W), j.Same jnext →
            ((ref.replace (E := E) (q.encodeJobRow jnext)) >>= fun ok =>
              if ok = true then (pure () : TxnME S E Unit) >>= fun _ => pure ok else pure ok).run m ids i db =
              .ok (a, db', i') →
            IdWell ref db' ∧ ∀ run w, q.HasM ref db run w → q.HasM ref db' run w := by
          intro jnext hsame hrep
          rw [DbM.bind_eq, dbm_run_bind] at hrep
          simp only [TableRef.replace, DbM.run] at hrep
          cases hb : ((ref.replaceOp (q.encodeJobRow jnext)).eval db).1 <;>
            (simp only [hb, Bool.false_eq_true, ↓reduceIte, DbM.bind_eq, DbM.pure_eq, DbM.run,
              Except.ok.injEq, Prod.mk.injEq] at hrep
             obtain ⟨-, rfl, -⟩ := hrep
             exact q.replace_same_keeps ref hkey hwell hget hdec hsame)
        by_cases ha1 : q.table.admits (JobRow.toRow (q.encodeJobRow (cfg.finished now_ms j v))) = true
        · simp only [ha1, ↓reduceIte] at hrun
          exact hrunRep _ (finished_same cfg now_ms j v) hrun
        · simp only [ha1, Bool.false_eq_true, ↓reduceIte] at hrun
          by_cases ha2 : q.table.admits (JobRow.toRow (q.encodeJobRow { cfg.finished now_ms j v with note := "" })) = true
          · simp only [ha2, ↓reduceIte] at hrun
            have hs : j.Same { cfg.finished now_ms j v with note := "" } := by
              have h := finished_same cfg now_ms j v
              exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
            exact hrunRep _ hs hrun
          · simp only [ha2, Bool.false_eq_true, ↓reduceIte, DbM.pure_eq, DbM.run,
              Except.ok.injEq, Prod.mk.injEq] at hrun
            obtain ⟨-, rfl, -⟩ := hrun
            exact ⟨hwell, fun _ _ h => h⟩
      · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
        obtain ⟨-, rfl, -⟩ := hrun
        exact ⟨hwell, fun _ _ h => h⟩

theorem finishAllM_keeps [q.payload.Lawful] {S E : Type} [Tables S] (ref : TableRef S Int64 JobRow)
    (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    (cfg : Config) (now_ms : Int64) (os : List Outcome) :
    q.KeepsM ref (q.finishAllM (E := E) ref cfg now_ms os) := by
  induction os with
  | nil =>
    intro _ _ _ _ _ _ _ hwell hrun
    simp only [finishAllM, finishAllWithM, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨-, rfl, -⟩ := hrun
    exact ⟨hwell, fun _ _ h => h⟩
  | cons o rest ih =>
    intro m ids i db a db' i' hwell hrun
    unfold finishAllM finishAllWithM at hrun
    rw [DbM.bind_eq, dbm_run_bind] at hrun
    cases h1 : (q.finishWithM (E := E) ref cfg (fun _ _ => pure ()) o.id o.lease now_ms o.verdict).run m ids i db with
    | error _ => simp [h1] at hrun
    | ok res1 =>
      rcases res1 with ⟨c1, db1, i1⟩
      simp only [h1] at hrun
      obtain ⟨hwell1, hk1⟩ := q.finishM_keeps ref hkey cfg o.id o.lease now_ms o.verdict m ids i db c1 db1 i1 hwell h1
      rw [DbM.bind_eq, dbm_run_bind] at hrun
      cases h2 : (q.finishAllWithM (E := E) ref cfg (fun _ _ => pure ()) now_ms rest).run m ids i1 db1 with
      | error _ => rw [h2] at hrun; cases hrun
      | ok res2 =>
        rcases res2 with ⟨cs, db2, i2⟩
        rw [h2] at hrun
        simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
        obtain ⟨-, rfl, -⟩ := hrun
        obtain ⟨hwell2, hk2⟩ := ih m ids i1 db1 cs db2 i2 hwell1 h2
        exact ⟨hwell2, fun run w hh => hk2 run w (hk1 run w hh)⟩

theorem handlerM_keeps [q.payload.Lawful] {S E : Type} [Tables S] (ref : TableRef S Int64 JobRow)
    (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    (cfg : Config)
    (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms)
    (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) = ref.codec.of.toRow { r with due_ms := d })
    (hdueValid : 3 < ref.table.columns.length)
    (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status)
    (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) = ref.codec.of.toRow { r with status := s })
    (hstValid : 4 < ref.table.columns.length) (r : Req) :
    q.KeepsM ref (q.handlerM (E := E) ref cfg hdueGet hdueSet hdueValid hstGet hstSet hstValid r) := by
  cases r with
  | due now limit =>
    intro m ids i db a db' i' hwell hrun
    simp only [handlerM, handlerWithM, listDueM, dbm_run_map, DbM.bind_eq, dbm_run_bind,
      TableRef.scanWhere, TableRef.scanWhereOp, DbM.pure_eq, DbM.run, Except.map,
      Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨-, rfl, -⟩ := hrun
    exact ⟨hwell, fun _ _ h => h⟩
  | claim id now =>
    intro m ids i db a db' i' hwell hrun
    simp only [handlerM, handlerWithM, dbm_run_map] at hrun
    cases h : (q.claimM (E := E) ref cfg id now).run m ids i db with
    | error _ => simp [h, Except.map] at hrun
    | ok res =>
      rcases res with ⟨opt, db₁, i₁⟩
      simp only [h, Except.map, Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨-, rfl, -⟩ := hrun
      exact q.claimM_keeps ref hkey cfg id now m ids i db opt db₁ i₁ hwell h
  | finish now os =>
    intro m ids i db a db' i' hwell hrun
    simp only [handlerM, handlerWithM, dbm_run_map] at hrun
    cases h : (q.finishAllWithM (E := E) ref cfg (fun _ _ => pure ()) now os).run m ids i db with
    | error _ => simp [h, Except.map] at hrun
    | ok res =>
      rcases res with ⟨bs, db₁, i₁⟩
      simp only [h, Except.map, Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨-, rfl, -⟩ := hrun
      exact q.finishAllM_keeps ref hkey cfg now os m ids i db bs db₁ i₁ hwell h

theorem claimed_runs (cfg : Config) (now : Int64) (j : Job W) :
    (cfg.claimed now j).runs = j.runs := by
  unfold Config.claimed; split <;> rfl

/-- **A committed `claimM` answers a job the post-state holds (`DbM`).** -/
theorem claimM_has [q.payload.Lawful] {S E : Type} [Tables S] (ref : TableRef S Int64 JobRow)
    (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    (cfg : Config) (id now_ms : Int64) (m : Moment) (ids : Nat → Int64) (i : Nat)
    {db db' : S} {j' : Job W} {i' : Nat}
    (hwell : IdWell ref db)
    (hrun : (q.claimM (E := E) ref cfg id now_ms).run m ids i db = .ok (some j', db', i')) :
    q.HasM ref db' j'.run j'.work := by
  have hstep : ∀ {raw : JobRow} {j j1 : Job W},
      (ref.getMap db).get id = some raw →
      q.decodeJobRow raw = some j →
      j.Same j1 →
      j1.runs = j.runs →
      ((discard (ref.replace (q.encodeJobRow j1)) : TxnME S E Unit) >>= fun _ =>
        (pure (if j1.status = .pending then some j1 else none) : TxnME S E (Option (Job W)))).run m ids i db =
        .ok (some j', db', i') →
      q.HasM ref db' j'.run j'.work := by
    intro raw j j1 hget hdec hsame hruns h
    rw [run_discard_replace] at h
    simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨hopt, rfl, -⟩ := h
    split at hopt
    · have hj' : j' = j1 := (Option.some.inj hopt).symm
      subst hj'
      have hjid : j.id = id := (q.decodeJobRow_id hdec).trans (hwell id raw hget)
      have hhas0 : q.HasM ref db j.run j.work :=
        ⟨raw, j, by simpa [Job.run, hjid] using hget, hdec, rfl, rfl, Int64.le_refl _, fun _ => rfl⟩
      have hk := (q.replace_same_keeps ref hkey hwell hget hdec hsame).2 j.run j.work hhas0
      have hrun_eq : j'.run = j.run := by
        simp [Job.run, hsame.1, hruns]
      rw [hrun_eq, hsame.2.2.1]
      exact hk
    · cases hopt
  unfold claimM at hrun
  rw [DbM.bind_eq, dbm_run_bind] at hrun
  simp only [TableRef.get, TableRef.getOp, DbM.run] at hrun
  cases hget : (ref.getMap db).get id with
  | none => simp [hget, DbM.pure_eq, DbM.run] at hrun
  | some raw =>
    simp only [hget] at hrun
    cases hdec : q.decodeJobRow raw with
    | none =>
      simp only [hdec] at hrun
      split at hrun
      · split at hrun
        · rw [run_discard_replace] at hrun; simp [DbM.pure_eq, DbM.run] at hrun
        · split at hrun
          · rw [run_discard_replace] at hrun; simp [DbM.pure_eq, DbM.run] at hrun
          · simp [DbM.pure_eq, DbM.run] at hrun
      · simp [DbM.pure_eq, DbM.run] at hrun
    | some j =>
      simp only [hdec] at hrun
      split at hrun
      · split at hrun
        · exact hstep hget hdec (claimed_same cfg now_ms j) (claimed_runs cfg now_ms j) hrun
        · split at hrun
          · have hs : j.Same { cfg.claimed now_ms j with note := "" } := by
              have h := claimed_same cfg now_ms j
              exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
            exact hstep hget hdec hs (claimed_runs cfg now_ms j) hrun
          · simp [DbM.pure_eq, DbM.run] at hrun
      · simp [DbM.pure_eq, DbM.run] at hrun

private theorem replace_same_fixed_once [q.payload.Lawful] {S : Type} [Tables S] (ref : TableRef S Int64 JobRow)
    {db : S} {id : Int64} {raw : JobRow} {j j' : Job W}
    (hget : (ref.getMap db).get id = some raw)
    (hdec : q.decodeJobRow raw = some j)
    (hfixed : q.FixedM ref Once db)
    (hsame : j.Same j') :
    q.FixedM ref Once ((ref.replaceOp (q.encodeJobRow j')).eval db).2 := by
  simp only [TableRef.replaceOp]
  split
  · exact hfixed
  · intro k r j₀ hr hd₀
    rw [TableRef.get_set, TableMap.get_update_snd] at hr
    by_cases hk : k = ref.codec.key.keyOf (q.encodeJobRow j')
    · subst hk
      simp only [beq_self_eq_true, ↓reduceIte] at hr
      cases hget' : (ref.getMap db).get (ref.codec.key.keyOf (q.encodeJobRow j')) with
      | none => simp [hget'] at hr
      | some raw' =>
        simp only [hget', Option.map_some, Option.some.injEq] at hr
        subst hr
        rw [q.decodeJobRow_encodeJobRow, Option.some.injEq] at hd₀
        subst hd₀
        exact hsame.2.2.2.1.trans (hfixed id raw j hget hdec)
    · have hne : (k == ref.codec.key.keyOf (q.encodeJobRow j')) = false := beq_eq_false_iff_ne.mpr hk
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hr
      exact hfixed k r j₀ hr hd₀

private theorem replace_deadLetter_fixed_once {S : Type} [Tables S] (ref : TableRef S Int64 JobRow)
    {db : S} {raw : JobRow} {lease' : Int64} {note' : String}
    (hbad : q.decodeJobRow raw = none)
    (hst : raw.status = Status.pending.code)
    (hfixed : q.FixedM ref Once db) :
    q.FixedM ref Once ((ref.replaceOp { raw with status := Status.failed.code, lease := lease', note := note' }).eval db).2 := by
  simp only [TableRef.replaceOp]
  split
  · exact hfixed
  · intro k r j₀ hr hd₀
    rw [TableRef.get_set, TableMap.get_update_snd] at hr
    by_cases hk : k = ref.codec.key.keyOf { raw with status := Status.failed.code, lease := lease', note := note' }
    · subst hk
      simp only [beq_self_eq_true, ↓reduceIte] at hr
      cases hget' : (ref.getMap db).get (ref.codec.key.keyOf { raw with status := Status.failed.code, lease := lease', note := note' }) with
      | none => simp [hget'] at hr
      | some _ =>
        simp only [hget', Option.map_some, Option.some.injEq] at hr
        subst hr
        rw [q.decodeJobRow_deadLetter_none hbad hst] at hd₀
        cases hd₀
    · have hne : (k == ref.codec.key.keyOf { raw with status := Status.failed.code, lease := lease', note := note' }) = false :=
        beq_eq_false_iff_ne.mpr hk
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hr
      exact hfixed k r j₀ hr hd₀

theorem claimM_fixed_once [q.payload.Lawful] {S E : Type} [Tables S] (ref : TableRef S Int64 JobRow)
    (cfg : Config) (id now_ms : Int64) :
    q.KeepsFixedM ref Once (q.claimM (E := E) ref cfg id now_ms) := by
  intro m ids i db a db' i' hfixed hrun
  unfold claimM at hrun
  rw [DbM.bind_eq, dbm_run_bind] at hrun
  simp only [TableRef.get, TableRef.getOp, DbM.run] at hrun
  cases hget : (ref.getMap db).get id with
  | none =>
    simp only [hget, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
    exact hrun.2.1 ▸ hfixed
  | some raw =>
    simp only [hget] at hrun
    cases hdec : q.decodeJobRow raw with
    | some j =>
      simp only [hdec] at hrun
      split at hrun
      · split at hrun
        · rw [run_discard_replace] at hrun
          simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
          obtain ⟨-, rfl, -⟩ := hrun
          exact q.replace_same_fixed_once ref hget hdec hfixed (claimed_same cfg now_ms j)
        · split at hrun
          · rw [run_discard_replace] at hrun
            simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
            obtain ⟨-, rfl, -⟩ := hrun
            have hs : j.Same { cfg.claimed now_ms j with note := "" } := by
              have h := claimed_same cfg now_ms j
              exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
            exact q.replace_same_fixed_once ref hget hdec hfixed hs
          · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
            exact hrun.2.1 ▸ hfixed
      · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
        exact hrun.2.1 ▸ hfixed
    | none =>
      simp only [hdec] at hrun
      split at hrun
      · next hpend =>
        split at hrun
        · rw [run_discard_replace] at hrun
          simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
          obtain ⟨-, rfl, -⟩ := hrun
          exact q.replace_deadLetter_fixed_once ref hdec hpend.1 hfixed
        · split at hrun
          · rw [run_discard_replace] at hrun
            simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
            obtain ⟨-, rfl, -⟩ := hrun
            exact q.replace_deadLetter_fixed_once ref hdec hpend.1 hfixed
          · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
            exact hrun.2.1 ▸ hfixed
      · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
        exact hrun.2.1 ▸ hfixed

theorem finishM_fixed_once [q.payload.Lawful] {S E : Type} [Tables S] (ref : TableRef S Int64 JobRow)
    (cfg : Config) (id lease now_ms : Int64) (v : Verdict) :
    q.KeepsFixedM ref Once (q.finishM (E := E) ref cfg id lease now_ms v) := by
  intro m ids i db a db' i' hfixed hrun
  unfold finishM finishWithM at hrun
  rw [DbM.bind_eq, dbm_run_bind] at hrun
  simp only [TableRef.get, TableRef.getOp, DbM.run] at hrun
  cases hget : (ref.getMap db).get id with
  | none =>
    simp only [hget, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
    exact hrun.2.1 ▸ hfixed
  | some raw =>
    simp only [hget] at hrun
    cases hdec : q.decodeJobRow raw with
    | none =>
      simp only [hdec, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
      exact hrun.2.1 ▸ hfixed
    | some j =>
      simp only [hdec] at hrun
      split at hrun
      · have hrunRep : ∀ (jnext : Job W), j.Same jnext →
            ((ref.replace (E := E) (q.encodeJobRow jnext)) >>= fun ok =>
              if ok = true then (pure () : TxnME S E Unit) >>= fun _ => pure ok else pure ok).run m ids i db =
              .ok (a, db', i') →
            q.FixedM ref Once db' := by
          intro jnext hsame hrep
          rw [DbM.bind_eq, dbm_run_bind] at hrep
          simp only [TableRef.replace, DbM.run] at hrep
          cases hb : ((ref.replaceOp (q.encodeJobRow jnext)).eval db).1 <;>
            (simp only [hb, Bool.false_eq_true, ↓reduceIte, DbM.bind_eq, DbM.pure_eq, DbM.run,
              Except.ok.injEq, Prod.mk.injEq] at hrep
             obtain ⟨-, rfl, -⟩ := hrep
             exact q.replace_same_fixed_once ref hget hdec hfixed hsame)
        by_cases ha1 : q.table.admits (JobRow.toRow (q.encodeJobRow (cfg.finished now_ms j v))) = true
        · simp only [ha1, ↓reduceIte] at hrun
          exact hrunRep _ (finished_same cfg now_ms j v) hrun
        · simp only [ha1, Bool.false_eq_true, ↓reduceIte] at hrun
          by_cases ha2 : q.table.admits (JobRow.toRow (q.encodeJobRow { cfg.finished now_ms j v with note := "" })) = true
          · simp only [ha2, ↓reduceIte] at hrun
            have hs : j.Same { cfg.finished now_ms j v with note := "" } := by
              have h := finished_same cfg now_ms j v
              exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
            exact hrunRep _ hs hrun
          · simp only [ha2, Bool.false_eq_true, ↓reduceIte, DbM.pure_eq, DbM.run,
              Except.ok.injEq, Prod.mk.injEq] at hrun
            exact hrun.2.1 ▸ hfixed
      · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
        exact hrun.2.1 ▸ hfixed

theorem finishAllM_fixed_once [q.payload.Lawful] {S E : Type} [Tables S] (ref : TableRef S Int64 JobRow)
    (cfg : Config) (now_ms : Int64) (os : List Outcome) :
    q.KeepsFixedM ref Once (q.finishAllM (E := E) ref cfg now_ms os) := by
  induction os with
  | nil =>
    intro _ _ _ _ _ _ _ hfixed hrun
    simp only [finishAllM, finishAllWithM, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
    exact hrun.2.1 ▸ hfixed
  | cons o rest ih =>
    intro m ids i db a db' i' hfixed hrun
    unfold finishAllM finishAllWithM at hrun
    rw [DbM.bind_eq, dbm_run_bind] at hrun
    cases h1 : (q.finishWithM (E := E) ref cfg (fun _ _ => pure ()) o.id o.lease now_ms o.verdict).run m ids i db with
    | error _ => simp [h1] at hrun
    | ok res1 =>
      rcases res1 with ⟨c1, db1, i1⟩
      simp only [h1] at hrun
      have hf1 := q.finishM_fixed_once ref cfg o.id o.lease now_ms o.verdict m ids i db c1 db1 i1 hfixed h1
      rw [DbM.bind_eq, dbm_run_bind] at hrun
      cases h2 : (q.finishAllWithM (E := E) ref cfg (fun _ _ => pure ()) now_ms rest).run m ids i1 db1 with
      | error _ => rw [h2] at hrun; cases hrun
      | ok res2 =>
        rcases res2 with ⟨cs, db2, i2⟩
        rw [h2] at hrun
        simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
        obtain ⟨-, rfl, -⟩ := hrun
        exact ih m ids i1 db1 cs db2 i2 hf1 h2

theorem handlerM_fixed_once [q.payload.Lawful] {S E : Type} [Tables S] (ref : TableRef S Int64 JobRow)
    (cfg : Config)
    (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms)
    (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) = ref.codec.of.toRow { r with due_ms := d })
    (hdueValid : 3 < ref.table.columns.length)
    (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status)
    (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) = ref.codec.of.toRow { r with status := s })
    (hstValid : 4 < ref.table.columns.length) (r : Req) :
    q.KeepsFixedM ref Once (q.handlerM (E := E) ref cfg hdueGet hdueSet hdueValid hstGet hstSet hstValid r) := by
  cases r with
  | due now limit =>
    intro m ids i db a db' i' hfixed hrun
    simp only [handlerM, handlerWithM, listDueM, dbm_run_map, DbM.bind_eq, dbm_run_bind,
      TableRef.scanWhere, TableRef.scanWhereOp, DbM.pure_eq, DbM.run, Except.map,
      Except.ok.injEq, Prod.mk.injEq] at hrun
    exact hrun.2.1 ▸ hfixed
  | claim id now =>
    intro m ids i db a db' i' hfixed hrun
    simp only [handlerM, handlerWithM, dbm_run_map] at hrun
    cases h : (q.claimM (E := E) ref cfg id now).run m ids i db with
    | error _ => simp [h, Except.map] at hrun
    | ok res =>
      rcases res with ⟨opt, db₁, i₁⟩
      simp only [h, Except.map, Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨-, rfl, -⟩ := hrun
      exact q.claimM_fixed_once ref cfg id now m ids i db opt db₁ i₁ hfixed h
  | finish now os =>
    intro m ids i db a db' i' hfixed hrun
    simp only [handlerM, handlerWithM, dbm_run_map] at hrun
    cases h : (q.finishAllWithM (E := E) ref cfg (fun _ _ => pure ()) now os).run m ids i db with
    | error _ => simp [h, Except.map] at hrun
    | ok res =>
      rcases res with ⟨bs, db₁, i₁⟩
      simp only [h, Except.map, Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨-, rfl, -⟩ := hrun
      exact q.finishAllM_fixed_once ref cfg now os m ids i db bs db₁ i₁ hfixed h

/-! ## Multi-worker lease uniqueness (`claims_nodup` on `DbM.Store.outside`) -/

/-- Upper bound on the number of lease increments one request may perform. -/
def reqBumps {Q : Type} : Q ⊕ Req → Nat
  | .inl _ => 0
  | .inr (.due _ _) => 0
  | .inr (.claim _ _) => 1
  | .inr (.finish _ os) => os.length

def eventBumps {In Out E Q A : Type} (port : DbM.Store.Port In Out E (Q ⊕ Req) (A ⊕ Ans W)) :
    Out ⊕ In → Nat
  | .inl out => match port.call out with
    | some c => reqBumps c.request
    | none => 0
  | .inr _ => 0

def totalBumps {In Out E Q A : Type} (port : DbM.Store.Port In Out E (Q ⊕ Req) (A ⊕ Ans W))
    (tr : List (Out ⊕ In)) : Nat :=
  (tr.map (eventBumps port)).sum

def claimedReplies {In Out E Q A : Type} (port : DbM.Store.Port In Out E (Q ⊕ Req) (A ⊕ Ans W))
    (tr : List (Out ⊕ In)) : List (Int64 × Int64) :=
  tr.filterMap fun
    | .inr x => match port.replied x with
      | some ⟨_, .ok (.inr (.claimed (some j)))⟩ => some (j.id, j.lease)
      | _ => none
    | .inl _ => none

def doneClaims {E A : Type} (done : List (Nat × Db.Outcome E (A ⊕ Ans W))) : List (Int64 × Int64) :=
  done.filterMap fun
    | (_, .ok (.inr (.claimed (some j)))) => some (j.id, j.lease)
    | _ => none

def worldBudget {S E Q A : Type} (w : DbM.Store.World S E (Q ⊕ Req) (A ⊕ Ans W)) : Nat :=
  (w.pending.map fun c => reqBumps c.request).sum + (w.lost.map fun c => reqBumps c.request).sum

/-- Every stored row in `ref` has a non-negative lease bounded by `B`. -/
def LeaseBoundM {S : Type} [Tables S] (ref : TableRef S Int64 JobRow) (B : Nat) (db : S) : Prop :=
  ∀ id raw, (ref.getMap db).get id = some raw → 0 ≤ raw.lease.toInt ∧ raw.lease.toInt ≤ B

/-- No existing row's lease decreases between `db` and `db'`. -/
def LeaseMonoM {S : Type} [Tables S] (ref : TableRef S Int64 JobRow) (db db' : S) : Prop :=
  ∀ id raw, (ref.getMap db).get id = some raw →
    ∃ raw', (ref.getMap db').get id = some raw' ∧ raw.lease.toInt ≤ raw'.lease.toInt

/-- No in-place replace keeping `id` and `key` collides on any unique index. -/
def KeyNoClashM {S : Type} [Tables S] (ref : TableRef S Int64 JobRow) (db : S) : Prop :=
  ∀ id raw r', (ref.getMap db).get id = some raw → r'.id = raw.id → r'.key = raw.key →
    ref.clashes (ref.getMap db) r' = false

/-- Application transactions preserve `IdWell`, `KeyNoClashM`, `LeaseMonoM`, and only add new jobs
with `lease = 0`. -/
def AppLeaseSafe {S E Q A : Type} [Tables S] (ref : TableRef S Int64 JobRow) (app : Q → TxnME S E A) : Prop :=
  ∀ q m ids i db a db' i', IdWell ref db → KeyNoClashM ref db →
    (app q).run m ids i db = .ok (a, db', i') →
    IdWell ref db' ∧ KeyNoClashM ref db' ∧ LeaseMonoM ref db db' ∧
      ∀ id raw', (ref.getMap db').get id = some raw' →
        (∃ raw, (ref.getMap db).get id = some raw ∧ raw'.lease = raw.lease) ∨ raw'.lease = 0

private theorem lease_inc_int {x : Int64} {B : Nat}
    (h0 : 0 ≤ x.toInt) (hB : x.toInt ≤ B) (hfit : B + 1 < 2 ^ 63) :
    (x + 1).toInt = x.toInt + 1 := by
  have h1 : (1 : Int64).toInt = 1 := by decide
  rw [Int64.toInt_add, h1, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem replace_lease_step {S : Type} [Tables S] (ref : TableRef S Int64 JobRow)
    (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    (hclash_same : ∀ m id raw r' v, m.get id = some raw → r'.id = raw.id → r'.key = raw.key →
      ref.clashes (m.update id (fun _ => r')).2 v = ref.clashes m v)
    {db : S} {id : Int64} {raw r' : JobRow} {B : Nat}
    (hwell : IdWell ref db) (hnc : KeyNoClashM ref db) (hlb : LeaseBoundM ref B db)
    (hfit : B + 1 < 2 ^ 63)
    (hget : (ref.getMap db).get id = some raw)
    (hid : r'.id = raw.id) (hkr : r'.key = raw.key)
    (hlease : r'.lease = raw.lease + 1) :
    let db' := ((ref.replaceOp r').eval db).2
    IdWell ref db' ∧ KeyNoClashM ref db' ∧ LeaseBoundM ref (B + 1) db' ∧ LeaseMonoM ref db db' ∧
      (ref.getMap db').get id = some r' := by
  have hrid : raw.id = id := hwell id raw hget
  have hrk : ref.codec.key.keyOf r' = id := by rw [hkey, hid, hrid]
  have hncl : ref.clashes (ref.getMap db) r' = false := hnc id raw r' hget hid hkr
  simp only [TableRef.replaceOp, hncl, Bool.false_eq_true, ↓reduceIte, hrk]
  have hget' : (ref.getMap (ref.setMap db ((ref.getMap db).update id fun _ => r').2)).get id = some r' := by
    simp only [TableRef.get_set, TableMap.get_update_snd, beq_self_eq_true, ↓reduceIte, hget]; rfl
  have hinc : r'.lease.toInt = raw.lease.toInt + 1 := by
    rw [hlease]
    exact lease_inc_int (hlb id raw hget).1 (hlb id raw hget).2 hfit
  refine ⟨?_, ?_, ?_, ?_, hget'⟩
  · intro k u hu
    rw [TableRef.get_set, TableMap.get_update_snd] at hu
    by_cases hk : k = id
    · subst k; simp only [beq_self_eq_true, ↓reduceIte, hget, Option.map_some, Option.some.injEq] at hu
      subst hu; exact hid.trans hrid
    · simp only [beq_eq_false_iff_ne.mpr hk, Bool.false_eq_true, ↓reduceIte] at hu
      exact hwell k u hu
  · intro k u v hu hvid hvkey
    rw [TableRef.get_set]
    rw [hclash_same _ id raw r' v hget hid hkr]
    rw [TableRef.get_set, TableMap.get_update_snd] at hu
    by_cases hk : k = id
    · subst k; simp only [beq_self_eq_true, ↓reduceIte, hget, Option.map_some, Option.some.injEq] at hu
      subst hu
      exact hnc id raw v hget (hvid.trans hid) (hvkey.trans hkr)
    · simp only [beq_eq_false_iff_ne.mpr hk, Bool.false_eq_true, ↓reduceIte] at hu
      exact hnc k u v hu hvid hvkey
  · intro k u hu
    rw [TableRef.get_set, TableMap.get_update_snd] at hu
    by_cases hk : k = id
    · subst k; simp only [beq_self_eq_true, ↓reduceIte, hget, Option.map_some, Option.some.injEq] at hu
      subst hu
      have hb := hlb id raw hget
      omega
    · simp only [beq_eq_false_iff_ne.mpr hk, Bool.false_eq_true, ↓reduceIte] at hu
      have hb := hlb k u hu
      omega
  · intro k u hu
    by_cases hk : k = id
    · subst k
      rw [hget, Option.some.injEq] at hu; subst hu
      exact ⟨r', hget', by omega⟩
    · refine ⟨u, ?_, Int.le_refl _⟩
      rw [TableRef.get_set, TableMap.get_update_snd, beq_eq_false_iff_ne.mpr hk]
      exact hu

private theorem claimM_lease_step {S E : Type} [Tables S] (ref : TableRef S Int64 JobRow)
    (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    (hclash_same : ∀ m id raw r' v, m.get id = some raw → r'.id = raw.id → r'.key = raw.key →
      ref.clashes (m.update id (fun _ => r')).2 v = ref.clashes m v)
    (cfg : Config) (id now_ms : Int64) (m : Moment) (ids : Nat → Int64) (i : Nat)
    {db db' : S} {opt : Option (Job W)} {i' B : Nat}
    (hwell : IdWell ref db) (hnc : KeyNoClashM ref db) (hlb : LeaseBoundM ref B db)
    (hfit : B + 1 < 2 ^ 63)
    (hrun : (q.claimM (E := E) ref cfg id now_ms).run m ids i db = .ok (opt, db', i')) :
    IdWell ref db' ∧ KeyNoClashM ref db' ∧ LeaseBoundM ref (B + 1) db' ∧ LeaseMonoM ref db db' ∧
      ∀ j', opt = some j' →
        (∃ raw', (ref.getMap db').get j'.id = some raw' ∧ raw'.lease = j'.lease) ∧
        (∀ raw, (ref.getMap db).get j'.id = some raw → raw.lease.toInt < j'.lease.toInt) := by
  have hnoop : IdWell ref db ∧ KeyNoClashM ref db ∧ LeaseBoundM ref (B + 1) db ∧ LeaseMonoM ref db db :=
    ⟨hwell, hnc, fun k u hu => by have := hlb k u hu; omega, fun k u hu => ⟨u, hu, Int.le_refl _⟩⟩
  have hstepJob : ∀ {raw : JobRow} {j j1 : Job W},
      (ref.getMap db).get id = some raw →
      q.decodeJobRow raw = some j →
      j1.id = raw.id → j1.key = raw.key → j1.lease = raw.lease + 1 →
      ((discard (ref.replace (q.encodeJobRow j1)) : TxnME S E Unit) >>= fun _ =>
        (pure (if j1.status = .pending then some j1 else none) : TxnME S E (Option (Job W)))).run m ids i db =
        .ok (opt, db', i') →
      IdWell ref db' ∧ KeyNoClashM ref db' ∧ LeaseBoundM ref (B + 1) db' ∧ LeaseMonoM ref db db' ∧
        ∀ j', opt = some j' →
          (∃ raw', (ref.getMap db').get j'.id = some raw' ∧ raw'.lease = j'.lease) ∧
          (∀ raw0, (ref.getMap db).get j'.id = some raw0 → raw0.lease.toInt < j'.lease.toInt) := by
    intro raw j j1 hget _ hid hkr hlease h
    rw [run_discard_replace] at h
    simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨hopt, rfl, -⟩ := h
    obtain ⟨hw', hnc', hlb', hmono', hget'⟩ :=
      replace_lease_step ref hkey hclash_same (r' := q.encodeJobRow j1) hwell hnc hlb hfit hget hid hkr hlease
    refine ⟨hw', hnc', hlb', hmono', fun j' hj' => ?_⟩
    subst hopt
    split at hj'
    · obtain rfl := Option.some.inj hj'
      have hjid : j1.id = id := hid.trans (hwell id raw hget)
      refine ⟨⟨q.encodeJobRow j1, hjid.symm ▸ hget', rfl⟩, fun raw0 hget0 => ?_⟩
      rw [hjid] at hget0
      rw [hget, Option.some.injEq] at hget0; subst hget0
      have hb := hlb id raw hget
      have hinc := lease_inc_int hb.1 hb.2 hfit
      rw [hlease, hinc]; omega
    · cases hj'
  have hclaimedProps : ∀ {raw : JobRow} {j : Job W}, q.decodeJobRow raw = some j →
      (cfg.claimed now_ms j).id = raw.id ∧ (cfg.claimed now_ms j).key = raw.key ∧
      (cfg.claimed now_ms j).lease = raw.lease + 1 := by
    intro raw j hdec
    unfold decodeJobRow at hdec
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hdec
    obtain ⟨_, _, _, _, rfl⟩ := hdec
    unfold Config.claimed; split <;> exact ⟨rfl, rfl, rfl⟩
  unfold claimM at hrun
  rw [DbM.bind_eq, dbm_run_bind] at hrun
  simp only [TableRef.get, TableRef.getOp, DbM.run] at hrun
  cases hget : (ref.getMap db).get id with
  | none =>
    simp only [hget, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl, -⟩ := hrun
    exact ⟨hnoop.1, hnoop.2.1, hnoop.2.2.1, hnoop.2.2.2, fun _ h => by cases h⟩
  | some raw =>
    simp only [hget] at hrun
    cases hdec : q.decodeJobRow raw with
    | some j =>
      simp only [hdec] at hrun
      obtain ⟨hid, hkr, hl⟩ := hclaimedProps hdec
      split at hrun
      · split at hrun
        · exact hstepJob (j1 := cfg.claimed now_ms j) hget hdec hid hkr hl hrun
        · split at hrun
          · exact hstepJob (j1 := { cfg.claimed now_ms j with note := "" }) hget hdec hid hkr hl hrun
          · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
            obtain ⟨rfl, rfl, -⟩ := hrun
            exact ⟨hnoop.1, hnoop.2.1, hnoop.2.2.1, hnoop.2.2.2, fun _ h => by cases h⟩
      · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl, -⟩ := hrun
        exact ⟨hnoop.1, hnoop.2.1, hnoop.2.2.1, hnoop.2.2.2, fun _ h => by cases h⟩
    | none =>
      simp only [hdec] at hrun
      split at hrun
      · split at hrun
        · rw [run_discard_replace] at hrun
          simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl, -⟩ := hrun
          obtain ⟨hw', hnc', hlb', hmono', -⟩ :=
            replace_lease_step ref hkey hclash_same
              (r' := { raw with status := Status.failed.code, lease := raw.lease + 1, note := cfg.clean "unreadable job payload" })
              hwell hnc hlb hfit hget rfl rfl rfl
          exact ⟨hw', hnc', hlb', hmono', fun _ h => by cases h⟩
        · split at hrun
          · rw [run_discard_replace] at hrun
            simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
            obtain ⟨rfl, rfl, -⟩ := hrun
            obtain ⟨hw', hnc', hlb', hmono', -⟩ :=
              replace_lease_step ref hkey hclash_same
                (r' := { raw with status := Status.failed.code, lease := raw.lease + 1, note := "" })
                hwell hnc hlb hfit hget rfl rfl rfl
            exact ⟨hw', hnc', hlb', hmono', fun _ h => by cases h⟩
          · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
            obtain ⟨rfl, rfl, -⟩ := hrun
            exact ⟨hnoop.1, hnoop.2.1, hnoop.2.2.1, hnoop.2.2.2, fun _ h => by cases h⟩
      · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl, -⟩ := hrun
        exact ⟨hnoop.1, hnoop.2.1, hnoop.2.2.1, hnoop.2.2.2, fun _ h => by cases h⟩

private theorem finishM_lease_step {S E : Type} [Tables S] (ref : TableRef S Int64 JobRow)
    (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    (hclash_same : ∀ m id raw r' v, m.get id = some raw → r'.id = raw.id → r'.key = raw.key →
      ref.clashes (m.update id (fun _ => r')).2 v = ref.clashes m v)
    (cfg : Config) (id lease now_ms : Int64) (v : Verdict) (m : Moment) (ids : Nat → Int64) (i : Nat)
    {db db' : S} {b : Bool} {i' B : Nat}
    (hwell : IdWell ref db) (hnc : KeyNoClashM ref db) (hlb : LeaseBoundM ref B db)
    (hfit : B + 1 < 2 ^ 63)
    (hrun : (q.finishM (E := E) ref cfg id lease now_ms v).run m ids i db = .ok (b, db', i')) :
    IdWell ref db' ∧ KeyNoClashM ref db' ∧ LeaseBoundM ref (B + 1) db' ∧ LeaseMonoM ref db db' := by
  have hnoop : IdWell ref db ∧ KeyNoClashM ref db ∧ LeaseBoundM ref (B + 1) db ∧ LeaseMonoM ref db db :=
    ⟨hwell, hnc, fun k u hu => by have := hlb k u hu; omega, fun k u hu => ⟨u, hu, Int.le_refl _⟩⟩
  have hfinProps : ∀ {raw : JobRow} {j : Job W}, q.decodeJobRow raw = some j →
      (cfg.finished now_ms j v).id = raw.id ∧ (cfg.finished now_ms j v).key = raw.key ∧
      (cfg.finished now_ms j v).lease = raw.lease + 1 := by
    intro raw j hdec
    have hprops : j.id = raw.id ∧ j.key = raw.key ∧ j.lease = raw.lease := by
      unfold decodeJobRow at hdec
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hdec
      obtain ⟨_, _, _, _, rfl⟩ := hdec
      exact ⟨rfl, rfl, rfl⟩
    unfold Config.finished
    cases v with
    | ok =>
      by_cases he : 0 < j.every_ms
      · simp only [he, ↓reduceIte]
        by_cases hr : j.runs < Int64.maxValue <;> simp [hr, hprops]
      · simp [he, hprops]
    | retry _ =>
      by_cases hs : cfg.spent j <;> simp [hs, hprops]
    | fatal _ => simp [hprops]
  unfold finishM finishWithM at hrun
  rw [DbM.bind_eq, dbm_run_bind] at hrun
  simp only [TableRef.get, TableRef.getOp, DbM.run] at hrun
  cases hget : (ref.getMap db).get id with
  | none =>
    simp only [hget, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨-, rfl, -⟩ := hrun; exact hnoop
  | some raw =>
    simp only [hget] at hrun
    cases hdec : q.decodeJobRow raw with
    | none =>
      simp only [hdec, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨-, rfl, -⟩ := hrun; exact hnoop
    | some j =>
      simp only [hdec] at hrun
      obtain ⟨hid, hkr, hl⟩ := hfinProps hdec
      split at hrun
      · have hrunRep : ∀ (jnext : Job W), jnext.id = raw.id → jnext.key = raw.key → jnext.lease = raw.lease + 1 →
            ((ref.replace (E := E) (q.encodeJobRow jnext)) >>= fun ok =>
              if ok = true then (pure () : TxnME S E Unit) >>= fun _ => pure ok else pure ok).run m ids i db =
              .ok (b, db', i') →
            IdWell ref db' ∧ KeyNoClashM ref db' ∧ LeaseBoundM ref (B + 1) db' ∧ LeaseMonoM ref db db' := by
          intro jnext hnid hnkr hnl hrep
          rw [DbM.bind_eq, dbm_run_bind] at hrep
          simp only [TableRef.replace, DbM.run] at hrep
          cases hb : ((ref.replaceOp (q.encodeJobRow jnext)).eval db).1 <;>
            (simp only [hb, Bool.false_eq_true, ↓reduceIte, DbM.bind_eq, DbM.pure_eq, DbM.run,
              Except.ok.injEq, Prod.mk.injEq] at hrep
             obtain ⟨-, rfl, -⟩ := hrep
             obtain ⟨a1, a2, a3, a4, -⟩ :=
               replace_lease_step ref hkey hclash_same (r' := q.encodeJobRow jnext) hwell hnc hlb hfit hget hnid hnkr hnl
             exact ⟨a1, a2, a3, a4⟩)
        by_cases ha1 : q.table.admits (JobRow.toRow (q.encodeJobRow (cfg.finished now_ms j v))) = true
        · simp only [ha1, ↓reduceIte] at hrun
          exact hrunRep (cfg.finished now_ms j v) hid hkr hl hrun
        · simp only [ha1, Bool.false_eq_true, ↓reduceIte] at hrun
          by_cases ha2 : q.table.admits (JobRow.toRow (q.encodeJobRow { cfg.finished now_ms j v with note := "" })) = true
          · simp only [ha2, ↓reduceIte] at hrun
            exact hrunRep { cfg.finished now_ms j v with note := "" } hid hkr hl hrun
          · simp only [ha2, Bool.false_eq_true, ↓reduceIte, DbM.pure_eq, DbM.run,
              Except.ok.injEq, Prod.mk.injEq] at hrun
            obtain ⟨-, rfl, -⟩ := hrun; exact hnoop
      · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
        obtain ⟨-, rfl, -⟩ := hrun; exact hnoop

private theorem finishAllM_lease_step {S E : Type} [Tables S] (ref : TableRef S Int64 JobRow)
    (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    (hclash_same : ∀ m id raw r' v, m.get id = some raw → r'.id = raw.id → r'.key = raw.key →
      ref.clashes (m.update id (fun _ => r')).2 v = ref.clashes m v)
    (cfg : Config) (now_ms : Int64) (os : List Outcome) :
    ∀ m ids i db bs db' i' B,
      IdWell ref db → KeyNoClashM ref db → LeaseBoundM ref B db → B + os.length < 2 ^ 63 →
      (q.finishAllM (E := E) ref cfg now_ms os).run m ids i db = .ok (bs, db', i') →
      IdWell ref db' ∧ KeyNoClashM ref db' ∧ LeaseBoundM ref (B + os.length) db' ∧ LeaseMonoM ref db db' := by
  induction os with
  | nil =>
    intro _ _ _ _ _ _ _ _ hw hnc hlb _ hrun
    simp only [finishAllM, finishAllWithM, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨-, rfl, -⟩ := hrun
    exact ⟨hw, hnc, by simpa using hlb, fun k u hu => ⟨u, hu, Int.le_refl _⟩⟩
  | cons o rest ih =>
    intro m ids i db bs db' i' B hw hnc hlb hfit hrun
    unfold finishAllM finishAllWithM at hrun
    rw [DbM.bind_eq, dbm_run_bind] at hrun
    cases h1 : (q.finishWithM (E := E) ref cfg (fun _ _ => pure ()) o.id o.lease now_ms o.verdict).run m ids i db with
    | error _ => simp [h1] at hrun
    | ok res1 =>
      rcases res1 with ⟨c1, db1, i1⟩
      simp only [h1] at hrun
      obtain ⟨hw1, hnc1, hlb1, hmono1⟩ :=
        q.finishM_lease_step ref hkey hclash_same cfg o.id o.lease now_ms o.verdict m ids i hw hnc hlb
          (by simp only [List.length_cons] at hfit; omega) h1
      rw [DbM.bind_eq, dbm_run_bind] at hrun
      cases h2 : (q.finishAllWithM (E := E) ref cfg (fun _ _ => pure ()) now_ms rest).run m ids i1 db1 with
      | error _ => rw [h2] at hrun; cases hrun
      | ok res2 =>
        rcases res2 with ⟨cs, db2, i2⟩
        rw [h2] at hrun
        simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
        obtain ⟨-, rfl, -⟩ := hrun
        obtain ⟨hw2, hnc2, hlb2, hmono2⟩ :=
          ih m ids i1 db1 cs db2 i2 (B + 1) hw1 hnc1 hlb1
            (by simp only [List.length_cons] at hfit; omega) h2
        refine ⟨hw2, hnc2, ?_, fun k u hu => ?_⟩
        · intro k u hu
          have h := hlb2 k u hu
          simp only [List.length_cons]; omega
        · obtain ⟨u1, hu1, hle1⟩ := hmono1 k u hu
          obtain ⟨u2, hu2, hle2⟩ := hmono2 k u1 hu1
          exact ⟨u2, hu2, Int.le_trans hle1 hle2⟩

private theorem sum_map_erase {α : Type} [DecidableEq α] (f : α → Nat) {x : α} {xs : List α}
    (hx : x ∈ xs) : ((xs.erase x).map f).sum + f x = (xs.map f).sum := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.erase_cons]
    by_cases hyx : y = x
    · subst hyx; simp [Nat.add_comm]
    · have hne : (y == x) = false := beq_eq_false_iff_ne.mpr hyx
      have hx' : x ∈ ys := (List.mem_cons.mp hx).resolve_left (Ne.symm hyx)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      have := ih hx'
      omega

private theorem filterMap_erase_sublist {α β : Type} [DecidableEq α] (f : α → Option β) (x : α) (xs : List α) :
    ((xs.erase x).filterMap f).Sublist (xs.filterMap f) := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.erase_cons]
    by_cases hyx : y = x
    · subst hyx; simp only [beq_self_eq_true, ↓reduceIte, List.filterMap_cons]
      cases f y <;> simp [List.Sublist.cons]
    · simp only [beq_eq_false_iff_ne.mpr hyx, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons]
      cases f y
      · exact ih
      · exact List.Sublist.cons_cons _ ih

private theorem list_rev_ind {α : Type} {P : List α → Prop}
    (nil : P []) (snoc : ∀ xs x, P xs → P (xs ++ [x])) : ∀ xs, P xs := by
  intro xs
  have h : ∀ ys : List α, P ys.reverse := by
    intro ys
    induction ys with
    | nil => exact nil
    | cons y ys ih => rw [List.reverse_cons]; exact snoc ys.reverse y ih
  simpa using h xs.reverse

private theorem doneClaims_answer_nodup [DecidableEq W] {S E Q A : Type}
    [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]
    {w w' : DbM.Store.World S E (Q ⊕ Req) (A ⊕ Ans W)} {r : DbM.Store.Reply E (A ⊕ Ans W)}
    (hmem : w' ∈ w.answer r) :
    ∀ (hist : List (Int64 × Int64)),
      (hist ++ doneClaims w.done).Nodup →
      let hist' := match r.outcome with
        | .ok (.inr (.claimed (some j))) => hist ++ [(j.id, j.lease)]
        | _ => hist
      (hist' ++ doneClaims w'.done).Nodup ∧
      ∀ p ∈ doneClaims w'.done, p ∈ doneClaims w.done := by
  intro hist hnd
  have hsub : ∀ p ∈ doneClaims w'.done, p ∈ doneClaims w.done := by
    intro p hp
    simp only [doneClaims, List.mem_filterMap] at hp ⊢
    obtain ⟨x, hx, hfx⟩ := hp
    exact ⟨x, DbM.Store.world_answer_done hmem x hx, hfx⟩
  unfold DbM.Store.World.answer at hmem
  cases h : r.outcome with
  | ok a =>
    simp only [h] at hmem
    split at hmem
    · next hcon =>
      simp only [List.mem_singleton] at hmem; subst hmem
      have hmemd : (r.id, Db.Outcome.ok a) ∈ w.done := List.contains_iff_mem.mp hcon
      cases a with
      | inl ax =>
        refine ⟨?_, hsub⟩
        have hsl : (doneClaims (w.done.erase (r.id, .ok (.inl ax)))).Sublist (doneClaims w.done) :=
          filterMap_erase_sublist _ _ _
        exact hnd.sublist (List.Sublist.append (List.Sublist.refl _) hsl)
      | inr ans =>
        cases ans with
        | due ds =>
          refine ⟨?_, hsub⟩
          have hsl := filterMap_erase_sublist (fun x : Nat × Db.Outcome E (A ⊕ Ans W) =>
            match x with | (_, .ok (.inr (.claimed (some j)))) => some (j.id, j.lease) | _ => none)
            (r.id, Db.Outcome.ok (.inr (.due ds))) w.done
          exact hnd.sublist (List.Sublist.append (List.Sublist.refl _) hsl)
        | finished bs =>
          refine ⟨?_, hsub⟩
          have hsl := filterMap_erase_sublist (fun x : Nat × Db.Outcome E (A ⊕ Ans W) =>
            match x with | (_, .ok (.inr (.claimed (some j)))) => some (j.id, j.lease) | _ => none)
            (r.id, Db.Outcome.ok (.inr (.finished bs))) w.done
          exact hnd.sublist (List.Sublist.append (List.Sublist.refl _) hsl)
        | claimed opt =>
          cases opt with
          | none =>
            refine ⟨?_, hsub⟩
            have hsl := filterMap_erase_sublist (fun x : Nat × Db.Outcome E (A ⊕ Ans W) =>
              match x with | (_, .ok (.inr (.claimed (some j)))) => some (j.id, j.lease) | _ => none)
              (r.id, Db.Outcome.ok (.inr (.claimed none))) w.done
            exact hnd.sublist (List.Sublist.append (List.Sublist.refl _) hsl)
          | some j =>
            refine ⟨?_, hsub⟩
            have hperm : ∀ {α β : Type} [DecidableEq α] (g : α → Option β) (a : α) (b : β) (xs : List α),
                a ∈ xs → g a = some b → (b :: (xs.erase a).filterMap g).Perm (xs.filterMap g) := by
              intro α β _ g a b xs hma hga
              induction xs with
              | nil => cases hma
              | cons x rest ih =>
                simp only [List.erase_cons]
                by_cases hx : x = a
                · subst hx; simp [hga]
                · have hne : (x == a) = false := beq_eq_false_iff_ne.mpr hx
                  have hm' := (List.mem_cons.mp hma).resolve_left (Ne.symm hx)
                  simp only [hne, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons]
                  cases hgx : g x with
                  | none => exact ih hm'
                  | some p => exact (List.Perm.swap p b _).trans (List.Perm.cons p (ih hm'))
            have hperm' : ((j.id, j.lease) :: doneClaims (w.done.erase (r.id, .ok (.inr (.claimed (some j)))))).Perm
                (doneClaims w.done) := by
              unfold doneClaims
              apply hperm _ (r.id, .ok (.inr (.claimed (some j)))) (j.id, j.lease) w.done hmemd
              rfl
            have hnd' : (hist ++ (j.id, j.lease) :: doneClaims (w.done.erase (r.id, .ok (.inr (.claimed (some j)))))).Nodup :=
              (List.Perm.append_left hist hperm').nodup_iff.mpr hnd
            simpa [List.append_assoc] using hnd'
    · cases hmem
  | aborted _ =>
    simp only [h] at hmem
    split at hmem
    · simp only [List.mem_singleton] at hmem; subst hmem
      refine ⟨hnd.sublist (List.Sublist.append (List.Sublist.refl _) (filterMap_erase_sublist _ _ _)), hsub⟩
    · cases hmem
  | failed _ =>
    simp only [h] at hmem
    split at hmem
    · simp only [List.mem_singleton] at hmem; subst hmem; exact ⟨hnd, hsub⟩
    · split at hmem
      · simp only [List.mem_singleton] at hmem; subst hmem; exact ⟨hnd, hsub⟩
      · cases hmem
  | unknown _ =>
    simp only [h] at hmem
    split at hmem
    · simp only [List.mem_singleton] at hmem; subst hmem; exact ⟨hnd, hsub⟩
    · simp only [List.mem_singleton] at hmem; subst hmem
      refine ⟨hnd.sublist (List.Sublist.append (List.Sublist.refl _) (filterMap_erase_sublist _ _ _)), hsub⟩
    · split at hmem
      · simp only [List.mem_singleton] at hmem; subst hmem; exact ⟨hnd, hsub⟩
      · cases hmem

/-- **Multi-worker lease uniqueness (`DbM.Store.outside`).** In any trace accepted by
`DbM.Store.outside` running `app` beside `q.handlerM`, below `2 ^ 63` total lease increments,
no two committed claims ever answer the same `(job.id, job.lease)`. -/
theorem claims_nodup [DecidableEq W] {In Out S E Q A : Type} [Tables S]
    [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]
    (ref : TableRef S Int64 JobRow)
    (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    (hclash_same : ∀ m id raw r' v, m.get id = some raw → r'.id = raw.id → r'.key = raw.key →
      ref.clashes (m.update id (fun _ => r')).2 v = ref.clashes m v)
    (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms)
    (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) = ref.codec.of.toRow { r with due_ms := d })
    (hdueValid : 3 < ref.table.columns.length)
    (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status)
    (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) = ref.codec.of.toRow { r with status := s })
    (hstValid : 4 < ref.table.columns.length)
    {app : Q → TxnME S E A} (happ : AppLeaseSafe ref app)
    (jobsCfg : Config) (dbcfg : DbM.Store.Config)
    (port : DbM.Store.Port In Out E (Q ⊕ Req) (A ⊕ Ans W))
    {start : S} (hwell : IdWell ref start) (hnc : KeyNoClashM ref start) {M₀ : Nat}
    (hlease : LeaseBoundM ref M₀ start)
    {ctxs : Db.Call (Q ⊕ Req) → List DbM.Store.CallCtx}
    {tr : List (Out ⊕ In)}
    (hfit : M₀ + totalBumps (W := W) port tr < 2 ^ 63)
    {s : DbM.Store.State S E (Q ⊕ Req) (A ⊕ Ans W)}
    (exec : Q ⊕ Req → TxnME S E (A ⊕ Ans W))
    (hexec : exec = fun
      | .inl x => .inl <$> app x
      | .inr r => .inr <$> q.handlerM (E := E) ref jobsCfg hdueGet hdueSet hdueValid hstGet hstSet hstValid r)
    (hdb : (DbM.Store.outside dbcfg exec start port ctxs).after tr = some s) :
    (claimedReplies port tr).Nodup := by
  subst hexec
  let execFn : Q ⊕ Req → TxnME S E (A ⊕ Ans W) := fun
    | .inl x => .inl <$> app x
    | .inr r => .inr <$> q.handlerM (E := E) ref jobsCfg hdueGet hdueSet hdueValid hstGet hstSet hstValid r
  let GoodWorld (cap : Nat) (hist : List (Int64 × Int64)) (w : DbM.Store.World S E (Q ⊕ Req) (A ⊕ Ans W)) : Prop :=
    IdWell ref w.db ∧ KeyNoClashM ref w.db ∧
    (∃ B, B + worldBudget w ≤ cap ∧ LeaseBoundM ref B w.db) ∧
    (hist ++ doneClaims w.done).Nodup ∧
    (∀ p ∈ hist ++ doneClaims w.done, ∃ raw, (ref.getMap w.db).get p.1 = some raw ∧ p.2.toInt ≤ raw.lease.toInt)
  have heffects : ∀ cap hist w, cap < 2 ^ 63 → GoodWorld cap hist w →
      ∀ w' ∈ w.effects execFn ctxs, GoodWorld cap hist w' := by
    intro cap hist w hcap ⟨hw, hncw, ⟨B, hBcap, hlb⟩, hnd, hseen⟩ w' hmem
    unfold DbM.Store.World.effects at hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · simp only [List.mem_flatMap, List.mem_map] at h1
      obtain ⟨c, hc, ctx, _, rfl⟩ := h1
      have hwb : worldBudget { w with pending := w.pending.erase c } + reqBumps c.request = worldBudget w := by
        simp only [worldBudget]; have := sum_map_erase (fun x : Db.Call (Q ⊕ Req) => reqBumps x.request) hc; omega
      cases hrun : DbM.Store.World.runAt (execFn c.request) ctx w.db with
      | error e =>
        have hdoneEq : doneClaims (w.done ++ [(c.id, .aborted e)]) = doneClaims w.done := by
          simp [doneClaims]
        exact ⟨hw, hncw, ⟨B, by simp only [worldBudget] at hBcap hwb ⊢; omega, hlb⟩,
          by simpa [hdoneEq] using hnd, by simpa [hdoneEq] using hseen⟩
      | ok res =>
        rcases res with ⟨a, db', n'⟩
        have hmemo := DbM.runMemo_eq_run (execFn c.request) ctx.moment { next := ctx.baseId } 0 w.db (Nat.zero_le _)
        unfold DbM.Store.World.runAt at hrun
        rw [hrun] at hmemo
        have hr := hmemo.1.symm
        cases hreq : c.request with
        | inl x =>
          rw [hreq] at hr hwb
          simp only [execFn, dbm_run_map] at hr
          cases ha' : (app x).run ctx.moment ({ next := ctx.baseId } : DbM.IdMemo).stream 0 w.db with
          | error _ => rw [ha'] at hr; simp [Except.map] at hr
          | ok res' =>
            rcases res' with ⟨ax, db1, i1⟩
            rw [ha'] at hr
            simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hr
            obtain ⟨rfl, rfl, -⟩ := hr
            obtain ⟨hw', hnc', hmono', hnew⟩ := happ x ctx.moment _ 0 w.db ax db1 i1 hw hncw ha'
            have hlb' : LeaseBoundM ref B db1 := fun k u hu => by
              rcases hnew k u hu with ⟨raw0, hg0, hle0⟩ | hz
              · rw [hle0]; exact hlb k raw0 hg0
              · rw [hz]; have h0 : (0 : Int64).toInt = 0 := (by decide); exact ⟨by omega, by omega⟩
            have hdoneEq : doneClaims (w.done ++ [(c.id, .ok (.inl ax))]) = doneClaims w.done := by
              simp [doneClaims]
            refine ⟨hw', hnc', ⟨B, by simp only [worldBudget] at hBcap hwb ⊢; omega, hlb'⟩,
              by rw [hdoneEq]; exact hnd, ?_⟩
            rw [hdoneEq]
            intro p hp
            obtain ⟨raw0, hg0, hle0⟩ := hseen p hp
            obtain ⟨raw1, hg1, hle1⟩ := hmono' p.1 raw0 hg0
            exact ⟨raw1, hg1, Int.le_trans hle0 hle1⟩
        | inr r =>
          rw [hreq] at hr hwb
          simp only [execFn, dbm_run_map] at hr
          cases r with
          | due now limit =>
            simp only [handlerM, handlerWithM, listDueM, dbm_run_map, DbM.bind_eq, dbm_run_bind,
              TableRef.scanWhere, TableRef.scanWhereOp, DbM.pure_eq, DbM.run, Except.map,
              Except.ok.injEq, Prod.mk.injEq] at hr
            obtain ⟨rfl, rfl, -⟩ := hr
            have hdoneEq : ∀ ids', doneClaims (w.done ++ [(c.id, .ok (.inr (.due ids')))]) = doneClaims w.done :=
              fun _ => by simp [doneClaims]
            exact ⟨hw, hncw, ⟨B, by simp only [worldBudget] at hBcap hwb ⊢; omega, hlb⟩,
              by rw [hdoneEq]; exact hnd, by rw [hdoneEq]; exact hseen⟩
          | claim jid now =>
            simp only [handlerM, handlerWithM, dbm_run_map] at hr
            cases hc' : (q.claimM (E := E) ref jobsCfg jid now).run ctx.moment ({ next := ctx.baseId } : DbM.IdMemo).stream 0 w.db with
            | error _ => rw [hc'] at hr; simp [Except.map] at hr
            | ok res' =>
              rcases res' with ⟨opt, db1, i1⟩
              rw [hc'] at hr
              simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hr
              obtain ⟨rfl, rfl, -⟩ := hr
              have hB1 : B + 1 < 2 ^ 63 := by simp only [reqBumps] at hwb; omega
              obtain ⟨hw', hnc', hlb', hmono', hopt⟩ :=
                q.claimM_lease_step ref hkey hclash_same jobsCfg jid now ctx.moment _ 0 hw hncw hlb hB1 hc'
              cases opt with
              | none =>
                have hdoneEq : doneClaims (w.done ++ [(c.id, .ok (.inr (.claimed none)))]) = doneClaims w.done := by
                  simp [doneClaims]
                refine ⟨hw', hnc', ⟨B + 1, by simp only [worldBudget, reqBumps] at hBcap hwb ⊢; omega, hlb'⟩,
                  by rw [hdoneEq]; exact hnd, ?_⟩
                rw [hdoneEq]
                intro p hp
                obtain ⟨raw0, hg0, hle0⟩ := hseen p hp
                obtain ⟨raw1, hg1, hle1⟩ := hmono' p.1 raw0 hg0
                exact ⟨raw1, hg1, Int.le_trans hle0 hle1⟩
              | some j' =>
                obtain ⟨⟨raw', hg', hlr'⟩, hlt⟩ := hopt j' rfl
                have hdoneEq : doneClaims (w.done ++ [(c.id, .ok (.inr (.claimed (some j'))))]) =
                    doneClaims w.done ++ [(j'.id, j'.lease)] := by
                  simp [doneClaims]
                have hnotin : (j'.id, j'.lease) ∉ hist ++ doneClaims w.done := by
                  intro hmem'
                  obtain ⟨raw0, hg0, hle0⟩ := hseen (j'.id, j'.lease) hmem'
                  dsimp only at hle0
                  have := hlt raw0 hg0
                  omega
                refine ⟨hw', hnc', ⟨B + 1, by simp only [worldBudget, reqBumps] at hBcap hwb ⊢; omega, hlb'⟩, ?_, ?_⟩
                · rw [hdoneEq, ← List.append_assoc]
                  exact List.nodup_append.mpr ⟨hnd, by simp, fun x hx y hy heq => by
                    rw [List.mem_singleton.mp hy] at heq; subst heq; exact hnotin hx⟩
                · rw [hdoneEq, ← List.append_assoc]
                  intro p hp
                  rcases List.mem_append.mp hp with hp | hp
                  · obtain ⟨raw0, hg0, hle0⟩ := hseen p hp
                    obtain ⟨raw1, hg1, hle1⟩ := hmono' p.1 raw0 hg0
                    exact ⟨raw1, hg1, Int.le_trans hle0 hle1⟩
                  · rw [List.mem_singleton.mp hp]
                    exact ⟨raw', hg', by dsimp only; rw [hlr']; exact Int.le_refl _⟩
          | finish now os =>
            simp only [handlerM, handlerWithM, dbm_run_map] at hr
            cases hf' : (q.finishAllWithM (E := E) ref jobsCfg (fun _ _ => pure ()) now os).run ctx.moment ({ next := ctx.baseId } : DbM.IdMemo).stream 0 w.db with
            | error _ => rw [hf'] at hr; simp [Except.map] at hr
            | ok res' =>
              rcases res' with ⟨bs, db1, i1⟩
              rw [hf'] at hr
              simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hr
              obtain ⟨rfl, rfl, -⟩ := hr
              have hBos : B + os.length < 2 ^ 63 := by simp only [reqBumps] at hwb; omega
              obtain ⟨hw', hnc', hlb', hmono'⟩ :=
                q.finishAllM_lease_step ref hkey hclash_same jobsCfg now os ctx.moment _ 0 w.db bs db1 i1 B
                  hw hncw hlb hBos hf'
              have hdoneEq : doneClaims (w.done ++ [(c.id, .ok (.inr (.finished bs)))]) = doneClaims w.done := by
                simp [doneClaims]
              refine ⟨hw', hnc', ⟨B + os.length, by simp only [worldBudget, reqBumps] at hBcap hwb ⊢; omega, hlb'⟩,
                by rw [hdoneEq]; exact hnd, ?_⟩
              rw [hdoneEq]
              intro p hp
              obtain ⟨raw0, hg0, hle0⟩ := hseen p hp
              obtain ⟨raw1, hg1, hle1⟩ := hmono' p.1 raw0 hg0
              exact ⟨raw1, hg1, Int.le_trans hle0 hle1⟩
    · simp only [List.mem_flatMap, List.mem_filterMap] at h2
      obtain ⟨c, hc, ctx, _, hstep⟩ := h2
      have hwb : worldBudget { w with lost := w.lost.erase c } + reqBumps c.request = worldBudget w := by
        simp only [worldBudget]; have := sum_map_erase (fun x : Db.Call (Q ⊕ Req) => reqBumps x.request) hc; omega
      cases hrun : DbM.Store.World.runAt (execFn c.request) ctx w.db with
      | error _ => simp [hrun] at hstep
      | ok res =>
        rcases res with ⟨a, db', n'⟩
        simp only [hrun, Option.some.injEq] at hstep
        subst hstep
        have hmemo := DbM.runMemo_eq_run (execFn c.request) ctx.moment { next := ctx.baseId } 0 w.db (Nat.zero_le _)
        unfold DbM.Store.World.runAt at hrun
        rw [hrun] at hmemo
        have hr := hmemo.1.symm
        cases hreq : c.request with
        | inl x =>
          rw [hreq] at hr hwb
          simp only [execFn, dbm_run_map] at hr
          cases ha' : (app x).run ctx.moment ({ next := ctx.baseId } : DbM.IdMemo).stream 0 w.db with
          | error _ => rw [ha'] at hr; simp [Except.map] at hr
          | ok res' =>
            rcases res' with ⟨ax, db1, i1⟩
            rw [ha'] at hr
            simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hr
            obtain ⟨-, rfl, -⟩ := hr
            obtain ⟨hw', hnc', hmono', hnew⟩ := happ x ctx.moment _ 0 w.db ax db1 i1 hw hncw ha'
            have hlb' : LeaseBoundM ref B db1 := fun k u hu => by
              rcases hnew k u hu with ⟨raw0, hg0, hle0⟩ | hz
              · rw [hle0]; exact hlb k raw0 hg0
              · rw [hz]; have h0 : (0 : Int64).toInt = 0 := (by decide); exact ⟨by omega, by omega⟩
            refine ⟨hw', hnc', ⟨B, by simp only [worldBudget] at hBcap hwb ⊢; omega, hlb'⟩, hnd, ?_⟩
            intro p hp
            obtain ⟨raw0, hg0, hle0⟩ := hseen p hp
            obtain ⟨raw1, hg1, hle1⟩ := hmono' p.1 raw0 hg0
            exact ⟨raw1, hg1, Int.le_trans hle0 hle1⟩
        | inr r =>
          rw [hreq] at hr hwb
          simp only [execFn, dbm_run_map] at hr
          cases r with
          | due now limit =>
            simp only [handlerM, handlerWithM, listDueM, dbm_run_map, DbM.bind_eq, dbm_run_bind,
              TableRef.scanWhere, TableRef.scanWhereOp, DbM.pure_eq, DbM.run, Except.map,
              Except.ok.injEq, Prod.mk.injEq] at hr
            obtain ⟨-, rfl, -⟩ := hr
            exact ⟨hw, hncw, ⟨B, by simp only [worldBudget] at hBcap hwb ⊢; omega, hlb⟩, hnd, hseen⟩
          | claim jid now =>
            simp only [handlerM, handlerWithM, dbm_run_map] at hr
            cases hc' : (q.claimM (E := E) ref jobsCfg jid now).run ctx.moment ({ next := ctx.baseId } : DbM.IdMemo).stream 0 w.db with
            | error _ => rw [hc'] at hr; simp [Except.map] at hr
            | ok res' =>
              rcases res' with ⟨opt, db1, i1⟩
              rw [hc'] at hr
              simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hr
              obtain ⟨-, rfl, -⟩ := hr
              have hB1 : B + 1 < 2 ^ 63 := by simp only [reqBumps] at hwb; omega
              obtain ⟨hw', hnc', hlb', hmono', -⟩ :=
                q.claimM_lease_step ref hkey hclash_same jobsCfg jid now ctx.moment _ 0 hw hncw hlb hB1 hc'
              refine ⟨hw', hnc', ⟨B + 1, by simp only [worldBudget, reqBumps] at hBcap hwb ⊢; omega, hlb'⟩, hnd, ?_⟩
              intro p hp
              obtain ⟨raw0, hg0, hle0⟩ := hseen p hp
              obtain ⟨raw1, hg1, hle1⟩ := hmono' p.1 raw0 hg0
              exact ⟨raw1, hg1, Int.le_trans hle0 hle1⟩
          | finish now os =>
            simp only [handlerM, handlerWithM, dbm_run_map] at hr
            cases hf' : (q.finishAllWithM (E := E) ref jobsCfg (fun _ _ => pure ()) now os).run ctx.moment ({ next := ctx.baseId } : DbM.IdMemo).stream 0 w.db with
            | error _ => rw [hf'] at hr; simp [Except.map] at hr
            | ok res' =>
              rcases res' with ⟨bs, db1, i1⟩
              rw [hf'] at hr
              simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hr
              obtain ⟨-, rfl, -⟩ := hr
              have hBos : B + os.length < 2 ^ 63 := by simp only [reqBumps] at hwb; omega
              obtain ⟨hw', hnc', hlb', hmono'⟩ :=
                q.finishAllM_lease_step ref hkey hclash_same jobsCfg now os ctx.moment _ 0 w.db bs db1 i1 B
                  hw hncw hlb hBos hf'
              refine ⟨hw', hnc', ⟨B + os.length, by simp only [worldBudget, reqBumps] at hBcap hwb ⊢; omega, hlb'⟩, hnd, ?_⟩
              intro p hp
              obtain ⟨raw0, hg0, hle0⟩ := hseen p hp
              obtain ⟨raw1, hg1, hle1⟩ := hmono' p.1 raw0 hg0
              exact ⟨raw1, hg1, Int.le_trans hle0 hle1⟩
  have hexpand : ∀ cap hist fuel w, cap < 2 ^ 63 → GoodWorld cap hist w →
      ∀ w' ∈ w.expand execFn ctxs fuel, GoodWorld cap hist w' := by
    intro cap hist fuel
    induction fuel with
    | zero => intro w _ hgw w' hm; simp only [DbM.Store.World.expand, List.mem_singleton] at hm; exact hm ▸ hgw
    | succ fuel ih =>
      intro w hcap hgw w' hm
      simp only [DbM.Store.World.expand, List.mem_cons, List.mem_flatMap] at hm
      rcases hm with rfl | ⟨w1, hw1, hw'⟩
      · exact hgw
      · exact ih w1 hcap (heffects cap hist w hcap hgw w1 hw1) w' hw'
  have hmain : ∀ (t : List (Out ⊕ In)) (st : DbM.Store.State S E (Q ⊕ Req) (A ⊕ Ans W)),
      M₀ + totalBumps (W := W) port t < 2 ^ 63 →
      (DbM.Store.outside dbcfg execFn start port ctxs).after t = some st →
      ∀ w ∈ st.worlds, GoodWorld (M₀ + totalBumps (W := W) port t) (claimedReplies port t) w := by
    intro t
    refine list_rev_ind (P := fun t => ∀ (st : DbM.Store.State S E (Q ⊕ Req) (A ⊕ Ans W)),
      M₀ + totalBumps (W := W) port t < 2 ^ 63 →
      (DbM.Store.outside dbcfg execFn start port ctxs).after t = some st →
      ∀ w ∈ st.worlds, GoodWorld (M₀ + totalBumps (W := W) port t) (claimedReplies port t) w) ?_ ?_ t
    · intro st _ ha w hw
      simp only [Model.Outside.after, DbM.Store.outside, List.foldlM_nil, Option.pure_def,
        Option.some.injEq] at ha
      subst ha
      simp only [List.mem_singleton] at hw
      subst hw
      exact ⟨hwell, hnc, ⟨M₀, by simp [worldBudget, totalBumps], hlease⟩, by simp [claimedReplies, doneClaims],
        by simp [claimedReplies, doneClaims]⟩
    · intro pref ev ih st hfit' ha
      have htb : totalBumps (W := W) port (pref ++ [ev]) =
          totalBumps (W := W) port pref + eventBumps (W := W) port ev := by
        simp [totalBumps]
      have ha' : (DbM.Store.outside dbcfg execFn start port ctxs).after (pref ++ [ev]) =
          ((DbM.Store.outside dbcfg execFn start port ctxs).after pref).bind fun s0 =>
            match ev with
            | .inl out => some ((DbM.Store.outside dbcfg execFn start port ctxs).observe s0 out)
            | .inr x => (DbM.Store.outside dbcfg execFn start port ctxs).allow s0 x := by
        simp only [Model.Outside.after, List.foldlM_append, List.foldlM_cons, List.foldlM_nil,
          Option.bind_eq_bind, Option.pure_def, Option.bind_fun_some, Model.Outside.see]
        rfl
      rw [ha'] at ha
      obtain ⟨s0, hs0, hstep⟩ := Option.bind_eq_some_iff.mp ha
      have hpre := ih s0 (by omega) hs0
      cases ev with
      | inl out =>
        simp only [Option.some.injEq] at hstep; subst hstep
        have hcr : claimedReplies port (pref ++ [.inl out]) = claimedReplies port pref := by
          simp [claimedReplies]
        rw [hcr, htb]
        simp only [DbM.Store.outside]
        cases hcall : port.call out with
        | none =>
          intro w hw
          have hgw := hpre w hw
          obtain ⟨hw1, hnc1, ⟨B, hB, hlb1⟩, hnd1, hseen1⟩ := hgw
          exact ⟨hw1, hnc1, ⟨B, by omega, hlb1⟩, hnd1, hseen1⟩
        | some c =>
          intro w hw
          simp only [DbM.Store.State.observe, List.mem_map] at hw
          obtain ⟨w0, hw0, rfl⟩ := hw
          obtain ⟨hw1, hnc1, ⟨B, hB, hlb1⟩, hnd1, hseen1⟩ := hpre w0 hw0
          have hwb : worldBudget (w0.send dbcfg c) ≤ worldBudget w0 + reqBumps c.request := by
            unfold DbM.Store.World.send
            split <;> simp only [worldBudget, List.map_append, List.sum_append, List.map_cons,
              List.map_nil, List.sum_cons, List.sum_nil] <;> omega
          have hsd := DbM.Store.world_send_done dbcfg w0 c
          exact ⟨hsd.1 ▸ hw1, hsd.1 ▸ hnc1,
            ⟨B, by simp only [eventBumps, hcall]; omega, hsd.1 ▸ hlb1⟩,
            hsd.2 ▸ hnd1, by rw [hsd.1, hsd.2]; exact hseen1⟩
      | inr x =>
        simp only [DbM.Store.outside, Option.bind_eq_some_iff] at hstep
        obtain ⟨r, hrep, hallow⟩ := hstep
        unfold DbM.Store.State.allow at hallow
        dsimp only at hallow
        split at hallow
        · cases hallow
        · simp only [Option.some.injEq] at hallow; subst hallow
          intro w hw
          have hw := List.mem_eraseDups.mp hw
          simp only [List.mem_flatMap] at hw
          obtain ⟨w0, hw0, w1, hw1, hans⟩ := hw
          have hgw1 := hexpand (M₀ + totalBumps (W := W) port pref) (claimedReplies port pref) w0.fuel w0
            (by omega) (hpre w0 hw0) w1 hw1
          obtain ⟨hw1', hnc1', ⟨B, hB, hlb1'⟩, hnd1', hseen1'⟩ := hgw1
          have hdb1 := DbM.Store.world_answer_db hans
          have hwb1 : worldBudget w ≤ worldBudget w1 := by
            unfold DbM.Store.World.answer at hans
            cases ho : r.outcome with
            | ok a =>
              simp only [ho] at hans; split at hans
              · simp only [List.mem_singleton] at hans; subst hans; simp [worldBudget]
              · cases hans
            | aborted e =>
              simp only [ho] at hans; split at hans
              · simp only [List.mem_singleton] at hans; subst hans; simp [worldBudget]
              · cases hans
            | failed why =>
              simp only [ho] at hans; split at hans
              · simp only [List.mem_singleton] at hans; subst hans; simp [worldBudget]
              · split at hans
                · next c hc =>
                  simp only [List.mem_singleton] at hans; subst hans
                  have hcm : c ∈ w1.pending := List.mem_of_find?_eq_some hc
                  have := sum_map_erase (fun z : Db.Call (Q ⊕ Req) => reqBumps z.request) hcm
                  simp only [worldBudget]; omega
                · cases hans
            | unknown why =>
              simp only [ho] at hans; split at hans
              · next c hc =>
                simp only [List.mem_singleton] at hans; subst hans
                have hcm : c ∈ w1.pending := List.mem_of_find?_eq_some hc
                have := sum_map_erase (fun z : Db.Call (Q ⊕ Req) => reqBumps z.request) hcm
                simp only [worldBudget, List.map_append, List.sum_append, List.map_cons, List.map_nil,
                  List.sum_cons, List.sum_nil]; omega
              · simp only [List.mem_singleton] at hans; subst hans; simp [worldBudget]
              · split at hans
                · simp only [List.mem_singleton] at hans; subst hans; simp [worldBudget]
                · cases hans
          obtain ⟨hnd', hsub⟩ := doneClaims_answer_nodup hans (claimedReplies port pref) hnd1'
          have hcr : claimedReplies port (pref ++ [.inr x]) =
              match r.outcome with
              | .ok (.inr (.claimed (some j))) => claimedReplies port pref ++ [(j.id, j.lease)]
              | _ => claimedReplies port pref := by
            rcases r with ⟨rid, rout⟩
            simp only [claimedReplies, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hrep]
            cases rout with
            | ok a =>
              cases a with
              | inl _ => simp
              | inr ans => cases ans with
                | due _ | finished _ => simp
                | claimed opt => cases opt <;> simp
            | aborted _ | failed _ | unknown _ => simp
          rw [hcr, htb]
          refine ⟨hdb1 ▸ hw1', hdb1 ▸ hnc1', ⟨B, by simp only [eventBumps]; omega, hdb1 ▸ hlb1'⟩,
            hnd', ?_⟩
          intro p hp
          rw [hdb1]
          rcases List.mem_append.mp hp with hp | hp
          · cases ho : r.outcome with
            | ok a =>
              cases a with
              | inl _ => simp only [ho] at hp; exact hseen1' p (List.mem_append_left _ hp)
              | inr ans =>
                cases ans with
                | due _ | finished _ => simp only [ho] at hp; exact hseen1' p (List.mem_append_left _ hp)
                | claimed opt =>
                  cases opt with
                  | none => simp only [ho] at hp; exact hseen1' p (List.mem_append_left _ hp)
                  | some j =>
                    simp only [ho] at hp
                    rcases List.mem_append.mp hp with hp | hp
                    · exact hseen1' p (List.mem_append_left _ hp)
                    · rw [List.mem_singleton.mp hp]
                      have hdin : (r.id, Db.Outcome.ok (.inr (.claimed (some j)))) ∈ w1.done := by
                        rcases r with ⟨rid, rout⟩
                        simp only at ho; subst ho
                        exact (DbM.Store.world_answer_ok hans).1
                      have hmemc : (j.id, j.lease) ∈ doneClaims w1.done :=
                        List.mem_filterMap.mpr ⟨(r.id, .ok (.inr (.claimed (some j)))), hdin, rfl⟩
                      exact hseen1' (j.id, j.lease) (List.mem_append_right _ hmemc)
            | aborted _ | failed _ | unknown _ =>
              simp only [ho] at hp; exact hseen1' p (List.mem_append_left _ hp)
          · exact hseen1' p (List.mem_append_right _ (hsub p hp))
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (DbM.Store.worlds_ne_nil hdb)
  exact (List.nodup_append.mp (hmain tr s hfit hdb w hw).2.2.2.1).1

end Queue

end Lanes.Db.Jobs
