/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Jobs
public import Lanes.Db.DbMSound
public import Lanes.Db.DbMStoreSound
public import Lanes.Lib.Encoding.Json.PlainSound

/-! What the jobs transactions keep: overflow-safe lease and retry arithmetic, a job's identity, and a lease that every claim and finish increments. -/

@[expose] public section

namespace Lanes.Db.Jobs

/-- A JSON payload of a plain type reads back what it wrote. -/
instance Payload.json_lawful {W : Type} [ToJson W] [FromJson W] [LawfulJson W] [PlainJson W] :
    (Payload.json : Payload W).Lawful :=
  ⟨fun w => by
    simp [Payload.json, Json.parse_compress_plain (toJson_plain w), Except.toOption,
      fromJson?_toJson]⟩

variable {S W : Type} [Tables S] (q : Queue S W)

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

private theorem run_replace_ {E α : Type} (r : JobRow)
    (k : Unit → TxnM S E α) (m : Moment) (ids : Nat → Int64) (i : Nat) (db : S) :
    ((q.ref.replace_ r : TxnM S E Unit) >>= k).run m ids i db =
      (k ()).run m ids i ((q.ref.replaceOp r).eval db).2 := by
  rw [DbM.bind_eq, DbM.run_bind]
  rfl

/-- **Poison-pill dead-lettering (`DbM`).** Claiming a pending due row whose payload fails to
decode (`decodeJobRow raw = none`) dead-letters it (`.failed`, `lease + 1`) and returns `none`
without aborting the transaction or starving the queue. -/
theorem claimM_deadLetters_poison {E : Type}
    (cfg : Config) (id now_ms : Int64) (m : Moment) (ids : Nat → Int64) (i : Nat) (db : S)
    {raw : JobRow}
    (hget : (q.ref.getMap db).get id = some raw)
    (hid : raw.id = id)
    (hbad : q.decodeJobRow raw = none)
    (hpend : raw.status = Status.pending.code ∧ raw.due_ms ≤ now_ms)
    (hadmit : q.table.admits (JobRow.toRow { raw with
      status := Status.failed.code, lease := raw.lease + 1,
      note := cfg.clean "unreadable job payload" }) = true)
    (hclash : q.ref.clashes (q.ref.getMap db) { raw with
      status := Status.failed.code, lease := raw.lease + 1,
      note := cfg.clean "unreadable job payload" } = false) :
    ∃ db', (q.claimM (E := E) cfg id now_ms).run m ids i db = .ok (none, db', i) ∧
      ∃ dl, (q.ref.getMap db').get id = some dl ∧
        dl.status = Status.failed.code ∧ dl.lease = raw.lease + 1 := by
  let dl : JobRow := { raw with status := Status.failed.code, lease := raw.lease + 1,
                                note := cfg.clean "unreadable job payload" }
  have hdlKey : q.ref.codec.keyOf dl = id := by rw [q.layout.keyOf_eq]; exact hid
  refine ⟨q.ref.setMap db ((q.ref.getMap db).update id (fun _ => dl)).2, ?_, dl, ?_, rfl, rfl⟩
  · unfold claimM
    rw [DbM.bind_eq, DbM.run_bind]
    simp only [TableRef.get, TableRef.getOp, DbM.run, hget, hbad, hpend, and_self, ↓reduceIte]
    have hstep : (if q.table.admits (JobRow.toRow dl) = true then
        (q.ref.replace_ dl : TxnM S E Unit) >>= fun _ => (pure none : TxnM S E (Option (Job W)))
      else
        let dlBare := { dl with note := "" }
        if q.table.admits (JobRow.toRow dlBare) = true then
          (q.ref.replace_ dlBare : TxnM S E Unit) >>= fun _ => (pure none : TxnM S E (Option (Job W)))
        else pure none).run m ids i db =
        .ok (none, q.ref.setMap db ((q.ref.getMap db).update id (fun _ => dl)).2, i) := by
      have had : q.table.admits (JobRow.toRow dl) = true := hadmit
      have hcl : q.ref.clashes (q.ref.getMap db) dl = false := hclash
      simp only [had, ↓reduceIte]
      rw [run_replace_]
      simp only [TableRef.replaceOp, hcl, Bool.false_eq_true, ↓reduceIte, hdlKey, DbM.pure_eq, DbM.run]
    exact hstep
  · simp [TableRef.get_set, TableMap.get_update_snd, hget]

/-- **Stale claims are no-ops (`DbM`).** Claiming a missing id, or a decodable job that is not
`.pending` or not yet due (`now_ms < j.due_ms`), commits returning `none` and leaves `db`
untouched. -/
theorem claimM_stale {E : Type}
    (cfg : Config) (id now_ms : Int64) (m : Moment) (ids : Nat → Int64) (i : Nat) (db : S)
    (h : (q.ref.getMap db).get id = none ∨
         ∃ raw j, (q.ref.getMap db).get id = some raw ∧ q.decodeJobRow raw = some j ∧
           ¬ (j.status = .pending ∧ j.due_ms ≤ now_ms)) :
    (q.claimM (E := E) cfg id now_ms).run m ids i db = .ok (none, db, i) := by
  rcases h with hnone | ⟨raw, j, hget, hdec, hnot⟩
  · simp [claimM, TableRef.get, TableRef.getOp, DbM.bind_eq, DbM.pure_eq, DbM.bind, DbM.run, hnone]
  · simp [claimM, TableRef.get, TableRef.getOp, DbM.bind_eq, DbM.pure_eq, DbM.bind, DbM.run,
      hget, hdec, hnot]

/-- **Safe lease clamping and attempt bound (`DbM`).** Whenever `claimM` returns `some j'`, the
claimed job is still `.pending`, its `attempts` stay within `cfg.attemptsMax`, and its new
`due_ms` uses saturating addition `Config.addMsSat now_ms (Config.clampMs cfg.lease_ms)`. -/
theorem claimM_leases_no_wrap {E : Type}
    (cfg : Config) (id now_ms : Int64) (m : Moment) (ids : Nat → Int64) (i : Nat)
    {db db' : S} {j' : Job W} {i' : Nat}
    (h : (q.claimM (E := E) cfg id now_ms).run m ids i db = .ok (some j', db', i')) :
    j'.status = .pending ∧ j'.attempts.toInt ≤ cfg.attemptsMax ∧
      j'.due_ms = Config.addMsSat now_ms (Config.clampMs cfg.lease_ms) := by
  have hextract : ∀ (j : Job W) (note_opt : Option String) (r : JobRow),
      let j1 := match note_opt with | none => cfg.claimed now_ms j | some n => { cfg.claimed now_ms j with note := n }
      ((q.ref.replace_ r : TxnM S E Unit) >>= fun _ =>
        (pure (if j1.status = .pending then some j1 else none) : TxnM S E (Option (Job W)))).run m ids i db =
        .ok (some j', db', i') →
      j'.status = .pending ∧ j'.attempts.toInt ≤ cfg.attemptsMax ∧
        j'.due_ms = Config.addMsSat now_ms (Config.clampMs cfg.lease_ms) := by
    intro j note_opt r j1 hstep
    rw [run_replace_] at hstep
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
  rw [DbM.bind_eq, DbM.run_bind] at h
  simp only [TableRef.get, TableRef.getOp, DbM.run] at h
  cases hget : (q.ref.getMap db).get id with
  | none => simp [hget, DbM.pure_eq, DbM.run] at h
  | some raw =>
    simp only [hget] at h
    cases hdec : q.decodeJobRow raw with
    | none =>
      simp only [hdec] at h
      split at h
      · split at h
        · rw [run_replace_] at h; simp [DbM.pure_eq, DbM.run] at h
        · split at h
          · rw [run_replace_] at h; simp [DbM.pure_eq, DbM.run] at h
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
theorem finishWithM_abort {E : Type}
    (cfg : Config) (onFinish : Job W → Verdict → TxnM S E Unit)
    (id lease now_ms : Int64) (v : Verdict) (m : Moment) (ids : Nat → Int64) (i : Nat)
    (db : S) {raw : JobRow} {j : Job W} {e : E}
    (hget : (q.ref.getMap db).get id = some raw)
    (hdec : q.decodeJobRow raw = some j)
    (hmatch : j.status = .pending ∧ j.lease = lease)
    (hid : j.id = id)
    (hadmit : q.table.admits (JobRow.toRow (q.encodeJobRow (cfg.finished now_ms j v))) = true)
    (hclash : q.ref.clashes (q.ref.getMap db) (q.encodeJobRow (cfg.finished now_ms j v)) = false)
    (habort : (onFinish j v).run m ids i
      (q.ref.setMap db ((q.ref.getMap db).update id (fun _ => q.encodeJobRow (cfg.finished now_ms j v))).2) =
      .error e) :
    (q.finishWithM cfg onFinish id lease now_ms v).run m ids i db = .error e := by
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
  have hrfKey : q.ref.codec.keyOf (q.encodeJobRow (cfg.finished now_ms j v)) = id := by
    rw [q.layout.keyOf_eq]; exact hfinId
  have hupdFst : ((q.ref.getMap db).update id (fun _ => q.encodeJobRow (cfg.finished now_ms j v))).1 = true := by
    simp [TableMap.update, TableMap.updateReturning, hget]
  unfold finishWithM
  rw [DbM.bind_eq, DbM.run_bind]
  simp only [TableRef.get, TableRef.getOp, DbM.run, hget, hdec, hmatch, and_self, ↓reduceIte, hadmit]
  rw [DbM.bind_eq, DbM.run_bind]
  simp only [TableRef.replace, TableRef.replaceOp, DbM.run, hclash, Bool.false_eq_true, ↓reduceIte,
    hrfKey, hupdFst, DbM.bind_eq, DbM.run_bind, habort]

/-- **Pending jobs survive terminal pruning (`DbM`).** `pruneTerminalBeforeM` leaves every
`.pending` job row in `q.ref.getMap db` intact. -/
theorem pruneTerminalBeforeM_preserves_pending {E : Type}
    (cutoff_ms : Int64)
    (m : Moment) (ids : Nat → Int64) (i : Nat) {db db' : S} {n : Nat} {i' : Nat}
    {id : Int64} {r : JobRow}
    (hget : (q.ref.getMap db).get id = some r)
    (hpend : r.status = Status.pending.code)
    (hrun : (q.pruneTerminalBeforeM (E := E) cutoff_ms).run m ids i db = .ok (n, db', i')) :
    (q.ref.getMap db').get id = some r := by
  simp only [pruneTerminalBeforeM, TableRef.deleteWhereCount, TableRef.deleteWhereCountOp,
    DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl, -⟩ := hrun
  rw [TableRef.get_set, TableMap.get_deleteWhere_snd, hget]
  simp [WhereClause.and, ColOf.ne, ColOf.lt, JobRow.colStatus, JobRow.colDueMs, ColOf.of, hpend]

/-! ## `DbM` job preservation and multi-worker lease uniqueness (`WorkerSound`) -/

/-- Every stored `JobRow` has its `id` field matching its primary key in `ref`. -/
def IdWell  (db : S) : Prop :=
  ∀ id raw, (q.ref.getMap db).get id = some raw → raw.id = id

/-- The table holds a decodable job for `run` with `work`, at run number ≥ `run.number`
(and equal if `every_ms ≤ 0`). -/
def HasM  (db : S) (run : Run) (w : W) : Prop :=
  ∃ raw j, (q.ref.getMap db).get run.job = some raw ∧ q.decodeJobRow raw = some j ∧
    j.id = run.job ∧ j.work = w ∧ run.number ≤ j.runs ∧ (¬ 0 < j.every_ms → j.runs = run.number)

/-- A `DbM` transaction preserves `IdWell` and every `HasM` job in `ref`. -/
def KeepsM {E α : Type} (t : TxnM S E α) : Prop :=
  ∀ m ids i db a db' i', q.IdWell db → t.run m ids i db = .ok (a, db', i') →
    q.IdWell db' ∧ ∀ run w, q.HasM db run w → q.HasM db' run w

/-- Every decodable job in `ref` satisfies `P`. -/
def FixedM  (P : Job W → Prop) (db : S) : Prop :=
  ∀ id raw j, (q.ref.getMap db).get id = some raw → q.decodeJobRow raw = some j → P j

/-- A `DbM` transaction preserves `FixedM P`. -/
def KeepsFixedM {E α : Type} (P : Job W → Prop)
    (t : TxnM S E α) : Prop :=
  ∀ m ids i db a db' i', q.FixedM P db → t.run m ids i db = .ok (a, db', i') →
    q.FixedM P db'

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

private theorem replace_same_keeps [q.payload.Lawful] 
    {db : S} {id : Int64} {raw : JobRow} {j j' : Job W}
    (hwell : q.IdWell db)
    (hget : (q.ref.getMap db).get id = some raw)
    (hdec : q.decodeJobRow raw = some j)
    (hsame : j.Same j') :
    let db' := ((q.ref.replaceOp (q.encodeJobRow j')).eval db).2
    q.IdWell db' ∧ (∀ run w, q.HasM db run w → q.HasM db' run w) := by
  have hjid : j.id = id := (q.decodeJobRow_id hdec).trans (hwell id raw hget)
  have hj'id : j'.id = id := hsame.1.trans hjid
  have hrk : q.ref.codec.keyOf (q.encodeJobRow j') = id := by rw [q.layout.keyOf_eq]; exact hj'id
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

private theorem replace_deadLetter_keeps 
    {db : S} {id : Int64} {raw : JobRow} {lease' : Int64} {note' : String}
    (hwell : q.IdWell db)
    (hget : (q.ref.getMap db).get id = some raw)
    (hbad : q.decodeJobRow raw = none) :
    let dl : JobRow := { raw with status := Status.failed.code, lease := lease', note := note' }
    let db' := ((q.ref.replaceOp dl).eval db).2
    q.IdWell db' ∧ (∀ run w, q.HasM db run w → q.HasM db' run w) := by
  have hrid : raw.id = id := hwell id raw hget
  let dl : JobRow := { raw with status := Status.failed.code, lease := lease', note := note' }
  have hrk : q.ref.codec.keyOf dl = id := by rw [q.layout.keyOf_eq]; exact hrid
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

theorem listDueM_keeps {E : Type} (now_ms : Int64) (limit : Nat) :
    q.KeepsM (q.listDueM (eff := .write) (E := E) now_ms limit) := by
  intro m ids i db a db' i' hwell hrun
  unfold listDueM at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  simp only [TableRef.scanWhere, TableRef.scanWhereOp, DbM.pure_eq, DbM.run,
    Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl, -⟩ := hrun
  exact ⟨hwell, fun _ _ h => h⟩

/-- A listing changes nothing, and lists no more than one scan holds. -/
theorem listDueM_run {E : Type} (now_ms : Int64) (limit : Nat)
    {m : Moment} {ids : Nat → Int64} {i : Nat} {db db' : S} {a : List Int64} {i' : Nat}
    (hrun : (q.listDueM (eff := .write) (E := E) now_ms limit).run m ids i db = .ok (a, db', i')) :
    db' = db ∧ a.length ≤ Scan.limit_max := by
  unfold listDueM at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  simp only [TableRef.scanWhere, TableRef.scanWhereOp, DbM.pure_eq, DbM.run,
    Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨rfl, rfl, -⟩ := hrun
  refine ⟨rfl, ?_⟩
  simp only [TableMap.scanInOrder, List.length_map, List.length_take]
  omega

theorem claimM_keeps [q.payload.Lawful] {E : Type}
    (cfg : Config) (id now_ms : Int64) :
    q.KeepsM (q.claimM (E := E) cfg id now_ms) := by
  intro m ids i db a db' i' hwell hrun
  unfold claimM at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  simp only [TableRef.get, TableRef.getOp, DbM.run] at hrun
  cases hget : (q.ref.getMap db).get id with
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
        · rw [run_replace_] at hrun
          simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
          obtain ⟨-, rfl, -⟩ := hrun
          exact q.replace_same_keeps hwell hget hdec (claimed_same cfg now_ms j)
        · split at hrun
          · rw [run_replace_] at hrun
            simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
            obtain ⟨-, rfl, -⟩ := hrun
            have hs : j.Same { cfg.claimed now_ms j with note := "" } := by
              have h := claimed_same cfg now_ms j
              exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
            exact q.replace_same_keeps hwell hget hdec hs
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
        · rw [run_replace_] at hrun
          simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
          obtain ⟨-, rfl, -⟩ := hrun
          exact q.replace_deadLetter_keeps hwell hget hdec
        · split at hrun
          · rw [run_replace_] at hrun
            simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
            obtain ⟨-, rfl, -⟩ := hrun
            exact q.replace_deadLetter_keeps hwell hget hdec
          · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
            obtain ⟨-, rfl, -⟩ := hrun
            exact ⟨hwell, fun _ _ h => h⟩
      · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
        obtain ⟨-, rfl, -⟩ := hrun
        exact ⟨hwell, fun _ _ h => h⟩

theorem KeepsM.pure {E α : Type} (a : α) :
    q.KeepsM (Pure.pure a : TxnM S E α) := by
  intro m ids i db b db' i' hwell hrun
  simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl, -⟩ := hrun
  exact ⟨hwell, fun _ _ h => h⟩

theorem KeepsM.bind {E α β : Type} {t : TxnM S E α}
    {f : α → TxnM S E β} (ht : q.KeepsM t) (hf : ∀ a, q.KeepsM (f a)) :
    q.KeepsM (t >>= f) := by
  intro m ids i db b db' i' hwell hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  cases h : t.run m ids i db with
  | error e => rw [h] at hrun; cases hrun
  | ok res =>
    obtain ⟨a, db₁, i₁⟩ := res
    rw [h] at hrun
    obtain ⟨hwell₁, hkeep₁⟩ := ht m ids i db a db₁ i₁ hwell h
    obtain ⟨hwell₂, hkeep₂⟩ := hf a m ids i₁ db₁ b db' i' hwell₁ hrun
    exact ⟨hwell₂, fun run w h => hkeep₂ run w (hkeep₁ run w h)⟩

/-- A finish keeps every job, when its hook does. -/
theorem finishWithM_keeps [q.payload.Lawful] {E : Type}
    (cfg : Config) (onFinish : Job W → Verdict → TxnM S E Unit)
    (honFinish : ∀ j v, q.KeepsM (onFinish j v)) (id lease now_ms : Int64) (v : Verdict) :
    q.KeepsM (q.finishWithM cfg onFinish id lease now_ms v) := by
  intro m ids i db a db' i' hwell hrun
  unfold finishWithM at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  simp only [TableRef.get, TableRef.getOp, DbM.run] at hrun
  cases hget : (q.ref.getMap db).get id with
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
            ((q.ref.replace (E := E) (q.encodeJobRow jnext)) >>= fun ok =>
              if ok = true then onFinish j v >>= fun _ => pure ok else pure ok).run m ids i db =
              .ok (a, db', i') →
            q.IdWell db' ∧ ∀ run w, q.HasM db run w → q.HasM db' run w := by
          intro jnext hsame hrep
          rw [DbM.bind_eq, DbM.run_bind] at hrep
          simp only [TableRef.replace, DbM.run] at hrep
          have hmid := q.replace_same_keeps hwell hget hdec hsame
          cases hb : ((q.ref.replaceOp (q.encodeJobRow jnext)).eval db).1 with
          | false =>
            simp only [hb, Bool.false_eq_true, ↓reduceIte, DbM.pure_eq, DbM.run,
              Except.ok.injEq, Prod.mk.injEq] at hrep
            obtain ⟨-, rfl, -⟩ := hrep
            exact hmid
          | true =>
            simp only [hb, ↓reduceIte] at hrep
            rw [DbM.bind_eq, DbM.run_bind] at hrep
            cases hhook : (onFinish j v).run m ids i ((q.ref.replaceOp (q.encodeJobRow jnext)).eval db).2 with
            | error e => rw [hhook] at hrep; cases hrep
            | ok res =>
              obtain ⟨u, db₂, i₂⟩ := res
              rw [hhook] at hrep
              simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrep
              obtain ⟨-, rfl, -⟩ := hrep
              obtain ⟨hwell₂, hkeep₂⟩ := honFinish j v m ids i _ u db₂ i₂ hmid.1 hhook
              exact ⟨hwell₂, fun run w h => hkeep₂ run w (hmid.2 run w h)⟩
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

theorem claimed_runs (cfg : Config) (now : Int64) (j : Job W) :
    (cfg.claimed now j).runs = j.runs := by
  unfold Config.claimed; split <;> rfl

/-- **A committed `claimM` answers a job the post-state holds (`DbM`).** -/
theorem claimM_has [q.payload.Lawful] {E : Type}
    (cfg : Config) (id now_ms : Int64) (m : Moment) (ids : Nat → Int64) (i : Nat)
    {db db' : S} {j' : Job W} {i' : Nat}
    (hwell : q.IdWell db)
    (hrun : (q.claimM (E := E) cfg id now_ms).run m ids i db = .ok (some j', db', i')) :
    q.HasM db' j'.run j'.work := by
  have hstep : ∀ {raw : JobRow} {j j1 : Job W},
      (q.ref.getMap db).get id = some raw →
      q.decodeJobRow raw = some j →
      j.Same j1 →
      j1.runs = j.runs →
      ((q.ref.replace_ (q.encodeJobRow j1) : TxnM S E Unit) >>= fun _ =>
        (pure (if j1.status = .pending then some j1 else none) : TxnM S E (Option (Job W)))).run m ids i db =
        .ok (some j', db', i') →
      q.HasM db' j'.run j'.work := by
    intro raw j j1 hget hdec hsame hruns h
    rw [run_replace_] at h
    simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨hopt, rfl, -⟩ := h
    split at hopt
    · have hj' : j' = j1 := (Option.some.inj hopt).symm
      subst hj'
      have hjid : j.id = id := (q.decodeJobRow_id hdec).trans (hwell id raw hget)
      have hhas0 : q.HasM db j.run j.work :=
        ⟨raw, j, by simpa [Job.run, hjid] using hget, hdec, rfl, rfl, Int64.le_refl _, fun _ => rfl⟩
      have hk := (q.replace_same_keeps hwell hget hdec hsame).2 j.run j.work hhas0
      have hrun_eq : j'.run = j.run := by
        simp [Job.run, hsame.1, hruns]
      rw [hrun_eq, hsame.2.2.1]
      exact hk
    · cases hopt
  unfold claimM at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  simp only [TableRef.get, TableRef.getOp, DbM.run] at hrun
  cases hget : (q.ref.getMap db).get id with
  | none => simp [hget, DbM.pure_eq, DbM.run] at hrun
  | some raw =>
    simp only [hget] at hrun
    cases hdec : q.decodeJobRow raw with
    | none =>
      simp only [hdec] at hrun
      split at hrun
      · split at hrun
        · rw [run_replace_] at hrun; simp [DbM.pure_eq, DbM.run] at hrun
        · split at hrun
          · rw [run_replace_] at hrun; simp [DbM.pure_eq, DbM.run] at hrun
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

private theorem replace_same_fixed_once [q.payload.Lawful] 
    {db : S} {id : Int64} {raw : JobRow} {j j' : Job W}
    (hget : (q.ref.getMap db).get id = some raw)
    (hdec : q.decodeJobRow raw = some j)
    (hfixed : q.FixedM Once db)
    (hsame : j.Same j') :
    q.FixedM Once ((q.ref.replaceOp (q.encodeJobRow j')).eval db).2 := by
  simp only [TableRef.replaceOp]
  split
  · exact hfixed
  · intro k r j₀ hr hd₀
    rw [TableRef.get_set, TableMap.get_update_snd] at hr
    by_cases hk : k = q.ref.codec.keyOf (q.encodeJobRow j')
    · subst hk
      simp only [beq_self_eq_true, ↓reduceIte] at hr
      cases hget' : (q.ref.getMap db).get (q.ref.codec.keyOf (q.encodeJobRow j')) with
      | none => simp [hget'] at hr
      | some raw' =>
        simp only [hget', Option.map_some, Option.some.injEq] at hr
        subst hr
        rw [q.decodeJobRow_encodeJobRow, Option.some.injEq] at hd₀
        subst hd₀
        exact hsame.2.2.2.1.trans (hfixed id raw j hget hdec)
    · have hne : (k == q.ref.codec.keyOf (q.encodeJobRow j')) = false := beq_eq_false_iff_ne.mpr hk
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hr
      exact hfixed k r j₀ hr hd₀

private theorem replace_deadLetter_fixed_once 
    {db : S} {raw : JobRow} {lease' : Int64} {note' : String}
    (hbad : q.decodeJobRow raw = none)
    (hst : raw.status = Status.pending.code)
    (hfixed : q.FixedM Once db) :
    q.FixedM Once ((q.ref.replaceOp { raw with status := Status.failed.code, lease := lease', note := note' }).eval db).2 := by
  simp only [TableRef.replaceOp]
  split
  · exact hfixed
  · intro k r j₀ hr hd₀
    rw [TableRef.get_set, TableMap.get_update_snd] at hr
    by_cases hk : k = q.ref.codec.keyOf { raw with status := Status.failed.code, lease := lease', note := note' }
    · subst hk
      simp only [beq_self_eq_true, ↓reduceIte] at hr
      cases hget' : (q.ref.getMap db).get (q.ref.codec.keyOf { raw with status := Status.failed.code, lease := lease', note := note' }) with
      | none => simp [hget'] at hr
      | some _ =>
        simp only [hget', Option.map_some, Option.some.injEq] at hr
        subst hr
        rw [q.decodeJobRow_deadLetter_none hbad hst] at hd₀
        cases hd₀
    · have hne : (k == q.ref.codec.keyOf { raw with status := Status.failed.code, lease := lease', note := note' }) = false :=
        beq_eq_false_iff_ne.mpr hk
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hr
      exact hfixed k r j₀ hr hd₀

theorem claimM_fixed_once [q.payload.Lawful] {E : Type}
    (cfg : Config) (id now_ms : Int64) :
    q.KeepsFixedM Once (q.claimM (E := E) cfg id now_ms) := by
  intro m ids i db a db' i' hfixed hrun
  unfold claimM at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  simp only [TableRef.get, TableRef.getOp, DbM.run] at hrun
  cases hget : (q.ref.getMap db).get id with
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
        · rw [run_replace_] at hrun
          simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
          obtain ⟨-, rfl, -⟩ := hrun
          exact q.replace_same_fixed_once hget hdec hfixed (claimed_same cfg now_ms j)
        · split at hrun
          · rw [run_replace_] at hrun
            simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
            obtain ⟨-, rfl, -⟩ := hrun
            have hs : j.Same { cfg.claimed now_ms j with note := "" } := by
              have h := claimed_same cfg now_ms j
              exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
            exact q.replace_same_fixed_once hget hdec hfixed hs
          · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
            exact hrun.2.1 ▸ hfixed
      · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
        exact hrun.2.1 ▸ hfixed
    | none =>
      simp only [hdec] at hrun
      split at hrun
      · next hpend =>
        split at hrun
        · rw [run_replace_] at hrun
          simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
          obtain ⟨-, rfl, -⟩ := hrun
          exact q.replace_deadLetter_fixed_once hdec hpend.1 hfixed
        · split at hrun
          · rw [run_replace_] at hrun
            simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
            obtain ⟨-, rfl, -⟩ := hrun
            exact q.replace_deadLetter_fixed_once hdec hpend.1 hfixed
          · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
            exact hrun.2.1 ▸ hfixed
      · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
        exact hrun.2.1 ▸ hfixed

theorem finishWithM_fixed_once [q.payload.Lawful] {E : Type}
    (cfg : Config) (onFinish : Job W → Verdict → TxnM S E Unit)
    (honFinish : ∀ j v, q.KeepsFixedM Once (onFinish j v))
    (id lease now_ms : Int64) (v : Verdict) :
    q.KeepsFixedM Once (q.finishWithM cfg onFinish id lease now_ms v) := by
  intro m ids i db a db' i' hfixed hrun
  unfold finishWithM at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  simp only [TableRef.get, TableRef.getOp, DbM.run] at hrun
  cases hget : (q.ref.getMap db).get id with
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
            ((q.ref.replace (E := E) (q.encodeJobRow jnext)) >>= fun ok =>
              if ok = true then onFinish j v >>= fun _ => pure ok else pure ok).run m ids i db =
              .ok (a, db', i') →
            q.FixedM Once db' := by
          intro jnext hsame hrep
          rw [DbM.bind_eq, DbM.run_bind] at hrep
          simp only [TableRef.replace, DbM.run] at hrep
          have hfixed₁ := q.replace_same_fixed_once hget hdec hfixed hsame
          cases hb : ((q.ref.replaceOp (q.encodeJobRow jnext)).eval db).1 with
          | false =>
            simp only [hb, Bool.false_eq_true, ↓reduceIte, DbM.pure_eq, DbM.run,
              Except.ok.injEq, Prod.mk.injEq] at hrep
            obtain ⟨-, rfl, -⟩ := hrep
            exact hfixed₁
          | true =>
            simp only [hb, ↓reduceIte] at hrep
            rw [DbM.bind_eq, DbM.run_bind] at hrep
            cases hhook : (onFinish j v).run m ids i ((q.ref.replaceOp (q.encodeJobRow jnext)).eval db).2 with
            | error e => rw [hhook] at hrep; cases hrep
            | ok res =>
              obtain ⟨u, db₂, i₂⟩ := res
              rw [hhook] at hrep
              simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrep
              obtain ⟨-, rfl, -⟩ := hrep
              exact honFinish j v m ids i _ u db₂ i₂ hfixed₁ hhook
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

/-! ## Every claim and every finish increments the row's lease -/

/-- Every stored row in `ref` has a non-negative lease bounded by `B`. -/
def LeaseBoundM  (B : Nat) (db : S) : Prop :=
  ∀ id raw, (q.ref.getMap db).get id = some raw → 0 ≤ raw.lease.toInt ∧ raw.lease.toInt ≤ B

/-- No existing row's lease decreases between `db` and `db'`. -/
def LeaseMonoM  (db db' : S) : Prop :=
  ∀ id raw, (q.ref.getMap db).get id = some raw →
    ∃ raw', (q.ref.getMap db').get id = some raw' ∧ raw.lease.toInt ≤ raw'.lease.toInt

/-- No in-place replace keeping `id` and `key` collides on any unique index. -/
def KeyNoClashM  (db : S) : Prop :=
  ∀ id raw r', (q.ref.getMap db).get id = some raw → r'.id = raw.id → r'.key = raw.key →
    q.ref.clashes (q.ref.getMap db) r' = false

/-- No stored row's lease is negative. -/
def LeaseNonNegM  (db : S) : Prop :=
  ∀ id raw, (q.ref.getMap db).get id = some raw → 0 ≤ raw.lease.toInt

theorem LeaseMonoM.refl  (db : S) :
    q.LeaseMonoM db db := fun _ raw h => ⟨raw, h, Int.le_refl _⟩

theorem LeaseMonoM.trans  {a b c : S}
    (hab : q.LeaseMonoM a b) (hbc : q.LeaseMonoM b c) : q.LeaseMonoM a c := fun id raw h =>
  let ⟨raw₁, h₁, hle₁⟩ := hab id raw h
  let ⟨raw₂, h₂, hle₂⟩ := hbc id raw₁ h₁
  ⟨raw₂, h₂, Int.le_trans hle₁ hle₂⟩

/-- A transaction keeps the ids, the keys apart, and every lease from going back, of a table
whose leases are not negative. -/
def LeaseKeepsM {E α : Type} (t : TxnM S E α) : Prop :=
  ∀ m ids i db a db' i', q.IdWell db → q.KeyNoClashM db → q.LeaseNonNegM db →
    t.run m ids i db = .ok (a, db', i') →
    q.IdWell db' ∧ q.KeyNoClashM db' ∧ q.LeaseNonNegM db' ∧ q.LeaseMonoM db db'

theorem LeaseKeepsM.pure {E α : Type} (a : α) :
    q.LeaseKeepsM (Pure.pure a : TxnM S E α) := by
  intro m ids i db b db' i' hwell hnc hnn hrun
  simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl, -⟩ := hrun
  exact ⟨hwell, hnc, hnn, LeaseMonoM.refl q db⟩

private theorem lease_inc_int {x : Int64} {B : Nat}
    (h0 : 0 ≤ x.toInt) (hB : x.toInt ≤ B) (hfit : B + 1 < 2 ^ 63) :
    (x + 1).toInt = x.toInt + 1 := by
  have h1 : (1 : Int64).toInt = 1 := by decide
  rw [Int64.toInt_add, h1, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem replace_lease_step 
    (hclash_same : ∀ m id raw r' v, m.get id = some raw → r'.id = raw.id → r'.key = raw.key →
      q.ref.clashes (m.update id (fun _ => r')).2 v = q.ref.clashes m v)
    {db : S} {id : Int64} {raw r' : JobRow} {B : Nat}
    (hwell : q.IdWell db) (hnc : q.KeyNoClashM db) (hlb : q.LeaseBoundM B db)
    (hfit : B + 1 < 2 ^ 63)
    (hget : (q.ref.getMap db).get id = some raw)
    (hid : r'.id = raw.id) (hkr : r'.key = raw.key)
    (hlease : r'.lease = raw.lease + 1) :
    let db' := ((q.ref.replaceOp r').eval db).2
    q.IdWell db' ∧ q.KeyNoClashM db' ∧ q.LeaseBoundM (B + 1) db' ∧ q.LeaseMonoM db db' ∧
      (q.ref.getMap db').get id = some r' := by
  have hrid : raw.id = id := hwell id raw hget
  have hrk : q.ref.codec.keyOf r' = id := by rw [q.layout.keyOf_eq, hid, hrid]
  have hncl : q.ref.clashes (q.ref.getMap db) r' = false := hnc id raw r' hget hid hkr
  simp only [TableRef.replaceOp, hncl, Bool.false_eq_true, ↓reduceIte, hrk]
  have hget' : (q.ref.getMap (q.ref.setMap db ((q.ref.getMap db).update id fun _ => r').2)).get id = some r' := by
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

theorem claimM_lease_step {E : Type}
    (hclash_same : ∀ m id raw r' v, m.get id = some raw → r'.id = raw.id → r'.key = raw.key →
      q.ref.clashes (m.update id (fun _ => r')).2 v = q.ref.clashes m v)
    (cfg : Config) (id now_ms : Int64) (m : Moment) (ids : Nat → Int64) (i : Nat)
    {db db' : S} {opt : Option (Job W)} {i' B : Nat}
    (hwell : q.IdWell db) (hnc : q.KeyNoClashM db) (hlb : q.LeaseBoundM B db)
    (hfit : B + 1 < 2 ^ 63)
    (hrun : (q.claimM (E := E) cfg id now_ms).run m ids i db = .ok (opt, db', i')) :
    q.IdWell db' ∧ q.KeyNoClashM db' ∧ q.LeaseBoundM (B + 1) db' ∧ q.LeaseMonoM db db' ∧
      ∀ j', opt = some j' →
        (∃ raw', (q.ref.getMap db').get j'.id = some raw' ∧ raw'.lease = j'.lease) ∧
        (∀ raw, (q.ref.getMap db).get j'.id = some raw → raw.lease.toInt < j'.lease.toInt) := by
  have hnoop : q.IdWell db ∧ q.KeyNoClashM db ∧ q.LeaseBoundM (B + 1) db ∧ q.LeaseMonoM db db :=
    ⟨hwell, hnc, fun k u hu => by have := hlb k u hu; omega, fun k u hu => ⟨u, hu, Int.le_refl _⟩⟩
  have hstepJob : ∀ {raw : JobRow} {j j1 : Job W},
      (q.ref.getMap db).get id = some raw →
      q.decodeJobRow raw = some j →
      j1.id = raw.id → j1.key = raw.key → j1.lease = raw.lease + 1 →
      ((q.ref.replace_ (q.encodeJobRow j1) : TxnM S E Unit) >>= fun _ =>
        (pure (if j1.status = .pending then some j1 else none) : TxnM S E (Option (Job W)))).run m ids i db =
        .ok (opt, db', i') →
      q.IdWell db' ∧ q.KeyNoClashM db' ∧ q.LeaseBoundM (B + 1) db' ∧ q.LeaseMonoM db db' ∧
        ∀ j', opt = some j' →
          (∃ raw', (q.ref.getMap db').get j'.id = some raw' ∧ raw'.lease = j'.lease) ∧
          (∀ raw0, (q.ref.getMap db).get j'.id = some raw0 → raw0.lease.toInt < j'.lease.toInt) := by
    intro raw j j1 hget _ hid hkr hlease h
    rw [run_replace_] at h
    simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨hopt, rfl, -⟩ := h
    obtain ⟨hw', hnc', hlb', hmono', hget'⟩ :=
      replace_lease_step q hclash_same (r' := q.encodeJobRow j1) hwell hnc hlb hfit hget hid hkr hlease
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
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  simp only [TableRef.get, TableRef.getOp, DbM.run] at hrun
  cases hget : (q.ref.getMap db).get id with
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
        · rw [run_replace_] at hrun
          simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl, -⟩ := hrun
          obtain ⟨hw', hnc', hlb', hmono', -⟩ :=
            replace_lease_step q hclash_same
              (r' := { raw with status := Status.failed.code, lease := raw.lease + 1, note := cfg.clean "unreadable job payload" })
              hwell hnc hlb hfit hget rfl rfl rfl
          exact ⟨hw', hnc', hlb', hmono', fun _ h => by cases h⟩
        · split at hrun
          · rw [run_replace_] at hrun
            simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
            obtain ⟨rfl, rfl, -⟩ := hrun
            obtain ⟨hw', hnc', hlb', hmono', -⟩ :=
              replace_lease_step q hclash_same
                (r' := { raw with status := Status.failed.code, lease := raw.lease + 1, note := "" })
                hwell hnc hlb hfit hget rfl rfl rfl
            exact ⟨hw', hnc', hlb', hmono', fun _ h => by cases h⟩
          · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
            obtain ⟨rfl, rfl, -⟩ := hrun
            exact ⟨hnoop.1, hnoop.2.1, hnoop.2.2.1, hnoop.2.2.2, fun _ h => by cases h⟩
      · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl, -⟩ := hrun
        exact ⟨hnoop.1, hnoop.2.1, hnoop.2.2.1, hnoop.2.2.2, fun _ h => by cases h⟩

theorem finishWithM_lease_step {E : Type}
    (hclash_same : ∀ m id raw r' v, m.get id = some raw → r'.id = raw.id → r'.key = raw.key →
      q.ref.clashes (m.update id (fun _ => r')).2 v = q.ref.clashes m v)
    (cfg : Config) (onFinish : Job W → Verdict → TxnM S E Unit)
    (honFinish : ∀ j v, q.LeaseKeepsM (onFinish j v))
    (id lease now_ms : Int64) (v : Verdict) (m : Moment) (ids : Nat → Int64) (i : Nat)
    {db db' : S} {b : Bool} {i' B : Nat}
    (hwell : q.IdWell db) (hnc : q.KeyNoClashM db) (hlb : q.LeaseBoundM B db)
    (hfit : B + 1 < 2 ^ 63)
    (hrun : (q.finishWithM cfg onFinish id lease now_ms v).run m ids i db = .ok (b, db', i')) :
    q.IdWell db' ∧ q.KeyNoClashM db' ∧ q.LeaseNonNegM db' ∧ q.LeaseMonoM db db' := by
  have hnoop : q.IdWell db ∧ q.KeyNoClashM db ∧ q.LeaseNonNegM db ∧ q.LeaseMonoM db db :=
    ⟨hwell, hnc, fun k u hu => (hlb k u hu).1, LeaseMonoM.refl q db⟩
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
  unfold finishWithM at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  simp only [TableRef.get, TableRef.getOp, DbM.run] at hrun
  cases hget : (q.ref.getMap db).get id with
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
            ((q.ref.replace (E := E) (q.encodeJobRow jnext)) >>= fun ok =>
              if ok = true then onFinish j v >>= fun _ => pure ok else pure ok).run m ids i db =
              .ok (b, db', i') →
            q.IdWell db' ∧ q.KeyNoClashM db' ∧ q.LeaseNonNegM db' ∧ q.LeaseMonoM db db' := by
          intro jnext hnid hnkr hnl hrep
          rw [DbM.bind_eq, DbM.run_bind] at hrep
          simp only [TableRef.replace, DbM.run] at hrep
          obtain ⟨a1, a2, a3, a4, -⟩ :=
            replace_lease_step q hclash_same (r' := q.encodeJobRow jnext) hwell hnc hlb hfit hget hnid hnkr hnl
          cases hb : ((q.ref.replaceOp (q.encodeJobRow jnext)).eval db).1 with
          | false =>
            simp only [hb, Bool.false_eq_true, ↓reduceIte, DbM.pure_eq, DbM.run,
              Except.ok.injEq, Prod.mk.injEq] at hrep
            obtain ⟨-, rfl, -⟩ := hrep
            exact ⟨a1, a2, fun k u hu => (a3 k u hu).1, a4⟩
          | true =>
            simp only [hb, ↓reduceIte] at hrep
            rw [DbM.bind_eq, DbM.run_bind] at hrep
            cases hhook : (onFinish j v).run m ids i ((q.ref.replaceOp (q.encodeJobRow jnext)).eval db).2 with
            | error e => rw [hhook] at hrep; cases hrep
            | ok res =>
              obtain ⟨u, db₂, i₂⟩ := res
              rw [hhook] at hrep
              simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrep
              obtain ⟨-, rfl, -⟩ := hrep
              obtain ⟨w1, w2, w3, w4⟩ :=
                honFinish j v m ids i _ u db₂ i₂ a1 a2 (fun k u hu => (a3 k u hu).1) hhook
              exact ⟨w1, w2, w3, LeaseMonoM.trans q a4 w4⟩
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

/-- A finish that counted left the row's lease past the attempt's. -/
private theorem finishWithM_lease_past {E : Type}
    (hclash_same : ∀ m id raw r' v, m.get id = some raw → r'.id = raw.id → r'.key = raw.key →
      q.ref.clashes (m.update id (fun _ => r')).2 v = q.ref.clashes m v)
    (cfg : Config) (onFinish : Job W → Verdict → TxnM S E Unit)
    (honFinish : ∀ j v, q.LeaseKeepsM (onFinish j v))
    (id lease now_ms : Int64) (v : Verdict) (m : Moment) (ids : Nat → Int64) (i : Nat)
    {db db' : S} {i' B : Nat}
    (hwell : q.IdWell db) (hnc : q.KeyNoClashM db) (hlb : q.LeaseBoundM B db)
    (hfit : B + 1 < 2 ^ 63)
    (hrun : (q.finishWithM cfg onFinish id lease now_ms v).run m ids i db = .ok (true, db', i')) :
    ∃ raw', (q.ref.getMap db').get id = some raw' ∧ lease.toInt < raw'.lease.toInt := by
  have hfinProps : ∀ {raw : JobRow} {j : Job W}, q.decodeJobRow raw = some j →
      j.lease = raw.lease ∧
      (cfg.finished now_ms j v).id = raw.id ∧ (cfg.finished now_ms j v).key = raw.key ∧
      (cfg.finished now_ms j v).lease = raw.lease + 1 := by
    intro raw j hdec
    have hprops : j.id = raw.id ∧ j.key = raw.key ∧ j.lease = raw.lease := by
      unfold decodeJobRow at hdec
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hdec
      obtain ⟨_, _, _, _, rfl⟩ := hdec
      exact ⟨rfl, rfl, rfl⟩
    refine ⟨hprops.2.2, ?_⟩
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
  unfold finishWithM at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  simp only [TableRef.get, TableRef.getOp, DbM.run] at hrun
  cases hget : (q.ref.getMap db).get id with
  | none => simp [hget, DbM.pure_eq, DbM.run] at hrun
  | some raw =>
    simp only [hget] at hrun
    cases hdec : q.decodeJobRow raw with
    | none => simp [hdec, DbM.pure_eq, DbM.run] at hrun
    | some j =>
      simp only [hdec] at hrun
      obtain ⟨hjl, hid, hkr, hl⟩ := hfinProps hdec
      split at hrun
      · next hmatch =>
        have hrunRep : ∀ (jnext : Job W), jnext.id = raw.id → jnext.key = raw.key → jnext.lease = raw.lease + 1 →
            ((q.ref.replace (E := E) (q.encodeJobRow jnext)) >>= fun ok =>
              if ok = true then onFinish j v >>= fun _ => pure ok else pure ok).run m ids i db =
              .ok (true, db', i') →
            ∃ raw', (q.ref.getMap db').get id = some raw' ∧ lease.toInt < raw'.lease.toInt := by
          intro jnext hnid hnkr hnl hrep
          rw [DbM.bind_eq, DbM.run_bind] at hrep
          simp only [TableRef.replace, DbM.run] at hrep
          obtain ⟨a1, a2, a3, -, a5⟩ :=
            replace_lease_step q hclash_same (r' := q.encodeJobRow jnext) hwell hnc hlb hfit hget hnid hnkr hnl
          have hinc : (q.encodeJobRow jnext).lease.toInt = lease.toInt + 1 := by
            have h : (q.encodeJobRow jnext).lease = raw.lease + 1 := hnl
            rw [h, lease_inc_int (hlb id raw hget).1 (hlb id raw hget).2 hfit, ← hjl, hmatch.2]
          cases hb : ((q.ref.replaceOp (q.encodeJobRow jnext)).eval db).1 with
          | false =>
            simp [hb, DbM.pure_eq, DbM.run] at hrep
          | true =>
            simp only [hb, ↓reduceIte] at hrep
            rw [DbM.bind_eq, DbM.run_bind] at hrep
            cases hhook : (onFinish j v).run m ids i ((q.ref.replaceOp (q.encodeJobRow jnext)).eval db).2 with
            | error e => rw [hhook] at hrep; cases hrep
            | ok res =>
              obtain ⟨u, db₂, i₂⟩ := res
              rw [hhook] at hrep
              simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrep
              obtain ⟨-, rfl, -⟩ := hrep
              obtain ⟨-, -, -, w4⟩ :=
                honFinish j v m ids i _ u db₂ i₂ a1 a2 (fun k u hu => (a3 k u hu).1) hhook
              obtain ⟨raw', hget', hle⟩ := w4 id _ a5
              exact ⟨raw', hget', by omega⟩
        by_cases ha1 : q.table.admits (JobRow.toRow (q.encodeJobRow (cfg.finished now_ms j v))) = true
        · simp only [ha1, ↓reduceIte] at hrun
          exact hrunRep (cfg.finished now_ms j v) hid hkr hl hrun
        · simp only [ha1, Bool.false_eq_true, ↓reduceIte] at hrun
          by_cases ha2 : q.table.admits (JobRow.toRow (q.encodeJobRow { cfg.finished now_ms j v with note := "" })) = true
          · simp only [ha2, ↓reduceIte] at hrun
            exact hrunRep { cfg.finished now_ms j v with note := "" } hid hkr hl hrun
          · simp [ha2, DbM.pure_eq, DbM.run] at hrun
      · simp [DbM.pure_eq, DbM.run] at hrun

/-- **Only the current attempt counts (`DbM`).** Once `finishWithM` commits returning `true`,
with a hook that keeps the leases from going back, a second finish under the same `(id, lease)`,
whatever its verdict and hook, commits returning `false` and leaves `db'` unchanged. -/
theorem finishWithM_once {E : Type}
    (hclash_same : ∀ m id raw r' v, m.get id = some raw → r'.id = raw.id → r'.key = raw.key →
      q.ref.clashes (m.update id (fun _ => r')).2 v = q.ref.clashes m v)
    (cfg cfg' : Config) (onFinish onFinish' : Job W → Verdict → TxnM S E Unit)
    (honFinish : ∀ j v, q.LeaseKeepsM (onFinish j v))
    (id lease now_ms now_ms' : Int64) (v v' : Verdict)
    (m m' : Moment) (ids ids' : Nat → Int64) (i i₂ : Nat) {db db' : S} {i' B : Nat}
    (hwell : q.IdWell db) (hnc : q.KeyNoClashM db) (hlb : q.LeaseBoundM B db)
    (hfit : B + 1 < 2 ^ 63)
    (h1 : (q.finishWithM cfg onFinish id lease now_ms v).run m ids i db = .ok (true, db', i')) :
    (q.finishWithM cfg' onFinish' id lease now_ms' v').run m' ids' i₂ db' =
      .ok (false, db', i₂) := by
  obtain ⟨raw', hget', hlt⟩ :=
    q.finishWithM_lease_past hclash_same cfg onFinish honFinish id lease now_ms v m ids i
      hwell hnc hlb hfit h1
  unfold finishWithM
  rw [DbM.bind_eq, DbM.run_bind]
  simp only [TableRef.get, TableRef.getOp, DbM.run, hget']
  cases hdec : q.decodeJobRow raw' with
  | none => rfl
  | some j' =>
    have hjl : j'.lease = raw'.lease := by
      unfold decodeJobRow at hdec
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hdec
      obtain ⟨_, _, _, _, rfl⟩ := hdec
      rfl
    have hne : ¬(j'.status = .pending ∧ j'.lease = lease) := fun h => by
      rw [← h.2, hjl] at hlt; omega
    simp [hne, DbM.pure_eq, DbM.run]

/-! ## Only a finish with verdict `ok` records a job done -/

/-- Job `j` is in the table, done. -/
def DoneM  (db : S) (j : Job W) : Prop :=
  ∃ id raw, (q.ref.getMap db).get id = some raw ∧ q.decodeJobRow raw = some j ∧ j.status = .done

/-- A transaction records no job done: a job done after it was done before it, under its run. -/
def KeepsDoneM {E α : Type} (t : TxnM S E α) : Prop :=
  ∀ m ids i db a db' i', t.run m ids i db = .ok (a, db', i') →
    ∀ j, q.DoneM db' j → ∃ j₀, q.DoneM db j₀ ∧ j₀.run = j.run

theorem KeepsDoneM.pure {E α : Type} (a : α) :
    q.KeepsDoneM (Pure.pure a : TxnM S E α) := by
  intro m ids i db b db' i' hrun j hj
  simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl, -⟩ := hrun
  exact ⟨j, hj, rfl⟩

private theorem replace_get  (db : S) (r' : JobRow)
    {k : Int64} {u : JobRow} (h : (q.ref.getMap ((q.ref.replaceOp r').eval db).2).get k = some u) :
    (q.ref.getMap db).get k = some u ∨ u = r' := by
  simp only [TableRef.replaceOp] at h
  split at h
  · exact .inl h
  · rw [TableRef.get_set, TableMap.get_update_snd] at h
    split at h
    · cases hg : (q.ref.getMap db).get (q.ref.codec.keyOf r') with
      | none => simp [hg] at h
      | some _ => simp only [hg, Option.map_some, Option.some.injEq] at h; exact .inr h.symm
    · exact .inl h

private theorem decodeJobRow_encode_status {j j' : Job W}
    (h : q.decodeJobRow (q.encodeJobRow j) = some j') :
    j'.status = j.status ∧ j'.run = j.run := by
  unfold decodeJobRow at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, _, st, hst, rfl⟩ := h
  simp only [encodeJobRow, Status.ofCode_code, Option.some.injEq] at hst
  exact ⟨hst.symm, rfl⟩

private theorem replace_done  (db : S)
    {r' : JobRow} {j : Job W} (h : q.DoneM ((q.ref.replaceOp r').eval db).2 j) :
    q.DoneM db j ∨ q.decodeJobRow r' = some j := by
  obtain ⟨id, raw, hget, hdec, hdone⟩ := h
  rcases replace_get q db r' hget with hget | rfl
  · exact .inl ⟨id, raw, hget, hdec, hdone⟩
  · exact .inr hdec

theorem claimed_not_done (cfg : Config) (now : Int64) (j : Job W) (h : j.status = .pending) :
    (cfg.claimed now j).status ≠ .done := by
  unfold Config.claimed
  split <;> simp [h]

/-- A finish records its job done only on verdict `ok`, for a job that runs once, under its run. -/
theorem finished_done (cfg : Config) (now : Int64) (j : Job W) (v : Verdict)
    (hpending : j.status = .pending) (h : (cfg.finished now j v).status = .done) :
    v = .ok ∧ ¬ 0 < j.every_ms ∧ (cfg.finished now j v).run = j.run := by
  unfold Config.finished at h ⊢
  cases v with
  | ok =>
    by_cases he : 0 < j.every_ms
    · by_cases hr : j.runs < Int64.maxValue <;> simp [he, hr, hpending] at h
    · simp [he, Job.run]
  | retry _ => by_cases hs : cfg.spent j <;> simp [hs, hpending] at h
  | fatal _ => simp at h

theorem KeepsDoneM.bind {E α β : Type} {t : TxnM S E α}
    {f : α → TxnM S E β} (ht : q.KeepsDoneM t) (hf : ∀ a, q.KeepsDoneM (f a)) :
    q.KeepsDoneM (t >>= f) := by
  intro m ids i db b db' i' hrun j hj
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  cases h : t.run m ids i db with
  | error e => rw [h] at hrun; cases hrun
  | ok res =>
    obtain ⟨a, db₁, i₁⟩ := res
    rw [h] at hrun
    obtain ⟨j₁, hj₁, hrun₁⟩ := hf a m ids i₁ db₁ b db' i' hrun j hj
    obtain ⟨j₀, hj₀, hrun₀⟩ := ht m ids i db a db₁ i₁ h j₁ hj₁
    exact ⟨j₀, hj₀, hrun₀.trans hrun₁⟩

/-- A row with status `failed` reads as no job done. -/
private theorem decodeJobRow_failed {r' : JobRow} {j : Job W}
    (hst : r'.status = Status.failed.code) (hdec : q.decodeJobRow r' = some j) : j.status ≠ .done := by
  unfold decodeJobRow at hdec
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hdec
  obtain ⟨_, _, st, hcode, rfl⟩ := hdec
  rw [hst] at hcode
  cases hcode
  simp

/-- Writing a row that reads as no job done, and no more, records no job done. -/
private theorem replace_keepsDone {E : Type}
    (r' : JobRow) (o : Option (Job W))
    (hnot : ∀ j, q.decodeJobRow r' = some j → j.status ≠ .done) :
    q.KeepsDoneM ((q.ref.replace_ r' : TxnM S E Unit) >>= fun _ =>
      (pure o : TxnM S E (Option (Job W)))) := by
  intro m ids i db opt db' i' hrun j' hj'
  rw [run_replace_] at hrun
  simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl, -⟩ := hrun
  rcases q.replace_done db hj' with h | h
  · exact ⟨j', h, rfl⟩
  · exact absurd hj'.choose_spec.choose_spec.2.2 (hnot j' h)

/-- **No claim records a job done.** -/
theorem claimM_keepsDone {E : Type} (cfg : Config)
    (id now_ms : Int64) : q.KeepsDoneM (q.claimM (E := E) cfg id now_ms) := by
  intro m ids i db opt db' i' hrun j' hj'
  have hsame : db' = db → ∃ j₀, q.DoneM db j₀ ∧ j₀.run = j'.run := fun h => ⟨j', h ▸ hj', rfl⟩
  have hjob : ∀ (j1 : Job W) (o : Option (Job W)), j1.status ≠ .done →
      ((q.ref.replace_ (q.encodeJobRow j1) : TxnM S E Unit) >>= fun _ =>
        (pure o : TxnM S E (Option (Job W)))).run m ids i db = .ok (opt, db', i') →
      ∃ j₀, q.DoneM db j₀ ∧ j₀.run = j'.run := fun j1 o hne h =>
    q.replace_keepsDone _ o (fun j hdec => (q.decodeJobRow_encode_status hdec).1 ▸ hne)
      m ids i db opt db' i' h j' hj'
  have hdead : ∀ (r' : JobRow), r'.status = Status.failed.code →
      ((q.ref.replace_ r' : TxnM S E Unit) >>= fun _ =>
        (pure none : TxnM S E (Option (Job W)))).run m ids i db = .ok (opt, db', i') →
      ∃ j₀, q.DoneM db j₀ ∧ j₀.run = j'.run := fun r' hst h =>
    q.replace_keepsDone r' none (fun _ hdec => q.decodeJobRow_failed hst hdec)
      m ids i db opt db' i' h j' hj'
  unfold claimM at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  simp only [TableRef.get, TableRef.getOp, DbM.run] at hrun
  cases hget : (q.ref.getMap db).get id with
  | none =>
    simp only [hget, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
    exact hsame hrun.2.1.symm
  | some raw =>
    simp only [hget] at hrun
    cases hdec : q.decodeJobRow raw with
    | some j =>
      simp only [hdec] at hrun
      split at hrun
      · next hdue =>
        have hne := claimed_not_done cfg now_ms j hdue.1
        split at hrun
        · exact hjob _ _ hne hrun
        · split at hrun
          · exact hjob { cfg.claimed now_ms j with note := "" } _ hne hrun
          · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
            exact hsame hrun.2.1.symm
      · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
        exact hsame hrun.2.1.symm
    | none =>
      simp only [hdec] at hrun
      split at hrun
      · split at hrun
        · exact hdead _ rfl hrun
        · split at hrun
          · exact hdead _ rfl hrun
          · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
            exact hsame hrun.2.1.symm
      · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
        exact hsame hrun.2.1.symm

private theorem finished_replace_done 
    (cfg : Config) (now_ms : Int64) {db : S} {j jnext j₁ : Job W} {v : Verdict}
    (hpending : j.status = .pending) (hst : jnext.status = (cfg.finished now_ms j v).status)
    (hrn : jnext.run = (cfg.finished now_ms j v).run)
    (hj₁ : q.DoneM ((q.ref.replaceOp (q.encodeJobRow jnext)).eval db).2 j₁) :
    (∃ j₀, q.DoneM db j₀ ∧ j₀.run = j₁.run) ∨ (v = .ok ∧ ¬ 0 < j.every_ms ∧ j.run = j₁.run) := by
  rcases q.replace_done db hj₁ with h | h
  · exact .inl ⟨j₁, h, rfl⟩
  · obtain ⟨hst₁, hrn₁⟩ := q.decodeJobRow_encode_status h
    obtain ⟨hv, hevery, hrun'⟩ := finished_done cfg now_ms j v hpending
      (hst ▸ hst₁ ▸ hj₁.choose_spec.choose_spec.2.2)
    exact .inr ⟨hv, hevery, by rw [hrn₁, hrn, hrun']⟩

/-- The finish's write of `jnext`, a job with the finished job's status and run, and its hook. -/
private theorem finished_write_done {E : Type}
    (cfg : Config) (onFinish : Job W → Verdict → TxnM S E Unit)
    (honFinish : ∀ j v, q.KeepsDoneM (onFinish j v)) (now_ms : Int64)
    {j jnext j' : Job W} {v : Verdict} {m : Moment} {ids : Nat → Int64} {i i' : Nat}
    {db db' : S} {b : Bool} (hpending : j.status = .pending)
    (hst : jnext.status = (cfg.finished now_ms j v).status)
    (hrn : jnext.run = (cfg.finished now_ms j v).run)
    (hrep : ((q.ref.replace (E := E) (q.encodeJobRow jnext)) >>= fun ok =>
      if ok = true then onFinish j v >>= fun _ => pure ok else pure ok).run m ids i db =
      .ok (b, db', i'))
    (hj' : q.DoneM db' j') :
    (∃ j₀, q.DoneM db j₀ ∧ j₀.run = j'.run) ∨ (v = .ok ∧ ¬ 0 < j.every_ms ∧ j.run = j'.run) := by
  rw [DbM.bind_eq, DbM.run_bind] at hrep
  simp only [TableRef.replace, DbM.run] at hrep
  cases hb : ((q.ref.replaceOp (q.encodeJobRow jnext)).eval db).1 with
  | false =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte, DbM.pure_eq, DbM.run,
      Except.ok.injEq, Prod.mk.injEq] at hrep
    obtain ⟨-, rfl, -⟩ := hrep
    exact q.finished_replace_done cfg now_ms hpending hst hrn hj'
  | true =>
    simp only [hb, ↓reduceIte] at hrep
    rw [DbM.bind_eq, DbM.run_bind] at hrep
    cases hhook : (onFinish j v).run m ids i ((q.ref.replaceOp (q.encodeJobRow jnext)).eval db).2 with
    | error e => rw [hhook] at hrep; cases hrep
    | ok res =>
      obtain ⟨u, db₂, i₂⟩ := res
      rw [hhook] at hrep
      simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrep
      obtain ⟨-, rfl, -⟩ := hrep
      obtain ⟨j₁, hj₁, hrun₁⟩ := honFinish j v m ids i _ u db₂ i₂ hhook j' hj'
      rw [← hrun₁]
      exact q.finished_replace_done cfg now_ms hpending hst hrn hj₁

/-- **A finish records a job done only on verdict `ok`.** A job done after a finish whose hook
records none was done before it, or is the finish's own, which runs once and whose verdict was
`ok`. -/
theorem finishWithM_done {E : Type} (cfg : Config)
    (onFinish : Job W → Verdict → TxnM S E Unit)
    (honFinish : ∀ j v, q.KeepsDoneM (onFinish j v))
    (id lease now_ms : Int64) (v : Verdict) {m : Moment} {ids : Nat → Int64} {i : Nat}
    {db db' : S} {b : Bool} {i' : Nat}
    (hrun : (q.finishWithM cfg onFinish id lease now_ms v).run m ids i db = .ok (b, db', i'))
    {j' : Job W} (hj' : q.DoneM db' j') :
    (∃ j₀, q.DoneM db j₀ ∧ j₀.run = j'.run) ∨
      (v = .ok ∧ ∃ raw j, (q.ref.getMap db).get id = some raw ∧ q.decodeJobRow raw = some j ∧
        ¬ 0 < j.every_ms ∧ j.run = j'.run) := by
  have hsame : db' = db → ∃ j₀, q.DoneM db j₀ ∧ j₀.run = j'.run := fun h => ⟨j', h ▸ hj', rfl⟩
  unfold finishWithM at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  simp only [TableRef.get, TableRef.getOp, DbM.run] at hrun
  cases hget : (q.ref.getMap db).get id with
  | none =>
    simp only [hget, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
    exact .inl (hsame hrun.2.1.symm)
  | some raw =>
    simp only [hget] at hrun
    cases hdec : q.decodeJobRow raw with
    | none =>
      simp only [hdec, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
      exact .inl (hsame hrun.2.1.symm)
    | some j =>
      simp only [hdec] at hrun
      split at hrun
      · next hmine =>
        have hwrap : (∃ j₀, q.DoneM db j₀ ∧ j₀.run = j'.run) ∨
            (v = .ok ∧ ¬ 0 < j.every_ms ∧ j.run = j'.run) →
            (∃ j₀, q.DoneM db j₀ ∧ j₀.run = j'.run) ∨
              (v = .ok ∧ ∃ raw₀ j₀, some raw = some raw₀ ∧ q.decodeJobRow raw₀ = some j₀ ∧
                ¬ 0 < j₀.every_ms ∧ j₀.run = j'.run) := fun h =>
          h.imp (fun h₀ => h₀) fun ⟨hv, hevery, hr⟩ => ⟨hv, raw, j, rfl, hdec, hevery, hr⟩
        by_cases ha1 : q.table.admits (JobRow.toRow (q.encodeJobRow (cfg.finished now_ms j v))) = true
        · simp only [ha1, ↓reduceIte] at hrun
          exact hwrap (q.finished_write_done cfg onFinish honFinish now_ms hmine.1 rfl rfl hrun hj')
        · simp only [ha1, Bool.false_eq_true, ↓reduceIte] at hrun
          by_cases ha2 : q.table.admits (JobRow.toRow (q.encodeJobRow { cfg.finished now_ms j v with note := "" })) = true
          · simp only [ha2, ↓reduceIte] at hrun
            exact hwrap (q.finished_write_done cfg onFinish honFinish now_ms hmine.1
              (jnext := { cfg.finished now_ms j v with note := "" }) rfl rfl hrun hj')
          · simp only [ha2, Bool.false_eq_true, ↓reduceIte, DbM.pure_eq, DbM.run,
              Except.ok.injEq, Prod.mk.injEq] at hrun
            exact .inl (hsame hrun.2.1.symm)
      · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
        exact .inl (hsame hrun.2.1.symm)

/-! ## The premises, read off a table -/

theorem IdWell.of_all  {db : S}
    (h : ((q.ref.getMap db).entries.all fun kv => kv.2.id == kv.1) = true) : q.IdWell db :=
  fun id raw hget => by
    simpa using List.all_eq_true.mp h (id, raw) ((TableMap.get_some_iff_mem _ _ _).mp hget)

theorem LeaseBoundM.of_all  {db : S} {B : Nat}
    (h : ((q.ref.getMap db).entries.all fun kv =>
      decide (0 ≤ kv.2.lease.toInt ∧ kv.2.lease.toInt ≤ B)) = true) : q.LeaseBoundM B db :=
  fun id raw hget => by
    simpa using List.all_eq_true.mp h (id, raw) ((TableMap.get_some_iff_mem _ _ _).mp hget)

/-- No job is done in a table whose rows are all of another status. -/
theorem not_doneM_of_all  {db : S}
    (h : ((q.ref.getMap db).entries.all fun kv => kv.2.status != Status.done.code) = true)
    (j : Job W) : ¬ q.DoneM db j := by
  rintro ⟨id, raw, hget, hdec, hdone⟩
  have hne := List.all_eq_true.mp h (id, raw) ((TableMap.get_some_iff_mem _ _ _).mp hget)
  unfold decodeJobRow at hdec
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hdec
  obtain ⟨_, _, st, hcode, rfl⟩ := hdec
  subst hdone
  simp only [Status.ofCode] at hcode
  split at hcode
  · cases hcode
  · split at hcode
    · next h1 => simp [h1, Status.code] at hne
    · split at hcode
      · cases hcode
      · split at hcode <;> cases hcode

/-- The key is the table's only unique index: a row clashes with a row of another id under its
key. -/
def KeyIndexed  : Prop :=
  ∀ (m : TableMap Int64 JobRow) (v : JobRow),
    q.ref.clashes m v = m.entries.any fun kv => kv.2.id != v.id && kv.2.key == v.key

/-- A row written again under its id and key clashes with what it clashed with. -/
theorem KeyIndexed.clash_same 
    (h : q.KeyIndexed) (m : TableMap Int64 JobRow) (id : Int64)
    (raw r' v : JobRow) (hget : m.get id = some raw) (hid : r'.id = raw.id) (hkr : r'.key = raw.key) :
    q.ref.clashes (m.update id (fun _ => r')).2 v = q.ref.clashes m v := by
  rw [h, h, Bool.eq_iff_iff]
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨⟨k, u⟩, hmem, hp⟩
    have hu := (TableMap.get_some_iff_mem _ _ _).mpr hmem
    rw [TableMap.get_update_snd] at hu
    split at hu
    · rw [hget, Option.map_some, Option.some.injEq] at hu
      subst hu
      exact ⟨(id, raw), (TableMap.get_some_iff_mem _ _ _).mp hget, by simpa [hid, hkr] using hp⟩
    · exact ⟨(k, u), (TableMap.get_some_iff_mem _ _ _).mp hu, hp⟩
  · rintro ⟨⟨k, u⟩, hmem, hp⟩
    have hu := (TableMap.get_some_iff_mem _ _ _).mpr hmem
    by_cases hk : k = id
    · subst hk
      rw [hget, Option.some.injEq] at hu
      subst hu
      refine ⟨(k, r'), (TableMap.get_some_iff_mem _ _ _).mp ?_, by simpa [hid, hkr] using hp⟩
      rw [TableMap.get_update_snd, hget]; simp
    · refine ⟨(k, u), (TableMap.get_some_iff_mem _ _ _).mp ?_, hp⟩
      rw [TableMap.get_update_snd]; simp [hk, hu]

/-- A table with its ids well kept and no two rows under one key takes a row again under its id
and key. -/
theorem KeyIndexed.keyNoClash 
    (h : q.KeyIndexed) {db : S} (hwell : q.IdWell db)
    (hapart : ∀ a ∈ (q.ref.getMap db).entries, ∀ b ∈ (q.ref.getMap db).entries,
      a.2.key = b.2.key → a.1 = b.1) :
    q.KeyNoClashM db := by
  intro id raw r' hget hid hkr
  rw [h, Bool.eq_false_iff]
  intro hany
  obtain ⟨⟨k, u⟩, hmem, hp⟩ := List.any_eq_true.mp hany
  have hk : u.id = k := hwell k u ((TableMap.get_some_iff_mem _ _ _).mpr hmem)
  have hrid : raw.id = id := hwell id raw hget
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hp
  have hsame : k = id := hapart (k, u) hmem (id, raw) ((TableMap.get_some_iff_mem _ _ _).mp hget)
    (hp.2.trans hkr)
  exact hp.1 (by rw [hk, hsame, hid, hrid])

/-! ## Composable `wp` specifications for `Queue.*` -/

theorem decodeJobRow_poison_deadLetter (raw : JobRow) (st l : Int64) (note : String)
    (hpending : raw.status = Status.pending.code)
    (hnone : q.decodeJobRow raw = none) :
    q.decodeJobRow { raw with status := st, lease := l, note := note } = none := by
  unfold decodeJobRow at hnone ⊢
  cases hw : q.payload.decode raw.work with
  | none => simp
  | some w => simp [hw, hpending, Status.ofCode_code] at hnone

theorem claimed_fields (cfg : Config) (now_ms : Int64) (j : Job W) :
    let j' := cfg.claimed now_ms j
    j'.id = j.id ∧ j'.key = j.key ∧ j'.work = j.work ∧ j'.every_ms = j.every_ms ∧ j'.runs = j.runs := by
  unfold Config.claimed
  split <;> simp

theorem finished_fields (cfg : Config) (now_ms : Int64) (j : Job W) (v : Verdict) :
    let j' := cfg.finished now_ms j v
    j'.id = j.id ∧ j'.key = j.key ∧ j'.work = j.work ∧ j'.every_ms = j.every_ms ∧
      (j.every_ms = 0 → j'.runs = j.runs) := by
  unfold Config.finished
  cases v with
  | ok =>
    dsimp only
    split
    · next h =>
      split
      · exact ⟨rfl, rfl, rfl, rfl, fun hev => by rw [hev] at h; exact absurd h (by decide)⟩
      · exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | retry _ =>
    dsimp only
    split <;> exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | fatal _ =>
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- Composable weakest precondition for `Queue.enqueueWithIdM`. -/
theorem wp_enqueueWithIdM {E : Type} (spec : EnqueueSpec W) (onErr : String → E)
    (post : Enqueued → S → Prop) (m : Moment) (db : S)
    (hadded :
      let job : Job W :=
        { id := spec.id, key := spec.key, work := spec.work, due_ms := spec.due_ms,
          status := .pending, attempts := 0, lease := 0,
          every_ms := spec.every_ms, created_at_ms := spec.created_at_ms }
      let row := q.encodeJobRow job
      q.ref.clashes (q.ref.getMap db) row = false →
      (q.ref.getMap db).contains spec.id = false →
      post (.added spec.id) (q.ref.setMap db ((q.ref.getMap db).insert spec.id row).2))
    (halready : ∀ r,
      r ∈ (q.ref.getMap db).scanInOrder ((JobRow.colKey q.layout).eq spec.key).eval
        (OrderBy.pk (t := q.ref.codec)).before 1 →
      post (.already r.id) db) :
    (q.enqueueWithIdM spec onErr).wp post m db := by
  unfold enqueueWithIdM
  let job : Job W :=
    { id := spec.id, key := spec.key, work := spec.work, due_ms := spec.due_ms,
      status := .pending, attempts := 0, lease := 0,
      every_ms := spec.every_ms, created_at_ms := spec.created_at_ms }
  let row := q.encodeJobRow job
  cases hfit : q.fitsHeadroom job with
  | false => simp [job, hfit, DbM.wp_abort]
  | true =>
    simp only [job, hfit, ↓reduceIte, DbM.bind_eq, DbM.wp_bind, TableRef.wp_insert,
      q.layout.keyOf_eq, encodeJobRow]
    cases hcl : q.ref.clashes (q.ref.getMap db) row with
    | true =>
      have hcl' : q.ref.clashes (q.ref.getMap db) (q.encodeJobRow job) = true := hcl
      simp only [encodeJobRow, job] at hcl'
      simp only [hcl', ↓reduceIte, Bool.false_eq_true, DbM.wp_bind, TableRef.wp_scanWhere]
      cases hsc : (q.ref.getMap db).scanInOrder ((JobRow.colKey q.layout).eq spec.key).eval
          (OrderBy.pk (t := q.ref.codec)).before 1 with
      | nil => trivial
      | cons r rs => exact halready r (by rw [hsc]; exact List.mem_cons_self)
    | false =>
      have hcl' : q.ref.clashes (q.ref.getMap db) (q.encodeJobRow job) = false := hcl
      simp only [encodeJobRow, job] at hcl'
      simp only [hcl', Bool.false_eq_true, ↓reduceIte, TableMap.insert]
      by_cases hc : (q.ref.getMap db).contains spec.id = true
      · simp only [hc, ↓reduceIte, Bool.false_eq_true, TableRef.set_get, DbM.wp_bind,
          TableRef.wp_scanWhere]
        cases hsc : (q.ref.getMap db).scanInOrder ((JobRow.colKey q.layout).eq spec.key).eval
            (OrderBy.pk (t := q.ref.codec)).before 1 with
        | nil => trivial
        | cons r rs => exact halready r (by rw [hsc]; exact List.mem_cons_self)
      · have hcf : (q.ref.getMap db).contains spec.id = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, DbM.pure_eq, DbM.wp_pure]
        simpa [row, job, encodeJobRow, TableMap.insert, hcf] using hadded hcl hcf

/-- Composable weakest precondition for `Queue.enqueueM`. -/
theorem wp_enqueueM (key : String) (work : W) (due_ms : Int64) (every_ms : Int64 := 0)
    (post : Enqueued → S → Prop) (m : Moment) (db : S)
    (hadded : ∀ id : Int64,
      let job : Job W :=
        { id, key, work, due_ms, status := .pending, attempts := 0, lease := 0,
          every_ms, created_at_ms := Int64.ofNat m.now_ms }
      let row := q.encodeJobRow job
      q.ref.clashes (q.ref.getMap db) row = false →
      (q.ref.getMap db).contains id = false →
      post (.added id) (q.ref.setMap db ((q.ref.getMap db).insert id row).2))
    (halready : ∀ r,
      r ∈ (q.ref.getMap db).scanInOrder ((JobRow.colKey q.layout).eq key).eval
        (OrderBy.pk (t := q.ref.codec)).before 1 →
      post (.already r.id) db) :
    (q.enqueueM key work due_ms every_ms).wp post m db := by
  unfold enqueueM
  db_wp
  intro id
  exact q.wp_enqueueWithIdM _ _ post m db (hadded id) halready

/-- Composable weakest precondition for `Queue.claimM`: separates the no-op case (missing, stale,
or oversize), the normal claim case (for either full or empty fallback note, with `db'` either
unchanged on clash or updated), and the poison-pill dead-letter case. -/
theorem wp_claimM {E : Type} (cfg : Config) (id now_ms : Int64)
    (post : Option (Job W) → S → Prop) (m : Moment) (db : S)
    (hnoop : post none db)
    (hclaimed : ∀ raw j, (q.ref.getMap db).get id = some raw →
      q.decodeJobRow raw = some j → j.status = .pending ∧ j.due_ms ≤ now_ms →
      ∀ noteVal : String,
        let j' := { cfg.claimed now_ms j with note := noteVal }
        let r' := q.encodeJobRow j'
        post (if j'.status = .pending then some j' else none)
          (if q.ref.clashes (q.ref.getMap db) r' then db
           else q.ref.setMap db ((q.ref.getMap db).update r'.id (fun _ => r')).2))
    (hpoison : ∀ raw, (q.ref.getMap db).get id = some raw →
      q.decodeJobRow raw = none → raw.status = Status.pending.code ∧ raw.due_ms ≤ now_ms →
      ∀ noteVal : String,
        let dl := { raw with status := Status.failed.code, lease := raw.lease + 1, note := noteVal }
        q.ref.clashes (q.ref.getMap db) dl = false →
        post none (q.ref.setMap db ((q.ref.getMap db).update dl.id (fun _ => dl)).2)) :
    (q.claimM (E := E) cfg id now_ms).wp post m db := by
  unfold claimM
  rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_get]
  cases hget : (q.ref.getMap db).get id with
  | none => exact hnoop
  | some raw =>
    dsimp only
    cases hdec : q.decodeJobRow raw with
    | some j =>
      dsimp only
      split
      · next hpend =>
        have hstep (noteVal : String) :
            let j' := { cfg.claimed now_ms j with note := noteVal }
            let r' := q.encodeJobRow j'
            ((q.ref.replace_ (E := E) r') >>= fun _ =>
                (pure (if j'.status = .pending then some j' else none) : TxnM S E (Option (Job W)))).wp
              post m db := by
          intro j' r'
          rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_replace_, q.layout.keyOf_eq]
          have hc := hclaimed raw j hget hdec hpend noteVal
          cases hcl : q.ref.clashes (q.ref.getMap db) r' with
          | true => simpa [j', r', hcl, DbM.pure_eq, DbM.wp_pure] using hc
          | false => simpa [j', r', hcl, DbM.pure_eq, DbM.wp_pure] using hc
        split
        · exact hstep (cfg.claimed now_ms j).note
        · split
          · exact hstep ""
          · exact hnoop
      · exact hnoop
    | none =>
      dsimp only
      split
      · next hpend =>
        have hdl (noteVal : String) :
            let dl := { raw with status := Status.failed.code, lease := raw.lease + 1, note := noteVal }
            ((q.ref.replace_ (E := E) dl) >>= fun _ => (pure none : TxnM S E (Option (Job W)))).wp
              post m db := by
          intro dl
          rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_replace_, q.layout.keyOf_eq]
          cases hcl : q.ref.clashes (q.ref.getMap db) dl with
          | true => simpa [DbM.pure_eq, DbM.wp_pure] using hnoop
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, DbM.pure_eq, DbM.wp_pure]
            exact hpoison raw hget hdec hpend noteVal hcl
        split
        · exact hdl (cfg.clean "unreadable job payload")
        · split
          · exact hdl ""
          · exact hnoop
      · exact hnoop

/-- Composable weakest precondition for `Queue.finishWithM`: separates the `false` no-op paths
from the successful replace + `onFinish` hook path (for either full or empty fallback note). -/
theorem wp_finishWithM {E : Type} (cfg : Config)
    (onFinish : Job W → Verdict → TxnM S E Unit)
    (id lease now_ms : Int64) (v : Verdict)
    (post : Bool → S → Prop) (m : Moment) (db : S)
    (hfalse : post false db)
    (hmiss : ∀ raw j, (q.ref.getMap db).get id = some raw →
      q.decodeJobRow raw = some j → j.status = .pending ∧ j.lease = lease →
      ∀ noteVal : String,
        let j' := { cfg.finished now_ms j v with note := noteVal }
        let rf := q.encodeJobRow j'
        q.ref.clashes (q.ref.getMap db) rf = false →
        ((q.ref.getMap db).update rf.id (fun _ => rf)).1 = false →
        post false (q.ref.setMap db ((q.ref.getMap db).update rf.id (fun _ => rf)).2))
    (hfinish : ∀ raw j, (q.ref.getMap db).get id = some raw →
      q.decodeJobRow raw = some j → j.status = .pending ∧ j.lease = lease →
      ∀ noteVal : String,
        let j' := { cfg.finished now_ms j v with note := noteVal }
        let rf := q.encodeJobRow j'
        q.ref.clashes (q.ref.getMap db) rf = false →
        ((q.ref.getMap db).update rf.id (fun _ => rf)).1 = true →
        (onFinish j v).wp (fun _ db₂ => post true db₂) m
          (q.ref.setMap db ((q.ref.getMap db).update rf.id (fun _ => rf)).2)) :
    (q.finishWithM cfg onFinish id lease now_ms v).wp post m db := by
  unfold finishWithM
  rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_get]
  cases hget : (q.ref.getMap db).get id with
  | none => exact hfalse
  | some raw =>
    dsimp only
    cases hdec : q.decodeJobRow raw with
    | none => exact hfalse
    | some j =>
      dsimp only
      split
      · next hmatch =>
        have hstep (noteVal : String) :
            let j' := { cfg.finished now_ms j v with note := noteVal }
            let rf := q.encodeJobRow j'
            ((q.ref.replace (E := E) rf) >>= fun ok =>
              if ok = true then (onFinish j v >>= fun _ => (pure ok : TxnM S E Bool))
              else (pure ok : TxnM S E Bool)).wp post m db := by
          intro j' rf
          rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_replace, q.layout.keyOf_eq]
          cases hcl : q.ref.clashes (q.ref.getMap db) rf with
          | true => simpa [DbM.pure_eq, DbM.wp_pure] using hfalse
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hok : ((q.ref.getMap db).update rf.id (fun _ => rf)).1 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, DbM.pure_eq, DbM.wp_pure]
              exact hmiss raw j hget hdec hmatch noteVal hcl hok
            | true =>
              simp only [↓reduceIte, DbM.bind_eq, DbM.pure_eq, DbM.wp_bind, DbM.wp_pure]
              exact hfinish raw j hget hdec hmatch noteVal hcl hok
        split
        · next rf hchosen =>
          by_cases ha1 : q.table.admits (JobRow.toRow (q.encodeJobRow (cfg.finished now_ms j v))) = true
          · simp only [ha1, ↓reduceIte, Option.some.injEq] at hchosen
            subst hchosen
            exact hstep (cfg.finished now_ms j v).note
          · simp only [ha1, Bool.false_eq_true, ↓reduceIte] at hchosen
            by_cases ha2 : q.table.admits (JobRow.toRow (q.encodeJobRow { cfg.finished now_ms j v with note := "" })) = true
            · simp only [ha2, ↓reduceIte, Option.some.injEq] at hchosen
              subst hchosen
              exact hstep ""
            · simp [ha2] at hchosen
        · exact hfalse
      · exact hfalse

/-- Composable weakest precondition for `Queue.cancelM`. -/
theorem wp_cancelM {E : Type} (key : String)
    (post : Bool → S → Prop) (m : Moment) (db : S)
    (hfalse : post false db)
    (hcancel : ∀ r,
      r ∈ (q.ref.getMap db).scanInOrder ((JobRow.colKey q.layout).eq key).eval
        (OrderBy.pk (t := q.ref.codec)).before 1 →
      r.status = Status.pending.code →
      let r' := { r with status := Status.cancelled.code, lease := r.lease + 1 }
      q.ref.clashes (q.ref.getMap db) r' = false →
      post ((q.ref.getMap db).update r'.id (fun _ => r')).1
        (q.ref.setMap db ((q.ref.getMap db).update r'.id (fun _ => r')).2)) :
    (q.cancelM (E := E) key).wp post m db := by
  unfold cancelM
  rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_scanWhere]
  cases hsc : (q.ref.getMap db).scanInOrder ((JobRow.colKey q.layout).eq key).eval
      (OrderBy.pk (t := q.ref.codec)).before 1 with
  | nil => exact hfalse
  | cons r rs =>
    dsimp only
    split
    · next hpend =>
      rw [TableRef.wp_replace, q.layout.keyOf_eq]
      cases hcl : q.ref.clashes (q.ref.getMap db)
          { r with status := Status.cancelled.code, lease := r.lease + 1 } with
      | true => simpa [hcl] using hfalse
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hcancel r (by rw [hsc]; exact List.mem_cons_self) hpend hcl
    · exact hfalse

end Queue

end Lanes.Db.Jobs
