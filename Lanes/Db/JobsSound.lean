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
  ⟨Json.ofText?_text⟩

/-- A JSON-encoded queue's payload is lawful whenever `W` has `LawfulJson` and `PlainJson`. -/
instance Queue.json_lawful {Db W : Type} [DbState Db] [ToJson W] [FromJson W]
    [LawfulJson W] [PlainJson W]
    (ref : TableRef Db Int64 JobRow) (layout : JobRow.Layout ref.codec) :
    (Queue.json (W := W) ref layout).payload.Lawful :=
  Payload.json_lawful

/-- Exact wire-byte count of a `JobRow` on any standard jobs table (`key = 1`,
`indexes = [byKey, byDue]`): `260` bytes of fixed fields and index overhead, three times the
key's UTF-8 bytes (row plus two unique-index guard parameters), plus the encoded work and note. -/
theorem JobRow.rowBytes_eq {t : Sql.Table} (hkey : t.key = 1)
    (hidx : t.indexes = [byKey, byDue]) (r : JobRow) :
    t.rowBytes (JobRow.toRow r) =
      260 + 3 * r.key.utf8ByteSize + r.work.utf8ByteSize + r.note.utf8ByteSize := by
  have hrow : JobRow.toRow r =
      [.int r.id, .text r.key, .text r.work, .int r.due_ms, .int r.status, .int r.attempts,
       .int r.lease, .int r.every_ms, .text r.note, .int r.created_at_ms, .int r.runs] := rfl
  rw [hrow]
  simp only [Sql.Table.rowBytes, Sql.Table.keyOf, hkey, hidx, byKey, byDue, Sql.Index.project,
    Sql.Value.wireBytes, List.filter, List.map, List.take, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, List.sum_cons, List.sum_nil, Option.getD_some]
  omega

variable {S W : Type} [DbState S] (q : Queue S W)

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
  simp only [Config.spent, Config.attemptsLimit, h, decide_eq_false_iff_not, not_or]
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


/-! ## `DbM` job preservation and multi-worker lease uniqueness (`WorkerSound`) -/

/-- Every stored `JobRow` has its `id` field matching its primary key in `ref`. -/
def IdWell  (db : S) : Prop :=
  ∀ id raw, (q.ref.getMap db).get id = some raw → raw.id = id

/-- The table holds a decodable job for `run` with `work`, at run number ≥ `run.number`
(and equal if `every_ms ≤ 0`). -/
def Has  (db : S) (run : Run) (w : W) : Prop :=
  ∃ raw j, (q.ref.getMap db).get run.job = some raw ∧ q.decodeJobRow raw = some j ∧
    j.id = run.job ∧ j.work = w ∧ run.number ≤ j.runs ∧ (¬ 0 < j.every_ms → j.runs = run.number)

theorem has_iff (db : S) (run : Run) (w : W) : q.Has db run w ↔
    ∃ raw j, (q.ref.getMap db).get run.job = some raw ∧ q.decodeJobRow raw = some j ∧
      j.id = run.job ∧ j.work = w ∧ run.number ≤ j.runs ∧ (¬ 0 < j.every_ms → j.runs = run.number) :=
  Iff.rfl

/-- A `DbM` transaction preserves `IdWell` and every `Has` job in `ref`. -/
def Keeps {E α : Type} (t : TxnM S E α) : Prop :=
  ∀ m ids i db a db' i', q.IdWell db → t.run m ids i db = .ok (a, db', i') →
    q.IdWell db' ∧ ∀ run w, q.Has db run w → q.Has db' run w

theorem decodeJobRow_id {raw : JobRow} {j : Job W} (h : q.decodeJobRow raw = some j) :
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
    q.IdWell db' ∧ (∀ run w, q.Has db run w → q.Has db' run w) := by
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
    q.IdWell db' ∧ (∀ run w, q.Has db run w → q.Has db' run w) := by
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

theorem listDue_keeps {E : Type} (now_ms : Int64) (limit : Nat) :
    q.Keeps (q.listDue (eff := .write) (E := E) now_ms limit) := by
  intro m ids i db a db' i' hwell hrun
  unfold listDue at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  simp only [TableRef.scanWhere, TableRef.scanWhereOp, DbM.pure_eq, DbM.run,
    Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl, -⟩ := hrun
  exact ⟨hwell, fun _ _ h => h⟩

/-- A listing changes nothing, and lists no more than one scan holds. -/
theorem listDue_run {E : Type} (now_ms : Int64) (limit : Nat)
    {m : Moment} {ids : Nat → Int64} {i : Nat} {db db' : S} {a : List Int64} {i' : Nat}
    (hrun : (q.listDue (eff := .write) (E := E) now_ms limit).run m ids i db = .ok (a, db', i')) :
    db' = db ∧ a.length ≤ Sql.Scan.limit_max := by
  unfold listDue at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  simp only [TableRef.scanWhere, TableRef.scanWhereOp, DbM.pure_eq, DbM.run,
    Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨rfl, rfl, -⟩ := hrun
  refine ⟨rfl, ?_⟩
  simp only [TableMap.scanInOrder, List.length_map, List.length_take]
  omega

theorem Keeps.pure {E α : Type} (a : α) :
    q.Keeps (Pure.pure a : TxnM S E α) := by
  intro m ids i db b db' i' hwell hrun
  simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl, -⟩ := hrun
  exact ⟨hwell, fun _ _ h => h⟩

theorem Keeps.bind {E α β : Type} {t : TxnM S E α}
    {f : α → TxnM S E β} (ht : q.Keeps t) (hf : ∀ a, q.Keeps (f a)) :
    q.Keeps (t >>= f) := by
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

/-! ## How a claim, a finish and a cancel run -/

theorem same_note {j j' : Job W} (h : j.Same j') (note : String) : j.Same { j' with note } :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

private theorem run_bind_ok {E α β : Type} {t : TxnM S E α} {f : α → TxnM S E β} {m : Moment}
    {ids : Nat → Int64} {i : Nat} {db db' : S} {b : β} {i' : Nat}
    (h : (t >>= f).run m ids i db = .ok (b, db', i')) :
    ∃ a db₁ i₁, t.run m ids i db = .ok (a, db₁, i₁) ∧ (f a).run m ids i₁ db₁ = .ok (b, db', i') := by
  rw [DbM.bind_eq, DbM.run_bind] at h
  cases ht : t.run m ids i db with
  | error e => rw [ht] at h; cases h
  | ok res =>
    obtain ⟨a, db₁, i₁⟩ := res
    rw [ht] at h
    exact ⟨a, db₁, i₁, rfl, h⟩

private theorem run_pure_ok {E α : Type} {a b : α} {m : Moment} {ids : Nat → Int64} {i : Nat}
    {db db' : S} {i' : Nat} (h : (pure a : TxnM S E α).run m ids i db = .ok (b, db', i')) :
    b = a ∧ db' = db ∧ i' = i := by
  simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

private theorem update_false {m : TableMap Int64 JobRow} {k : Int64} {f : JobRow → JobRow}
    (h : (m.update k f).1 = false) : (m.update k f).2 = m := by
  simp only [TableMap.update, TableMap.updateReturning] at h ⊢
  split at h
  · simp
  · simp at h

/-- A replace that wrote nothing left the table as it was. -/
private theorem replaceOp_false {r : JobRow} {db : S}
    (h : ((q.ref.replaceOp r).eval db).1 = false) : ((q.ref.replaceOp r).eval db).2 = db := by
  simp only [TableRef.replaceOp] at h ⊢
  split
  · rfl
  · next hcl =>
    simp only [hcl, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [update_false h, TableRef.set_get]

private theorem fit_note {r rf : JobRow} (h : q.fit r = some rf) : ∃ note, rf = { r with note } := by
  unfold fit at h
  split at h
  · cases h; exact ⟨r.note, rfl⟩
  · split at h
    · cases h; exact ⟨"", rfl⟩
    · cases h

/-- `db'` is `db₁` after `onEnd` ran, told of the ending of the job the row `r` holds if it ended. -/
def Told {E : Type} (onEnd : Ending W → TxnM S E Unit) (r : JobRow) (m : Moment)
    (ids : Nat → Int64) (i : Nat) (db₁ db' : S) (i' : Nat) : Prop :=
  match q.ending? r with
  | some e => (onEnd e).run m ids i db₁ = .ok ((), db', i')
  | none => db' = db₁ ∧ i' = i

theorem ending?_encode [q.payload.Lawful] (j : Job W) :
    q.ending? (q.encodeJobRow j) = Ending.of? j := by
  simp [ending?, decodeJobRow_encodeJobRow]

theorem ending?_unreadable {r : JobRow} (hbad : q.decodeJobRow r = none)
    (hst : r.status ≠ Status.pending.code) : q.ending? r = some (.unreadable r) := by
  simp [ending?, hbad, hst]

/-- A write commits having written nothing, the table as it was, or having written a row of
`r`'s over its own and then told `onEnd` of it (`Told`). -/
theorem write_run {E : Type} {onEnd : Ending W → TxnM S E Unit} {r : JobRow} {m : Moment}
    {ids : Nat → Int64} {i : Nat} {db db' : S} {o : Option JobRow} {i' : Nat}
    (h : (q.write onEnd r).run m ids i db = .ok (o, db', i')) :
    (o = none ∧ db' = db ∧ i' = i) ∨
      ∃ note, o = some { r with note } ∧ ((q.ref.replaceOp { r with note }).eval db).1 = true ∧
        q.Told onEnd { r with note } m ids i ((q.ref.replaceOp { r with note }).eval db).2 db' i' := by
  unfold write at h
  split at h
  · obtain ⟨rfl, rfl, rfl⟩ := run_pure_ok h
    exact .inl ⟨rfl, rfl, rfl⟩
  · next rf hf =>
    obtain ⟨note, rfl⟩ := q.fit_note hf
    obtain ⟨ok, db₁, i₁, hrep, hk⟩ := run_bind_ok h
    simp only [TableRef.replace, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrep
    obtain ⟨rfl, rfl, rfl⟩ := hrep
    cases hok : ((q.ref.replaceOp { r with note }).eval db).1 with
    | false =>
      simp only [hok, Bool.false_eq_true, ↓reduceIte] at hk
      obtain ⟨rfl, rfl, rfl⟩ := run_pure_ok hk
      exact .inl ⟨rfl, q.replaceOp_false hok, rfl⟩
    | true =>
      simp only [hok, ↓reduceIte] at hk
      refine .inr ⟨note, ?_, hok, ?_⟩ <;> (try unfold Told) <;> split at hk
      · obtain ⟨u, db₂, i₂, -, hk⟩ := run_bind_ok hk
        exact (run_pure_ok hk).1
      · exact (run_pure_ok hk).1
      · next e he =>
        rw [he]
        obtain ⟨u, db₂, i₂, htell, hk⟩ := run_bind_ok hk
        obtain ⟨-, rfl, rfl⟩ := run_pure_ok hk
        exact htell
      · next he =>
        rw [he]
        obtain ⟨-, rfl, rfl⟩ := run_pure_ok hk
        exact ⟨rfl, rfl⟩

/-- A claim commits having changed nothing, or having written the job as claimed, or a row whose
work does not read as failed, and told `onEnd`. -/
theorem claim_run {E : Type} {cfg : Config} {onEnd : Ending W → TxnM S E Unit}
    {id now_ms : Int64} {m : Moment} {ids : Nat → Int64} {i : Nat} {db db' : S}
    {o : Option (Job W)} {i' : Nat}
    (h : (q.claim cfg onEnd id now_ms).run m ids i db = .ok (o, db', i')) :
    (o = none ∧ db' = db ∧ i' = i) ∨
    (∃ raw j, (q.ref.getMap db).get id = some raw ∧ q.decodeJobRow raw = some j ∧
      j.status = .pending ∧ j.due_ms ≤ now_ms ∧ ∃ note,
        ((q.ref.replaceOp (q.encodeJobRow { cfg.claimed now_ms j with note })).eval db).1 = true ∧
        q.Told onEnd (q.encodeJobRow { cfg.claimed now_ms j with note }) m ids i
          ((q.ref.replaceOp (q.encodeJobRow { cfg.claimed now_ms j with note })).eval db).2 db' i' ∧
        o = if (cfg.claimed now_ms j).status = .pending then some { cfg.claimed now_ms j with note }
          else none) ∨
    (∃ raw, (q.ref.getMap db).get id = some raw ∧ q.decodeJobRow raw = none ∧
      raw.status = Status.pending.code ∧ raw.due_ms ≤ now_ms ∧ ∃ note,
        ((q.ref.replaceOp { raw with status := Status.failed.code, lease := raw.lease + 1, note }).eval
          db).1 = true ∧
        q.Told onEnd { raw with status := Status.failed.code, lease := raw.lease + 1, note } m ids i
          ((q.ref.replaceOp { raw with status := Status.failed.code, lease := raw.lease + 1, note }).eval
            db).2 db' i' ∧ o = none) := by
  unfold claim at h
  obtain ⟨got, db₀, i₀, hget, h⟩ := run_bind_ok h
  simp only [TableRef.get, TableRef.getOp, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hget
  obtain ⟨rfl, rfl, rfl⟩ := hget
  cases hg : (q.ref.getMap db).get id with
  | none =>
    rw [hg] at h
    obtain ⟨rfl, rfl, rfl⟩ := run_pure_ok h
    exact .inl ⟨rfl, rfl, rfl⟩
  | some raw =>
    rw [hg] at h
    simp only at h
    cases hdec : q.decodeJobRow raw with
    | some j =>
      rw [hdec] at h
      simp only at h
      split at h
      · next hpend =>
        obtain ⟨w, db₁, i₁, hw, hk⟩ := run_bind_ok h
        rcases q.write_run hw with ⟨rfl, rfl, rfl⟩ | ⟨note, rfl, hok, htold⟩
        · obtain ⟨rfl, rfl, rfl⟩ := run_pure_ok hk
          exact .inl ⟨rfl, rfl, rfl⟩
        · obtain ⟨rfl, rfl, rfl⟩ := run_pure_ok hk
          exact .inr (.inl ⟨raw, j, rfl, hdec, hpend.1, hpend.2, note, hok, htold, rfl⟩)
      · obtain ⟨rfl, rfl, rfl⟩ := run_pure_ok h
        exact .inl ⟨rfl, rfl, rfl⟩
    | none =>
      rw [hdec] at h
      simp only at h
      split at h
      · next hpend =>
        obtain ⟨w, db₁, i₁, hw, hk⟩ := run_bind_ok h
        obtain ⟨rfl, rfl, rfl⟩ := run_pure_ok hk
        rcases q.write_run hw with ⟨-, rfl, rfl⟩ | ⟨note, -, hok, htold⟩
        · exact .inl ⟨rfl, rfl, rfl⟩
        · exact .inr (.inr ⟨raw, rfl, hdec, hpend.1, hpend.2, note, hok, htold, rfl⟩)
      · obtain ⟨rfl, rfl, rfl⟩ := run_pure_ok h
        exact .inl ⟨rfl, rfl, rfl⟩

/-- A finish commits having changed nothing, or having written the job as the verdict leaves it
and told `onEnd`. -/
theorem finishWith_run {E : Type} {cfg : Config} {onEnd : Ending W → TxnM S E Unit}
    {id lease now_ms : Int64} {v : Verdict} {m : Moment} {ids : Nat → Int64} {i : Nat}
    {db db' : S} {b : Bool} {i' : Nat}
    (h : (q.finishWith cfg onEnd id lease now_ms v).run m ids i db = .ok (b, db', i')) :
    (b = false ∧ db' = db ∧ i' = i) ∨
    (∃ raw j, (q.ref.getMap db).get id = some raw ∧ q.decodeJobRow raw = some j ∧
      j.status = .pending ∧ j.lease = lease ∧ ∃ note,
        ((q.ref.replaceOp (q.encodeJobRow { cfg.finished now_ms j v with note })).eval db).1 = true ∧
        q.Told onEnd (q.encodeJobRow { cfg.finished now_ms j v with note }) m ids i
          ((q.ref.replaceOp (q.encodeJobRow { cfg.finished now_ms j v with note })).eval db).2 db' i' ∧
        b = true) := by
  unfold finishWith at h
  obtain ⟨got, db₀, i₀, hget, h⟩ := run_bind_ok h
  simp only [TableRef.get, TableRef.getOp, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hget
  obtain ⟨rfl, rfl, rfl⟩ := hget
  cases hg : (q.ref.getMap db).get id with
  | none =>
    rw [hg] at h
    obtain ⟨rfl, rfl, rfl⟩ := run_pure_ok h
    exact .inl ⟨rfl, rfl, rfl⟩
  | some raw =>
    rw [hg] at h
    simp only at h
    cases hdec : q.decodeJobRow raw with
    | none =>
      rw [hdec] at h
      obtain ⟨rfl, rfl, rfl⟩ := run_pure_ok h
      exact .inl ⟨rfl, rfl, rfl⟩
    | some j =>
      rw [hdec] at h
      simp only at h
      split at h
      · next hpend =>
        obtain ⟨w, db₁, i₁, hw, hk⟩ := run_bind_ok h
        obtain ⟨rfl, rfl, rfl⟩ := run_pure_ok hk
        rcases q.write_run hw with ⟨rfl, rfl, rfl⟩ | ⟨note, rfl, hok, htold⟩
        · exact .inl ⟨rfl, rfl, rfl⟩
        · exact .inr ⟨raw, j, rfl, hdec, hpend.1, hpend.2, note, hok, htold, rfl⟩
      · obtain ⟨rfl, rfl, rfl⟩ := run_pure_ok h
        exact .inl ⟨rfl, rfl, rfl⟩

/-- A cancel commits having changed nothing, or having written the pending row under the key as
cancelled and told `onEnd`. -/
theorem cancel_run {E : Type} {onEnd : Ending W → TxnM S E Unit} {key : String} {m : Moment}
    {ids : Nat → Int64} {i : Nat} {db db' : S} {b : Bool} {i' : Nat}
    (h : (q.cancel onEnd key).run m ids i db = .ok (b, db', i')) :
    (b = false ∧ db' = db ∧ i' = i) ∨
    (∃ r rest, (q.ref.getMap db).scanInOrder ((JobRow.colKey q.layout).eq key).eval
        (OrderBy.pk (t := q.ref.codec)).before 1 = r :: rest ∧
      r.status = Status.pending.code ∧ ∃ note,
        ((q.ref.replaceOp { r with status := Status.cancelled.code, lease := r.lease + 1, note }).eval
          db).1 = true ∧
        q.Told onEnd { r with status := Status.cancelled.code, lease := r.lease + 1, note } m ids i
          ((q.ref.replaceOp { r with status := Status.cancelled.code, lease := r.lease + 1, note }).eval
            db).2 db' i' ∧ b = true) := by
  unfold cancel at h
  obtain ⟨got, db₀, i₀, hscan, h⟩ := run_bind_ok h
  simp only [TableRef.scanWhere, TableRef.scanWhereOp, DbM.run, Except.ok.injEq,
    Prod.mk.injEq] at hscan
  obtain ⟨rfl, rfl, rfl⟩ := hscan
  split at h
  · next r rest hsc =>
    split at h
    · next hpend =>
      obtain ⟨w, db₁, i₁, hw, hk⟩ := run_bind_ok h
      obtain ⟨rfl, rfl, rfl⟩ := run_pure_ok hk
      rcases q.write_run hw with ⟨rfl, rfl, rfl⟩ | ⟨note, rfl, hok, htold⟩
      · exact .inl ⟨rfl, rfl, rfl⟩
      · exact .inr ⟨r, rest, hsc, hpend, note, hok, htold, rfl⟩
    · obtain ⟨rfl, rfl, rfl⟩ := run_pure_ok h
      exact .inl ⟨rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := run_pure_ok h
    exact .inl ⟨rfl, rfl, rfl⟩

/-! ## Every job that ends, ends with its hook told -/

/-- **A claim ends a job only with `onEnd` told, in its transaction (`DbM`).** A claim that
commits changed nothing, or wrote one row and then ran `onEnd`, told of the ending of the job the
row holds if it ended. -/
theorem claim_ends {E : Type} (cfg : Config) (onEnd : Ending W → TxnM S E Unit)
    (id now_ms : Int64) {m : Moment} {ids : Nat → Int64} {i : Nat} {db db' : S}
    {o : Option (Job W)} {i' : Nat}
    (h : (q.claim cfg onEnd id now_ms).run m ids i db = .ok (o, db', i')) :
    db' = db ∨ ∃ r, ((q.ref.replaceOp r).eval db).1 = true ∧
      q.Told onEnd r m ids i ((q.ref.replaceOp r).eval db).2 db' i' := by
  rcases q.claim_run h with ⟨-, rfl, -⟩ | ⟨_, _, _, _, _, _, note, hok, htold, _⟩ |
      ⟨_, _, _, _, _, note, hok, htold, _⟩
  · exact .inl rfl
  · exact .inr ⟨_, hok, htold⟩
  · exact .inr ⟨_, hok, htold⟩

/-- **A finish ends a job only with `onEnd` told, in its transaction (`DbM`).** -/
theorem finishWith_ends {E : Type} (cfg : Config) (onEnd : Ending W → TxnM S E Unit)
    (id lease now_ms : Int64) (v : Verdict) {m : Moment} {ids : Nat → Int64} {i : Nat}
    {db db' : S} {b : Bool} {i' : Nat}
    (h : (q.finishWith cfg onEnd id lease now_ms v).run m ids i db = .ok (b, db', i')) :
    db' = db ∨ ∃ r, ((q.ref.replaceOp r).eval db).1 = true ∧
      q.Told onEnd r m ids i ((q.ref.replaceOp r).eval db).2 db' i' := by
  rcases q.finishWith_run h with ⟨-, rfl, -⟩ | ⟨_, _, _, _, _, _, note, hok, htold, _⟩
  · exact .inl rfl
  · exact .inr ⟨_, hok, htold⟩

/-- **A cancel ends a job only with `onEnd` told, in its transaction (`DbM`).** -/
theorem cancel_ends {E : Type} (onEnd : Ending W → TxnM S E Unit) (key : String)
    {m : Moment} {ids : Nat → Int64} {i : Nat} {db db' : S} {b : Bool} {i' : Nat}
    (h : (q.cancel onEnd key).run m ids i db = .ok (b, db', i')) :
    db' = db ∨ ∃ r, ((q.ref.replaceOp r).eval db).1 = true ∧
      q.Told onEnd r m ids i ((q.ref.replaceOp r).eval db).2 db' i' := by
  rcases q.cancel_run h with ⟨-, rfl, -⟩ | ⟨_, _, _, _, note, hok, htold, _⟩
  · exact .inl rfl
  · exact .inr ⟨_, hok, htold⟩

/-- A write of a row that fits and clashes with none over the row of its id runs `onEnd` told
of its ending, on the table it leaves. -/
private theorem write_tells {E : Type} (onEnd : Ending W → TxnM S E Unit) (r : JobRow) {e : Ending W}
    (m : Moment) (ids : Nat → Int64) (i : Nat) (db : S) {id : Int64} {raw : JobRow}
    (hget : (q.ref.getMap db).get id = some raw) (hid : r.id = id)
    (hadmit : q.table.admits (JobRow.toRow r) = true)
    (hclash : q.ref.clashes (q.ref.getMap db) r = false) (he : q.ending? r = some e) :
    (q.write onEnd r).run m ids i db =
      ((onEnd e).run m ids i (q.ref.setMap db ((q.ref.getMap db).update id (fun _ => r)).2)).map
        fun p => (some r, p.2) := by
  have hkey : q.ref.codec.keyOf r = id := by rw [q.layout.keyOf_eq]; exact hid
  have hupd : ((q.ref.getMap db).update id (fun _ => r)).1 = true := by
    simp [TableMap.update, TableMap.updateReturning, hget]
  unfold write fit
  simp only [hadmit, ↓reduceIte]
  rw [DbM.bind_eq, DbM.run_bind]
  simp only [TableRef.replace, TableRef.replaceOp, DbM.run, hclash, Bool.false_eq_true, ↓reduceIte,
    hkey, hupd, he]
  rw [DbM.bind_eq, DbM.run_bind]
  cases (onEnd e).run m ids i (q.ref.setMap db ((q.ref.getMap db).update id (fun _ => r)).2) with
  | error err => rfl
  | ok p => obtain ⟨u, db₂, i₂⟩ := p; rfl

/-- **A claim that finds a job's attempts spent fails it and tells `onEnd`, in its transaction
(`DbM`).** -/
theorem claim_exhausts [q.payload.Lawful] {E : Type} (cfg : Config)
    (onEnd : Ending W → TxnM S E Unit) (id now_ms : Int64) (m : Moment) (ids : Nat → Int64)
    (i : Nat) (db : S) {raw : JobRow} {j : Job W}
    (hget : (q.ref.getMap db).get id = some raw) (hdec : q.decodeJobRow raw = some j)
    (hid : j.id = id) (hpend : j.status = .pending ∧ j.due_ms ≤ now_ms) (hspent : cfg.spent j = true)
    (hadmit : q.table.admits (JobRow.toRow (q.encodeJobRow (cfg.claimed now_ms j))) = true)
    (hclash : q.ref.clashes (q.ref.getMap db) (q.encodeJobRow (cfg.claimed now_ms j)) = false) :
    (q.claim cfg onEnd id now_ms).run m ids i db =
      ((onEnd (.failed (cfg.claimed now_ms j))).run m ids i
        (q.ref.setMap db ((q.ref.getMap db).update id
          (fun _ => q.encodeJobRow (cfg.claimed now_ms j))).2)).map fun p => (none, p.2) := by
  have hst : (cfg.claimed now_ms j).status = .failed := by simp [Config.claimed, hspent]
  have hcid : (q.encodeJobRow (cfg.claimed now_ms j)).id = id := by
    simp [encodeJobRow, Config.claimed, hspent, hid]
  have he : q.ending? (q.encodeJobRow (cfg.claimed now_ms j)) = some (.failed (cfg.claimed now_ms j)) := by
    rw [ending?_encode]; simp [Ending.of?, hst]
  unfold claim
  rw [DbM.bind_eq, DbM.run_bind]
  simp only [TableRef.get, TableRef.getOp, DbM.run, hget, hdec, hpend, and_self, ↓reduceIte]
  rw [DbM.bind_eq, DbM.run_bind, q.write_tells onEnd (q.encodeJobRow (cfg.claimed now_ms j)) m ids i db hget hcid hadmit
    hclash he]
  cases (onEnd (.failed (cfg.claimed now_ms j))).run m ids i _ with
  | error err => rfl
  | ok p => obtain ⟨u, db₂, i₂⟩ := p; simp [hst, DbM.pure_eq, DbM.run, Except.map]

/-- **Poison-pill dead-lettering (`DbM`).** Claiming a pending due row whose payload fails to
decode fails it (`.failed`, `lease + 1`) and tells `onEnd` that it is unreadable, in its
transaction, answering no job. -/
theorem claim_deadLetters_poison {E : Type}
    (cfg : Config) (onEnd : Ending W → TxnM S E Unit) (id now_ms : Int64) (m : Moment)
    (ids : Nat → Int64) (i : Nat) (db : S) {raw : JobRow}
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
    let dl := { raw with status := Status.failed.code, lease := raw.lease + 1,
                         note := cfg.clean "unreadable job payload" }
    (q.claim cfg onEnd id now_ms).run m ids i db =
      ((onEnd (.unreadable dl)).run m ids i
        (q.ref.setMap db ((q.ref.getMap db).update id (fun _ => dl)).2)).map fun p => (none, p.2) := by
  intro dl
  have hdl : q.decodeJobRow dl = none := q.decodeJobRow_poison_deadLetter raw _ _ _ hpend.1 hbad
  have he : q.ending? dl = some (.unreadable dl) :=
    q.ending?_unreadable hdl (by simp [dl, Status.code])
  unfold claim
  rw [DbM.bind_eq, DbM.run_bind]
  simp only [TableRef.get, TableRef.getOp, DbM.run, hget, hbad, hpend, and_self, ↓reduceIte]
  rw [DbM.bind_eq, DbM.run_bind, q.write_tells onEnd dl m ids i db hget hid hadmit hclash he]
  cases (onEnd (.unreadable dl)).run m ids i _ with
  | error err => rfl
  | ok p => obtain ⟨u, db₂, i₂⟩ := p; simp [DbM.pure_eq, DbM.run, Except.map]

/-- **A finish that ends a job tells `onEnd`, in its transaction (`DbM`).** -/
theorem finishWith_tells [q.payload.Lawful] {E : Type} (cfg : Config)
    (onEnd : Ending W → TxnM S E Unit) (id lease now_ms : Int64) (v : Verdict) (m : Moment)
    (ids : Nat → Int64) (i : Nat) (db : S) {raw : JobRow} {j : Job W} {e : Ending W}
    (hget : (q.ref.getMap db).get id = some raw) (hdec : q.decodeJobRow raw = some j)
    (hmatch : j.status = .pending ∧ j.lease = lease) (hid : j.id = id)
    (hadmit : q.table.admits (JobRow.toRow (q.encodeJobRow (cfg.finished now_ms j v))) = true)
    (hclash : q.ref.clashes (q.ref.getMap db) (q.encodeJobRow (cfg.finished now_ms j v)) = false)
    (he : Ending.of? (cfg.finished now_ms j v) = some e) :
    (q.finishWith cfg onEnd id lease now_ms v).run m ids i db =
      ((onEnd e).run m ids i (q.ref.setMap db ((q.ref.getMap db).update id
        (fun _ => q.encodeJobRow (cfg.finished now_ms j v))).2)).map fun p => (true, p.2) := by
  have hfid : (q.encodeJobRow (cfg.finished now_ms j v)).id = id :=
    (finished_fields cfg now_ms j v).1.trans hid
  unfold finishWith
  rw [DbM.bind_eq, DbM.run_bind]
  simp only [TableRef.get, TableRef.getOp, DbM.run, hget, hdec, hmatch, and_self, ↓reduceIte]
  rw [DbM.bind_eq, DbM.run_bind,
    q.write_tells onEnd (q.encodeJobRow (cfg.finished now_ms j v)) m ids i db hget hfid hadmit
      hclash ((q.ending?_encode _).trans he)]
  cases (onEnd e).run m ids i _ with
  | error err => rfl
  | ok p => obtain ⟨u, db₂, i₂⟩ := p; simp [DbM.pure_eq, DbM.run, Except.map]

/-- **Atomic hook abort rollback (`DbM`).** If `onEnd`, told of the job a finish ends, aborts with
`e`, the finish aborts with `e`: no part of it commits. -/
theorem finishWith_abort [q.payload.Lawful] {E : Type}
    (cfg : Config) (onEnd : Ending W → TxnM S E Unit)
    (id lease now_ms : Int64) (v : Verdict) (m : Moment) (ids : Nat → Int64) (i : Nat)
    (db : S) {raw : JobRow} {j : Job W} {ending : Ending W} {e : E}
    (hget : (q.ref.getMap db).get id = some raw)
    (hdec : q.decodeJobRow raw = some j)
    (hmatch : j.status = .pending ∧ j.lease = lease)
    (hid : j.id = id)
    (hadmit : q.table.admits (JobRow.toRow (q.encodeJobRow (cfg.finished now_ms j v))) = true)
    (hclash : q.ref.clashes (q.ref.getMap db) (q.encodeJobRow (cfg.finished now_ms j v)) = false)
    (hend : Ending.of? (cfg.finished now_ms j v) = some ending)
    (habort : (onEnd ending).run m ids i
      (q.ref.setMap db ((q.ref.getMap db).update id (fun _ => q.encodeJobRow (cfg.finished now_ms j v))).2) =
      .error e) :
    (q.finishWith cfg onEnd id lease now_ms v).run m ids i db = .error e := by
  rw [q.finishWith_tells cfg onEnd id lease now_ms v m ids i db hget hdec hmatch hid hadmit hclash
    hend, habort]
  rfl

/-- **A cancel tells `onEnd` of the job it cancels, in its transaction (`DbM`).** -/
theorem cancel_tells {E : Type} (onEnd : Ending W → TxnM S E Unit) (key : String) (m : Moment)
    (ids : Nat → Int64) (i : Nat) (db : S) {r : JobRow} {rest : List JobRow} {j : Job W}
    (hscan : (q.ref.getMap db).scanInOrder ((JobRow.colKey q.layout).eq key).eval
      (OrderBy.pk (t := q.ref.codec)).before 1 = r :: rest)
    (hpend : r.status = Status.pending.code) (hget : (q.ref.getMap db).get r.id = some r)
    (hdec : q.decodeJobRow { r with status := Status.cancelled.code, lease := r.lease + 1 } = some j)
    (hadmit : q.table.admits (JobRow.toRow
      { r with status := Status.cancelled.code, lease := r.lease + 1 }) = true)
    (hclash : q.ref.clashes (q.ref.getMap db)
      { r with status := Status.cancelled.code, lease := r.lease + 1 } = false) :
    (q.cancel onEnd key).run m ids i db =
      ((onEnd (.cancelled j)).run m ids i (q.ref.setMap db ((q.ref.getMap db).update r.id
        (fun _ => { r with status := Status.cancelled.code, lease := r.lease + 1 })).2)).map
        fun p => (true, p.2) := by
  have hj : j.status = .cancelled := by
    unfold decodeJobRow at hdec
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hdec
    obtain ⟨_, _, st, hcode, rfl⟩ := hdec
    simp [Status.code, Status.ofCode] at hcode
    exact hcode.symm
  have he : q.ending? { r with status := Status.cancelled.code, lease := r.lease + 1 } =
      some (.cancelled j) := by simp [ending?, hdec, Ending.of?, hj]
  unfold cancel
  rw [DbM.bind_eq, DbM.run_bind]
  simp only [TableRef.scanWhere, TableRef.scanWhereOp, DbM.run, hscan, hpend, ↓reduceIte]
  rw [DbM.bind_eq, DbM.run_bind, q.write_tells onEnd { r with status := Status.cancelled.code, lease := r.lease + 1 } m ids i db
    hget rfl hadmit hclash he]
  cases (onEnd (.cancelled j)).run m ids i _ with
  | error err => rfl
  | ok p => obtain ⟨u, db₂, i₂⟩ := p; simp [DbM.pure_eq, DbM.run, Except.map]

private theorem keeps_told {E : Type} {onEnd : Ending W → TxnM S E Unit}
    (honEnd : ∀ e, q.Keeps (onEnd e)) {r : JobRow} {db db₁ db' : S} {m : Moment}
    {ids : Nat → Int64} {i i' : Nat}
    (hmid : q.IdWell db₁ ∧ ∀ run w, q.Has db run w → q.Has db₁ run w)
    (h : q.Told onEnd r m ids i db₁ db' i') :
    q.IdWell db' ∧ ∀ run w, q.Has db run w → q.Has db' run w := by
  unfold Told at h
  split at h
  · obtain ⟨hw', hk'⟩ := honEnd _ m ids i db₁ () db' i' hmid.1 h
    exact ⟨hw', fun run w hh => hk' run w (hmid.2 run w hh)⟩
  · obtain ⟨rfl, -⟩ := h
    exact hmid

/-- A claim keeps every job, when its hook does. -/
theorem claim_keeps [q.payload.Lawful] {E : Type} (cfg : Config)
    {onEnd : Ending W → TxnM S E Unit} (honEnd : ∀ e, q.Keeps (onEnd e)) (id now_ms : Int64) :
    q.Keeps (q.claim cfg onEnd id now_ms) := by
  intro m ids i db a db' i' hwell hrun
  rcases q.claim_run hrun with ⟨-, rfl, -⟩ | ⟨raw, j, hget, hdec, -, -, note, -, htold, -⟩ |
      ⟨raw, hget, hdec, -, -, note, -, htold, -⟩
  · exact ⟨hwell, fun _ _ h => h⟩
  · exact q.keeps_told honEnd
      (q.replace_same_keeps hwell hget hdec (same_note (claimed_same cfg now_ms j) note)) htold
  · exact q.keeps_told honEnd (q.replace_deadLetter_keeps hwell hget hdec) htold

/-- A finish keeps every job, when its hook does. -/
theorem finishWith_keeps [q.payload.Lawful] {E : Type}
    (cfg : Config) (onEnd : Ending W → TxnM S E Unit)
    (honEnd : ∀ e, q.Keeps (onEnd e)) (id lease now_ms : Int64) (v : Verdict) :
    q.Keeps (q.finishWith cfg onEnd id lease now_ms v) := by
  intro m ids i db a db' i' hwell hrun
  rcases q.finishWith_run hrun with ⟨-, rfl, -⟩ | ⟨raw, j, hget, hdec, -, -, note, -, htold, -⟩
  · exact ⟨hwell, fun _ _ h => h⟩
  · exact q.keeps_told honEnd
      (q.replace_same_keeps hwell hget hdec (same_note (finished_same cfg now_ms j v) note)) htold

theorem claimed_runs (cfg : Config) (now : Int64) (j : Job W) :
    (cfg.claimed now j).runs = j.runs := by
  unfold Config.claimed; split <;> rfl

theorem ending?_pending {j : Job W} (hp : j.status = .pending) :
    q.ending? (q.encodeJobRow j) = none := by
  unfold ending?
  split
  · next j2 h =>
    unfold decodeJobRow at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, _, st, hst, rfl⟩ := h
    simp only [encodeJobRow, hp, Status.ofCode_code, Option.some.injEq] at hst
    subst hst
    rfl
  · simp [encodeJobRow, hp]

/-- A job claimed and still pending: the hook was told of nothing. -/
private theorem told_pending {E : Type} {onEnd : Ending W → TxnM S E Unit}
    {j : Job W} (hp : j.status = .pending) {m : Moment} {ids : Nat → Int64} {i i' : Nat}
    {db₁ db' : S} (h : q.Told onEnd (q.encodeJobRow j) m ids i db₁ db' i') : db' = db₁ ∧ i' = i := by
  unfold Told at h
  rw [q.ending?_pending hp] at h
  exact h

/-- **A committed `claim` answers a job the post-state holds (`DbM`).** -/
theorem claim_has [q.payload.Lawful] {E : Type}
    (cfg : Config) (onEnd : Ending W → TxnM S E Unit) (id now_ms : Int64) (m : Moment)
    (ids : Nat → Int64) (i : Nat) {db db' : S} {j' : Job W} {i' : Nat}
    (hwell : q.IdWell db)
    (hrun : (q.claim cfg onEnd id now_ms).run m ids i db = .ok (some j', db', i')) :
    q.Has db' j'.run j'.work := by
  rcases q.claim_run hrun with ⟨h, -, -⟩ | ⟨raw, j, hget, hdec, -, -, note, -, htold, ho⟩ |
      ⟨-, -, -, -, -, -, -, -, h⟩
  · cases h
  · split at ho
    · next hp =>
      obtain rfl := (Option.some.inj ho)
      obtain ⟨rfl, -⟩ := q.told_pending (j := { cfg.claimed now_ms j with note }) hp htold
      have hjid : j.id = id := (q.decodeJobRow_id hdec).trans (hwell id raw hget)
      have hhas0 : q.Has db j.run j.work :=
        ⟨raw, j, by simpa [Job.run, hjid] using hget, hdec, rfl, rfl, Int64.le_refl _, fun _ => rfl⟩
      have hsame := same_note (claimed_same cfg now_ms j) note
      have hk := (q.replace_same_keeps hwell hget hdec hsame).2 j.run j.work hhas0
      have hrun_eq : ({ cfg.claimed now_ms j with note } : Job W).run = j.run := by
        simp [Job.run, (claimed_fields cfg now_ms j).1, claimed_runs]
      rw [hrun_eq, hsame.2.2.1]
      exact hk
    · cases ho
  · cases h

/-- A claim that leaves a job pending leaves its attempts within the bound and its lease due at
`now_ms` plus the clamped `lease_ms`. -/
theorem claimed_pending (cfg : Config) (now_ms : Int64) (j : Job W)
    (hp : (cfg.claimed now_ms j).status = .pending) :
    (cfg.claimed now_ms j).attempts.toInt ≤ cfg.attemptsLimit ∧
      (cfg.claimed now_ms j).due_ms = Config.addMsSat now_ms (Config.clampMs cfg.lease_ms) := by
  have hnotSpent : ¬ cfg.spent j := by
    intro hsp
    simp [Config.claimed, hsp] at hp
  have hspF : cfg.spent j = false := Bool.eq_false_iff.mpr hnotSpent
  refine ⟨?_, by simp [Config.claimed, hspF]⟩
  simp only [Config.claimed, hspF, Bool.false_eq_true, ↓reduceIte]
  have hsp := hnotSpent
  unfold Config.spent at hsp
  simp only [decide_eq_true_eq, not_or] at hsp
  have hnonneg : 0 ≤ j.attempts.toInt := by omega
  have hltNat : j.attempts.toInt.toNat < cfg.attemptsLimit := by omega
  have hltInt : j.attempts.toInt < (cfg.attemptsLimit : Int) := by omega
  by_cases hwrap : j.attempts.toInt + 1 < 2 ^ 63
  · have h1 : (j.attempts + 1).toInt = j.attempts.toInt + 1 := by
      rw [Int64.toInt_add]
      have h1i : (1 : Int64).toInt = 1 := rfl
      rw [h1i]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    omega
  · have hbound : (j.attempts + 1).toInt < 2 ^ 63 := Int64.toInt_lt (j.attempts + 1)
    omega

/-- **Stale claims are no-ops (`DbM`).** Claiming a missing id, or a decodable job that is not
`.pending` or not yet due (`now_ms < j.due_ms`), commits returning `none` and leaves `db`
untouched. -/
theorem claim_stale {E : Type}
    (cfg : Config) (onEnd : Ending W → TxnM S E Unit) (id now_ms : Int64) (m : Moment)
    (ids : Nat → Int64) (i : Nat) (db : S)
    (h : (q.ref.getMap db).get id = none ∨
         ∃ raw j, (q.ref.getMap db).get id = some raw ∧ q.decodeJobRow raw = some j ∧
           ¬ (j.status = .pending ∧ j.due_ms ≤ now_ms)) :
    (q.claim cfg onEnd id now_ms).run m ids i db = .ok (none, db, i) := by
  rcases h with hnone | ⟨raw, j, hget, hdec, hnot⟩
  · simp [claim, TableRef.get, TableRef.getOp, DbM.bind_eq, DbM.pure_eq, DbM.bind, DbM.run, hnone]
  · simp [claim, TableRef.get, TableRef.getOp, DbM.bind_eq, DbM.pure_eq, DbM.bind, DbM.run,
      hget, hdec, hnot]

/-- **Safe lease clamping and attempt bound (`DbM`).** Whenever `claim` returns `some j'`, the
claimed job is still `.pending`, its `attempts` stay within `cfg.attemptsLimit`, and its new
`due_ms` uses saturating addition `Config.addMsSat now_ms (Config.clampMs cfg.lease_ms)`. -/
theorem claim_leases_no_wrap {E : Type}
    (cfg : Config) (onEnd : Ending W → TxnM S E Unit) (id now_ms : Int64) (m : Moment)
    (ids : Nat → Int64) (i : Nat) {db db' : S} {j' : Job W} {i' : Nat}
    (h : (q.claim cfg onEnd id now_ms).run m ids i db = .ok (some j', db', i')) :
    j'.status = .pending ∧ j'.attempts.toInt ≤ cfg.attemptsLimit ∧
      j'.due_ms = Config.addMsSat now_ms (Config.clampMs cfg.lease_ms) := by
  rcases q.claim_run h with ⟨h, -, -⟩ | ⟨raw, j, -, -, -, -, note, -, -, ho⟩ |
      ⟨-, -, -, -, -, -, -, -, h⟩
  · cases h
  · split at ho
    · next hp =>
      obtain rfl := Option.some.inj ho
      exact ⟨hp, claimed_pending cfg now_ms j hp⟩
    · cases ho
  · cases h

/-! ## Every claim and every finish increments the row's lease -/

/-- Every stored row in `ref` has a non-negative lease bounded by `B`. -/
def LeaseBound  (B : Nat) (db : S) : Prop :=
  ∀ id raw, (q.ref.getMap db).get id = some raw → 0 ≤ raw.lease.toInt ∧ raw.lease.toInt ≤ B

/-- No existing row's lease decreases between `db` and `db'`. -/
def LeaseMono  (db db' : S) : Prop :=
  ∀ id raw, (q.ref.getMap db).get id = some raw →
    ∃ raw', (q.ref.getMap db').get id = some raw' ∧ raw.lease.toInt ≤ raw'.lease.toInt

/-- No in-place replace keeping `id` and `key` collides on any unique index. -/
def KeyNoClash  (db : S) : Prop :=
  ∀ id raw r', (q.ref.getMap db).get id = some raw → r'.id = raw.id → r'.key = raw.key →
    q.ref.clashes (q.ref.getMap db) r' = false

/-- No stored row's lease is negative. -/
def LeaseNonNeg  (db : S) : Prop :=
  ∀ id raw, (q.ref.getMap db).get id = some raw → 0 ≤ raw.lease.toInt

theorem LeaseMono.refl  (db : S) :
    q.LeaseMono db db := fun _ raw h => ⟨raw, h, Int.le_refl _⟩

theorem LeaseMono.trans  {a b c : S}
    (hab : q.LeaseMono a b) (hbc : q.LeaseMono b c) : q.LeaseMono a c := fun id raw h =>
  let ⟨raw₁, h₁, hle₁⟩ := hab id raw h
  let ⟨raw₂, h₂, hle₂⟩ := hbc id raw₁ h₁
  ⟨raw₂, h₂, Int.le_trans hle₁ hle₂⟩

/-- A transaction keeps the ids, the keys apart, and every lease from going back, of a table
whose leases are not negative. -/
def LeaseKeeps {E α : Type} (t : TxnM S E α) : Prop :=
  ∀ m ids i db a db' i', q.IdWell db → q.KeyNoClash db → q.LeaseNonNeg db →
    t.run m ids i db = .ok (a, db', i') →
    q.IdWell db' ∧ q.KeyNoClash db' ∧ q.LeaseNonNeg db' ∧ q.LeaseMono db db'

theorem LeaseKeeps.pure {E α : Type} (a : α) :
    q.LeaseKeeps (Pure.pure a : TxnM S E α) := by
  intro m ids i db b db' i' hwell hnc hnn hrun
  simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl, -⟩ := hrun
  exact ⟨hwell, hnc, hnn, LeaseMono.refl q db⟩

private theorem lease_inc_int {x : Int64} {B : Nat}
    (h0 : 0 ≤ x.toInt) (hB : x.toInt ≤ B) (hfit : B + 1 < 2 ^ 63) :
    (x + 1).toInt = x.toInt + 1 := by
  have h1 : (1 : Int64).toInt = 1 := by decide
  rw [Int64.toInt_add, h1, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem replace_lease_step 
    (hclash_same : ∀ m id raw r' v, m.get id = some raw → r'.id = raw.id → r'.key = raw.key →
      q.ref.clashes (m.update id (fun _ => r')).2 v = q.ref.clashes m v)
    {db : S} {id : Int64} {raw r' : JobRow} {B : Nat}
    (hwell : q.IdWell db) (hnc : q.KeyNoClash db) (hlb : q.LeaseBound B db)
    (hfit : B + 1 < 2 ^ 63)
    (hget : (q.ref.getMap db).get id = some raw)
    (hid : r'.id = raw.id) (hkr : r'.key = raw.key)
    (hlease : r'.lease = raw.lease + 1) :
    let db' := ((q.ref.replaceOp r').eval db).2
    q.IdWell db' ∧ q.KeyNoClash db' ∧ q.LeaseBound (B + 1) db' ∧ q.LeaseMono db db' ∧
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

/-- A transaction keeps every lease of the table within a bound it was within. -/
def BoundKeeps {E α : Type} (t : TxnM S E α) : Prop :=
  ∀ m ids i db a db' i' B, q.LeaseBound B db → t.run m ids i db = .ok (a, db', i') →
    q.LeaseBound B db'

theorem BoundKeeps.pure {E α : Type} (a : α) : q.BoundKeeps (Pure.pure a : TxnM S E α) := by
  intro m ids i db b db' i' B hlb hrun
  obtain ⟨-, rfl, -⟩ := run_pure_ok hrun
  exact hlb

private theorem claimed_lease {cfg : Config} {now_ms : Int64} {raw : JobRow} {j : Job W}
    (hdec : q.decodeJobRow raw = some j) (note : String) :
    (q.encodeJobRow { cfg.claimed now_ms j with note }).id = raw.id ∧
      (q.encodeJobRow { cfg.claimed now_ms j with note }).key = raw.key ∧
      (q.encodeJobRow { cfg.claimed now_ms j with note }).lease = raw.lease + 1 := by
  unfold decodeJobRow at hdec
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hdec
  obtain ⟨_, _, _, _, rfl⟩ := hdec
  unfold Config.claimed; split <;> exact ⟨rfl, rfl, rfl⟩

private theorem finished_lease {cfg : Config} {now_ms : Int64} {v : Verdict} {raw : JobRow}
    {j : Job W} (hdec : q.decodeJobRow raw = some j) (note : String) :
    j.lease = raw.lease ∧
    (q.encodeJobRow { cfg.finished now_ms j v with note }).id = raw.id ∧
      (q.encodeJobRow { cfg.finished now_ms j v with note }).key = raw.key ∧
      (q.encodeJobRow { cfg.finished now_ms j v with note }).lease = raw.lease + 1 := by
  have hprops : j.id = raw.id ∧ j.key = raw.key ∧ j.lease = raw.lease := by
    unfold decodeJobRow at hdec
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hdec
    obtain ⟨_, _, _, _, rfl⟩ := hdec
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨hprops.2.2, ?_⟩
  simp only [encodeJobRow]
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

/-- The hook, told after a write, keeps the leases from going back and within their bound. -/
private theorem lease_told {E : Type} {onEnd : Ending W → TxnM S E Unit}
    (honEnd : ∀ e, q.LeaseKeeps (onEnd e)) (hbound : ∀ e, q.BoundKeeps (onEnd e))
    {r : JobRow} {db db₁ db' : S} {m : Moment} {ids : Nat → Int64} {i i' B : Nat}
    (hmid : q.IdWell db₁ ∧ q.KeyNoClash db₁ ∧ q.LeaseBound B db₁ ∧ q.LeaseMono db db₁)
    (h : q.Told onEnd r m ids i db₁ db' i') :
    q.IdWell db' ∧ q.KeyNoClash db' ∧ q.LeaseBound B db' ∧ q.LeaseMono db db' := by
  unfold Told at h
  split at h
  · obtain ⟨w1, w2, -, w4⟩ := honEnd _ m ids i db₁ () db' i' hmid.1 hmid.2.1
      (fun k u hu => (hmid.2.2.1 k u hu).1) h
    exact ⟨w1, w2, hbound _ m ids i db₁ () db' i' B hmid.2.2.1 h, LeaseMono.trans q hmid.2.2.2 w4⟩
  · obtain ⟨rfl, -⟩ := h
    exact hmid

theorem claim_lease_step {E : Type}
    (hclash_same : ∀ m id raw r' v, m.get id = some raw → r'.id = raw.id → r'.key = raw.key →
      q.ref.clashes (m.update id (fun _ => r')).2 v = q.ref.clashes m v)
    (cfg : Config) {onEnd : Ending W → TxnM S E Unit}
    (honEnd : ∀ e, q.LeaseKeeps (onEnd e)) (hbound : ∀ e, q.BoundKeeps (onEnd e))
    (id now_ms : Int64) (m : Moment) (ids : Nat → Int64) (i : Nat)
    {db db' : S} {opt : Option (Job W)} {i' B : Nat}
    (hwell : q.IdWell db) (hnc : q.KeyNoClash db) (hlb : q.LeaseBound B db)
    (hfit : B + 1 < 2 ^ 63)
    (hrun : (q.claim cfg onEnd id now_ms).run m ids i db = .ok (opt, db', i')) :
    q.IdWell db' ∧ q.KeyNoClash db' ∧ q.LeaseBound (B + 1) db' ∧ q.LeaseMono db db' ∧
      ∀ j', opt = some j' →
        (∃ raw', (q.ref.getMap db').get j'.id = some raw' ∧ raw'.lease = j'.lease) ∧
        (∀ raw, (q.ref.getMap db).get j'.id = some raw → raw.lease.toInt < j'.lease.toInt) := by
  rcases q.claim_run hrun with ⟨rfl, rfl, -⟩ | ⟨raw, j, hget, hdec, -, -, note, -, htold, ho⟩ |
      ⟨raw, hget, hdec, -, -, note, -, htold, rfl⟩
  · exact ⟨hwell, hnc, fun k u hu => by have := hlb k u hu; omega, LeaseMono.refl q _,
      fun _ h => by cases h⟩
  · obtain ⟨hid, hkr, hl⟩ := q.claimed_lease (cfg := cfg) (now_ms := now_ms) hdec note
    obtain ⟨hw', hnc', hlb', hmono', hget'⟩ :=
      replace_lease_step q hclash_same hwell hnc hlb hfit hget hid hkr hl
    obtain ⟨w1, w2, w3, w4⟩ := q.lease_told honEnd hbound ⟨hw', hnc', hlb', hmono'⟩ htold
    refine ⟨w1, w2, w3, w4, fun j' hj' => ?_⟩
    subst ho
    split at hj'
    · next hp =>
      obtain rfl := Option.some.inj hj'
      have hjid : (q.encodeJobRow { cfg.claimed now_ms j with note }).id = id :=
        hid.trans (hwell id raw hget)
      obtain ⟨rfl, -⟩ := q.told_pending (j := { cfg.claimed now_ms j with note }) hp htold
      refine ⟨⟨_, hjid ▸ hget', rfl⟩, fun raw0 hget0 => ?_⟩
      have hjid' : ({ cfg.claimed now_ms j with note } : Job W).id = id := hjid
      rw [hjid', hget, Option.some.injEq] at hget0
      subst hget0
      have hb := hlb id raw hget
      have hinc := lease_inc_int hb.1 hb.2 hfit
      have hl' : ({ cfg.claimed now_ms j with note } : Job W).lease = raw.lease + 1 := hl
      rw [hl', hinc]; omega
    · cases hj'
  · obtain ⟨hw', hnc', hlb', hmono', -⟩ := replace_lease_step q hclash_same
      (r' := { raw with status := Status.failed.code, lease := raw.lease + 1, note })
      hwell hnc hlb hfit hget rfl rfl rfl
    obtain ⟨w1, w2, w3, w4⟩ := q.lease_told honEnd hbound ⟨hw', hnc', hlb', hmono'⟩ htold
    exact ⟨w1, w2, w3, w4, fun _ h => by cases h⟩

theorem finishWith_lease_step {E : Type}
    (hclash_same : ∀ m id raw r' v, m.get id = some raw → r'.id = raw.id → r'.key = raw.key →
      q.ref.clashes (m.update id (fun _ => r')).2 v = q.ref.clashes m v)
    (cfg : Config) (onEnd : Ending W → TxnM S E Unit)
    (honEnd : ∀ e, q.LeaseKeeps (onEnd e))
    (id lease now_ms : Int64) (v : Verdict) (m : Moment) (ids : Nat → Int64) (i : Nat)
    {db db' : S} {b : Bool} {i' B : Nat}
    (hwell : q.IdWell db) (hnc : q.KeyNoClash db) (hlb : q.LeaseBound B db)
    (hfit : B + 1 < 2 ^ 63)
    (hrun : (q.finishWith cfg onEnd id lease now_ms v).run m ids i db = .ok (b, db', i')) :
    q.IdWell db' ∧ q.KeyNoClash db' ∧ q.LeaseNonNeg db' ∧ q.LeaseMono db db' := by
  rcases q.finishWith_run hrun with ⟨-, rfl, -⟩ | ⟨raw, j, hget, hdec, -, -, note, -, htold, -⟩
  · exact ⟨hwell, hnc, fun k u hu => (hlb k u hu).1, LeaseMono.refl q _⟩
  · obtain ⟨-, hid, hkr, hl⟩ := q.finished_lease (cfg := cfg) (now_ms := now_ms) (v := v) hdec note
    obtain ⟨a1, a2, a3, a4, -⟩ := replace_lease_step q hclash_same hwell hnc hlb hfit hget hid hkr hl
    unfold Told at htold
    split at htold
    · obtain ⟨w1, w2, w3, w4⟩ :=
        honEnd _ m ids i _ () db' i' a1 a2 (fun k u hu => (a3 k u hu).1) htold
      exact ⟨w1, w2, w3, LeaseMono.trans q a4 w4⟩
    · obtain ⟨rfl, -⟩ := htold
      exact ⟨a1, a2, fun k u hu => (a3 k u hu).1, a4⟩

/-- A finish that counted left the row's lease past the attempt's. -/
private theorem finishWith_lease_past {E : Type}
    (hclash_same : ∀ m id raw r' v, m.get id = some raw → r'.id = raw.id → r'.key = raw.key →
      q.ref.clashes (m.update id (fun _ => r')).2 v = q.ref.clashes m v)
    (cfg : Config) (onEnd : Ending W → TxnM S E Unit)
    (honEnd : ∀ e, q.LeaseKeeps (onEnd e))
    (id lease now_ms : Int64) (v : Verdict) (m : Moment) (ids : Nat → Int64) (i : Nat)
    {db db' : S} {i' B : Nat}
    (hwell : q.IdWell db) (hnc : q.KeyNoClash db) (hlb : q.LeaseBound B db)
    (hfit : B + 1 < 2 ^ 63)
    (hrun : (q.finishWith cfg onEnd id lease now_ms v).run m ids i db = .ok (true, db', i')) :
    ∃ raw', (q.ref.getMap db').get id = some raw' ∧ lease.toInt < raw'.lease.toInt := by
  rcases q.finishWith_run hrun with ⟨h, -, -⟩ | ⟨raw, j, hget, hdec, -, hjlease, note, -, htold, -⟩
  · cases h
  · obtain ⟨hjl, hid, hkr, hl⟩ := q.finished_lease (cfg := cfg) (now_ms := now_ms) (v := v) hdec note
    obtain ⟨a1, a2, a3, -, a5⟩ := replace_lease_step q hclash_same hwell hnc hlb hfit hget hid hkr hl
    have hinc : (q.encodeJobRow { cfg.finished now_ms j v with note }).lease.toInt = lease.toInt + 1 := by
      rw [hl, lease_inc_int (hlb id raw hget).1 (hlb id raw hget).2 hfit, ← hjl, hjlease]
    unfold Told at htold
    split at htold
    · obtain ⟨-, -, -, w4⟩ :=
        honEnd _ m ids i _ () db' i' a1 a2 (fun k u hu => (a3 k u hu).1) htold
      obtain ⟨raw', hget', hle⟩ := w4 id _ a5
      exact ⟨raw', hget', by omega⟩
    · obtain ⟨rfl, -⟩ := htold
      exact ⟨_, a5, by omega⟩

/-- **Only the current attempt counts (`DbM`).** Once `finishWith` commits returning `true`,
with a hook that keeps the leases from going back, a second finish under the same `(id, lease)`,
whatever its verdict and hook, commits returning `false` and leaves `db'` unchanged. -/
theorem finishWith_once {E : Type}
    (hclash_same : ∀ m id raw r' v, m.get id = some raw → r'.id = raw.id → r'.key = raw.key →
      q.ref.clashes (m.update id (fun _ => r')).2 v = q.ref.clashes m v)
    (cfg cfg' : Config) (onEnd onEnd' : Ending W → TxnM S E Unit)
    (honEnd : ∀ e, q.LeaseKeeps (onEnd e))
    (id lease now_ms now_ms' : Int64) (v v' : Verdict)
    (m m' : Moment) (ids ids' : Nat → Int64) (i i₂ : Nat) {db db' : S} {i' B : Nat}
    (hwell : q.IdWell db) (hnc : q.KeyNoClash db) (hlb : q.LeaseBound B db)
    (hfit : B + 1 < 2 ^ 63)
    (h1 : (q.finishWith cfg onEnd id lease now_ms v).run m ids i db = .ok (true, db', i')) :
    (q.finishWith cfg' onEnd' id lease now_ms' v').run m' ids' i₂ db' =
      .ok (false, db', i₂) := by
  obtain ⟨raw', hget', hlt⟩ :=
    q.finishWith_lease_past hclash_same cfg onEnd honEnd id lease now_ms v m ids i
      hwell hnc hlb hfit h1
  unfold finishWith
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
def Done  (db : S) (j : Job W) : Prop :=
  ∃ id raw, (q.ref.getMap db).get id = some raw ∧ q.decodeJobRow raw = some j ∧ j.status = .done

/-- A transaction records no job done: a job done after it was done before it, under its run. -/
def KeepsDone {E α : Type} (t : TxnM S E α) : Prop :=
  ∀ m ids i db a db' i', t.run m ids i db = .ok (a, db', i') →
    ∀ j, q.Done db' j → ∃ j₀, q.Done db j₀ ∧ j₀.run = j.run

theorem KeepsDone.pure {E α : Type} (a : α) :
    q.KeepsDone (Pure.pure a : TxnM S E α) := by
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
    {r' : JobRow} {j : Job W} (h : q.Done ((q.ref.replaceOp r').eval db).2 j) :
    q.Done db j ∨ q.decodeJobRow r' = some j := by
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

theorem KeepsDone.bind {E α β : Type} {t : TxnM S E α}
    {f : α → TxnM S E β} (ht : q.KeepsDone t) (hf : ∀ a, q.KeepsDone (f a)) :
    q.KeepsDone (t >>= f) := by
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

/-- A job done after the hook ran was done before it, under its run. -/
private theorem done_told {E : Type} {onEnd : Ending W → TxnM S E Unit}
    (hhook : ∀ e, q.KeepsDone (onEnd e)) {r : JobRow} {db₁ db' : S} {m : Moment}
    {ids : Nat → Int64} {i i' : Nat} (h : q.Told onEnd r m ids i db₁ db' i') {j : Job W}
    (hj : q.Done db' j) : ∃ j₁, q.Done db₁ j₁ ∧ j₁.run = j.run := by
  unfold Told at h
  split at h
  · exact hhook _ m ids i db₁ () db' i' h j hj
  · obtain ⟨rfl, -⟩ := h
    exact ⟨j, hj, rfl⟩

/-- **No claim records a job done**, when its hook records none. -/
theorem claim_keepsDone {E : Type} (cfg : Config) {onEnd : Ending W → TxnM S E Unit}
    (hhook : ∀ e, q.KeepsDone (onEnd e)) (id now_ms : Int64) :
    q.KeepsDone (q.claim cfg onEnd id now_ms) := by
  intro m ids i db opt db' i' hrun j' hj'
  rcases q.claim_run hrun with ⟨-, rfl, -⟩ | ⟨raw, j, -, -, hpend, -, note, -, htold, -⟩ |
      ⟨raw, -, -, -, -, note, -, htold, -⟩
  · exact ⟨j', hj', rfl⟩
  · obtain ⟨j₁, hj₁, hrun₁⟩ := q.done_told hhook htold hj'
    rcases q.replace_done db hj₁ with h | h
    · exact ⟨j₁, h, hrun₁⟩
    · have hst := (q.decodeJobRow_encode_status h).1
      exact absurd (hst.symm.trans hj₁.choose_spec.choose_spec.2.2)
        (claimed_not_done cfg now_ms j hpend)
  · obtain ⟨j₁, hj₁, hrun₁⟩ := q.done_told hhook htold hj'
    rcases q.replace_done db hj₁ with h | h
    · exact ⟨j₁, h, hrun₁⟩
    · exact absurd hj₁.choose_spec.choose_spec.2.2 (q.decodeJobRow_failed rfl h)

/-- **A finish records a job done only on verdict `ok`.** A job done after a finish whose hook
records none was done before it, or is the finish's own, which runs once and whose verdict was
`ok`. -/
theorem finishWith_done {E : Type} (cfg : Config)
    (onEnd : Ending W → TxnM S E Unit)
    (hhook : ∀ e, q.KeepsDone (onEnd e))
    (id lease now_ms : Int64) (v : Verdict) {m : Moment} {ids : Nat → Int64} {i : Nat}
    {db db' : S} {b : Bool} {i' : Nat}
    (hrun : (q.finishWith cfg onEnd id lease now_ms v).run m ids i db = .ok (b, db', i'))
    {j' : Job W} (hj' : q.Done db' j') :
    (∃ j₀, q.Done db j₀ ∧ j₀.run = j'.run) ∨
      (v = .ok ∧ ∃ raw j, (q.ref.getMap db).get id = some raw ∧ q.decodeJobRow raw = some j ∧
        ¬ 0 < j.every_ms ∧ j.run = j'.run) := by
  rcases q.finishWith_run hrun with ⟨-, rfl, -⟩ | ⟨raw, j, hget, hdec, hpend, -, note, -, htold, -⟩
  · exact .inl ⟨j', hj', rfl⟩
  · obtain ⟨j₁, hj₁, hrun₁⟩ := q.done_told hhook htold hj'
    rcases q.replace_done db hj₁ with h | h
    · exact .inl ⟨j₁, h, hrun₁⟩
    · obtain ⟨hst₁, hrn₁⟩ := q.decodeJobRow_encode_status h
      obtain ⟨hv, hevery, hrun'⟩ := finished_done cfg now_ms j v hpend
        (hst₁ ▸ hj₁.choose_spec.choose_spec.2.2)
      refine .inr ⟨hv, raw, j, hget, hdec, hevery, ?_⟩
      rw [← hrun₁, hrn₁]
      exact hrun'.symm

/-! ## The premises, read off a table -/

theorem IdWell.of_all  {db : S}
    (h : ((q.ref.getMap db).entries.all fun kv => kv.2.id == kv.1) = true) : q.IdWell db :=
  fun id raw hget => by
    simpa using List.all_eq_true.mp h (id, raw) ((TableMap.get_some_iff_mem _ _ _).mp hget)

theorem LeaseBound.of_all  {db : S} {B : Nat}
    (h : ((q.ref.getMap db).entries.all fun kv =>
      decide (0 ≤ kv.2.lease.toInt ∧ kv.2.lease.toInt ≤ B)) = true) : q.LeaseBound B db :=
  fun id raw hget => by
    simpa using List.all_eq_true.mp h (id, raw) ((TableMap.get_some_iff_mem _ _ _).mp hget)

/-- No job is done in a table whose rows are all of another status. -/
theorem not_done_of_all  {db : S}
    (h : ((q.ref.getMap db).entries.all fun kv => kv.2.status != Status.done.code) = true)
    (j : Job W) : ¬ q.Done db j := by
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

/-- A table of `JobRow.tableCodec`, whatever its name, is `KeyIndexed`. -/
theorem KeyIndexed.of_codec {name : String} (h : q.ref.codec = JobRow.tableCodec name) :
    q.KeyIndexed := by
  intro m v
  have hrow : ∀ r : JobRow, (JobRow.tableCodec name).toRow r = JobRow.toRow r := fun _ => rfl
  have hkey : ∀ r : JobRow, (JobRow.tableCodec name).table.keyOf (JobRow.toRow r) = [.int r.id] :=
    fun _ => rfl
  have hk : ∀ r : JobRow, byKey.project (JobRow.toRow r) = [.text r.key] := fun _ => rfl
  have hidx : (JobRow.tableCodec name).table.indexes = [byKey, byDue] := rfl
  have hu : byDue.unique = false := rfl
  have hu' : byKey.unique = true := rfl
  simp only [TableRef.clashes, TableRef.table, h, hrow, Sql.Table.clashes, hidx, List.any_map, hkey, hk,
    hu, hu', List.any_cons, List.any_nil, Bool.true_and, Bool.false_and, Bool.or_false]
  congr 1; funext kv
  rw [Bool.eq_iff_iff]
  simp [bne_iff_ne, hkey, hk]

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
    q.KeyNoClash db := by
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

/-- **Pending jobs survive terminal pruning (`DbM`).** `pruneTerminalBefore` leaves every
`.pending` job row in `q.ref.getMap db` intact. -/
theorem pruneTerminalBefore_preserves_pending {E : Type}
    (cutoff_ms : Int64)
    (m : Moment) (ids : Nat → Int64) (i : Nat) {db db' : S} {n : Nat} {i' : Nat}
    {id : Int64} {r : JobRow}
    (hget : (q.ref.getMap db).get id = some r)
    (hpend : r.status = Status.pending.code)
    (hrun : (q.pruneTerminalBefore (E := E) cutoff_ms).run m ids i db = .ok (n, db', i')) :
    (q.ref.getMap db').get id = some r := by
  simp only [pruneTerminalBefore, TableRef.deleteWhereCount, TableRef.deleteWhereCountOp,
    DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl, -⟩ := hrun
  rw [TableRef.get_set, TableMap.get_deleteWhere_snd, hget]
  simp [WhereClause.and, Column.ne, Column.lt, JobRow.colStatus, JobRow.colDueMs, Column.of, hpend]

/-- Typed-outcome weakest precondition for `Queue.enqueueWithId`: a job added, the job that holds
the key answered, or an abort with `onErr` of the reason: `.noHeadroom` for a row that does not
fit, `.idTaken` for one that the table does not take while no job holds its key. -/
theorem wpResult_enqueueWithId {E : Type} (spec : EnqueueSpec W) (onErr : EnqueueError → E)
    (postOk : Enqueued → S → Prop) (postErr : E → Prop) (m : Moment) (db : S)
    (hadded :
      let job := spec.job
      let row := q.encodeJobRow job
      q.ref.clashes (q.ref.getMap db) row = false →
      (q.ref.getMap db).contains spec.id = false →
      postOk (.added spec.id) (q.ref.setMap db ((q.ref.getMap db).insert spec.id row).2))
    (halready : ∀ r,
      r ∈ (q.ref.getMap db).scanInOrder ((JobRow.colKey q.layout).eq spec.key).eval
        (OrderBy.pk (t := q.ref.codec)).before 1 →
      postOk (.already r.id) db)
    (hidTaken :
      let job := spec.job
      q.fitsHeadroom job = true →
      (q.ref.clashes (q.ref.getMap db) (q.encodeJobRow job) = true ∨
        (q.ref.getMap db).contains spec.id = true) →
      (q.ref.getMap db).scanInOrder ((JobRow.colKey q.layout).eq spec.key).eval
        (OrderBy.pk (t := q.ref.codec)).before 1 = [] →
      postErr (onErr .idTaken))
    (hnoHeadroom :
      q.fitsHeadroom spec.job = false →
      postErr (onErr .noHeadroom)) :
    (q.enqueueWithId spec onErr).wpResult postOk postErr m db := by
  unfold enqueueWithId
  let job := spec.job
  let row := q.encodeJobRow job
  cases hfit : q.fitsHeadroom job with
  | false => simpa [job, hfit, DbM.wpResult_abort] using hnoHeadroom hfit
  | true =>
    simp only [job, hfit, ↓reduceIte, DbM.bind_eq, DbM.wpResult_bind, TableRef.wpResult_insert,
      q.layout.keyOf_eq, encodeJobRow]
    dsimp only [EnqueueSpec.job]
    cases hcl : q.ref.clashes (q.ref.getMap db) row with
    | true =>
      have hcl' : q.ref.clashes (q.ref.getMap db) (q.encodeJobRow job) = true := hcl
      simp only [encodeJobRow, job, EnqueueSpec.job] at hcl'
      simp only [hcl', ↓reduceIte, Bool.false_eq_true, DbM.wpResult_bind,
        TableRef.wpResult_scanWhere]
      cases hsc : (q.ref.getMap db).scanInOrder ((JobRow.colKey q.layout).eq spec.key).eval
          (OrderBy.pk (t := q.ref.codec)).before 1 with
      | nil => exact hidTaken hfit (.inl hcl) hsc
      | cons r rs => exact halready r (by rw [hsc]; exact List.mem_cons_self)
    | false =>
      have hcl' : q.ref.clashes (q.ref.getMap db) (q.encodeJobRow job) = false := hcl
      simp only [encodeJobRow, job, EnqueueSpec.job] at hcl'
      simp only [hcl', Bool.false_eq_true, ↓reduceIte, TableMap.insert]
      by_cases hc : (q.ref.getMap db).contains spec.id = true
      · simp only [hc, ↓reduceIte, Bool.false_eq_true, TableRef.set_get, DbM.wpResult_bind,
          TableRef.wpResult_scanWhere]
        cases hsc : (q.ref.getMap db).scanInOrder ((JobRow.colKey q.layout).eq spec.key).eval
            (OrderBy.pk (t := q.ref.codec)).before 1 with
        | nil => exact hidTaken hfit (.inr hc) hsc
        | cons r rs => exact halready r (by rw [hsc]; exact List.mem_cons_self)
      · have hcf : (q.ref.getMap db).contains spec.id = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, DbM.pure_eq, DbM.wpResult_pure]
        simpa [row, job, encodeJobRow, EnqueueSpec.job, TableMap.insert, hcf] using hadded hcl hcf

/-- Composable weakest precondition for `Queue.enqueueWithId`: `wpResult_enqueueWithId` with
nothing asked of an abort. -/
theorem wp_enqueueWithId {E : Type} (spec : EnqueueSpec W) (onErr : EnqueueError → E)
    (post : Enqueued → S → Prop) (m : Moment) (db : S)
    (hadded :
      let job := spec.job
      let row := q.encodeJobRow job
      q.ref.clashes (q.ref.getMap db) row = false →
      (q.ref.getMap db).contains spec.id = false →
      post (.added spec.id) (q.ref.setMap db ((q.ref.getMap db).insert spec.id row).2))
    (halready : ∀ r,
      r ∈ (q.ref.getMap db).scanInOrder ((JobRow.colKey q.layout).eq spec.key).eval
        (OrderBy.pk (t := q.ref.codec)).before 1 →
      post (.already r.id) db) :
    (q.enqueueWithId spec onErr).wp post m db :=
  DbM.wp_of_wpResult (q.wpResult_enqueueWithId spec onErr post _ m db hadded halready
    (fun _ _ _ => trivial) (fun _ => trivial))

/-- Typed-outcome weakest precondition for `Queue.enqueue`: `wpResult_enqueueWithId` for every
id drawn, at the moment's time. -/
theorem wpResult_enqueue {E : Type} (key : String) (work : W) (due_ms : Int64)
    (every_ms : Int64 := 0) (onErr : EnqueueError → E)
    (postOk : Enqueued → S → Prop) (postErr : E → Prop) (m : Moment) (db : S)
    (hadded : ∀ id : Int64,
      let job := ({ id, key, work, due_ms, every_ms, created_at_ms := Int64.ofNat m.now_ms } : EnqueueSpec W).job
      let row := q.encodeJobRow job
      q.ref.clashes (q.ref.getMap db) row = false →
      (q.ref.getMap db).contains id = false →
      postOk (.added id) (q.ref.setMap db ((q.ref.getMap db).insert id row).2))
    (halready : ∀ r,
      r ∈ (q.ref.getMap db).scanInOrder ((JobRow.colKey q.layout).eq key).eval
        (OrderBy.pk (t := q.ref.codec)).before 1 →
      postOk (.already r.id) db)
    (hidTaken : ∀ id : Int64,
      let job := ({ id, key, work, due_ms, every_ms, created_at_ms := Int64.ofNat m.now_ms } : EnqueueSpec W).job
      q.fitsHeadroom job = true →
      (q.ref.clashes (q.ref.getMap db) (q.encodeJobRow job) = true ∨
        (q.ref.getMap db).contains id = true) →
      (q.ref.getMap db).scanInOrder ((JobRow.colKey q.layout).eq key).eval
        (OrderBy.pk (t := q.ref.codec)).before 1 = [] →
      postErr (onErr .idTaken))
    (hnoHeadroom : ∀ id : Int64,
      q.fitsHeadroom
        ({ id, key, work, due_ms, every_ms, created_at_ms := Int64.ofNat m.now_ms } : EnqueueSpec W).job = false →
      postErr (onErr .noHeadroom)) :
    (q.enqueue key work due_ms every_ms onErr).wpResult postOk postErr m db := by
  unfold enqueue
  simp only [DbM.bind_eq, DbM.wpResult_bind, DbM.wpResult_freshId, DbM.wpResult_nowMs]
  intro id
  exact q.wpResult_enqueueWithId _ _ postOk postErr m db (hadded id) halready (hidTaken id)
    (hnoHeadroom id)

/-- Composable weakest precondition for `Queue.enqueue`: `wpResult_enqueue` with nothing asked of
an abort. -/
theorem wp_enqueue {E : Type} (key : String) (work : W) (due_ms : Int64) (every_ms : Int64 := 0)
    (onErr : EnqueueError → E)
    (post : Enqueued → S → Prop) (m : Moment) (db : S)
    (hadded : ∀ id : Int64,
      let job := ({ id, key, work, due_ms, every_ms, created_at_ms := Int64.ofNat m.now_ms } : EnqueueSpec W).job
      let row := q.encodeJobRow job
      q.ref.clashes (q.ref.getMap db) row = false →
      (q.ref.getMap db).contains id = false →
      post (.added id) (q.ref.setMap db ((q.ref.getMap db).insert id row).2))
    (halready : ∀ r,
      r ∈ (q.ref.getMap db).scanInOrder ((JobRow.colKey q.layout).eq key).eval
        (OrderBy.pk (t := q.ref.codec)).before 1 →
      post (.already r.id) db) :
    (q.enqueue key work due_ms every_ms onErr).wp post m db :=
  DbM.wp_of_wpResult (q.wpResult_enqueue key work due_ms every_ms onErr post _ m db hadded
    halready (fun _ _ _ _ => trivial) (fun _ _ => trivial))

/-- **An enqueue at a free id commits the job added.** When the job's row fits below the table's
headroom (`fitsHeadroom`), clashes with no row and its id is free, `enqueueWithId` commits `post`
of `.added` with the row stored at its id. -/
theorem wpTotal_enqueueWithId {E : Type} (spec : EnqueueSpec W) (onErr : EnqueueError → E)
    (post : Enqueued → S → Prop) (m : Moment) (db : S)
    (hfit : q.fitsHeadroom spec.job = true)
    (hclash : q.ref.clashes (q.ref.getMap db) (q.encodeJobRow spec.job) = false)
    (hfree : (q.ref.getMap db).get spec.id = none)
    (hpost : post (.added spec.id)
      (q.ref.setMap db ((q.ref.getMap db).upsert spec.id (q.encodeJobRow spec.job)))) :
    (q.enqueueWithId spec onErr).wpTotal post m db := by
  unfold enqueueWithId
  simp only [hfit, ↓reduceIte, DbM.bind_eq, DbM.wpTotal_bind, TableRef.wpTotal_insert, hclash,
    Bool.false_eq_true, q.layout.keyOf_eq]
  rw [TableMap.insert_of_get_none (by exact hfree)]
  exact hpost

/-- **A job fits when its key and encoded work fit within the row headroom.**
For any standard jobs table (`key = 1`, `indexes = [byKey, byDue]`), bounding `j.key.utf8ByteSize`
and `(q.payload.encode j.work).utf8ByteSize` discharges `Queue.fitsHeadroom` for a fresh job
(`j.note = ""`). -/
theorem fitsHeadroom_of_bounds {j : Job W} {kMax wMax : Nat}
    (hk : j.key.utf8ByteSize ≤ kMax)
    (hw : (q.payload.encode j.work).utf8ByteSize ≤ wMax)
    (hnote : j.note = "" := by rfl)
    (hfit : 260 + 3 * kMax + wMax ≤ Sql.Table.rowBytes_max - 800 := by decide)
    (hkey : q.table.key = 1 := by rfl)
    (hidx : q.table.indexes = [byKey, byDue] := by rfl) :
    q.fitsHeadroom j = true := by
  rw [q.fitsHeadroom_iff, JobRow.rowBytes_eq hkey hidx]
  simp only [encodeJobRow, hnote, String.utf8ByteSize_empty]
  omega

/-! ## Enqueueing keeps the leases -/

/-- The table of `db'` is that of `db` with pending jobs added under lease 0: each row of `db`
stays as it was, and each row `db'` adds is such a job at its own id, under a key no row of
another id has. `enqueueWithId` grows the table so (`wp_enqueueWithId_grew`), and a transaction
that only grows it keeps its ids, its keys apart and every lease (`LeaseKeeps.of_grew`) within
its bound (`BoundKeeps.of_grew`), every job (`Keeps.of_grew`), and records no job done
(`KeepsDone.of_grew`). -/
def Grew (db db' : S) : Prop :=
  (∀ id raw, (q.ref.getMap db).get id = some raw → (q.ref.getMap db').get id = some raw) ∧
    ∀ id raw, (q.ref.getMap db').get id = some raw → (q.ref.getMap db).get id = none →
      (∃ j : Job W, raw = q.encodeJobRow j ∧ j.id = id ∧ j.status = .pending ∧ j.lease = 0) ∧
        ∀ k u, (q.ref.getMap db').get k = some u → u.id ≠ raw.id → u.key ≠ raw.key

namespace Grew

variable {q}

theorem refl (db : S) : q.Grew db db :=
  ⟨fun _ _ h => h, fun _ _ h h' => by rw [h'] at h; cases h⟩

/-- A row of the grown table is a row of the table, or a job added. -/
theorem row {db db' : S} (h : q.Grew db db') {id : Int64} {raw : JobRow}
    (hget : (q.ref.getMap db').get id = some raw) :
    (q.ref.getMap db).get id = some raw ∨ ((q.ref.getMap db).get id = none ∧
      (∃ j : Job W, raw = q.encodeJobRow j ∧ j.id = id ∧ j.status = .pending ∧ j.lease = 0) ∧
        ∀ k u, (q.ref.getMap db').get k = some u → u.id ≠ raw.id → u.key ≠ raw.key) := by
  cases hold : (q.ref.getMap db).get id with
  | none => exact .inr ⟨rfl, h.2 id raw hget hold⟩
  | some r =>
    have := h.1 id r hold
    rw [hget, Option.some.injEq] at this
    exact .inl (congrArg some this.symm)

theorem trans {a b c : S} (hab : q.Grew a b) (hbc : q.Grew b c) : q.Grew a c := by
  refine ⟨fun id raw h => hbc.1 _ _ (hab.1 _ _ h), fun id raw hc ha => ?_⟩
  rcases hbc.row hc with hb | ⟨-, hnew⟩
  · obtain ⟨hjob, hkey⟩ := hab.2 id raw hb ha
    refine ⟨hjob, fun k u hu hne => ?_⟩
    rcases hbc.row hu with hub | ⟨-, -, hukey⟩
    · exact hkey k u hub hne
    · exact fun heq => hukey id raw hc (Ne.symm hne) heq.symm
  · exact hnew

/-- A table grown and then left as it was is grown. -/
theorem of_getMap {db db₁ db' : S} (h : q.Grew db db₁) (hmap : q.ref.getMap db' = q.ref.getMap db₁) :
    q.Grew db db' := by
  unfold Grew
  rw [hmap]
  exact h

theorem idWell {db db' : S} (h : q.Grew db db') (hwell : q.IdWell db) : q.IdWell db' := by
  intro id raw hget
  rcases h.row hget with hold | ⟨-, ⟨j, rfl, hj, -, -⟩, -⟩
  · exact hwell id raw hold
  · exact hj

theorem keyNoClash (hk : q.KeyIndexed) {db db' : S} (h : q.Grew db db') (hnc : q.KeyNoClash db) :
    q.KeyNoClash db' := by
  intro id raw r' hget hid hkey
  rw [hk, Bool.eq_false_iff]
  intro hany
  obtain ⟨⟨k, u⟩, hmem, hp⟩ := List.any_eq_true.mp hany
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hp
  have hu := (TableMap.get_some_iff_mem _ _ _).mpr hmem
  rcases h.row hget with hold | ⟨-, -, hfresh⟩
  · rcases h.row hu with huold | ⟨-, -, hufresh⟩
    · have hno := hnc id raw r' hold hid hkey
      rw [hk] at hno
      have hyes : (q.ref.getMap db).entries.any (fun kv => kv.2.id != r'.id && kv.2.key == r'.key) :=
        List.any_eq_true.mpr ⟨(k, u), (TableMap.get_some_iff_mem _ _ _).mp huold, by simp [hp]⟩
      rw [hno] at hyes
      cases hyes
    · exact hufresh id raw hget (fun e => hp.1 (by rw [hid, e])) (by rw [← hkey, hp.2])
  · exact hfresh k u hu (by rw [← hid]; exact hp.1) (by rw [← hkey]; exact hp.2)

theorem leaseNonNeg {db db' : S} (h : q.Grew db db') (hnn : q.LeaseNonNeg db) :
    q.LeaseNonNeg db' := by
  intro id raw hget
  rcases h.row hget with hold | ⟨-, ⟨j, rfl, -, -, hl⟩, -⟩
  · exact hnn id raw hold
  · show 0 ≤ j.lease.toInt
    rw [hl]; decide

theorem leaseMono {db db' : S} (h : q.Grew db db') : q.LeaseMono db db' :=
  fun _ raw hget => ⟨raw, h.1 _ _ hget, Int.le_refl _⟩

end Grew

/-- **Enqueueing grows the table**: `enqueueWithId` adds a pending job under lease 0 at an id the
table had no row of, under a key no row of another id has, or leaves the table as it was. -/
theorem wp_enqueueWithId_grew (hk : q.KeyIndexed) {E : Type} (spec : EnqueueSpec W)
    (onErr : EnqueueError → E) (post : Enqueued → S → Prop) (m : Moment) (db : S)
    (h : ∀ e db', q.Grew db db' → post e db') :
    (q.enqueueWithId spec onErr).wp post m db := by
  refine q.wp_enqueueWithId spec onErr post m db (fun hcl hcon => h _ _ ?_)
    fun _ _ => h _ _ (Grew.refl db)
  have hfree : (q.ref.getMap db).get spec.id = none := by
    simpa [TableMap.contains] using hcon
  rw [TableMap.insert_of_get_none hfree]
  refine ⟨fun id raw hget => ?_, fun id raw hget hnone => ?_⟩
  · have hne : id ≠ spec.id := fun e => by rw [e, hfree] at hget; cases hget
    rw [TableRef.get_set, TableMap.get_upsert]
    simp [hne, hget]
  · rw [TableRef.get_set, TableMap.get_upsert] at hget
    by_cases hid : id = spec.id
    · subst hid
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
      subst hget
      refine ⟨⟨_, rfl, rfl, rfl, rfl⟩, fun k u hu hne hkey => ?_⟩
      rw [TableRef.get_set, TableMap.get_upsert] at hu
      by_cases hks : k = spec.id
      · subst hks
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hu
        exact hne (by rw [hu])
      · simp only [beq_eq_false_iff_ne.mpr hks, Bool.false_eq_true, ↓reduceIte] at hu
        rw [hk, List.any_eq_false] at hcl
        exact hcl (k, u) ((TableMap.get_some_iff_mem _ _ _).mp hu) (by simp [hne, hkey])
    · simp only [beq_eq_false_iff_ne.mpr hid, Bool.false_eq_true, ↓reduceIte] at hget
      rw [hget] at hnone
      cases hnone

/-- **A transaction that only grows the table keeps its ids, its keys apart and every lease.** -/
theorem LeaseKeeps.of_grew (hk : q.KeyIndexed) {E α : Type} {t : TxnM S E α}
    (h : ∀ m db, t.wp (fun _ db' => q.Grew db db') m db) : q.LeaseKeeps t :=
  fun m ids i db a db' i' hwell hnc hnn hrun =>
    have hg := DbM.wp_sound _ _ m db (h m db) ids i a db' i' hrun
    ⟨hg.idWell hwell, hg.keyNoClash hk hnc, hg.leaseNonNeg hnn, hg.leaseMono⟩

/-- **A transaction that only grows the table keeps every job of it.** -/
theorem Keeps.of_grew {E α : Type} {t : TxnM S E α}
    (h : ∀ m db, t.wp (fun _ db' => q.Grew db db') m db) : q.Keeps t :=
  fun m ids i db a db' i' hwell hrun =>
    have hg := DbM.wp_sound _ _ m db (h m db) ids i a db' i' hrun
    ⟨hg.idWell hwell, fun _ _ ⟨raw, j, hget, hrest⟩ => ⟨raw, j, hg.1 _ _ hget, hrest⟩⟩

/-- **A transaction that only grows the table keeps every lease within its bound**: the jobs it
adds are under lease 0. -/
theorem BoundKeeps.of_grew {E α : Type} {t : TxnM S E α}
    (h : ∀ m db, t.wp (fun _ db' => q.Grew db db') m db) : q.BoundKeeps t := by
  intro m ids i db a db' i' B hlb hrun id raw hget
  rcases (DbM.wp_sound _ _ m db (h m db) ids i a db' i' hrun).row hget with
    hold | ⟨-, ⟨j, rfl, -, -, hl⟩, -⟩
  · exact hlb id raw hold
  · show 0 ≤ j.lease.toInt ∧ j.lease.toInt ≤ B
    rw [hl]
    exact ⟨by decide, by simp⟩

/-- **A transaction that only grows the table records no job done**: the jobs it adds are
pending. -/
theorem KeepsDone.of_grew [q.payload.Lawful] {E α : Type} {t : TxnM S E α}
    (h : ∀ m db, t.wp (fun _ db' => q.Grew db db') m db) : q.KeepsDone t := by
  intro m ids i db a db' i' hrun j' ⟨id, raw, hget, hdec, hdone⟩
  rcases (DbM.wp_sound _ _ m db (h m db) ids i a db' i' hrun).row hget with
    hold | ⟨-, ⟨j, rfl, -, hp, -⟩, -⟩
  · exact ⟨j', ⟨id, raw, hold, hdec, hdone⟩, rfl⟩
  · rw [q.decodeJobRow_encodeJobRow, Option.some.injEq] at hdec
    subst hdec
    rw [hp] at hdone
    cases hdone

/-- `post` after `onEnd` ran, told of the ending of the job the row `r` holds if it ended. -/
def ToldWp {E : Type} (onEnd : Ending W → TxnM S E Unit) (r : JobRow) (post : S → Prop)
    (m : Moment) (db : S) : Prop :=
  match q.ending? r with
  | some e => (onEnd e).wp (fun _ db' => post db') m db
  | none => post db

theorem ToldWp.of_wp {E : Type} {onEnd : Ending W → TxnM S E Unit} {r : JobRow} {post : S → Prop}
    {m : Moment} {db : S} (hpost : post db)
    (hend : ∀ e, (onEnd e).wp (fun _ db' => post db') m db) : q.ToldWp onEnd r post m db := by
  unfold ToldWp
  split
  · exact hend _
  · exact hpost

/-- Composable weakest precondition for `Queue.write`. -/
theorem wp_write {E : Type} (onEnd : Ending W → TxnM S E Unit) (r : JobRow)
    (post : Option JobRow → S → Prop) (m : Moment) (db : S)
    (hnone : post none db)
    (hsome : ∀ note : String,
      let rf := { r with note }
      q.ref.clashes (q.ref.getMap db) rf = false →
      ((q.ref.getMap db).update rf.id (fun _ => rf)).1 = true →
      q.ToldWp onEnd rf (post (some rf)) m
        (q.ref.setMap db ((q.ref.getMap db).update rf.id (fun _ => rf)).2)) :
    (q.write onEnd r).wp post m db := by
  unfold write
  split
  · exact hnone
  · next rf hf =>
    obtain ⟨note, rfl⟩ := q.fit_note hf
    rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_replace, q.layout.keyOf_eq]
    split
    · exact hnone
    · next hcl =>
      cases hok : ((q.ref.getMap db).update ({ r with note } : JobRow).id
          (fun _ => { r with note })).1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, DbM.pure_eq, DbM.wp_pure]
        rw [update_false hok, TableRef.set_get]
        exact hnone
      | true =>
        simp only [↓reduceIte, DbM.bind_eq]
        have h := hsome note (Bool.eq_false_iff.mpr hcl) hok
        unfold ToldWp at h
        split
        · next e he =>
          simp only [he] at h
          rw [DbM.wp_bind]
          exact DbM.wp_mono h fun _ _ hp => by simpa [DbM.pure_eq, DbM.wp_pure] using hp
        · next he =>
          simp only [he] at h
          simpa [DbM.pure_eq, DbM.wp_pure] using h

/-- Composable weakest precondition for `Queue.claim`: the no-op case (missing, stale, or not
written), the claim, and the poison-pill dead letter, each written and then told. -/
theorem wp_claim {E : Type} (cfg : Config) (onEnd : Ending W → TxnM S E Unit) (id now_ms : Int64)
    (post : Option (Job W) → S → Prop) (m : Moment) (db : S)
    (hnoop : post none db)
    (hclaimed : ∀ raw j, (q.ref.getMap db).get id = some raw →
      q.decodeJobRow raw = some j → j.status = .pending ∧ j.due_ms ≤ now_ms →
      ∀ note : String,
        let j' := { cfg.claimed now_ms j with note }
        let r' := q.encodeJobRow j'
        q.ref.clashes (q.ref.getMap db) r' = false →
        ((q.ref.getMap db).update r'.id (fun _ => r')).1 = true →
        q.ToldWp onEnd r' (post (if j'.status = .pending then some j' else none)) m
          (q.ref.setMap db ((q.ref.getMap db).update r'.id (fun _ => r')).2))
    (hpoison : ∀ raw, (q.ref.getMap db).get id = some raw →
      q.decodeJobRow raw = none → raw.status = Status.pending.code ∧ raw.due_ms ≤ now_ms →
      ∀ note : String,
        let dl := { raw with status := Status.failed.code, lease := raw.lease + 1, note }
        q.ref.clashes (q.ref.getMap db) dl = false →
        ((q.ref.getMap db).update dl.id (fun _ => dl)).1 = true →
        q.ToldWp onEnd dl (post none) m
          (q.ref.setMap db ((q.ref.getMap db).update dl.id (fun _ => dl)).2)) :
    (q.claim cfg onEnd id now_ms).wp post m db := by
  unfold claim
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
        rw [DbM.bind_eq, DbM.wp_bind]
        refine q.wp_write onEnd _ _ m db hnoop fun note hcl hok => ?_
        exact hclaimed raw j hget hdec hpend note hcl hok
      · exact hnoop
    | none =>
      dsimp only
      split
      · next hpend =>
        rw [DbM.bind_eq, DbM.wp_bind]
        refine q.wp_write onEnd _ _ m db hnoop fun note hcl hok => ?_
        exact hpoison raw hget hdec hpend note hcl hok
      · exact hnoop

/-- Composable weakest precondition for `Queue.finishWith`: the `false` no-op paths, and the
write of the finished job, told to `onEnd`. -/
theorem wp_finishWith {E : Type} (cfg : Config)
    (onEnd : Ending W → TxnM S E Unit)
    (id lease now_ms : Int64) (v : Verdict)
    (post : Bool → S → Prop) (m : Moment) (db : S)
    (hfalse : post false db)
    (hfinish : ∀ raw j, (q.ref.getMap db).get id = some raw →
      q.decodeJobRow raw = some j → j.status = .pending ∧ j.lease = lease →
      ∀ note : String,
        let rf := q.encodeJobRow { cfg.finished now_ms j v with note }
        q.ref.clashes (q.ref.getMap db) rf = false →
        ((q.ref.getMap db).update rf.id (fun _ => rf)).1 = true →
        q.ToldWp onEnd rf (post true) m
          (q.ref.setMap db ((q.ref.getMap db).update rf.id (fun _ => rf)).2)) :
    (q.finishWith cfg onEnd id lease now_ms v).wp post m db := by
  unfold finishWith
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
        rw [DbM.bind_eq, DbM.wp_bind]
        refine q.wp_write onEnd _ _ m db hfalse fun note hcl hok => ?_
        exact hfinish raw j hget hdec hmatch note hcl hok
      · exact hfalse

/-! ## A claim and a finish rewrite one row in place -/

/-- `t'` is `t` with its row at one id written again under that id: holding a job the old row's
job became (`Job.Same`), or none where the old row held none. What a claim or a finish writes
before its hook runs (`wp_claim_reworked`, `wp_finishWith_reworked`); no other table changes. -/
def Reworked (t t' : TableMap Int64 JobRow) : Prop :=
  ∃ id raw r', t.get id = some raw ∧ r'.id = id ∧ t' = (t.update id (fun _ => r')).2 ∧
    Option.Rel Job.Same (q.decodeJobRow raw) (q.decodeJobRow r')

/-- **A claim keeps what a row written again in place and `onEnd` keep**, on a table whose ids are
well kept. -/
theorem wp_claim_reworked [q.payload.Lawful] {E : Type} (cfg : Config)
    (onEnd : Ending W → TxnM S E Unit) (id now_ms : Int64) {P : S → Prop} (m : Moment) (db : S)
    (h : P db) (hwell : q.IdWell db)
    (hrework : ∀ t', q.Reworked (q.ref.getMap db) t' → P (q.ref.setMap db t'))
    (hend : ∀ e db₁, P db₁ → (onEnd e).wp (fun _ db' => P db') m db₁) :
    (q.claim cfg onEnd id now_ms).wp (fun _ db' => P db') m db := by
  refine q.wp_claim cfg onEnd id now_ms _ m db h (fun raw j hget hdec _ note _ _ => ?_)
    fun raw hget hdec hpend note _ _ => ?_
  · have hid : (q.encodeJobRow { cfg.claimed now_ms j with note }).id = id := by
      rw [← hwell id raw hget, ← q.decodeJobRow_id hdec]
      exact (claimed_same cfg now_ms j).1
    rw [hid]
    have hP := hrework _ ⟨id, raw, _, hget, hid, rfl,
      by rw [hdec, q.decodeJobRow_encodeJobRow]; exact .some (same_note (claimed_same cfg now_ms j) note)⟩
    exact ToldWp.of_wp q hP fun e => hend e _ hP
  · obtain rfl : raw.id = id := hwell id raw hget
    have hP := hrework _ ⟨raw.id, raw,
      { raw with status := Status.failed.code, lease := raw.lease + 1, note }, hget, rfl, rfl,
      by rw [hdec, q.decodeJobRow_poison_deadLetter raw _ _ note hpend.1 hdec]; exact .none⟩
    exact ToldWp.of_wp q hP fun e => hend e _ hP

/-- **A finish keeps what a row written again in place and `onEnd` keep**, on a table whose ids
are well kept. -/
theorem wp_finishWith_reworked [q.payload.Lawful] {E : Type} (cfg : Config)
    (onEnd : Ending W → TxnM S E Unit) (id lease now_ms : Int64) (v : Verdict) {P : S → Prop}
    (m : Moment) (db : S) (h : P db) (hwell : q.IdWell db)
    (hrework : ∀ t', q.Reworked (q.ref.getMap db) t' → P (q.ref.setMap db t'))
    (hend : ∀ e db₁, P db₁ → (onEnd e).wp (fun _ db' => P db') m db₁) :
    (q.finishWith cfg onEnd id lease now_ms v).wp (fun _ db' => P db') m db := by
  refine q.wp_finishWith cfg onEnd id lease now_ms v _ m db h fun raw j hget hdec _ note _ _ => ?_
  have hid : (q.encodeJobRow { cfg.finished now_ms j v with note }).id = id := by
    rw [← hwell id raw hget, ← q.decodeJobRow_id hdec]
    exact (finished_same cfg now_ms j v).1
  rw [hid]
  have hP := hrework _ ⟨id, raw, _, hget, hid, rfl,
    by rw [hdec, q.decodeJobRow_encodeJobRow]; exact .some (same_note (finished_same cfg now_ms j v) note)⟩
  exact ToldWp.of_wp q hP fun e => hend e _ hP

/-- Composable weakest precondition for `Queue.cancel`. -/
theorem wp_cancel {E : Type} (onEnd : Ending W → TxnM S E Unit) (key : String)
    (post : Bool → S → Prop) (m : Moment) (db : S)
    (hfalse : post false db)
    (hcancel : ∀ r,
      r ∈ (q.ref.getMap db).scanInOrder ((JobRow.colKey q.layout).eq key).eval
        (OrderBy.pk (t := q.ref.codec)).before 1 →
      r.status = Status.pending.code →
      ∀ note : String,
        let r' := { r with status := Status.cancelled.code, lease := r.lease + 1, note }
        q.ref.clashes (q.ref.getMap db) r' = false →
        ((q.ref.getMap db).update r'.id (fun _ => r')).1 = true →
        q.ToldWp onEnd r' (post true) m
          (q.ref.setMap db ((q.ref.getMap db).update r'.id (fun _ => r')).2)) :
    (q.cancel onEnd key).wp post m db := by
  unfold cancel
  rw [DbM.bind_eq, DbM.wp_bind, TableRef.wp_scanWhere]
  cases hsc : (q.ref.getMap db).scanInOrder ((JobRow.colKey q.layout).eq key).eval
      (OrderBy.pk (t := q.ref.codec)).before 1 with
  | nil => exact hfalse
  | cons r rs =>
    dsimp only
    split
    · next hpend =>
      rw [DbM.bind_eq, DbM.wp_bind]
      refine q.wp_write onEnd _ _ m db hfalse fun note hcl hok => ?_
      exact hcancel r (by rw [hsc]; exact List.mem_cons_self) hpend note hcl hok
    · exact hfalse

@[db_wp_simps]
theorem wp_pruneTerminalBefore {E : Type} (cutoff_ms : Int64)
    (post : Nat → S → Prop) (m : Moment) (db : S) :
    (q.pruneTerminalBefore (E := E) cutoff_ms).wp post m db ↔
      post ((q.ref.getMap db).deleteWhere
        (((JobRow.colStatus q.layout).ne Status.pending.code).and
          ((JobRow.colDueMs q.layout).lt cutoff_ms)).eval).1.length
        (q.ref.setMap db
          ((q.ref.getMap db).deleteWhere
            (((JobRow.colStatus q.layout).ne Status.pending.code).and
              ((JobRow.colDueMs q.layout).lt cutoff_ms)).eval).2) :=
  TableRef.wp_deleteWhereCount _ _ _ _ _

/-! ## `FOR UPDATE SKIP LOCKED` hot-path & skipping soundness -/

/-- `Config.spentRaw` agrees with `Config.spent` on every decodable row. -/
theorem spentRaw_eq_spent (cfg : Config) {r : JobRow} {j : Job W}
    (hdec : q.decodeJobRow r = some j) : cfg.spentRaw r = cfg.spent j := by
  unfold decodeJobRow at hdec
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hdec
  obtain ⟨_, _, _, _, rfl⟩ := hdec
  rfl

/-- Applying the `FOR UPDATE SKIP LOCKED` hot-path update `Config.leaseRaw` to an unspent
decodable row decodes to the exact same job as `Config.claimed`. -/
theorem decodeJobRow_leaseRaw (cfg : Config) (now_ms : Int64) {r : JobRow} {j : Job W}
    (hdec : q.decodeJobRow r = some j) (hunspent : cfg.spent j = false) :
    q.decodeJobRow (cfg.leaseRaw now_ms r) = some (cfg.claimed now_ms j) := by
  unfold decodeJobRow at hdec ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hdec ⊢
  obtain ⟨w, hw, st, hst, rfl⟩ := hdec
  refine ⟨w, hw, st, hst, ?_⟩
  simp [Config.claimed, Config.leaseRaw, hunspent]

/-- `Config.leaseRaw` preserves undecodability on a poison-pill row (`work` and `status` are unchanged). -/
theorem decodeJobRow_leaseRaw_none (cfg : Config) (now_ms : Int64) {r : JobRow}
    (hbad : q.decodeJobRow r = none) :
    q.decodeJobRow (cfg.leaseRaw now_ms r) = none := by
  simpa [decodeJobRow, Config.leaseRaw] using hbad

/-- The `FOR UPDATE SKIP LOCKED` hot-path update changes only fixed-width integer columns
(`attempts`, `lease`, `due_ms`), so a row's wire-byte size is unchanged (`admits` is preserved). -/
theorem leaseRaw_rowBytes_eq {t : Sql.Table} (hkey : t.key = 1)
    (hidx : t.indexes = [byKey, byDue]) (cfg : Config) (now_ms : Int64) (r : JobRow) :
    t.rowBytes (JobRow.toRow (cfg.leaseRaw now_ms r)) = t.rowBytes (JobRow.toRow r) := by
  rw [JobRow.rowBytes_eq hkey hidx, JobRow.rowBytes_eq hkey hidx]
  rfl

/-- **Single-row `SKIP LOCKED` hot-path update satisfies `Queue.Reworked`**: updating an unspent
row in place via `Config.leaseRaw` preserves `id`, `key`, `work`, `every_ms`, `created_at_ms`, and
`runs`, so every `Reworked`-closed invariant holds across the `READ COMMITTED` lease update. -/
theorem leaseRaw_reworked (cfg : Config) (now_ms : Int64) {t : TableMap Int64 JobRow}
    {id : Int64} {raw : JobRow} (hget : t.get id = some raw) (hid : raw.id = id)
    (hunspent : cfg.spentRaw raw = false) :
    q.Reworked t (t.update id (fun _ => cfg.leaseRaw now_ms raw)).2 := by
  refine ⟨id, raw, cfg.leaseRaw now_ms raw, hget, hid, rfl, ?_⟩
  cases hdec : q.decodeJobRow raw with
  | none =>
    rw [q.decodeJobRow_leaseRaw_none cfg now_ms hdec]
    exact .none
  | some j =>
    have hj : cfg.spent j = false := (q.spentRaw_eq_spent cfg hdec).symm.trans hunspent
    rw [q.decodeJobRow_leaseRaw cfg now_ms hdec hj]
    exact .some (claimed_same cfg now_ms j)

/-- A skip-locked listing changes nothing, returns at most `Scan.limit_max` ids, and skips every
row whose id is currently held (`held id = true`). -/
theorem listDueSkip_run {E : Type} (held : Int64 → Bool) (now_ms : Int64) (limit : Nat)
    {m : Moment} {ids : Nat → Int64} {i : Nat} {db db' : S} {a : List Int64} {i' : Nat}
    (hrun : (q.listDueSkip (eff := .write) (E := E) held now_ms limit).run m ids i db =
      .ok (a, db', i')) :
    db' = db ∧ a.length ≤ Sql.Scan.limit_max ∧ ∀ id ∈ a, held id = false := by
  unfold listDueSkip at hrun
  rw [DbM.bind_eq, DbM.run_bind] at hrun
  simp only [TableRef.scanWhere, TableRef.scanWhereOp, DbM.pure_eq, DbM.run,
    Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨rfl, rfl, -⟩ := hrun
  refine ⟨rfl, ?_, ?_⟩
  · simp only [List.length_map, List.length_take]
    omega
  · intro id hid
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hid
    have hmem := List.mem_of_mem_take hr
    have hfilt := (List.mem_filter.mp hmem).2
    simpa using hfilt

theorem listDueSkip_keeps {E : Type} (held : Int64 → Bool) (now_ms : Int64) (limit : Nat) :
    q.Keeps (q.listDueSkip (eff := .write) (E := E) held now_ms limit) := by
  intro m ids i db a db' i' hwell hrun
  obtain ⟨rfl, -, -⟩ := q.listDueSkip_run held now_ms limit hrun
  exact ⟨hwell, fun _ _ h => h⟩

/-- `dueSkipRows` returns at most `min limit Scan.limit_max` rows. -/
theorem dueSkipRows_length_le (held : Int64 → Bool) (now_ms : Int64) (limit : Nat)
    (t : TableMap Int64 JobRow) :
    (q.dueSkipRows held now_ms limit t).length ≤ min limit Sql.Scan.limit_max := by
  unfold dueSkipRows
  rw [TableMap.length_scanInOrder]
  exact Nat.min_le_left _ _

/-- `dueSkipRows` never returns a row whose id is currently held (`held r.id = true`). -/
theorem dueSkipRows_skips_held (held : Int64 → Bool) (now_ms : Int64) (limit : Nat)
    (t : TableMap Int64 JobRow) {r : JobRow} (hr : r ∈ q.dueSkipRows held now_ms limit t) :
    held r.id = false := by
  unfold dueSkipRows at hr
  have hpred := (TableMap.mem_scanInOrder hr).2
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpred
  exact hpred.2

/-- **Positive skipping selection**: when `limit > 0` and the table holds any pending due row `r`
with `held r.id = false`, `dueSkipRows` returns a non-empty list — even when arbitrarily many
earlier due rows are held (including more than `Scan.limit_max`). -/
theorem dueSkipRows_nonempty_of_unheld {held : Int64 → Bool} {now_ms : Int64} {limit : Nat}
    {t : TableMap Int64 JobRow} {id : Int64} {r : JobRow}
    (hlim : 0 < limit) (hget : t.get id = some r)
    (hpend : r.status = Status.pending.code) (hdue : r.due_ms ≤ now_ms)
    (hunheld : held r.id = false) :
    q.dueSkipRows held now_ms limit t ≠ [] := by
  unfold dueSkipRows
  have hmin : 0 < min limit Sql.Scan.limit_max := by
    have : 0 < Sql.Scan.limit_max := by decide
    omega
  have hpred : (((JobRow.colStatus q.layout).eq Status.pending.code).and
      ((JobRow.colDueMs q.layout).le now_ms)).eval r && !held r.id = true := by
    simp [WhereClause.and, Column.eq, Column.le, Column.of, JobRow.colStatus, JobRow.colDueMs,
      hpend, hdue, hunheld]
  exact TableMap.scanInOrder_ne_nil hget hpred _ hmin

/-- **Later eligible row is selected when earlier rows are held**: when `limit > 0` and `r` is an
unheld pending due row while every other pending due row in `t` is held, `dueSkipRows` selects `r`. -/
theorem dueSkipRows_selects_after_held {held : Int64 → Bool} {now_ms : Int64} {limit : Nat}
    {t : TableMap Int64 JobRow} {id : Int64} {r : JobRow}
    (hlim : 0 < limit) (hget : t.get id = some r)
    (hpend : r.status = Status.pending.code) (hdue : r.due_ms ≤ now_ms)
    (hunheld : held r.id = false)
    (hothers : ∀ r' ∈ t.rows, r'.status = Status.pending.code → r'.due_ms ≤ now_ms →
      held r'.id = false → r' = r) :
    r ∈ q.dueSkipRows held now_ms limit t := by
  have hne := q.dueSkipRows_nonempty_of_unheld hlim hget hpend hdue hunheld
  cases hres : q.dueSkipRows held now_ms limit t with
  | nil => exact absurd hres hne
  | cons x xs =>
    have hx : x ∈ q.dueSkipRows held now_ms limit t := by rw [hres]; exact List.mem_cons_self
    unfold dueSkipRows at hx
    obtain ⟨⟨xk, hxget⟩, hxpred⟩ := TableMap.mem_scanInOrder hx
    have hxmem : x ∈ t.rows :=
      List.mem_map.mpr ⟨(xk, x), (TableMap.get_some_iff_mem _ _ _).mp hxget, rfl⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', WhereClause.and, Column.eq, Column.le,
      Column.of, JobRow.colStatus, JobRow.colDueMs, beq_iff_eq] at hxpred
    have hxr : x = r := hothers x hxmem hxpred.1.1 hxpred.1.2 hxpred.2
    subst hxr
    exact List.mem_cons_self

/-- **Lease-fenced poison-pill dead-lettering preserves `Queue.Keeps`** when `onEnd` does. -/
theorem deadLetterUnreadable_keeps {E : Type} (cfg : Config) {onEnd : Ending W → TxnM S E Unit}
    (honEnd : ∀ e, q.Keeps (onEnd e)) (id lease : Int64) :
    q.Keeps (q.deadLetterUnreadable cfg onEnd id lease) := by
  intro m ids i db a db' i' hwell hrun
  unfold deadLetterUnreadable at hrun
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
      simp only [hdec, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨-, rfl, -⟩ := hrun
      exact ⟨hwell, fun _ _ h => h⟩
    | none =>
      simp only [hdec] at hrun
      split at hrun
      · next hcond =>
        rw [DbM.bind_eq, DbM.run_bind] at hrun
        cases hw : (q.write onEnd { raw with
            status := Status.failed.code, lease := raw.lease + 1,
            note := cfg.clean "unreadable job payload" }).run m ids i db with
        | error e => rw [hw] at hrun; cases hrun
        | ok res =>
          obtain ⟨rf, db₁, i₁⟩ := res
          rw [hw] at hrun
          simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
          obtain ⟨-, rfl, -⟩ := hrun
          rcases q.write_run hw with ⟨-, rfl, -⟩ | ⟨note, -, -, htold⟩
          · exact ⟨hwell, fun _ _ h => h⟩
          · exact q.keeps_told honEnd (q.replace_deadLetter_keeps hwell hget hdec) htold
      · simp only [DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at hrun
        obtain ⟨-, rfl, -⟩ := hrun
        exact ⟨hwell, fun _ _ h => h⟩

/-- **Lease-fenced poison-pill dead-lettering never mutates a readable or re-leased row**: if the
row at `id` now decodes or no longer holds `lease`, `deadLetterUnreadable` returns `false` with
`db` unchanged. -/
theorem deadLetterUnreadable_skips_readable {E : Type} (cfg : Config)
    (onEnd : Ending W → TxnM S E Unit) (id lease : Int64)
    (m : Moment) (ids : Nat → Int64) (i : Nat) (db : S) {raw : JobRow}
    (hget : (q.ref.getMap db).get id = some raw)
    (hskip : (∃ j, q.decodeJobRow raw = some j) ∨ raw.lease ≠ lease) :
    (q.deadLetterUnreadable cfg onEnd id lease).run m ids i db = .ok (false, db, i) := by
  unfold deadLetterUnreadable
  rw [DbM.bind_eq, DbM.run_bind]
  simp only [TableRef.get, TableRef.getOp, DbM.run, hget]
  rcases hskip with ⟨j, hdec⟩ | hne
  · simp [hdec, DbM.pure_eq, DbM.run]
  · cases hdec : q.decodeJobRow raw with
    | some _ => simp [DbM.pure_eq, DbM.run]
    | none => simp [hne, DbM.pure_eq, DbM.run]

end Queue

end Lanes.Db.Jobs
