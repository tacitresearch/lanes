/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Sequenced
public import Lanes.Db.Wp

/-! # Framing and gapless commit-order numbering proofs for sequenced tables -/

@[expose] public section

namespace Lanes.Db.Sequenced

variable {α : Type} (s : Sequenced α)

theorem insert_all {ids : Nat} (c : Handler.Ctx ids) (a : α) {P : Op → Prop}
    (h : P (.insert s.stagedTable (s.staged.toRow (Int64.ofNat c.order, a)))) :
    (s.insert c a).All P := by
  unfold insert
  split
  · exact .abort _
  · refine Txn.All.bind (s.staged.insert_all _ h) fun ok => ?_
    cases ok with
    | false => exact .abort _
    | true => exact .pure ()

theorem sequence_all (limit : Nat) {P : Op → Prop}
    (h : ∀ o, o.table = s.stagedTable ∨ o.table = s.numberedTable → P o) :
    (s.sequence limit).All P := by
  unfold sequence
  refine Txn.All.bind (s.staged.scan_all _ (h _ (.inl rfl))) fun staged => ?_
  refine Txn.All.bind (s.numbered.scan_all _ (h _ (.inr rfl))) fun _ => ?_
  refine Txn.All.bind (Txn.All.forIn_list _ (fun p _ => ?_) staged.zipIdx ()) fun _ => ?_
  · refine Txn.All.bind (s.staged.delete_all _ (h _ (.inl rfl))) fun ok => ?_
    cases ok with
    | false => exact .abort _
    | true =>
      refine Txn.All.bind (s.numbered.insert_all _ (h _ (.inr rfl))) fun ok₂ => ?_
      cases ok₂ with
      | false => exact .abort _
      | true => exact .pure _
  · refine Txn.All.bind (s.numbered.scan_all _ (h _ (.inr rfl))) fun old => ?_
    refine Txn.All.bind (Txn.All.forIn_list _ (fun n _ => ?_) old ()) fun _ => .pure _
    refine Txn.All.bind (s.numbered.delete_all _ (h _ (.inr rfl))) fun ok => ?_
    cases ok with
    | false => exact .abort _
    | true => exact .pure _

theorem wp_insert {ids : Nat} (c : Handler.Ctx ids) (a : α) (post : Unit → Db → Prop) (db : Db) :
    (s.insert c a).wp post db ↔
      (c.order ≠ 0 →
        ∀ db', (Op.insert s.stagedTable (s.staged.toRow (Int64.ofNat c.order, a))).apply db
          = .ok (true, db') → post () db') := by
  unfold insert
  simp only [Txn.bind_eq, Txn.pure_eq, Txn.wp_bind, Txn.wp_ite, Txn.wp_abort, Txn.wp_pure,
    TableOf.wp_insert]
  split
  · next hc => simp [hc]
  · next hc =>
    constructor
    · intro h _ db' happ
      exact h true db' happ
    · intro h b db' happ
      cases b with
      | false => trivial
      | true => exact h hc db' happ

theorem wp_insert_keeps_other {ids : Nat} (c : Handler.Ctx ids) (a : α) {I : Db → Prop}
    (hI : ∀ db r db', I db →
      (Op.insert s.stagedTable (s.staged.toRow (Int64.ofNat c.order, a))).apply db = .ok (r, db') →
      I db')
    {db : Db} (hdb : I db) :
    (s.insert c a).wp (fun _ db' => I db') db :=
  (s.wp_insert c a _ db).mpr fun _ db' happ => hI db true db' hdb happ

theorem wp_insert_other_table {ids : Nat} (c : Handler.Ctx ids) (a : α) {name : String}
    (hn : s.stagedTable.name ≠ name) (db : Db) :
    (s.insert c a).wp (fun _ db' => db'.rows name = db.rows name) db :=
  Txn.wp_of_others_table (s.insert_all c a fun _ => hn) db

theorem wp_sequence_other_table (limit : Nat) {name : String}
    (hs : s.stagedTable.name ≠ name) (hnum : s.numberedTable.name ≠ name) (db : Db) :
    (s.sequence limit).wp (fun _ db' => db'.rows name = db.rows name) db :=
  Txn.wp_of_others_table (s.sequence_all limit fun o ho _ => by
    rcases ho with h | h <;> rw [h]
    · exact hs
    · exact hnum) db

/-! ## Total preorder of `Value.compare`, `compareRows`, and `Scan.before` -/

private theorem valueCompare_swap (a b : Value) :
    Value.compare b a = (Value.compare a b).swap := by
  cases a <;> cases b <;> simp only [Value.compare, Value.rank] <;>
    first | exact Std.OrientedOrd.eq_swap | decide

private theorem valueCompare_rank_le {a b : Value} (h : (Value.compare a b).isLE) :
    a.rank ≤ b.rank := by
  cases a <;> cases b <;> simp [Value.compare, Value.rank] at h ⊢ <;> exact absurd h (by decide)

private theorem valueCompare_of_rank_lt {a b : Value} (h : a.rank < b.rank) :
    Value.compare a b = .lt := by
  cases a <;> cases b <;> simp [Value.rank] at h <;> simp [Value.compare, Value.rank] <;> decide

private theorem valueCompare_trans {a b c : Value} :
    (Value.compare a b).isLE → (Value.compare b c).isLE → (Value.compare a c).isLE := by
  intro h1 h2
  have hab := valueCompare_rank_le h1
  have hbc := valueCompare_rank_le h2
  by_cases hlt : a.rank < c.rank
  · rw [valueCompare_of_rank_lt hlt]; rfl
  · cases a <;> cases b <;> cases c <;>
      first
      | (simp only [Value.rank] at hab hbc hlt; omega)
      | (simp only [Value.compare] at h1 h2 ⊢; exact Std.TransOrd.isLE_trans h1 h2)

private theorem valueCompare_eq_trans {a b c : Value} :
    Value.compare a b = .eq → Value.compare b c = .eq → Value.compare a c = .eq := by
  intro h1 h2
  have hle1 : (Value.compare a b).isLE := by simp [h1]
  have hle2 : (Value.compare b c).isLE := by simp [h2]
  have hge1 : (Value.compare b a).isLE := by rw [valueCompare_swap, h1]; rfl
  have hge2 : (Value.compare c b).isLE := by rw [valueCompare_swap, h2]; rfl
  have hac := valueCompare_trans hle1 hle2
  have hca := valueCompare_trans hge2 hge1
  rw [valueCompare_swap] at hca
  cases h : Value.compare a c <;> simp_all [Ordering.isLE, Ordering.swap]

private theorem valueCompare_lt_of_lt_le {a b c : Value} :
    Value.compare a b = .lt → (Value.compare b c).isLE → Value.compare a c = .lt := by
  intro h1 h2
  have hle : (Value.compare a c).isLE := valueCompare_trans (by simp [h1]) h2
  cases h : Value.compare a c with
  | lt => rfl
  | gt => simp [h] at hle
  | eq =>
    have hca : Value.compare c a = .eq := by rw [valueCompare_swap, h]; rfl
    have hba : (Value.compare b a).isLE := valueCompare_trans h2 (by simp [hca])
    rw [valueCompare_swap, h1] at hba
    simp at hba

private theorem valueCompare_lt_of_le_lt {a b c : Value} :
    (Value.compare a b).isLE → Value.compare b c = .lt → Value.compare a c = .lt := by
  intro h1 h2
  have hle : (Value.compare a c).isLE := valueCompare_trans h1 (by simp [h2])
  cases h : Value.compare a c with
  | lt => rfl
  | gt => simp [h] at hle
  | eq =>
    have hca : Value.compare c a = .eq := by rw [valueCompare_swap, h]; rfl
    have hcb : (Value.compare c b).isLE := valueCompare_trans (by simp [hca]) h1
    rw [valueCompare_swap, h2] at hcb
    simp at hcb

private theorem compareRows_swap : ∀ (a b : Row), compareRows b a = (compareRows a b).swap
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    simp only [compareRows, valueCompare_swap a b, compareRows_swap as bs, Ordering.swap_then]

private theorem compareRows_le_trans :
    ∀ {a b c : Row}, (compareRows a b).isLE → (compareRows b c).isLE → (compareRows a c).isLE
  | [], [], [], _, _ => by simp [compareRows]
  | [], [], _ :: _, _, _ => by simp [compareRows]
  | [], _ :: _, [], _, h2 => by simp [compareRows] at h2
  | [], _ :: _, _ :: _, _, _ => by simp [compareRows]
  | _ :: _, [], _, h1, _ => by simp [compareRows] at h1
  | _ :: _, _ :: _, [], _, h2 => by simp [compareRows] at h2
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [compareRows] at h1 h2 ⊢
    cases hab : Value.compare a b <;> cases hbc : Value.compare b c
    · rw [valueCompare_lt_of_lt_le hab (by simp [hbc])]; rfl
    · rw [valueCompare_lt_of_lt_le hab (by simp [hbc])]; rfl
    · rw [hbc] at h2; simp at h2
    · rw [valueCompare_lt_of_le_lt (by simp [hab]) hbc]; rfl
    · rw [hab] at h1; rw [hbc] at h2
      rw [valueCompare_eq_trans hab hbc]
      exact compareRows_le_trans h1 h2
    · rw [hbc] at h2; simp at h2
    · rw [hab] at h1; simp at h1
    · rw [hab] at h1; simp at h1
    · rw [hab] at h1; simp at h1

private theorem scan_before_total (sc : Scan) (a b : Row) :
    (sc.before a b || sc.before b a) = true := by
  unfold Scan.before
  cases sc.order <;> simp only [Bool.or_eq_true, bne_iff_ne, ne_eq]
  · rw [compareRows_swap (sc.sortKey a) (sc.sortKey b)]
    cases compareRows (sc.sortKey a) (sc.sortKey b) <;> simp
  · rw [compareRows_swap (sc.sortKey a) (sc.sortKey b)]
    cases compareRows (sc.sortKey a) (sc.sortKey b) <;> simp

private theorem scan_before_trans (sc : Scan) (a b c : Row) :
    sc.before a b = true → sc.before b c = true → sc.before a c = true := by
  unfold Scan.before
  cases sc.order
  · intro h1 h2
    have h1' : (compareRows (sc.sortKey a) (sc.sortKey b)).isLE := by
      cases h : compareRows (sc.sortKey a) (sc.sortKey b) <;> simp_all [Ordering.isLE]
    have h2' : (compareRows (sc.sortKey b) (sc.sortKey c)).isLE := by
      cases h : compareRows (sc.sortKey b) (sc.sortKey c) <;> simp_all [Ordering.isLE]
    have h3 := compareRows_le_trans h1' h2'
    cases h : compareRows (sc.sortKey a) (sc.sortKey c) <;> simp_all [Ordering.isLE]
  · intro h1 h2
    have h1' : (compareRows (sc.sortKey b) (sc.sortKey a)).isLE := by
      rw [compareRows_swap]
      cases h : compareRows (sc.sortKey a) (sc.sortKey b) <;> simp_all [Ordering.isLE]
    have h2' : (compareRows (sc.sortKey c) (sc.sortKey b)).isLE := by
      rw [compareRows_swap]
      cases h : compareRows (sc.sortKey b) (sc.sortKey c) <;> simp_all [Ordering.isLE]
    have h3 := compareRows_le_trans h2' h1'
    rw [compareRows_swap] at h3
    cases h : compareRows (sc.sortKey a) (sc.sortKey c) <;> simp_all [Ordering.isLE]

/-! ## `Int64` arithmetic helpers for sequence numbers below `2 ^ 63` -/

private theorem int64_toInt_ofNat {n : Nat} (h : n < 2 ^ 63) :
    (Int64.ofNat n).toInt = (n : Int) := by
  rw [Int64.toInt_ofNat']
  exact Int.bmod_eq_of_le (by simp [Int64.size]) (by simp [Int64.size]; omega)

private theorem int64_toInt_sub_ofNat {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (Int64.ofNat a - Int64.ofNat b).toInt = (a : Int) - (b : Int) := by
  rw [Int64.toInt_sub, int64_toInt_ofNat ha, int64_toInt_ofNat hb]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem int64_ofNat_inj {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63)
    (h : Int64.ofNat a = Int64.ofNat b) : a = b := by
  have hi := congrArg Int64.toInt h
  rw [int64_toInt_ofNat ha, int64_toInt_ofNat hb] at hi
  omega

private theorem int_compare_iff_lt (a b : Int) : Ord.compare a b = .lt ↔ a < b := by
  simp [Ord.compare, compareOfLessAndEq]
  split <;> simp_all <;> omega

private theorem int_compare_iff_eq (a b : Int) : Ord.compare a b = .eq ↔ a = b := by
  simp [Ord.compare, compareOfLessAndEq]
  split <;> simp_all <;> omega

private theorem int_compare_iff_gt (a b : Int) : Ord.compare a b = .gt ↔ b < a := by
  simp [Ord.compare, compareOfLessAndEq]
  split <;> simp_all <;> omega

/-! ## Gapless contiguous numbering invariant -/

/-- `rows` of `s.numberedTable` hold exactly one row for each consecutive sequence number in
`(lo, hi]` with `hi < 2 ^ 63`, and once any row has been numbered (`hi > 0`) at least the head
row remains (`lo < hi`). -/
def RangeRows (lo hi : Nat) (rows : List Row) : Prop :=
  ((lo = 0 ∧ hi = 0) ∨ lo < hi) ∧ hi < 2 ^ 63 ∧
  (∀ r ∈ rows, ∃ k : Nat, lo < k ∧ k ≤ hi ∧ s.numberedTable.keyOf r = [.int (Int64.ofNat k)]) ∧
  (∀ k : Nat, lo < k → k ≤ hi → ∃ r ∈ rows, s.numberedTable.keyOf r = [.int (Int64.ofNat k)]) ∧
  (rows.Pairwise fun x y => s.numberedTable.keyOf x ≠ s.numberedTable.keyOf y)

/-- A database's numbered table holds a gapless contiguous interval of sequence numbers `(lo, hi]`. -/
def Contiguous (db : Db) : Prop :=
  ∃ lo hi, s.RangeRows lo hi (db.rows s.numberedTable.name)

theorem staged_ne_numbered : s.stagedTable.name ≠ s.numberedTable.name := by
  intro h
  have hl := congrArg String.length h
  simp [stagedTable, numberedTable] at hl

theorem retain_pos : 1 ≤ s.retain := by
  unfold retain; omega

theorem retain_lt : s.retain < 2 ^ 63 := by
  unfold retain; omega

theorem rangeRows_empty : s.RangeRows 0 0 [] :=
  ⟨.inl ⟨rfl, rfl⟩, by decide, fun _ h => absurd h (by simp), fun _ h1 h2 => by omega,
    List.Pairwise.nil⟩

/-- The empty database for any schema has a contiguous (empty) sequenced table. -/
theorem contiguous_empty (schema : Schema) : s.Contiguous (Db.empty schema) :=
  ⟨0, 0, by
    have h : (Db.empty schema).rows s.numberedTable.name = [] := by
      simp [Db.empty, Db.rows]
      induction schema with
      | nil => rfl
      | cons t rest ih =>
        simp only [List.map_cons, List.lookup_cons]
        split
        · rfl
        · exact ih
    rw [h]
    exact s.rangeRows_empty⟩

/-- `insert` only writes to `s.stagedTable`, so it preserves `Contiguous`. -/
theorem wp_insert_contiguous {ids : Nat} (c : Handler.Ctx ids) (a : α) {db : Db}
    (h : s.Contiguous db) :
    (s.insert c a).wp (fun _ db' => s.Contiguous db') db :=
  Txn.wp_mono (s.wp_insert_other_table c a s.staged_ne_numbered db) fun _ db' hrows => by
    obtain ⟨lo, hi, hr⟩ := h
    exact ⟨lo, hi, hrows ▸ hr⟩

private theorem keyOf_numbered_head {r : Row} {v : Value}
    (h : s.numberedTable.keyOf r = [v]) : r.getD 0 .null = v := by
  unfold Table.keyOf numberedTable at h
  cases r with
  | nil => simp at h
  | cons x rest =>
    simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at h
    simp [h]

private theorem ofRow_seq_of_key {r : Row} {seq : Int64} {n : Numbered α}
    (hk : s.numberedTable.keyOf r = [.int seq]) (ho : s.numbered.ofRow r = some n) :
    n.seq = seq := by
  unfold Table.keyOf numberedTable at hk
  cases r with
  | nil => simp at hk
  | cons x rest =>
    simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at hk
    subst hk
    simp only [numbered, ofNumbered, Option.map_eq_some_iff] at ho
    obtain ⟨a, _, hne⟩ := ho
    rw [← hne]

private theorem rangeRows_zero_nil {rows : List Row} (h : s.RangeRows 0 0 rows) : rows = [] := by
  cases rows with
  | nil => rfl
  | cons r rest =>
    obtain ⟨k, h1, h2, _⟩ := h.2.2.1 r List.mem_cons_self
    omega

private theorem rangeRows_insert {lo hi : Nat} {db db' : Db} {a : α}
    (hr : s.RangeRows lo hi (db.rows s.numberedTable.name)) (hroom : hi + 1 < 2 ^ 63)
    (happ : (Op.insert s.numberedTable (s.numbered.toRow { seq := Int64.ofNat (hi + 1), row := a })).apply db
      = .ok (true, db')) :
    s.RangeRows lo (hi + 1) (db'.rows s.numberedTable.name) := by
  obtain ⟨hlohi, hlt, hmem, hcov, hpw⟩ := hr
  have hrows_eq := Op.rows_apply _ happ
  have htrue : ((Op.insert s.numberedTable (s.numbered.toRow { seq := Int64.ofNat (hi + 1), row := a })).onRows
      (db.rows s.numberedTable.name)).1 = true := by
    unfold Op.apply at happ
    split at happ
    · exact (Prod.mk.inj (Except.ok.inj happ)).1
    · cases happ
  have hkey_new : s.numberedTable.keyOf (s.numbered.toRow { seq := Int64.ofNat (hi + 1), row := a })
      = [.int (Int64.ofNat (hi + 1))] := rfl
  have hperm : (db'.rows s.numberedTable.name).Perm
      (s.numbered.toRow { seq := Int64.ofNat (hi + 1), row := a } :: db.rows s.numberedTable.name) := by
    rw [hrows_eq]
    simp only [Op.writes, Op.table, and_self, ↓reduceIte]
    have hins := Op.insert_onRows s.numberedTable
      (s.numbered.toRow { seq := Int64.ofNat (hi + 1), row := a }) (db.rows s.numberedTable.name) htrue
    rw [hins.1]
    exact s.numberedTable.insertSorted_perm _ _
  have hfresh : ∀ x ∈ db.rows s.numberedTable.name,
      s.numberedTable.keyOf (s.numbered.toRow { seq := Int64.ofNat (hi + 1), row := a })
        ≠ s.numberedTable.keyOf x := by
    intro x hx heq
    obtain ⟨k, _, hkle, hxk⟩ := hmem x hx
    rw [hkey_new, hxk] at heq
    simp only [List.cons.injEq, Value.int.injEq, and_true] at heq
    have := int64_ofNat_inj hroom (by omega) heq
    omega
  refine ⟨.inr (by omega), hroom, ?_, ?_, ?_⟩
  · intro r hr'
    rcases List.mem_cons.mp (hperm.mem_iff.mp hr') with rfl | hold
    · exact ⟨hi + 1, by omega, Nat.le_refl _, hkey_new⟩
    · obtain ⟨k, h1, h2, hk⟩ := hmem r hold
      exact ⟨k, h1, by omega, hk⟩
  · intro k hk1 hk2
    by_cases htop : k = hi + 1
    · subst htop
      exact ⟨s.numbered.toRow { seq := Int64.ofNat (hi + 1), row := a },
        hperm.mem_iff.mpr List.mem_cons_self, hkey_new⟩
    · obtain ⟨r, hr_in, hkr⟩ := hcov k hk1 (by omega)
      exact ⟨r, hperm.mem_iff.mpr (List.mem_cons_of_mem _ hr_in), hkr⟩
  · exact (List.Pairwise.cons hfresh hpw).perm hperm.symm (fun h => h.symm)

private theorem rangeRows_delete_min {lo hi : Nat} {db db' : Db}
    (hr : s.RangeRows lo hi (db.rows s.numberedTable.name)) (hlt_lo : lo + 1 < hi)
    (happ : (Op.delete s.numberedTable [.int (Int64.ofNat (lo + 1))]).apply db = .ok (true, db')) :
    s.RangeRows (lo + 1) hi (db'.rows s.numberedTable.name) := by
  obtain ⟨_, hlt, hmem, hcov, hpw⟩ := hr
  have hrows : db'.rows s.numberedTable.name =
      (db.rows s.numberedTable.name).filter (!s.numberedTable.hasKey [.int (Int64.ofNat (lo + 1))] ·) := by
    rw [Op.rows_apply _ happ]
    simp only [Op.writes, Op.table, and_self, ↓reduceIte, Op.delete_rows]
  rw [hrows]
  refine ⟨.inr hlt_lo, hlt, ?_, ?_, hpw.filter _⟩
  · intro r hr'
    obtain ⟨hr_in, hne⟩ := List.mem_filter.mp hr'
    obtain ⟨k, h1, h2, hk⟩ := hmem r hr_in
    refine ⟨k, ?_, h2, hk⟩
    by_cases hgt : lo + 1 < k
    · exact hgt
    · have hkeq : k = lo + 1 := by omega
      subst hkeq
      simp [Table.hasKey, hk] at hne
  · intro k hk1 hk2
    obtain ⟨r, hr_in, hkr⟩ := hcov k (by omega) hk2
    refine ⟨r, List.mem_filter.mpr ⟨hr_in, ?_⟩, hkr⟩
    simp only [Bool.not_eq_true', Table.hasKey, beq_eq_false_iff_ne, ne_eq, hkr]
    intro heq
    simp only [List.cons.injEq, Value.int.injEq, and_true] at heq
    have := int64_ofNat_inj (by omega) (by omega) heq
    omega

private def headSeq (ns : List (Numbered α)) : Int64 :=
  match ns with | n :: _ => n.seq | [] => 0

private theorem rangeRows_lastScan {lo hi : Nat} {rows : List Row} {ns : List (Numbered α)}
    (hr : s.RangeRows lo hi rows)
    (hdec : (s.lastScan.run rows).map s.numbered.ofRow = ns.map some) :
    headSeq ns = Int64.ofNat hi := by
  obtain ⟨hlohi, hlt, hmem, hcov, hpw_key⟩ := hr
  rcases hlohi with ⟨rfl, rfl⟩ | hlohi
  · have hnil := s.rangeRows_zero_nil ⟨.inl ⟨rfl, rfl⟩, hlt, hmem, hcov, hpw_key⟩
    have hrun : s.lastScan.run [] = [] := by simp [Scan.run, lastScan]
    rw [hnil, hrun] at hdec
    cases ns with
    | nil => rfl
    | cons _ _ => simp at hdec
  · have hfilt : rows.filter s.lastScan.matches = rows :=
      List.filter_eq_self.mpr fun _ _ => by
        simp [lastScan, Scan.matches, Scan.conds, Scan.columns, numberedTable]
    have hrun_eq : s.lastScan.run rows = (rows.mergeSort s.lastScan.before).take 1 := by
      unfold Scan.run
      rw [hfilt]
      rfl
    have hperm := List.mergeSort_perm rows s.lastScan.before
    have hpw := List.pairwise_mergeSort (scan_before_trans s.lastScan) (scan_before_total s.lastScan) rows
    obtain ⟨rhi, hrhi_in, hrhi_key⟩ := hcov hi hlohi (Nat.le_refl _)
    cases hms : rows.mergeSort s.lastScan.before with
    | nil =>
      rw [hms] at hperm
      have := hperm.mem_iff.mpr hrhi_in
      cases this
    | cons top tail =>
      rw [hms] at hrun_eq hperm hpw
      simp only [List.take_succ_cons, List.take_zero] at hrun_eq
      rw [hrun_eq] at hdec
      cases ns with
      | nil => simp at hdec
      | cons n rest =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq] at hdec
        have htop_in : top ∈ rows := hperm.mem_iff.mp List.mem_cons_self
        obtain ⟨ktop, _, hktop_le, htop_key⟩ := hmem top htop_in
        have hrhi_ms : rhi ∈ top :: tail := hperm.mem_iff.mpr hrhi_in
        have htop_eq : ktop = hi := by
          rcases List.mem_cons.mp hrhi_ms with rfl | htail
          · rw [htop_key] at hrhi_key
            simp only [List.cons.injEq, Value.int.injEq, and_true] at hrhi_key
            exact int64_ofNat_inj (by omega) hlt hrhi_key
          · have hbef := (List.pairwise_cons.mp hpw).1 rhi htail
            have hsk_top : s.lastScan.sortKey top = [.int (Int64.ofNat ktop), .int (Int64.ofNat ktop)] := by
              change [top.getD 0 .null] ++ s.numberedTable.keyOf top = _
              rw [keyOf_numbered_head s htop_key, htop_key]; rfl
            have hsk_hi : s.lastScan.sortKey rhi = [.int (Int64.ofNat hi), .int (Int64.ofNat hi)] := by
              change [rhi.getD 0 .null] ++ s.numberedTable.keyOf rhi = _
              rw [keyOf_numbered_head s hrhi_key, hrhi_key]; rfl
            have hcmp : compareRows (s.lastScan.sortKey top) (s.lastScan.sortKey rhi) =
                (Ord.compare (ktop : Int) (hi : Int)).then (Ord.compare (ktop : Int) (hi : Int)) := by
              rw [hsk_top, hsk_hi]
              simp [compareRows, Value.compare, int64_toInt_ofNat (by omega : ktop < 2 ^ 63),
                int64_toInt_ofNat hlt]
            have hne_lt : compareRows (s.lastScan.sortKey top) (s.lastScan.sortKey rhi) ≠ .lt := by
              simpa [Scan.before, lastScan] using hbef
            rw [hcmp] at hne_lt
            cases hc : Ord.compare (ktop : Int) (hi : Int) with
            | lt => rw [hc] at hne_lt; exact absurd rfl hne_lt
            | eq =>
              have := (int_compare_iff_eq _ _).mp hc
              omega
            | gt =>
              have := (int_compare_iff_gt _ _).mp hc
              omega
        subst htop_eq
        exact ofRow_seq_of_key s htop_key hdec.1

private theorem strictly_increasing_range {lo m : Nat} :
    ∀ (ks : List Nat),
      (∀ k ∈ ks, lo < k ∧ k ≤ m) →
      (∀ k, lo < k → k ≤ m → k ∈ ks) →
      ks.Pairwise (· < ·) →
      ks = (List.range (m - lo)).map (lo + 1 + ·) := by
  intro ks hbound hcov hpw
  induction ks generalizing lo with
  | nil =>
    have hle : m ≤ lo := by
      by_cases h : m ≤ lo
      · exact h
      · exfalso
        have := hcov (lo + 1) (by omega) (by omega)
        cases this
    simp [Nat.sub_eq_zero_of_le hle]
  | cons x rest ih =>
    obtain ⟨hx1, hx2⟩ := hbound x List.mem_cons_self
    obtain ⟨hhead, hpw_rest⟩ := List.pairwise_cons.mp hpw
    have hx_eq : x = lo + 1 := by
      by_cases h : x = lo + 1
      · exact h
      · exfalso
        have hmem := hcov (lo + 1) (by omega) (by omega)
        rcases List.mem_cons.mp hmem with h1 | h2
        · omega
        · have := hhead (lo + 1) h2; omega
    subst hx_eq
    have hbound' : ∀ k ∈ rest, lo + 1 < k ∧ k ≤ m := fun k hk =>
      ⟨hhead k hk, (hbound k (List.mem_cons_of_mem _ hk)).2⟩
    have hcov' : ∀ k, lo + 1 < k → k ≤ m → k ∈ rest := fun k hk1 hk2 => by
      rcases List.mem_cons.mp (hcov k (by omega) hk2) with rfl | hr
      · omega
      · exact hr
    have hrest := ih hbound' hcov' hpw_rest
    rw [hrest]
    have hsub : m - lo = (m - (lo + 1)) + 1 := by omega
    rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_def]
    omega

private def pruneScan (hi limit : Nat) : Scan :=
  { table := s.numberedTable
    upper := some { value := .int (Int64.ofNat hi - Int64.ofNat s.retain) }
    limit := batch limit }

private theorem rangeRows_pruneScan {lo hi limit : Nat} {rows : List Row} {old : List (Numbered α)}
    (hr : s.RangeRows lo hi rows)
    (hdec : ((s.pruneScan hi limit).run rows).map s.numbered.ofRow = old.map some) :
    old = [] ∨
      (lo + old.length < hi ∧
        ∀ i (hi' : i < old.length), old[i].seq = Int64.ofNat (lo + 1 + i)) := by
  obtain ⟨hlohi, hlt, hmem, hcov, hpw_key⟩ := hr
  let sc : Scan := s.pruneScan hi limit
  change (sc.run rows).map s.numbered.ofRow = old.map some at hdec
  have hcut : (Int64.ofNat hi - Int64.ofNat s.retain).toInt = (hi : Int) - (s.retain : Int) :=
    int64_toInt_sub_ofNat hlt s.retain_lt
  have hmatches : ∀ r ∈ rows, ∀ k, k < 2 ^ 63 → s.numberedTable.keyOf r = [.int (Int64.ofNat k)] →
      (sc.matches r = true ↔ (k : Int) ≤ (hi : Int) - (s.retain : Int)) := by
    intro r _ k hk hkr
    have hconds : sc.conds = [(0, .le (.int (Int64.ofNat hi - Int64.ofNat s.retain)))] := by
      simp [sc, pruneScan, Scan.conds, Scan.columns, numberedTable]
    simp only [Scan.matches, hconds, List.all_cons, List.all_nil, Bool.and_true, Cond.holds,
      keyOf_numbered_head s hkr, Value.compare, int64_toInt_ofNat hk, hcut]
    cases hc : Ord.compare (k : Int) ((hi : Int) - (s.retain : Int)) with
    | lt =>
      have := (int_compare_iff_lt _ _).mp hc
      simp; omega
    | eq =>
      have := (int_compare_iff_eq _ _).mp hc
      simp; omega
    | gt =>
      have := (int_compare_iff_gt _ _).mp hc
      simp; omega
  by_cases hle_cut : (hi : Int) - (s.retain : Int) ≤ (lo : Int)
  · left
    have hfilt_nil : rows.filter sc.matches = [] := by
      rw [List.filter_eq_nil_iff]
      intro r hr_in
      obtain ⟨k, hk1, hk2, hkr⟩ := hmem r hr_in
      intro hm
      have := (hmatches r hr_in k (by omega) hkr).mp hm
      omega
    have hrun_nil : sc.run rows = [] := by simp [Scan.run, hfilt_nil]
    rw [hrun_nil] at hdec
    cases old with
    | nil => rfl
    | cons _ _ => simp at hdec
  · right
    let m : Nat := ((hi : Int) - (s.retain : Int)).toNat
    have hm_int : (m : Int) = (hi : Int) - (s.retain : Int) := by
      have : 0 ≤ (hi : Int) - (s.retain : Int) := by omega
      exact Int.toNat_of_nonneg this
    have hlo_lt_m : lo < m := by omega
    have hm_lt_hi : m < hi := by have := s.retain_pos; omega
    let filt := rows.filter sc.matches
    let sorted := filt.mergeSort sc.before
    have hperm : sorted.Perm filt := List.mergeSort_perm filt sc.before
    have hpw_sort : sorted.Pairwise (fun a b => sc.before a b = true) :=
      List.pairwise_mergeSort (scan_before_trans sc) (scan_before_total sc) filt
    have hpw_uniq : sorted.Pairwise (fun a b => s.numberedTable.keyOf a ≠ s.numberedTable.keyOf b) :=
      (hpw_key.filter sc.matches).perm hperm.symm (fun h => h.symm)
    let keyNat (r : Row) : Nat := match r.getD 0 .null with
      | .int i => i.toInt.toNat
      | _ => 0
    have hkeyNat : ∀ r ∈ rows, ∀ k, k < 2 ^ 63 → s.numberedTable.keyOf r = [.int (Int64.ofNat k)] →
        keyNat r = k := by
      intro r _ k hk hkr
      change (match r.getD 0 .null with | .int i => i.toInt.toNat | _ => 0) = k
      rw [keyOf_numbered_head s hkr]
      dsimp only
      rw [int64_toInt_ofNat hk]
      simp
    have hsorted_in_rows : ∀ r ∈ sorted, r ∈ rows := fun r hr' =>
      (List.mem_filter.mp (hperm.mem_iff.mp hr')).1
    have hks_bound : ∀ k ∈ sorted.map keyNat, lo < k ∧ k ≤ m := by
      intro k hk
      obtain ⟨r, hr_s, rfl⟩ := List.mem_map.mp hk
      obtain ⟨hr_in, hrm⟩ := List.mem_filter.mp (hperm.mem_iff.mp hr_s)
      obtain ⟨k', hk1, hk2, hkr⟩ := hmem r hr_in
      have hle := (hmatches r hr_in k' (by omega) hkr).mp hrm
      rw [hkeyNat r hr_in k' (by omega) hkr]
      omega
    have hks_cov : ∀ k, lo < k → k ≤ m → k ∈ sorted.map keyNat := by
      intro k hk1 hk2
      obtain ⟨r, hr_in, hkr⟩ := hcov k hk1 (by omega)
      have hrm : sc.matches r = true := (hmatches r hr_in k (by omega) hkr).mpr (by omega)
      have hr_s : r ∈ sorted := hperm.mem_iff.mpr (List.mem_filter.mpr ⟨hr_in, hrm⟩)
      exact List.mem_map.mpr ⟨r, hr_s, hkeyNat r hr_in k (by omega) hkr⟩
    have hks_pw : (sorted.map keyNat).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      have hboth := List.Pairwise.and hpw_sort hpw_uniq
      have hmem_pw : ∀ l : List Row, (∀ r ∈ l, r ∈ rows) →
          l.Pairwise (fun a b => sc.before a b = true ∧ s.numberedTable.keyOf a ≠ s.numberedTable.keyOf b) →
          l.Pairwise (fun a b => keyNat a < keyNat b) := by
        intro l hl hpl
        induction hpl with
        | nil => exact .nil
        | @cons a rest ha _ ih =>
          refine List.pairwise_cons.mpr ⟨fun b hb => ?_, ih fun r hr' => hl r (List.mem_cons_of_mem _ hr')⟩
          have ⟨hbef, hne⟩ := ha b hb
          have ha_in := hl a List.mem_cons_self
          have hb_in := hl b (List.mem_cons_of_mem _ hb)
          obtain ⟨ka, _, hka_le, hka⟩ := hmem a ha_in
          obtain ⟨kb, _, hkb_le, hkb⟩ := hmem b hb_in
          rw [hkeyNat a ha_in ka (by omega) hka, hkeyNat b hb_in kb (by omega) hkb]
          have hne_k : ka ≠ kb := by
            intro heq; subst heq; exact hne (hka.trans hkb.symm)
          have hsk_a : sc.sortKey a = [.int (Int64.ofNat ka), .int (Int64.ofNat ka)] := by
            change [a.getD 0 .null] ++ s.numberedTable.keyOf a = _
            rw [keyOf_numbered_head s hka, hka]; rfl
          have hsk_b : sc.sortKey b = [.int (Int64.ofNat kb), .int (Int64.ofNat kb)] := by
            change [b.getD 0 .null] ++ s.numberedTable.keyOf b = _
            rw [keyOf_numbered_head s hkb, hkb]; rfl
          have hne_gt : compareRows (sc.sortKey a) (sc.sortKey b) ≠ .gt := by
            simpa [Scan.before, sc, pruneScan] using hbef
          have hcmp : compareRows (sc.sortKey a) (sc.sortKey b) =
              (Ord.compare (ka : Int) (kb : Int)).then (Ord.compare (ka : Int) (kb : Int)) := by
            rw [hsk_a, hsk_b]
            simp [compareRows, Value.compare, int64_toInt_ofNat (by omega : ka < 2 ^ 63),
              int64_toInt_ofNat (by omega : kb < 2 ^ 63)]
          rw [hcmp] at hne_gt
          cases hc : Ord.compare (ka : Int) (kb : Int) with
          | lt =>
            have := (int_compare_iff_lt _ _).mp hc
            omega
          | eq =>
            have := (int_compare_iff_eq _ _).mp hc
            omega
          | gt => rw [hc] at hne_gt; exact absurd rfl hne_gt
      exact hmem_pw sorted hsorted_in_rows hboth
    have hks_eq : sorted.map keyNat = (List.range (m - lo)).map (lo + 1 + ·) :=
      strictly_increasing_range (sorted.map keyNat) hks_bound hks_cov hks_pw
    have hlen_old : old.length = (sc.run rows).length := by
      have := congrArg List.length hdec
      simp at this
      exact this.symm
    have hrun_eq : sc.run rows = sorted.take (batch limit) := rfl
    have hlen_sorted : sorted.length = m - lo := by
      have := congrArg List.length hks_eq
      simp at this
      exact this
    have hlen_le : old.length ≤ m - lo := by
      rw [hlen_old, hrun_eq, List.length_take, hlen_sorted]
      exact Nat.min_le_right _ _
    refine ⟨by omega, fun i hi' => ?_⟩
    have hi_run : i < (sc.run rows).length := by omega
    have hi_sorted : i < sorted.length := by
      rw [hrun_eq, List.length_take] at hi_run; omega
    have hget_dec : s.numbered.ofRow (sc.run rows)[i] = some old[i] := by
      have h := congrArg (fun l => l[i]?) hdec
      simp [hi_run, hi'] at h
      exact h
    have hget_run : (sc.run rows)[i] = sorted[i] := by
      simp [hrun_eq, List.getElem_take]
    rw [hget_run] at hget_dec
    have hr_in : sorted[i] ∈ rows := hsorted_in_rows _ (List.getElem_mem hi_sorted)
    obtain ⟨k, _, hk_le, hkr⟩ := hmem sorted[i] hr_in
    have hki : keyNat sorted[i] = lo + 1 + i := by
      have h := congrArg (fun l => l[i]?) hks_eq
      have hi_range : i < m - lo := by omega
      simp [hi_sorted, hi_range] at h
      exact h
    rw [hkeyNat sorted[i] hr_in k (by omega) hkr] at hki
    subst hki
    exact ofRow_seq_of_key s hkr hget_dec

private theorem wp_insert_loop {lo hi : Nat} :
    ∀ (xs : List ((Int64 × α) × Nat)) (cur : Nat) (db : Db),
      (∀ i (hi' : i < xs.length), xs[i].2 = cur + i) →
      hi + cur + xs.length < 2 ^ 63 →
      s.RangeRows lo (hi + cur) (db.rows s.numberedTable.name) →
      (forIn xs PUnit.unit fun p (_ : PUnit) =>
        (s.staged.delete (.int p.1.1 :: s.base.table.keyOf (s.base.toRow p.1.2))).bind fun ok =>
          if ok = true then
            (s.numbered.insert { seq := Int64.ofNat hi + 1 + Int64.ofNat p.2, row := p.1.2 }).bind
              fun ok₂ =>
                if ok₂ = true then Txn.pure (ForInStep.yield PUnit.unit)
                else (Txn.abort (α := PUnit) "the number is taken").bind fun _ =>
                  Txn.pure (ForInStep.yield PUnit.unit)
          else
            (Txn.abort (α := PUnit) "the staged row is gone").bind fun _ =>
              (s.numbered.insert { seq := Int64.ofNat hi + 1 + Int64.ofNat p.2, row := p.1.2 }).bind
                fun ok₂ =>
                  if ok₂ = true then Txn.pure (ForInStep.yield PUnit.unit)
                  else (Txn.abort (α := PUnit) "the number is taken").bind fun _ =>
                    Txn.pure (ForInStep.yield PUnit.unit)).wp
        (fun _ db' => s.RangeRows lo (hi + cur + xs.length) (db'.rows s.numberedTable.name)) db
  | [], cur, db, _, _, hr => by
    simpa [forIn, List.forIn', Txn.wp_pure] using hr
  | ((order, a), k) :: rest, cur, db, hidx, hroom, hr => by
    have hk : k = cur := by simpa using hidx 0 (Nat.zero_lt_succ _)
    have hidx' : ∀ i (hi' : i < rest.length), rest[i].2 = (cur + 1) + i := fun i hi' => by
      have := hidx (i + 1) (Nat.succ_lt_succ hi')
      simp only [List.getElem_cons_succ] at this
      omega
    simp only [forIn, List.forIn'_cons, Txn.bind_eq, Txn.pure_eq, Txn.wp_bind,
      TableOf.wp_delete, TableOf.wp_insert, Txn.wp_ite, Txn.wp_abort, Txn.wp_pure]
    intro ok db₁ hdel
    cases ok with
    | false => trivial
    | true =>
      have hrows₁ : db₁.rows s.numberedTable.name = db.rows s.numberedTable.name :=
        Op.rows_other (Op.delete s.stagedTable _) (fun _ => s.staged_ne_numbered) hdel
      have hr₁ : s.RangeRows lo (hi + cur) (db₁.rows s.numberedTable.name) := hrows₁ ▸ hr
      intro ok₂ db₂ hins
      cases ok₂ with
      | false => trivial
      | true =>
        have hseq_eq : Int64.ofNat hi + 1 + Int64.ofNat k = Int64.ofNat (hi + cur + 1) := by
          rw [hk]
          change Int64.ofNat hi + Int64.ofNat 1 + Int64.ofNat cur = Int64.ofNat (hi + cur + 1)
          rw [← Int64.ofNat_add, ← Int64.ofNat_add]
          congr 1; omega
        rw [hseq_eq] at hins
        have hlen_c : (((order, a), k) :: rest).length = rest.length + 1 := rfl
        have hroom_step : hi + cur + 1 < 2 ^ 63 := by omega
        have hr₂ : s.RangeRows lo (hi + (cur + 1)) (db₂.rows s.numberedTable.name) := by
          have := s.rangeRows_insert hr₁ hroom_step hins
          rwa [show hi + cur + 1 = hi + (cur + 1) by omega] at this
        have hroom_rest : hi + (cur + 1) + rest.length < 2 ^ 63 := by omega
        have hrest := wp_insert_loop rest (cur + 1) db₂ hidx' hroom_rest hr₂
        exact Txn.wp_mono hrest fun _ db' hr' => by
          simpa [show hi + (cur + 1) + rest.length = hi + cur + (rest.length + 1) by omega] using hr'

private theorem wp_delete_loop {hi : Nat} :
    ∀ (old : List (Numbered α)) (lo : Nat) (db : Db),
      lo + old.length < hi →
      (∀ i (hi' : i < old.length), old[i].seq = Int64.ofNat (lo + 1 + i)) →
      s.RangeRows lo hi (db.rows s.numberedTable.name) →
      (forIn old PUnit.unit fun (n : Numbered α) (_ : PUnit) =>
        (s.numbered.delete [.int n.seq]).bind fun ok =>
          if ok = true then Txn.pure (ForInStep.yield PUnit.unit)
          else (Txn.abort (α := PUnit) "the pruned row is gone").bind fun _ =>
            Txn.pure (ForInStep.yield PUnit.unit)).wp
        (fun _ db' => s.RangeRows (lo + old.length) hi (db'.rows s.numberedTable.name)) db
  | [], lo, db, _, _, hr => by
    simpa [forIn, List.forIn', Txn.wp_pure] using hr
  | n :: rest, lo, db, hlt_hi, hseqs, hr => by
    have hn : n.seq = Int64.ofNat (lo + 1) := by simpa using hseqs 0 (Nat.zero_lt_succ _)
    have hseqs' : ∀ i (hi' : i < rest.length), rest[i].seq = Int64.ofNat ((lo + 1) + 1 + i) :=
      fun i hi' => by
        have := hseqs (i + 1) (Nat.succ_lt_succ hi')
        simp only [List.getElem_cons_succ] at this
        simpa [show lo + 1 + (i + 1) = lo + 1 + 1 + i by omega] using this
    simp only [forIn, List.forIn'_cons, Txn.bind_eq, Txn.pure_eq, Txn.wp_bind,
      TableOf.wp_delete, Txn.wp_ite, Txn.wp_abort, Txn.wp_pure]
    intro ok db₁ hdel
    cases ok with
    | false => trivial
    | true =>
      rw [hn] at hdel
      have hr₁ : s.RangeRows (lo + 1) hi (db₁.rows s.numberedTable.name) :=
        s.rangeRows_delete_min hr (by simp at hlt_hi; omega) hdel
      have hrest := wp_delete_loop rest (lo + 1) db₁ (by simp at hlt_hi; omega) hseqs' hr₁
      exact Txn.wp_mono hrest fun _ db' hr' => by
        simpa [show lo + 1 + rest.length = lo + (rest.length + 1) by omega] using hr'

/-- **`sequence` preserves gapless consecutive numbering and advances the head by exactly the
number of staged rows numbered.** -/
theorem wp_sequence_contiguous (limit : Nat) {db : Db} {lo hi : Nat}
    (h : s.RangeRows lo hi (db.rows s.numberedTable.name))
    (hroom : hi + batch limit < 2 ^ 63) :
    (s.sequence limit).wp
      (fun n db' => ∃ lo', s.RangeRows lo' (hi + n) (db'.rows s.numberedTable.name)) db := by
  unfold sequence
  simp only [Txn.bind_eq, Txn.pure_eq, Txn.wp_bind, TableOf.wp_scan]
  intro _ staged hstaged
  intro _ lastRows hlast
  have hlast_eq : headSeq lastRows = Int64.ofNat hi := s.rangeRows_lastScan h hlast
  have hstaged_len : staged.length ≤ batch limit := by
    have h1 := congrArg List.length hstaged
    simp only [List.length_map] at h1
    rw [← h1]
    exact List.length_take_le _ _
  have hzip_idx : ∀ i (hi' : i < staged.zipIdx.length), staged.zipIdx[i].2 = 0 + i := by
    intro i hi'
    simp [List.getElem_zipIdx]
  have hfinish : (forIn staged.zipIdx PUnit.unit fun p (_ : PUnit) =>
      (s.staged.delete (.int p.1.1 :: s.base.table.keyOf (s.base.toRow p.1.2))).bind fun ok =>
        if ok = true then
          (s.numbered.insert { seq := Int64.ofNat hi + 1 + Int64.ofNat p.2, row := p.1.2 }).bind
            fun ok₂ =>
              if ok₂ = true then Txn.pure (ForInStep.yield PUnit.unit)
              else (Txn.abort (α := PUnit) "the number is taken").bind fun _ =>
                Txn.pure (ForInStep.yield PUnit.unit)
        else
          (Txn.abort (α := PUnit) "the staged row is gone").bind fun _ =>
            (s.numbered.insert { seq := Int64.ofNat hi + 1 + Int64.ofNat p.2, row := p.1.2 }).bind
              fun ok₂ =>
                if ok₂ = true then Txn.pure (ForInStep.yield PUnit.unit)
                else (Txn.abort (α := PUnit) "the number is taken").bind fun _ =>
                  Txn.pure (ForInStep.yield PUnit.unit)).wp
      (fun _ db' =>
        ((Op.scan (s.pruneScan (hi + staged.length) limit)).valid = true ∧
          db'.holds s.numberedTable.name = true →
          ∀ (old : List (Numbered α)),
            ((s.pruneScan (hi + staged.length) limit).run (db'.rows s.numberedTable.name)).map
              s.numbered.ofRow = old.map some →
            (forIn old PUnit.unit fun (n : Numbered α) (_ : PUnit) =>
              (s.numbered.delete [.int n.seq]).bind fun ok =>
                if ok = true then Txn.pure (ForInStep.yield PUnit.unit)
                else (Txn.abort (α := PUnit) "the pruned row is gone").bind fun _ =>
                  Txn.pure (ForInStep.yield PUnit.unit)).wp
              (fun _ db'' => ∃ lo', s.RangeRows lo' (hi + staged.length) (db''.rows s.numberedTable.name))
              db')) db := by
    have hloop₁ := wp_insert_loop s (lo := lo) (hi := hi) staged.zipIdx 0 db hzip_idx
      (by simp only [List.length_zipIdx]; omega) (by simpa using h)
    refine Txn.wp_mono hloop₁ fun _ db₁ hr₁ => ?_
    have hr₁' : s.RangeRows lo (hi + staged.length) (db₁.rows s.numberedTable.name) := by
      simpa [List.length_zipIdx] using hr₁
    intro _ old hold
    rcases s.rangeRows_pruneScan hr₁' hold with rfl | ⟨hlt_hi, hseqs⟩
    · simpa [forIn, List.forIn', Txn.wp_pure] using ⟨lo, hr₁'⟩
    · have hloop₂ := wp_delete_loop s (hi := hi + staged.length) old lo db₁ hlt_hi hseqs hr₁'
      exact Txn.wp_mono hloop₂ fun _ db₂ hr₂ => ⟨lo + old.length, hr₂⟩
  have hhead : Int64.ofNat hi + Int64.ofNat staged.length = Int64.ofNat (hi + staged.length) :=
    (Int64.ofNat_add hi staged.length).symm
  cases lastRows with
  | nil =>
    simp only [headSeq] at hlast_eq
    simp only [Txn.wp_pure]
    rw [hlast_eq, hhead]
    exact hfinish
  | cons n rest =>
    simp only [headSeq] at hlast_eq
    simp only [Txn.wp_pure]
    rw [hlast_eq, hhead]
    exact hfinish

end Lanes.Db.Sequenced
