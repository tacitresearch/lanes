/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.DbMCore

/-! Each `TableRef` operation's SQL, run by `Sql.Op.exec`, agrees with its `TableMap` semantics. -/

@[expose] public section

namespace Lanes.Db

open Sql hiding Column

/-! ## SQL-lowering soundness (`TableRef.*_sql_sound`) and whole-program `DbM.runViaSql_eq_run` -/

/-! ### Total preorder, antisymmetry, and permutation-invariance helpers -/

private theorem valueCompare_swap (a b : Value) :
    Value.compare b a = (Value.compare a b).swap := by
  cases a <;> cases b <;> simp only [Value.compare, Value.rank] <;>
    first | exact Std.OrientedOrd.eq_swap | decide

private theorem valueCompare_eq_iff (a b : Value) : Value.compare a b = .eq ↔ a = b := by
  cases a with
  | null => cases b <;> simp [Value.compare, Value.rank]
  | int x =>
    cases b with
    | int y =>
      simp only [Value.compare, Value.int.injEq]
      constructor
      · intro h; exact Int64.toInt_inj.mp (Std.LawfulEqOrd.eq_of_compare h)
      · rintro rfl; exact Std.ReflOrd.compare_self
    | null | bytes _ | text _ | bool _ => simp [Value.compare, Value.rank]
  | bytes x =>
    cases b with
    | bytes y =>
      simp only [Value.compare, Value.bytes.injEq]
      constructor
      · exact Std.LawfulEqOrd.eq_of_compare
      · rintro rfl; exact Std.ReflOrd.compare_self
    | null | int _ | text _ | bool _ => simp [Value.compare, Value.rank]
  | text x =>
    cases b with
    | text y =>
      simp only [Value.compare, Value.text.injEq]
      constructor
      · exact Std.LawfulEqOrd.eq_of_compare
      · rintro rfl; exact Std.ReflOrd.compare_self
    | null | int _ | bytes _ | bool _ => simp [Value.compare, Value.rank]
  | bool x =>
    cases b with
    | bool y => cases x <;> cases y <;> decide
    | null | int _ | bytes _ | text _ => simp [Value.compare, Value.rank]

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
  rw [valueCompare_eq_iff] at h1 h2 ⊢
  exact h1.trans h2

private theorem valueCompare_lt_of_lt_le {a b c : Value} :
    Value.compare a b = .lt → (Value.compare b c).isLE → Value.compare a c = .lt := by
  intro h1 h2
  have hle : (Value.compare a c).isLE := valueCompare_trans (by simp [h1]) h2
  cases h : Value.compare a c with
  | lt => rfl
  | gt => simp [h] at hle
  | eq =>
    have hac : a = c := (valueCompare_eq_iff a c).mp h
    subst hac
    rw [valueCompare_swap, h1] at h2
    simp at h2

private theorem valueCompare_lt_of_le_lt {a b c : Value} :
    (Value.compare a b).isLE → Value.compare b c = .lt → Value.compare a c = .lt := by
  intro h1 h2
  have hle : (Value.compare a c).isLE := valueCompare_trans h1 (by simp [h2])
  cases h : Value.compare a c with
  | lt => rfl
  | gt => simp [h] at hle
  | eq =>
    have hac : a = c := (valueCompare_eq_iff a c).mp h
    subst hac
    rw [valueCompare_swap, h2] at h1
    simp at h1

private theorem compareRows_swap : ∀ (a b : Row), compareRows b a = (compareRows a b).swap
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    simp only [compareRows, valueCompare_swap a b, compareRows_swap as bs, Ordering.swap_then]

private theorem compareRows_eq_iff : ∀ (a b : Row), compareRows a b = .eq ↔ a = b
  | [], [] => by simp [compareRows]
  | [], _ :: _ => by simp [compareRows]
  | _ :: _, [] => by simp [compareRows]
  | a :: as, b :: bs => by
    simp only [compareRows, Ordering.then_eq_eq, valueCompare_eq_iff, compareRows_eq_iff,
      List.cons.injEq]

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

private theorem flipOrder_eq_swap (o : Ordering) : flipOrder o = o.swap := by
  cases o <;> rfl

private theorem compareSpecs_swap (specs : List OrderSpec) (a b : Row) :
    compareSpecs specs b a = (compareSpecs specs a b).swap := by
  induction specs with
  | nil => rfl
  | cons sp rest ih =>
    rw [compareSpecs, compareSpecs, valueCompare_swap, ih]
    cases sp.order
    · simp only [Ordering.swap_then]
    · simp only [flipOrder_eq_swap, Ordering.swap_then, Ordering.swap_swap]

private theorem compareSpecs_le_trans (specs : List OrderSpec) {a b c : Row} :
    (compareSpecs specs a b).isLE → (compareSpecs specs b c).isLE →
    (compareSpecs specs a c).isLE := by
  induction specs with
  | nil => intro _ _; rfl
  | cons sp rest ih =>
    intro h1 h2
    simp only [compareSpecs] at h1 h2 ⊢
    cases ho : sp.order <;> simp only [ho] at h1 h2 ⊢
    · cases hab : Value.compare (a.getD sp.column .null) (b.getD sp.column .null) <;>
        cases hbc : Value.compare (b.getD sp.column .null) (c.getD sp.column .null)
      · rw [valueCompare_lt_of_lt_le hab (by simp only [hbc, Ordering.isLE])]; rfl
      · rw [valueCompare_lt_of_lt_le hab (by simp only [hbc, Ordering.isLE])]; rfl
      · rw [hbc] at h2; simp at h2
      · rw [valueCompare_lt_of_le_lt (by simp only [hab, Ordering.isLE]) hbc]; rfl
      · rw [hab] at h1; rw [hbc] at h2
        rw [valueCompare_eq_trans hab hbc]; exact ih h1 h2
      · rw [hbc] at h2; simp at h2
      · rw [hab] at h1; simp at h1
      · rw [hab] at h1; simp at h1
      · rw [hab] at h1; simp at h1
    · cases hab : Value.compare (b.getD sp.column .null) (a.getD sp.column .null) <;>
        cases hbc : Value.compare (c.getD sp.column .null) (b.getD sp.column .null) <;>
        (have hab' : Value.compare (a.getD sp.column .null) (b.getD sp.column .null) =
            (Value.compare (b.getD sp.column .null) (a.getD sp.column .null)).swap :=
          valueCompare_swap _ _
         have hbc' : Value.compare (b.getD sp.column .null) (c.getD sp.column .null) =
            (Value.compare (c.getD sp.column .null) (b.getD sp.column .null)).swap :=
          valueCompare_swap _ _
         have hac' : Value.compare (a.getD sp.column .null) (c.getD sp.column .null) =
            (Value.compare (c.getD sp.column .null) (a.getD sp.column .null)).swap :=
          valueCompare_swap _ _)
      · have hle_ba : (Value.compare (b.getD sp.column .null) (a.getD sp.column .null)).isLE := by rw [hab]; rfl
        have hca := valueCompare_lt_of_lt_le hbc hle_ba
        rw [hac', hca]; rfl
      · have hle_cb : (Value.compare (c.getD sp.column .null) (b.getD sp.column .null)).isLE := by rw [hbc]; rfl
        have hca := valueCompare_lt_of_le_lt hle_cb hab
        rw [hac', hca]; rfl
      · rw [hbc', hbc] at h2; simp [flipOrder] at h2
      · have hle_ba : (Value.compare (b.getD sp.column .null) (a.getD sp.column .null)).isLE := by rw [hab]; rfl
        have hca := valueCompare_lt_of_lt_le hbc hle_ba
        rw [hac', hca]; rfl
      · have hca := valueCompare_eq_trans hbc hab
        rw [hab', hab] at h1; rw [hbc', hbc] at h2
        rw [hac', hca]; exact ih h1 h2
      · rw [hbc', hbc] at h2; simp [flipOrder] at h2
      · rw [hab', hab] at h1; simp [flipOrder] at h1
      · rw [hab', hab] at h1; simp [flipOrder] at h1
      · rw [hab', hab] at h1; simp [flipOrder] at h1

private theorem compareBy_swap (specs : List OrderSpec) (tbl : Table) (a b : Row) :
    Sql.Scan.compareBy specs tbl b a = (Sql.Scan.compareBy specs tbl a b).swap := by
  rw [Sql.Scan.compareBy_eq_compareSpecs, Sql.Scan.compareBy_eq_compareSpecs,
    compareSpecs_swap, compareRows_swap, Ordering.swap_then]

private theorem compareBy_le_trans (specs : List OrderSpec) (tbl : Table) {a b c : Row}
    (h1 : (Sql.Scan.compareBy specs tbl a b).isLE)
    (h2 : (Sql.Scan.compareBy specs tbl b c).isLE) :
    (Sql.Scan.compareBy specs tbl a c).isLE := by
  simp only [Sql.Scan.compareBy_eq_compareSpecs] at h1 h2 ⊢
  cases hab : compareSpecs specs a b <;> cases hbc : compareSpecs specs b c
  · have hle_ab : (compareSpecs specs a b).isLE := by rw [hab]; rfl
    have hle_bc : (compareSpecs specs b c).isLE := by rw [hbc]; rfl
    have hle : (compareSpecs specs a c).isLE := compareSpecs_le_trans specs hle_ab hle_bc
    cases hac : compareSpecs specs a c with
    | lt => rfl
    | gt => simp [hac] at hle
    | eq =>
      have hba : (compareSpecs specs b a).isLE := by
        have hca : (compareSpecs specs c a).isLE := by rw [compareSpecs_swap, hac]; rfl
        exact compareSpecs_le_trans specs hle_bc hca
      rw [compareSpecs_swap, hab] at hba; simp at hba
  · have hle_ab : (compareSpecs specs a b).isLE := by rw [hab]; rfl
    have hle_bc : (compareSpecs specs b c).isLE := by rw [hbc]; rfl
    have hle : (compareSpecs specs a c).isLE := compareSpecs_le_trans specs hle_ab hle_bc
    cases hac : compareSpecs specs a c with
    | lt => rfl
    | gt => simp [hac] at hle
    | eq =>
      have hba : (compareSpecs specs b a).isLE := by
        have hca : (compareSpecs specs c a).isLE := by rw [compareSpecs_swap, hac]; rfl
        exact compareSpecs_le_trans specs hle_bc hca
      rw [compareSpecs_swap, hab] at hba; simp at hba
  · rw [hbc] at h2; simp at h2
  · have hle_ab : (compareSpecs specs a b).isLE := by rw [hab]; rfl
    have hle_bc : (compareSpecs specs b c).isLE := by rw [hbc]; rfl
    have hle : (compareSpecs specs a c).isLE := compareSpecs_le_trans specs hle_ab hle_bc
    cases hac : compareSpecs specs a c with
    | lt => rfl
    | gt => simp [hac] at hle
    | eq =>
      have hcb : (compareSpecs specs c b).isLE := by
        have hca : (compareSpecs specs c a).isLE := by rw [compareSpecs_swap, hac]; rfl
        exact compareSpecs_le_trans specs hca hle_ab
      rw [compareSpecs_swap, hbc] at hcb; simp at hcb
  · rw [hab] at h1; rw [hbc] at h2
    have hle_ab : (compareSpecs specs a b).isLE := by rw [hab]; rfl
    have hle_bc : (compareSpecs specs b c).isLE := by rw [hbc]; rfl
    have hle1 : (compareSpecs specs a c).isLE := compareSpecs_le_trans specs hle_ab hle_bc
    have hle2 : (compareSpecs specs c a).isLE := by
      have hba : (compareSpecs specs b a).isLE := by rw [compareSpecs_swap, hab]; rfl
      have hcb : (compareSpecs specs c b).isLE := by rw [compareSpecs_swap, hbc]; rfl
      exact compareSpecs_le_trans specs hcb hba
    rw [compareSpecs_swap] at hle2
    cases hac : compareSpecs specs a c with
    | lt => rw [hac] at hle2; simp at hle2
    | gt => rw [hac] at hle1; simp at hle1
    | eq => exact compareRows_le_trans h1 h2
  · rw [hbc] at h2; simp at h2
  · rw [hab] at h1; simp at h1
  · rw [hab] at h1; simp at h1
  · rw [hab] at h1; simp at h1

private theorem richScan_before_total (s : Sql.Scan) (a b : Row) :
    (s.before a b || s.before b a) = true := by
  simp only [Sql.Scan.before]
  rw [compareBy_swap s.orderBy s.table a b]
  cases Sql.Scan.compareBy s.orderBy s.table a b <;> rfl

private theorem richScan_before_trans (s : Sql.Scan) (a b c : Row) :
    s.before a b = true → s.before b c = true → s.before a c = true := by
  intro h1 h2
  simp only [Sql.Scan.before] at h1 h2 ⊢
  have h1' : (Sql.Scan.compareBy s.orderBy s.table a b).isLE := by
    cases h : Sql.Scan.compareBy s.orderBy s.table a b <;> simp_all
  have h2' : (Sql.Scan.compareBy s.orderBy s.table b c).isLE := by
    cases h : Sql.Scan.compareBy s.orderBy s.table b c <;> simp_all
  have h3 := compareBy_le_trans s.orderBy s.table h1' h2'
  cases h : Sql.Scan.compareBy s.orderBy s.table a c <;> simp_all

private theorem richScan_before_antisymm (s : Sql.Scan) (a b : Row)
    (h1 : s.before a b = true) (h2 : s.before b a = true) :
    s.table.keyOf a = s.table.keyOf b := by
  simp only [Sql.Scan.before] at h1 h2
  rw [compareBy_swap] at h2
  have heq : Sql.Scan.compareBy s.orderBy s.table a b = .eq := by
    cases h : Sql.Scan.compareBy s.orderBy s.table a b <;> simp_all
  rw [Sql.Scan.compareBy_eq_compareSpecs, Ordering.then_eq_eq] at heq
  exact (compareRows_eq_iff _ _).mp heq.2

/-- A scan's order puts one of any two rows first. -/
theorem OrderBy.before_total {K V : Type} {t : TableCodec K V} (o : OrderBy t) (a b : V) :
    (o.before a b || o.before b a) = true := by
  let s : Sql.Scan := { table := t.table, orderBy := o.specs }
  have h1 := o.before_eq_richScan s rfl rfl a b
  have h2 := o.before_eq_richScan s rfl rfl b a
  rw [← h1, ← h2]
  exact richScan_before_total s (t.toRow a) (t.toRow b)

/-- A scan's order is transitive. -/
theorem OrderBy.before_trans {K V : Type} {t : TableCodec K V} (o : OrderBy t) (a b c : V) :
    o.before a b = true → o.before b c = true → o.before a c = true := by
  let s : Sql.Scan := { table := t.table, orderBy := o.specs }
  have h1 := o.before_eq_richScan s rfl rfl a b
  have h2 := o.before_eq_richScan s rfl rfl b c
  have h3 := o.before_eq_richScan s rfl rfl a c
  rw [← h1, ← h2, ← h3]
  exact richScan_before_trans s (t.toRow a) (t.toRow b) (t.toRow c)

/-- Integers compare as their values: one is not after another exactly when it is at most it. -/
@[simp] theorem Sql.Value.compare_int_ne_gt (x y : Int64) :
    Sql.Value.compare (.int x) (.int y) ≠ .gt ↔ x.toInt ≤ y.toInt := by
  simp only [Sql.Value.compare, ne_eq, Int.compare_eq_gt, Int.not_lt]

/-- Integers compare as their values: one is not before another exactly when it is at least it. -/
@[simp] theorem Sql.Value.compare_int_ne_lt (x y : Int64) :
    Sql.Value.compare (.int x) (.int y) ≠ .lt ↔ y.toInt ≤ x.toInt := by
  simp only [Sql.Value.compare, ne_eq, Int.compare_eq_lt, Int.not_lt]

namespace Column
variable {K V β : Type} {t : TableCodec K V} (col : Column t β)

/-- A row an `ORDER BY col ASC` scan puts before another has a value of `col` not after the
other's. -/
theorem asc_before {a b : V} (h : col.asc.before a b = true) :
    Sql.Value.compare (col.encode (col.get a)) (col.encode (col.get b)) ≠ .gt := by
  intro hgt
  simp [OrderBy.before, Column.asc, hgt] at h

/-- A row an `ORDER BY col DESC` scan puts before another has a value of `col` not before the
other's. -/
theorem desc_before {a b : V} (h : col.desc.before a b = true) :
    Sql.Value.compare (col.encode (col.get a)) (col.encode (col.get b)) ≠ .lt := by
  intro hlt
  simp [OrderBy.before, Column.desc, hlt, flipOrder] at h

end Column

/-- **The first row a scan returns comes before every row its filter passes**, in its order:
`ORDER BY … LIMIT 1` returns the least row. -/
theorem OrderBy.scanInOrder_head {K V : Type} [BEq K] [LawfulBEq K] {t : TableCodec K V}
    (o : OrderBy t) {m : TableMap K V} {p : V → Bool} {limit : Nat} {x : V} {rest : List V}
    (hscan : m.scanInOrder p o.before limit = x :: rest) {k : K} {v : V}
    (hget : m.get k = some v) (hp : p v = true) : o.before x v = true :=
  TableMap.scanInOrder_head_before (fun a b c => OrderBy.before_trans o a b c)
    (OrderBy.before_total o) hscan hget hp

private theorem orderBy_before_antisymm {K V : Type} {t : TableCodec K V} (o : OrderBy t) (a b : V)
    (h1 : o.before a b = true) (h2 : o.before b a = true) :
    t.table.keyOf (t.toRow a) = t.table.keyOf (t.toRow b) := by
  let s : Sql.Scan := { table := t.table, orderBy := o.specs }
  rw [← o.before_eq_richScan s rfl rfl a b] at h1
  rw [← o.before_eq_richScan s rfl rfl b a] at h2
  exact richScan_before_antisymm s (t.toRow a) (t.toRow b) h1 h2

/-- Two lists that are permutations of each other, have distinct keys, and are both sorted by a
key-antisymmetric comparator are identically equal. -/
private theorem eq_of_sorted_perm {α κ : Type} {le : α → α → Bool} {key : α → κ}
    (hanti : ∀ a b, le a b = true → le b a = true → key a = key b)
    {l₁ l₂ : List α} (hperm : l₁.Perm l₂)
    (hnd : (l₁.map key).Nodup)
    (hs₁ : l₁.Pairwise (fun a b => le a b = true))
    (hs₂ : l₂.Pairwise (fun a b => le a b = true)) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact List.Perm.nil_eq hperm
  | cons a t₁ ih =>
    cases l₂ with
    | nil => cases hperm.symm.nil_eq
    | cons b t₂ =>
      have hne_key : ∀ x ∈ t₁, key a ≠ key x := by
        intro x hx heq
        exact (List.nodup_cons.mp hnd).1 (List.mem_map.mpr ⟨x, hx, heq.symm⟩)
      have hab : a = b := by
        have ha_in : a ∈ b :: t₂ := hperm.subset List.mem_cons_self
        have hb_in : b ∈ a :: t₁ := hperm.symm.subset List.mem_cons_self
        rcases List.mem_cons.mp ha_in with rfl | ha_t₂
        · rfl
        · rcases List.mem_cons.mp hb_in with rfl | hb_t₁
          · rfl
          · have hle1 : le a b = true := (List.pairwise_cons.mp hs₁).1 b hb_t₁
            have hle2 : le b a = true := (List.pairwise_cons.mp hs₂).1 a ha_t₂
            exact absurd (hanti a b hle1 hle2) (hne_key b hb_t₁)
      subst hab
      congr 1
      exact ih hperm.cons_inv (List.nodup_cons.mp hnd).2
        (List.pairwise_cons.mp hs₁).2 (List.pairwise_cons.mp hs₂).2

private theorem mergeSort_perm_eq {α κ : Type} {le : α → α → Bool} {key : α → κ}
    (htot : ∀ a b, (le a b || le b a) = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (hanti : ∀ a b, le a b = true → le b a = true → key a = key b)
    {l₁ l₂ : List α} (hperm : l₁.Perm l₂) (hnd : (l₁.map key).Nodup) :
    l₁.mergeSort le = l₂.mergeSort le := by
  have hp₁ := List.mergeSort_perm l₁ le
  have hp₂ := List.mergeSort_perm l₂ le
  have hperm' : (l₁.mergeSort le).Perm (l₂.mergeSort le) := (hp₁.trans hperm).trans hp₂.symm
  have hnd' : ((l₁.mergeSort le).map key).Nodup := (hp₁.map key).nodup_iff.mpr hnd
  have hs₁ : (l₁.mergeSort le).Pairwise (fun a b => le a b = true) :=
    List.pairwise_mergeSort (le := le) (fun a b c h1 h2 => htrans a b c h1 h2)
      (fun a b => by simpa using htot a b) l₁
  have hs₂ : (l₂.mergeSort le).Pairwise (fun a b => le a b = true) :=
    List.pairwise_mergeSort (le := le) (fun a b c h1 h2 => htrans a b c h1 h2)
      (fun a b => by simpa using htot a b) l₂
  exact eq_of_sorted_perm hanti hperm' hnd' hs₁ hs₂

private theorem mergeSort_richScan_map_toRow {K V : Type} {t : TableCodec K V}
    (s : Sql.Scan) (o : OrderBy t) (ht : s.table = t.table) (ho : s.orderBy = o.specs)
    {rs : List Row} {vs : List V}
    (hperm : rs.Perm (vs.map t.toRow))
    (hnd : (vs.map fun v => t.table.keyOf (t.toRow v)).Nodup) :
    rs.mergeSort s.before = (vs.mergeSort o.before).map t.toRow := by
  have hp_rs := List.mergeSort_perm rs s.before
  have hp_vs := List.mergeSort_perm vs o.before
  have hperm' : (rs.mergeSort s.before).Perm ((vs.mergeSort o.before).map t.toRow) :=
    (hp_rs.trans hperm).trans (hp_vs.symm.map t.toRow)
  have hnd_vs : (rs.map s.table.keyOf).Nodup := by
    rw [ht]
    have hmap : (vs.map t.toRow).map t.table.keyOf = vs.map (fun v => t.table.keyOf (t.toRow v)) := by
      simp [List.map_map, Function.comp_def]
    exact (hperm.map t.table.keyOf).nodup_iff.mpr (hmap ▸ hnd)
  have hnd' : ((rs.mergeSort s.before).map s.table.keyOf).Nodup :=
    (hp_rs.map s.table.keyOf).nodup_iff.mpr hnd_vs
  have hs₁ : (rs.mergeSort s.before).Pairwise (fun a b => s.before a b = true) :=
    List.pairwise_mergeSort (le := s.before) (fun a b c h1 h2 => richScan_before_trans s a b c h1 h2)
      (fun a b => by simpa using richScan_before_total s a b) rs
  have hs_vs : (vs.mergeSort o.before).Pairwise (fun a b => o.before a b = true) :=
    List.pairwise_mergeSort (le := o.before) (fun a b c h1 h2 => OrderBy.before_trans o a b c h1 h2)
      (fun a b => by simpa using OrderBy.before_total o a b) vs
  have hs₂ : ((vs.mergeSort o.before).map t.toRow).Pairwise (fun a b => s.before a b = true) :=
    List.pairwise_map.mpr (hs_vs.imp fun h => by rw [o.before_eq_richScan s ht ho]; exact h)
  exact eq_of_sorted_perm (richScan_before_antisymm s) hperm' hnd' hs₁ hs₂

private theorem foldl_perm {α β : Type} (f : β → α → β)
    (hcomm : ∀ acc a b, f (f acc a) b = f (f acc b) a)
    {l₁ l₂ : List α} (h : l₁.Perm l₂) (init : β) :
    l₁.foldl f init = l₂.foldl f init := by
  induction h generalizing init with
  | nil => rfl
  | cons x _ ih => simp only [List.foldl_cons]; exact ih _
  | swap x y l => simp only [List.foldl_cons, hcomm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ init).trans (ih₂ init)

private theorem int64_add_right_comm (acc a b : Int64) : acc + a + b = acc + b + a := by
  rw [Int64.add_assoc, Int64.add_comm a b, ← Int64.add_assoc]

private def minInt64Step (acc : Option Int64) (x : Int64) : Option Int64 :=
  match acc with
  | none => some x
  | some c => some (if x < c then x else c)

private theorem minInt64Step_right_comm (acc : Option Int64) (a b : Int64) :
    minInt64Step (minInt64Step acc a) b = minInt64Step (minInt64Step acc b) a := by
  cases acc with
  | none =>
    simp only [minInt64Step, Option.some.injEq]
    by_cases h1 : b < a <;> by_cases h2 : a < b
    · rw [Int64.lt_iff_toInt_lt] at h1 h2; omega
    · simp [h1, h2]
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceIte]
      rw [Int64.lt_iff_toInt_lt] at h1 h2
      exact Int64.toInt_inj.mp (by omega)
  | some c =>
    simp only [minInt64Step, Option.some.injEq]
    by_cases h1 : a < c <;> by_cases h2 : b < c <;> by_cases h3 : b < a <;> by_cases h4 : a < b <;>
      simp only [h1, h2, h3, h4, ↓reduceIte] <;>
      simp only [Int64.lt_iff_toInt_lt] at h1 h2 h3 h4 <;>
      first | rfl | (exact Int64.toInt_inj.mp (by omega)) | omega

private def maxInt64Step (acc : Option Int64) (x : Int64) : Option Int64 :=
  match acc with
  | none => some x
  | some c => some (if c < x then x else c)

private theorem maxInt64Step_right_comm (acc : Option Int64) (a b : Int64) :
    maxInt64Step (maxInt64Step acc a) b = maxInt64Step (maxInt64Step acc b) a := by
  cases acc with
  | none =>
    simp only [maxInt64Step, Option.some.injEq]
    by_cases h1 : a < b <;> by_cases h2 : b < a
    · rw [Int64.lt_iff_toInt_lt] at h1 h2; omega
    · simp [h1, h2]
    · simp [h1, h2]
    · simp only [h1, h2, ↓reduceIte]
      rw [Int64.lt_iff_toInt_lt] at h1 h2
      exact Int64.toInt_inj.mp (by omega)
  | some c =>
    simp only [maxInt64Step, Option.some.injEq]
    by_cases h1 : c < a <;> by_cases h2 : c < b <;> by_cases h3 : a < b <;> by_cases h4 : b < a <;>
      simp only [h1, h2, h3, h4, ↓reduceIte] <;>
      simp only [Int64.lt_iff_toInt_lt] at h1 h2 h3 h4 <;>
      first | rfl | (exact Int64.toInt_inj.mp (by omega)) | omega

/-! ### Physical `Sql.State` and `Table` helper lemmas -/

theorem db_holds_setRows (db : Sql.State) (name : String) (rows : List Row) (n : String) :
    (db.setRows name rows).holds n = db.holds n := by
  simp only [Sql.State.holds, Sql.State.setRows, List.any_map]
  generalize db.tables = l
  induction l with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.any_cons, Function.comp_apply, ih]
    cases p.1 == name <;> rfl

theorem Sql.State.rows_setRows_same (db : Sql.State) (name : String) (rows : List Row)
    (h : db.holds name = true) :
    (db.setRows name rows).rows name = rows := by
  simp only [Sql.State.rows, Sql.State.setRows]
  simp only [Sql.State.holds] at h
  generalize db.tables = l at h ⊢
  induction l with
  | nil => simp at h
  | cons p rest ih =>
    rcases p with ⟨n, rs⟩
    simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq] at h
    simp only [List.map_cons]
    by_cases hne : n = name
    · subst hne; simp
    · have h1 : (n == name) = false := beq_eq_false_iff_ne.mpr hne
      have h2 : (name == n) = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
      simp only [h1, Bool.false_eq_true, ↓reduceIte, List.lookup_cons, h2]
      exact ih (h.resolve_left hne)

theorem Sql.State.rows_setRows_other (db : Sql.State) (name : String) (rows : List Row) {n : String}
    (hne : n ≠ name) :
    (db.setRows name rows).rows n = db.rows n := by
  simp only [Sql.State.rows, Sql.State.setRows]
  generalize db.tables = l
  induction l with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨m, rs⟩
    simp only [List.map_cons]
    by_cases hm : m = name
    · subst hm
      have h1 : (n == m) = false := beq_eq_false_iff_ne.mpr hne
      simp only [beq_self_eq_true, ↓reduceIte, List.lookup_cons, h1]
      exact ih
    · have h1 : (m == name) = false := beq_eq_false_iff_ne.mpr hm
      simp only [h1, Bool.false_eq_true, ↓reduceIte, List.lookup_cons]
      cases n == m
      · exact ih
      · rfl

theorem Table.clashes_perm (t : Table) {rs₁ rs₂ : List Row} (h : rs₁.Perm rs₂) (r : Row) :
    t.clashes rs₁ r = t.clashes rs₂ r := by
  unfold Table.clashes
  congr 1
  funext i
  congr 1
  exact h.any_eq

theorem Table.insertSorted_perm (t : Table) (r : Row) (rows : List Row) :
    (t.insertSorted r rows).Perm (r :: rows) := by
  induction rows with
  | nil => exact List.Perm.refl _
  | cons x rest ih =>
    simp only [Table.insertSorted]
    split
    · exact List.Perm.refl _
    · exact (ih.cons x).trans (List.Perm.swap r x rest)

theorem TableCodec.encodeKey_inj {K V : Type} (c : TableCodec K V) {k₁ k₂ : K}
    (h : c.encodeKey k₁ = c.encodeKey k₂) : k₁ = k₂ := by
  have hd := c.decodeKey_encodeKey k₁
  rw [h, c.decodeKey_encodeKey] at hd
  exact Option.some.inj hd.symm

theorem TableCodec.keyOf_setClause {K V : Type} (c : TableCodec K V)
    (sets : SetClause c) (v : V) :
    c.keyOf (sets.apply v) = c.keyOf v := by
  apply c.encodeKey_inj
  rw [c.encodeKey_keyOf, c.encodeKey_keyOf]
  exact sets.apply_preserves_key v

private theorem decodeRows_map_toRow {K V : Type} (of : TableCodec K V) (vs : List V) :
    TableRef.decodeRows of (vs.map of.toRow) = .ok vs := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.map_cons, TableRef.decodeRows, TableRef.decodeRow, of.ofRow_toRow, ih]
    rfl

private theorem decodeRows_perm_toRow {K V : Type} (of : TableCodec K V) {rs : List Row} {vs : List V}
    (hperm : rs.Perm (vs.map of.toRow)) :
    ∃ vs', TableRef.decodeRows of rs = .ok vs' ∧ vs'.Perm vs := by
  induction rs generalizing vs with
  | nil =>
    have hnil : vs.map of.toRow = [] := (List.Perm.nil_eq hperm).symm
    have hvs : vs = [] := List.map_eq_nil_iff.mp hnil
    subst hvs
    exact ⟨[], rfl, List.Perm.refl _⟩
  | cons r rest ih =>
    have hr_mem : r ∈ vs.map of.toRow := hperm.subset List.mem_cons_self
    obtain ⟨v, hv_mem, rfl⟩ := List.mem_map.mp hr_mem
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hv_mem
    have hperm_vs : (l₁ ++ v :: l₂).Perm (v :: (l₁ ++ l₂)) := List.perm_middle
    have hperm_rest : rest.Perm ((l₁ ++ l₂).map of.toRow) := by
      have h1 : (of.toRow v :: rest).Perm (of.toRow v :: (l₁ ++ l₂).map of.toRow) :=
        hperm.trans (hperm_vs.map of.toRow)
      exact h1.cons_inv
    obtain ⟨vs', hdec, hvs'_perm⟩ := ih hperm_rest
    refine ⟨v :: vs', ?_, (hvs'_perm.cons v).trans hperm_vs.symm⟩
    simp only [TableRef.decodeRows, TableRef.decodeRow, of.ofRow_toRow, hdec]
    rfl

private theorem hasKey_toRow [BEq K] [LawfulBEq K] {V : Type} (c : TableCodec K V)
    (k : K) (v : V) :
    c.table.hasKey (c.encodeKey k) (c.toRow v) = (c.keyOf v == k) := by
  simp only [Table.hasKey, ← c.encodeKey_keyOf]
  by_cases h : c.keyOf v = k
  · subst h; simp
  · have hne : c.encodeKey (c.keyOf v) ≠ c.encodeKey k :=
      fun he => h (c.encodeKey_inj he)
    simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hne]

private theorem perm_find?_eq_of_unique_match {α : Type} {p : α → Bool} {l₁ l₂ : List α}
    (hperm : l₁.Perm l₂)
    (huniq : ∀ a ∈ l₂, ∀ b ∈ l₂, p a = true → p b = true → a = b) :
    l₁.find? p = l₂.find? p := by
  cases h₂ : l₂.find? p with
  | none =>
    cases h₁ : l₁.find? p with
    | none => rfl
    | some a =>
      have ha_mem : a ∈ l₁ := List.mem_of_find?_eq_some h₁
      have ha_p : p a = true := List.find?_some h₁
      have ha_l₂ : a ∈ l₂ := hperm.subset ha_mem
      have hnone := List.find?_eq_none.mp h₂ a ha_l₂
      simp [ha_p] at hnone
  | some b =>
    have hb_mem : b ∈ l₂ := List.mem_of_find?_eq_some h₂
    have hb_p : p b = true := List.find?_some h₂
    cases h₁ : l₁.find? p with
    | none =>
      have hb_l₁ : b ∈ l₁ := hperm.symm.subset hb_mem
      have hnone := List.find?_eq_none.mp h₁ b hb_l₁
      simp [hb_p] at hnone
    | some a =>
      have ha_mem : a ∈ l₂ := hperm.subset (List.mem_of_find?_eq_some h₁)
      have ha_p : p a = true := List.find?_some h₁
      exact congrArg some (huniq a ha_mem b hb_mem ha_p hb_p)

/-! ### One table's representation and its frame -/

abbrev TableRef.Represents {S K V : Type} [DbState S] (t : TableRef S K V) (s : S) (raw : Sql.State) : Prop :=
  t.codec.Represents (t.getMap s) raw

/-- A table's representation survives raw changes confined to another table. -/
theorem TableCodec.Represents.frame {K V : Type} {c : TableCodec K V} {m : TableMap K V}
    {raw raw' : Sql.State} {other : String} (hr : c.Represents m raw) (hname : c.table.name ≠ other)
    (hholds : ∀ n, raw'.holds n = raw.holds n)
    (hrows : ∀ n, n ≠ other → raw'.rows n = raw.rows n) : c.Represents m raw' where
  holds := by rw [hholds]; exact hr.holds
  keysMatch := hr.keysMatch
  rowsPerm := by rw [hrows _ hname]; exact hr.rowsPerm

def ReadSpec.SqlSound {S α : Type} (R : S → Sql.State → Prop) (op : ReadSpec S α) : Prop :=
  ∀ s raw, R s raw →
    ∃ res, op.sql.exec raw = .ok (res, raw) ∧ op.decode res = .ok (op.eval s)

/-- A write through `t`: it keeps `t.Represents`, changes the state through `t.setMap` only, and
leaves every other raw table as it was. -/
def WriteSpec.SqlSoundOn {S K V α : Type} [DbState S] (t : TableRef S K V) (op : WriteSpec S α) : Prop :=
  ∀ s raw, t.Represents s raw →
    ∃ res raw' m', op.sql.exec raw = .ok (res, raw')
      ∧ op.decode res = .ok (op.eval s).1
      ∧ (op.eval s).2 = t.setMap s m'
      ∧ t.Represents (op.eval s).2 raw'
      ∧ (∀ n, raw'.holds n = raw.holds n)
      ∧ (∀ n, n ≠ t.name → raw'.rows n = raw.rows n)

/-- `SqlSound` for a read the database refuses on some states: there its SQL fails. -/
def ReadSpec.SqlSoundOrFails {S α : Type} (R : S → Sql.State → Prop) (op : ReadSpec S α) : Prop :=
  ∀ s raw, R s raw →
    (op.fails s = true → ∃ e, op.sql.exec raw = .error e) ∧
    (op.fails s = false → ∃ res, op.sql.exec raw = .ok (res, raw) ∧ op.decode res = .ok (op.eval s))

theorem ReadSpec.Sound.of_stores {S α : Type} [DbState S]
    {op : ReadSpec S α} (h : op.sql.valid = true → op.SqlSound (fun s raw => DbState.Stores raw s))
    (hf : ∀ s, op.fails s = false := by intro _; rfl) : op.Sound :=
  fun raw s hr hv => ⟨fun h1 => by simp [hf s] at h1, fun _ => h hv s raw hr⟩

theorem ReadSpec.Sound.of_table {S K V α : Type} [DbState S] (t : TableRef S K V)
    {op : ReadSpec S α} (h : op.sql.valid = true → op.SqlSound t.Represents)
    (hf : ∀ s, op.fails s = false := by intro _; rfl) : op.Sound :=
  fun raw s hr hv => ⟨fun h1 => by simp [hf s] at h1, fun _ => h hv s raw (t.stores_get raw s hr)⟩

theorem ReadSpec.Sound.of_table_fails {S K V α : Type} [DbState S] (t : TableRef S K V)
    {op : ReadSpec S α} (h : op.sql.valid = true → op.SqlSoundOrFails t.Represents) : op.Sound :=
  fun raw s hr hv => h hv s raw (t.stores_get raw s hr)

theorem WriteSpec.Sound.of_table {S K V α : Type} [DbState S] (t : TableRef S K V)
    {op : WriteSpec S α} (h : op.sql.valid = true → op.SqlSoundOn t) : op.Sound := by
  intro raw s hr hv
  obtain ⟨res, raw', m', hsql, hdec, hset, hr', hholds, hrows⟩ := h hv s raw (t.stores_get raw s hr)
  refine ⟨res, raw', hsql, hdec, ?_⟩
  rw [hset] at hr' ⊢
  exact t.stores_set raw raw' s m' hr (by simpa [TableRef.Represents] using hr') hholds hrows

/-! ### Primitive `TableRef.*_sql_sound` theorems (exact equality, zero `hnoclash`) -/

namespace TableRef

section Primitives

variable {S K V : Type} [DbState S]

private theorem sqlOp_exec_of_valid {o : Sql.Op} {raw : Sql.State}
    (hv : o.valid = true) (hh : raw.holds o.table.name = true)
    (hov : o.overflows (raw.rows o.table.name) = false := by rfl)
    (hextra : o.extraTables.all (fun t => raw.holds t.name) = true := by rfl) :
    o.exec raw = .ok (o.toResult (o.onState raw).1,
      if o.writes then raw.setRows o.table.name (o.onState raw).2 else raw) := by
  cases o <;> simp_all [Sql.Op.exec, Sql.Op.apply, Except.map]

private theorem sqlOp_exec_of_overflows {o : Sql.Op} {raw : Sql.State}
    (hov : o.overflows (raw.rows o.table.name) = true) : ∃ e, o.exec raw = .error e := by
  unfold Sql.Op.exec Sql.Op.apply
  repeat' split
  all_goals first | exact ⟨_, rfl⟩ | simp_all

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, ih hnd'⟩
    intro hmem
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
    exact hnot (hinj b a hfb ▸ hb)

private theorem keys_nodup_toRow {t : TableRef S K V} {s : S} {raw : Sql.State}
    (hr : t.Represents s raw) :
    (((t.getMap s).entries.map Prod.snd).map fun v => t.table.keyOf (t.codec.toRow v)).Nodup := by
  have heq :
      (((t.getMap s).entries.map Prod.snd).map fun v => t.table.keyOf (t.codec.toRow v)) =
      ((t.getMap s).entries.map Prod.fst).map t.codec.encodeKey := by
    have hkeys := hr.keysMatch
    generalize (t.getMap s).entries = l at hkeys ⊢
    induction l with
    | nil => rfl
    | cons kv rest ih =>
      have h1 : kv.1 = t.codec.keyOf kv.2 := hkeys kv List.mem_cons_self
      have hrest : ∀ x ∈ rest, x.1 = t.codec.keyOf x.2 :=
        fun x hx => hkeys x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, ih hrest, h1, t.codec.encodeKey_keyOf]
  rw [heq]
  exact nodup_map_inj (fun _ _ h => t.codec.encodeKey_inj h) (t.getMap s).nodup

private theorem find?_hasKey_eq [BEq K] [LawfulBEq K] {t : TableRef S K V} {s : S} {raw : Sql.State}
    (hr : t.Represents s raw) (k : K) :
    (raw.rows t.name).find? (t.table.hasKey (t.codec.encodeKey k)) =
      ((t.getMap s).get k).map t.codec.toRow := by
  have huniq : ∀ a ∈ ((t.getMap s).entries.map fun kv => t.codec.toRow kv.2),
      ∀ b ∈ ((t.getMap s).entries.map fun kv => t.codec.toRow kv.2),
      t.table.hasKey (t.codec.encodeKey k) a = true →
      t.table.hasKey (t.codec.encodeKey k) b = true → a = b := by
    intro a ha b hb hka hkb
    obtain ⟨⟨k₁, v₁⟩, hm₁, rfl⟩ := List.mem_map.mp ha
    obtain ⟨⟨k₂, v₂⟩, hm₂, rfl⟩ := List.mem_map.mp hb
    rw [hasKey_toRow, beq_iff_eq] at hka hkb
    have hk₁ : k₁ = k := (hr.keysMatch (k₁, v₁) hm₁).trans hka
    have hk₂ : k₂ = k := (hr.keysMatch (k₂, v₂) hm₂).trans hkb
    rcases hk₁ with rfl; rcases hk₂ with rfl
    have hv₁ := (TableMap.get_some_iff_mem (t.getMap s) _ v₁).mpr hm₁
    have hv₂ := (TableMap.get_some_iff_mem (t.getMap s) _ v₂).mpr hm₂
    rw [hv₁] at hv₂
    cases hv₂
    rfl
  rw [perm_find?_eq_of_unique_match hr.rowsPerm huniq]
  have hkeys := hr.keysMatch
  simp only [TableMap.get]
  generalize (t.getMap s).entries = l at hkeys ⊢
  induction l with
  | nil => rfl
  | cons kv rest ih =>
    have h1 : kv.1 = t.codec.keyOf kv.2 := hkeys kv List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.1 = t.codec.keyOf x.2 :=
      fun x hx => hkeys x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.find?_cons, hasKey_toRow, ← h1]
    cases kv.1 == k
    · exact ih hrest
    · rfl

private theorem any_hasKey_eq [BEq K] [LawfulBEq K] {t : TableRef S K V} {s : S} {raw : Sql.State}
    (hr : t.Represents s raw) (k : K) :
    (raw.rows t.name).any (t.table.hasKey (t.codec.encodeKey k)) =
      (t.getMap s).contains k := by
  have h := find?_hasKey_eq hr k
  rw [TableMap.contains]
  cases hf : (t.getMap s).get k with
  | none =>
    rw [hf] at h
    have hnone := List.find?_eq_none.mp h
    cases ha : (raw.rows t.name).any (t.table.hasKey (t.codec.encodeKey k)) with
    | false => rfl
    | true =>
      obtain ⟨r, hrm, hrp⟩ := List.any_eq_true.mp ha
      have := hnone r hrm; simp [hrp] at this
  | some v =>
    rw [hf] at h
    have hm := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    simp [List.any_eq_true.mpr ⟨_, hm, hp⟩]

private theorem without_perm_delete [BEq K] [LawfulBEq K] {t : TableRef S K V} {s : S} {raw : Sql.State}
    (hr : t.Represents s raw) (k : K) :
    (t.table.without (t.codec.encodeKey k) (raw.rows t.name)).Perm
      (((t.getMap s).delete k).entries.map fun kv => t.codec.toRow kv.2) := by
  unfold Table.without TableMap.delete
  have h1 := hr.rowsPerm.filter (fun r => !t.table.hasKey (t.codec.encodeKey k) r)
  have hkeys := hr.keysMatch
  have h2 : (((t.getMap s).entries.map fun kv => t.codec.toRow kv.2).filter
        fun r => !t.table.hasKey (t.codec.encodeKey k) r) =
      (((t.getMap s).entries.filter fun kv => !(kv.1 == k)).map fun kv => t.codec.toRow kv.2) := by
    generalize (t.getMap s).entries = l at hkeys ⊢
    induction l with
    | nil => rfl
    | cons kv rest ih =>
      have hk1 : kv.1 = t.codec.keyOf kv.2 := hkeys kv List.mem_cons_self
      have hrest : ∀ x ∈ rest, x.1 = t.codec.keyOf x.2 :=
        fun x hx => hkeys x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, List.filter_cons, hasKey_toRow, ← hk1]
      cases kv.1 == k <;> simp [ih hrest]
  rw [h2] at h1
  exact h1

private theorem clashes_raw_eq {t : TableRef S K V} {s : S} {raw : Sql.State}
    (hr : t.Represents s raw) (v : V) :
    t.table.clashes (raw.rows t.name) (t.codec.toRow v) = t.clashes (t.getMap s) v :=
  Table.clashes_perm t.table hr.rowsPerm (t.codec.toRow v)

private theorem entries_perm_cons_delete [BEq K] [LawfulBEq K] {m : TableMap K V} {k : K} {v : V}
    (hget : m.get k = some v) :
    m.entries.Perm ((k, v) :: (m.delete k).entries) := by
  have hmem : (k, v) ∈ m.entries := (TableMap.get_some_iff_mem m k v).mp hget
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem
  have hnd := m.nodup
  rw [hl] at hnd
  have hnot : k ∉ (l₁ ++ l₂).map Prod.fst := by
    have hpm : (l₁ ++ (k, v) :: l₂).Perm ((k, v) :: (l₁ ++ l₂)) := List.perm_middle
    have hnd' : (((k, v) :: (l₁ ++ l₂)).map Prod.fst).Nodup :=
      (hpm.map Prod.fst).nodup_iff.mp hnd
    exact (List.nodup_cons.mp hnd').1
  have hfilt : (m.delete k).entries = l₁ ++ l₂ := by
    simp only [TableMap.delete, hl, List.filter_append, List.filter_cons, beq_self_eq_true,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hfl : ∀ l : List (K × V), k ∉ l.map Prod.fst → l.filter (fun kv => !(kv.1 == k)) = l := by
      intro l hnl
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.mem_cons, not_or] at hnl
        have hne : (x.1 == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm hnl.1)
        simp [hne, ih hnl.2]
    have hnot1 : k ∉ l₁.map Prod.fst := fun h => hnot (by simp [h])
    have hnot2 : k ∉ l₂.map Prod.fst := fun h => hnot (by simp [h])
    rw [hfl l₁ hnot1, hfl l₂ hnot2]
  rw [hfilt, hl]
  exact List.perm_middle

private theorem map_replace_hasKey_perm [BEq K] [LawfulBEq K] {t : TableRef S K V} {s : S}
    {raw : Sql.State} (hr : t.Represents s raw) {k : K} {old v' : V} (hget : (t.getMap s).get k = some old) :
    ((raw.rows t.name).map fun x =>
        if t.table.hasKey (t.codec.encodeKey k) x then t.codec.toRow v' else x).Perm
      (((t.getMap s).upsert k v').entries.map fun kv => t.codec.toRow kv.2) := by
  have hp1 : (raw.rows t.name).Perm
      (t.codec.toRow old :: (((t.getMap s).delete k).entries.map fun kv => t.codec.toRow kv.2)) :=
    hr.rowsPerm.trans (by simpa [List.map_cons] using (entries_perm_cons_delete hget).map (fun kv => t.codec.toRow kv.2))
  have hp2 := hp1.map fun x =>
    if t.table.hasKey (t.codec.encodeKey k) x then t.codec.toRow v' else x
  have hold_key : k = t.codec.keyOf old :=
    hr.keysMatch (k, old) ((TableMap.get_some_iff_mem (t.getMap s) k old).mp hget)
  have hhead : (if t.table.hasKey (t.codec.encodeKey k) (t.codec.toRow old)
      then t.codec.toRow v' else t.codec.toRow old) = t.codec.toRow v' := by
    simp [hasKey_toRow, ← hold_key]
  have htail : ((((t.getMap s).delete k).entries.map fun kv => t.codec.toRow kv.2).map fun x =>
        if t.table.hasKey (t.codec.encodeKey k) x then t.codec.toRow v' else x) =
      (((t.getMap s).delete k).entries.map fun kv => t.codec.toRow kv.2) := by
    have hmem_del : ∀ kv ∈ ((t.getMap s).delete k).entries,
        kv.1 = t.codec.keyOf kv.2 ∧ kv.1 ≠ k := by
      intro kv hkv
      simp only [TableMap.delete, List.mem_filter, Bool.not_eq_true', beq_eq_false_iff_ne] at hkv
      exact ⟨hr.keysMatch kv hkv.1, hkv.2⟩
    generalize ((t.getMap s).delete k).entries = l at hmem_del ⊢
    induction l with
    | nil => rfl
    | cons kv rest ih =>
      have h1 := hmem_del kv List.mem_cons_self
      have hrest : ∀ x ∈ rest, x.1 = t.codec.keyOf x.2 ∧ x.1 ≠ k :=
        fun x hx => hmem_del x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, hasKey_toRow, ← h1.1, beq_eq_false_iff_ne.mpr h1.2,
        Bool.false_eq_true, ↓reduceIte, ih hrest]
  simp only [List.map_cons, hhead, htail] at hp2
  simpa [TableMap.upsert] using hp2

private theorem richScan_matches_toRow {t : TableRef S K V} (w : WhereClause t.codec)
    (after? : Option (KeysetCursor t.codec)) (order : OrderBy t.codec) (limit : Nat)
    (v : V) :
    ({ table := t.table, where_ := w.sql, keyset := after?.map (·.bound),
       orderBy := order.specs, limit } : Sql.Scan).matches
      (t.codec.toRow v) =
      (w.eval v && match after? with | none => true | some c => c.eval v) := by
  simp only [Sql.Scan.matches, w.sound]
  cases after? with
  | none => simp
  | some c => simp [c.sound]

private theorem filter_perm_where {t : TableRef S K V} {s : S} {raw : Sql.State}
    (hr : t.Represents s raw) (w : WhereClause t.codec)
    (after? : Option (KeysetCursor t.codec)) (order : OrderBy t.codec) (limit : Nat)
    :
    let sc : Sql.Scan :=
      { table := t.table, where_ := w.sql, keyset := after?.map (·.bound),
        orderBy := order.specs, limit }
    let pred v := w.eval v && match after? with | none => true | some c => c.eval v
    (raw.rows t.name |>.filter sc.matches).Perm (((t.getMap s).filter pred).map t.codec.toRow) := by
  intro sc pred
  have h1 := hr.rowsPerm.filter sc.matches
  have h2 : (((t.getMap s).entries.map fun kv => t.codec.toRow kv.2).filter sc.matches) =
      (((t.getMap s).filter pred).map t.codec.toRow) := by
    simp only [TableMap.filter]
    generalize (t.getMap s).entries = l
    induction l with
    | nil => rfl
    | cons kv rest ih =>
      simp only [List.map_cons, List.filter_cons]
      have hm : sc.matches (t.codec.toRow kv.2) = pred kv.2 :=
        richScan_matches_toRow w after? order limit kv.2
      rw [hm]
      cases pred kv.2 <;> simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, ih]
  rw [h2] at h1
  exact h1

/-- 1/24: SQL soundness of `TableRef.getOp`. -/
theorem get_sql_sound [BEq K] [LawfulBEq K] (t : TableRef S K V) (k : K)
    (hvalid : (t.getOp k).sql.valid = true) :
    (t.getOp k).SqlSound t.Represents := by
  intro s raw hr
  refine ⟨.row ((raw.rows t.name).find? (t.table.hasKey (t.codec.encodeKey k))), ?_, ?_⟩
  · rw [sqlOp_exec_of_valid hvalid (by simpa [getOp, Sql.Op.table] using hr.holds)]
    rfl
  · simp only [getOp, find?_hasKey_eq hr k]
    cases (t.getMap s).get k with
    | none => rfl
    | some v => simp [decodeOptRow, decodeRow, t.codec.ofRow_toRow, Except.map]

/-- 2/24: SQL soundness of `TableRef.containsOp`. -/
theorem contains_sql_sound [BEq K] [LawfulBEq K] (t : TableRef S K V) (k : K)
    (hvalid : (t.containsOp k).sql.valid = true) :
    (t.containsOp k).SqlSound t.Represents := by
  intro s raw hr
  refine ⟨.row ((raw.rows t.name).find? (t.table.hasKey (t.codec.encodeKey k))), ?_, ?_⟩
  · rw [sqlOp_exec_of_valid hvalid (by simpa [containsOp, Sql.Op.table] using hr.holds)]
    rfl
  · simp only [containsOp, find?_hasKey_eq hr k, TableMap.contains]
    cases (t.getMap s).get k <;> rfl

private theorem val_compare_eq_iff_public (a b : Value) : (a.compare b == .eq) = (a == b) := by
  cases h : a.compare b with
  | eq =>
    have heq := (valueCompare_eq_iff a b).mp h
    simp [heq]
  | lt =>
    have hne : a ≠ b := fun he => by
      have : a.compare b = .eq := (valueCompare_eq_iff a b).mpr he
      rw [this] at h; cases h
    simp [beq_eq_false_iff_ne.mpr hne]
  | gt =>
    have hne : a ≠ b := fun he => by
      have : a.compare b = .eq := (valueCompare_eq_iff a b).mpr he
      rw [this] at h; cases h
    simp [beq_eq_false_iff_ne.mpr hne]

private theorem key_cols_nonnull {t : Table} (hvalid : t.valid = true) {key : Row}
    (hadm : t.admitsKey key = true) :
    key.length = t.key ∧ ∀ i, i < t.key → key.getD i .null ≠ .null := by
  simp only [Table.valid, Bool.and_eq_true, List.all_eq_true] at hvalid
  simp only [Table.admitsKey, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hadm
  obtain ⟨⟨hlen, hzip⟩, _⟩ := hadm
  refine ⟨hlen, fun i hi => ?_⟩
  have hreq : t.required i = true := hvalid.1.1.2 i (List.mem_range.mpr hi)
  have hkle : t.key ≤ t.columns.length := of_decide_eq_true hvalid.1.1.1.2
  have hcol_lt : i < t.columns.length := Nat.lt_of_lt_of_le hi hkle
  simp only [Table.required, List.getElem?_eq_getElem hcol_lt, Option.any_some, Bool.not_eq_true'] at hreq
  have hi_key : i < key.length := hlen ▸ hi
  have hmem_zip : (t.columns[i], key[i]) ∈ (t.columns.take t.key).zip key := by
    have hlt_zip : i < ((t.columns.take t.key).zip key).length := by
      simp [List.length_zip, List.length_take]; omega
    have hget : ((t.columns.take t.key).zip key)[i] = (t.columns[i], key[i]) := by
      simp [List.getElem_zip, List.getElem_take]
    rw [← hget]
    exact List.getElem_mem hlt_zip
  have hc := hzip (t.columns[i], key[i]) hmem_zip
  have hgetD : key.getD i .null = key[i] := by simp [List.getD_eq_getElem?_getD, hi_key]
  rw [hgetD]
  intro hnull
  rw [hnull, Column.admits, hreq] at hc
  cases hc

private theorem keyMatch_holds_iff [BEq K] [LawfulBEq K] {V : Type} (c : TableCodec K V)
    (hvalid : c.table.valid = true) (k : K)
    (hkey : c.table.admitsKey (c.encodeKey k) = true) (v : V) :
    (Sql.Where.ofConds ((c.encodeKey k).zipIdx.map fun (val, i) => (i, Sql.Cond.eq val))).holds
      (c.toRow v) = (c.keyOf v == k) := by
  have hofConds : ∀ (cs : List (Nat × Sql.Cond)) (r : Row),
      (Sql.Where.ofConds cs).holds r = cs.all fun (i, cond) => cond.holds (r.getD i .null) := by
    intro cs r
    induction cs with
    | nil => rfl
    | cons p rest ih =>
      cases rest with
      | nil => simp [Sql.Where.ofConds, Sql.Where.holds]
      | cons q qs =>
        simp only [Sql.Where.ofConds, Sql.Where.holds, List.all_cons]
        rw [ih]
        rfl
  rw [hofConds, List.all_map]
  have ⟨hlen_k, hnn_k⟩ := key_cols_nonnull hvalid hkey
  have hkey_v : c.encodeKey (c.keyOf v) = (c.toRow v).take c.table.key :=
    c.encodeKey_keyOf v
  have hget_v : ∀ i, i < c.table.key →
      (c.toRow v).getD i .null = ((c.toRow v).take c.table.key).getD i .null := by
    intro i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
  by_cases heq : c.keyOf v = k
  · subst heq
    simp only [beq_self_eq_true, List.all_eq_true, Function.comp_apply]
    intro p hp
    rcases p with ⟨val, i⟩
    have hzi := List.mem_zipIdx hp
    have hi_lt : i < (c.encodeKey (c.keyOf v)).length := by omega
    have hval : (c.encodeKey (c.keyOf v))[i] = val := by simpa using hzi.2.2.symm
    have hi_k : i < c.table.key := hlen_k ▸ hi_lt
    simp only [Sql.Cond.holds, hget_v i hi_k, ← hkey_v]
    have hgetD : (c.encodeKey (c.keyOf v)).getD i .null = val := by
      simp [List.getD_eq_getElem?_getD, hi_lt, hval]
    rw [hgetD, val_compare_eq_iff_public]
    have hne : val ≠ .null := by rw [← hgetD]; exact hnn_k i hi_k
    simp [bne_iff_ne, hne]
  · rw [beq_eq_false_iff_ne.mpr heq]
    cases hall : ((c.encodeKey k).zipIdx.all
        ((fun (p : Nat × Sql.Cond) => p.2.holds ((c.toRow v).getD p.1 .null)) ∘
          fun (p : Value × Nat) => (p.2, Sql.Cond.eq p.1))) with
    | false => rfl
    | true =>
      exfalso
      apply heq
      apply c.encodeKey_inj
      have hcol : ∀ i (hi : i < (c.encodeKey k).length),
          (c.toRow v).getD i .null = (c.encodeKey k)[i] := by
        intro i hi
        have hmem : ((c.encodeKey k)[i], i) ∈ (c.encodeKey k).zipIdx := by
          have hlt : i < (c.encodeKey k).zipIdx.length := by simp [hi]
          have hgi : (c.encodeKey k).zipIdx[i] = ((c.encodeKey k)[i], i) := by simp
          rw [← hgi]
          exact List.getElem_mem hlt
        have hcond := List.all_eq_true.mp hall _ hmem
        simp only [Function.comp_apply, Sql.Cond.holds, val_compare_eq_iff_public,
          Bool.and_eq_true, beq_iff_eq] at hcond
        exact hcond.2
      have hlen_row : c.table.key ≤ (c.toRow v).length := by
        apply Nat.le_of_not_lt
        intro hlt
        have h := hcol (c.toRow v).length (by omega)
        have hnn := hnn_k (c.toRow v).length hlt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
          ← h] at hnn
        simp [List.getD_eq_getElem?_getD] at hnn
      rw [hkey_v]
      apply List.ext_getElem (by simp [List.length_take]; omega)
      intro i hi₁ hi₂
      have h := hcol i hi₂
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h
      simpa using h

private theorem keyInWhere_holds_iff [BEq K] [LawfulBEq K] {V : Type} (c : TableCodec K V)
    (hvalid : c.table.valid = true) (ks : List K)
    (hkey : ∀ k ∈ ks, c.table.admitsKey (c.encodeKey k) = true) (v : V) :
    (keyInWhere c ks).holds (c.toRow v) = ks.contains (c.keyOf v) := by
  unfold keyInWhere
  split
  · next hk1 =>
    have hk_eq : c.table.key = 1 := beq_iff_eq.mp hk1
    have hkey_v := c.encodeKey_keyOf v
    simp only [Sql.Where.holds, Sql.Cond.holds]
    induction ks with
    | nil => simp
    | cons k rest ih =>
      have ih' := ih (fun k' hk' => hkey k' (List.mem_cons_of_mem _ hk'))
      have ⟨hlen_k, hnn_k⟩ := key_cols_nonnull hvalid (hkey k List.mem_cons_self)
      obtain ⟨val, henc⟩ : ∃ val, c.encodeKey k = [val] := by
        cases henc : c.encodeKey k with
        | nil => rw [henc] at hlen_k; simp at hlen_k; omega
        | cons val tail =>
          cases tail with
          | nil => exact ⟨val, rfl⟩
          | cons _ _ => rw [henc] at hlen_k; simp at hlen_k; omega
      have hval : val ≠ .null := by
        have := hnn_k 0 (by omega)
        simpa [henc] using this
      simp only [List.filterMap_cons, henc, List.any_cons, List.contains_cons,
        Bool.and_or_distrib_left, ih']
      congr 1
      rw [val_compare_eq_iff_public]
      by_cases hkv : c.keyOf v = k
      · subst hkv
        have hx : (c.toRow v).getD 0 .null = val := by
          have h := hkey_v
          rw [henc] at h
          simp only [Table.keyOf, hk_eq] at h
          cases hrow : c.toRow v with
          | nil => rw [hrow] at h; simp at h
          | cons x xs => rw [hrow] at h; simp at h; simp [h]
        rw [hx]
        simp [hval]
      · rw [beq_eq_false_iff_ne.mpr hkv]
        cases hx : ((c.toRow v).getD 0 .null == val) with
        | false => simp
        | true =>
          exfalso
          apply hkv
          apply c.encodeKey_inj
          rw [hkey_v, henc]
          simp only [Table.keyOf, hk_eq]
          have hxe := beq_iff_eq.mp hx
          cases hrow : c.toRow v with
          | nil => rw [hrow] at hxe; simp at hxe; exact absurd hxe.symm hval
          | cons y ys => rw [hrow] at hxe; simp at hxe; simp [hxe]
  · cases ks with
    | nil => rfl
    | cons k rest =>
      have hfold : ∀ (acc : Sql.Where) (l : List K),
          (∀ k' ∈ l, c.table.admitsKey (c.encodeKey k') = true) →
          (l.foldl (fun a k' =>
              Sql.Where.or a (Sql.Where.ofConds ((c.encodeKey k').zipIdx.map fun (val, i) => (i, Sql.Cond.eq val))))
            acc).holds (c.toRow v) =
          (acc.holds (c.toRow v) || l.contains (c.keyOf v)) := by
        intro acc l
        induction l generalizing acc with
        | nil => simp
        | cons k' rest' ih =>
          intro hl
          simp only [List.foldl_cons, List.contains_cons,
            ih _ (fun k'' hk'' => hl k'' (List.mem_cons_of_mem _ hk'')), Sql.Where.holds,
            keyMatch_holds_iff c hvalid k' (hl k' List.mem_cons_self), Bool.or_assoc]
      rw [hfold _ _ (fun k' hk' => hkey k' (List.mem_cons_of_mem _ hk')),
        keyMatch_holds_iff c hvalid k (hkey k List.mem_cons_self)]
      simp

private theorem filterMap_congr {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filterMap_cons, h x List.mem_cons_self,
      filterMap_congr (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem filter_length_le_keys [BEq K] [LawfulBEq K] {l : List (K × V)}
    (hnd : (l.map Prod.fst).Nodup) (ks : List K) :
    (l.filter fun kv => ks.contains kv.1).length ≤ ks.length := by
  have hnd_f : ((l.filter fun kv => ks.contains kv.1).map Prod.fst).Nodup :=
    TableMap.nodup_filter hnd _
  have hsub : ∀ x ∈ (l.filter fun kv => ks.contains kv.1).map Prod.fst, x ∈ ks := by
    intro x hx
    obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp hx
    exact List.mem_of_elem_eq_true (List.mem_filter.mp hkv).2
  have hle : ((l.filter fun kv => ks.contains kv.1).map Prod.fst).length ≤ ks.length := by
    have hnd_sub : ∀ (a b : List K), a.Nodup → (∀ x ∈ a, x ∈ b) → a.length ≤ b.length := by
      intro a
      induction a with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons x xs ih =>
        intro b hnda hsub_a
        have ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnda
        have hx_in : x ∈ b := hsub_a x List.mem_cons_self
        obtain ⟨b₁, b₂, rfl⟩ := List.append_of_mem hx_in
        have hsub_xs : ∀ y ∈ xs, y ∈ b₁ ++ b₂ := by
          intro y hy
          have hyb := hsub_a y (List.mem_cons_of_mem _ hy)
          simp only [List.mem_append, List.mem_cons] at hyb ⊢
          rcases hyb with h1 | rfl | h2
          · exact Or.inl h1
          · exact absurd hy hx_not
          · exact Or.inr h2
        have ih' := ih (b₁ ++ b₂) hxs_nd hsub_xs
        simp only [List.length_cons, List.length_append] at ih' ⊢
        omega
    exact hnd_sub _ ks hnd_f hsub
  simpa using hle

/-- 3/24: SQL soundness of `TableRef.getManyOp`. -/
theorem getMany_sql_sound [BEq K] [LawfulBEq K] (t : TableRef S K V) (ks : List K)
    (hvalid : (t.getManyOp ks).sql.valid = true) :
    (t.getManyOp ks).SqlSound t.Represents := by
  intro s raw hr
  have hlimit : getManyLimit t.codec ks = Scan.limit_max ∧ ks.length ≤ Scan.limit_max ∧
      ∀ k ∈ ks, t.table.admitsKey (t.codec.encodeKey k) = true := by
    have hle : getManyLimit t.codec ks ≤ Scan.limit_max := by
      simp only [getManyOp, Sql.Op.valid, Sql.Scan.valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
      exact hvalid.1.1.1.1.2
    unfold getManyLimit at hle ⊢
    cases hg : (decide (ks.length ≤ Scan.limit_max) &&
        ks.all fun k => t.codec.table.admitsKey (t.codec.encodeKey k)) with
    | false => rw [hg] at hle; exact absurd hle (Nat.not_succ_le_self _)
    | true =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hg
      exact ⟨by simp, hg.1, hg.2⟩
  obtain ⟨hlim, hlen, hkey⟩ := hlimit
  let sc : Sql.Scan := { table := t.table, where_ := keyInWhere t.codec ks, limit := Scan.limit_max }
  have htbl_valid : t.table.valid = true := by
    simp only [getManyOp, Sql.Op.valid, Sql.Scan.valid, Bool.and_eq_true] at hvalid
    exact hvalid.1.1.1.1.1
  have hfilt_perm : (raw.rows t.name |>.filter sc.matches).Perm
      (((t.getMap s).entries.filter fun kv => ks.contains kv.1).map fun kv => t.codec.toRow kv.2) := by
    have h1 := hr.rowsPerm.filter sc.matches
    have hkeys := hr.keysMatch
    have h2 : (((t.getMap s).entries.map fun kv => t.codec.toRow kv.2).filter sc.matches) =
        (((t.getMap s).entries.filter fun kv => ks.contains kv.1).map fun kv => t.codec.toRow kv.2) := by
      generalize (t.getMap s).entries = l at hkeys ⊢
      induction l with
      | nil => rfl
      | cons kv rest ih =>
        have hk1 : kv.1 = t.codec.keyOf kv.2 := hkeys kv List.mem_cons_self
        have hrest : ∀ x ∈ rest, x.1 = t.codec.keyOf x.2 :=
          fun x hx => hkeys x (List.mem_cons_of_mem _ hx)
        simp only [List.map_cons, List.filter_cons]
        have hm : sc.matches (t.codec.toRow kv.2) = ks.contains kv.1 := by
          simp only [sc, Sql.Scan.matches, Option.all_none,
            Bool.and_true, keyInWhere_holds_iff t.codec htbl_valid ks hkey, ← hk1]
        rw [hm]
        cases ks.contains kv.1 <;> simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, ih hrest]
    rw [h2] at h1
    exact h1
  have hrun_len : (raw.rows t.name |>.filter sc.matches).length ≤ Scan.limit_max := by
    rw [hfilt_perm.length_eq, List.length_map]
    exact Nat.le_trans (filter_length_le_keys (t.getMap s).nodup ks) hlen
  have hrun_perm : (sc.run (raw.rows t.name)).Perm
      (((t.getMap s).entries.filter fun kv => ks.contains kv.1).map fun kv => t.codec.toRow kv.2) := by
    simp only [Sql.Scan.run]
    have hms := List.mergeSort_perm (raw.rows t.name |>.filter sc.matches) sc.before
    have htake : ((raw.rows t.name |>.filter sc.matches).mergeSort sc.before).take Scan.limit_max =
        (raw.rows t.name |>.filter sc.matches).mergeSort sc.before :=
      List.take_of_length_le (by rw [hms.length_eq]; exact hrun_len)
    rw [htake]
    exact hms.trans hfilt_perm
  have hrun_perm_vs : (sc.run (raw.rows t.name)).Perm
      ((((t.getMap s).entries.filter fun kv => ks.contains kv.1).map Prod.snd).map t.codec.toRow) := by
    simpa [List.map_map, Function.comp_def] using hrun_perm
  obtain ⟨vs, hdec, hvs_perm⟩ := decodeRows_perm_toRow t.codec hrun_perm_vs
  refine ⟨.rows (sc.run (raw.rows t.name)), ?_, ?_⟩
  · have hop : (t.getManyOp ks).sql = .scan sc := by simp [getManyOp, hlim, sc]
    rw [hop] at hvalid ⊢
    rw [sqlOp_exec_of_valid hvalid (by simpa [Sql.Op.table, sc] using hr.holds)]
    rfl
  · simp only [getManyOp, decodeRowList, hdec, TableMap.getMany]
    change Except.ok (ks.filterMap fun k => vs.find? fun v => t.codec.keyOf v == k) = _
    congr 1
    apply filterMap_congr
    intro k hk_mem
    have huniq : ∀ a ∈ (((t.getMap s).entries.filter fun kv => ks.contains kv.1).map Prod.snd),
        ∀ b ∈ (((t.getMap s).entries.filter fun kv => ks.contains kv.1).map Prod.snd),
        (t.codec.keyOf a == k) = true → (t.codec.keyOf b == k) = true → a = b := by
      intro a ha b hb hka hkb
      obtain ⟨⟨k₁, v₁⟩, hm₁, rfl⟩ := List.mem_map.mp ha
      obtain ⟨⟨k₂, v₂⟩, hm₂, rfl⟩ := List.mem_map.mp hb
      have hm₁' := (List.mem_filter.mp hm₁).1
      have hm₂' := (List.mem_filter.mp hm₂).1
      have hk₁ : k₁ = k := (hr.keysMatch _ hm₁').trans (beq_iff_eq.mp hka)
      have hk₂ : k₂ = k := (hr.keysMatch _ hm₂').trans (beq_iff_eq.mp hkb)
      rw [hk₁] at hm₁'; rw [hk₂] at hm₂'
      have hv₁ := (TableMap.get_some_iff_mem (t.getMap s) k v₁).mpr hm₁'
      have hv₂ := (TableMap.get_some_iff_mem (t.getMap s) k v₂).mpr hm₂'
      rw [hv₁] at hv₂; cases hv₂; rfl
    rw [perm_find?_eq_of_unique_match hvs_perm huniq]
    have hkeys := hr.keysMatch
    have hkc : ks.contains k = true := List.elem_eq_true_of_mem hk_mem
    simp only [TableMap.get]
    generalize (t.getMap s).entries = l at hkeys ⊢
    induction l with
    | nil => rfl
    | cons kv rest ih =>
      have hk1 : kv.1 = t.codec.keyOf kv.2 := hkeys kv List.mem_cons_self
      have hrest : ∀ x ∈ rest, x.1 = t.codec.keyOf x.2 :=
        fun x hx => hkeys x (List.mem_cons_of_mem _ hx)
      simp only [List.filter_cons, List.find?_cons]
      by_cases hkv : kv.1 = k
      · subst hkv
        simp only [hkc, ↓reduceIte, List.map_cons, List.find?_cons, ← hk1, beq_self_eq_true,
          Option.map_some]
      · have hne : (kv.1 == k) = false := beq_eq_false_iff_ne.mpr hkv
        cases ks.contains kv.1 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, hne, ih hrest]
        | true => simp only [↓reduceIte, List.map_cons, List.find?_cons, ← hk1, hne, ih hrest]

/-- 4/24: SQL soundness of `TableRef.countWhereOp`. -/
theorem countWhere_sql_sound (t : TableRef S K V) (w : WhereClause t.codec)
    (hvalid : (t.countWhereOp w).sql.valid = true) :
    (t.countWhereOp w).SqlSound t.Represents := by
  intro s raw hr
  let sc : Sql.Scan := { table := t.table, where_ := w.sql, limit := 0 }
  refine ⟨.count ((raw.rows t.name).filter sc.matches).length, ?_, ?_⟩
  · rw [sqlOp_exec_of_valid hvalid (by simpa [countWhereOp, Sql.Op.table] using hr.holds)]
    rfl
  · simp only [countWhereOp, decodeCount, TableMap.countWhere]
    have hfp := filter_perm_where hr w none .pk 0
    have hlen := hfp.length_eq
    simp only [List.length_map, TableMap.filter, Bool.and_true] at hlen
    exact congrArg Except.ok hlen

/-- 5/24: SQL soundness of `TableRef.existsWhereOp`. -/
theorem existsWhere_sql_sound (t : TableRef S K V) (w : WhereClause t.codec)
    (hvalid : (t.existsWhereOp w).sql.valid = true) :
    (t.existsWhereOp w).SqlSound t.Represents := by
  intro s raw hr
  let sc : Sql.Scan := { table := t.table, where_ := w.sql, limit := 1 }
  refine ⟨.bool ((raw.rows t.name).any sc.matches), ?_, ?_⟩
  · rw [sqlOp_exec_of_valid hvalid (by simpa [existsWhereOp, Sql.Op.table] using hr.holds)]
    rfl
  · simp only [existsWhereOp, decodeBool, TableMap.existsWhere]
    rw [hr.rowsPerm.any_eq, List.any_map]
    congr 1
    generalize (t.getMap s).entries = l
    induction l with
    | nil => rfl
    | cons kv rest ih =>
      simp only [List.any_cons, Function.comp_apply, sc, Sql.Scan.matches,
        Option.all_none, Bool.and_true, w.sound, ih]

private theorem scanCore_sql_sound (t : TableRef S K V) (w : WhereClause t.codec)
    (order : OrderBy t.codec) (after? : Option (KeysetCursor t.codec)) (limit : Nat)
    {s : S} {raw : Sql.State} (hr : t.Represents s raw) :
    let sc : Sql.Scan :=
      { table := t.table, where_ := w.sql, keyset := after?.map (·.bound),
        orderBy := order.specs, limit }
    let pred v := w.eval v && match after? with | none => true | some c => c.eval v
    decodeRows t.codec (sc.run (raw.rows t.name)) =
      .ok ((t.getMap s).scanInOrder pred order.before limit) := by
  intro sc pred
  have hfp := filter_perm_where hr w after? order limit
  have hnd_sub : (((t.getMap s).filter pred).map fun v => t.table.keyOf (t.codec.toRow v)).Nodup := by
    have hsub : ((t.getMap s).filter pred).Sublist ((t.getMap s).entries.map Prod.snd) := by
      simp only [TableMap.filter]
      exact List.filter_sublist.map Prod.snd
    exact (keys_nodup_toRow hr).sublist (hsub.map _)
  have hms := mergeSort_richScan_map_toRow sc order rfl rfl hfp hnd_sub
  simp only [Sql.Scan.run, TableMap.scanInOrder]
  rw [hms, ← List.map_take, decodeRows_map_toRow]

/-- 6/24: SQL soundness of `TableRef.scanWhereOp`. -/
theorem scanWhere_sql_sound (t : TableRef S K V) (w : WhereClause t.codec)
    (order : OrderBy t.codec := .pk) (limit : Nat := Scan.limit_max)
    (hvalid : (t.scanWhereOp w order limit).sql.valid = true) :
    (t.scanWhereOp w order limit).SqlSound t.Represents := by
  intro s raw hr
  let sc : Sql.Scan := { table := t.table, where_ := w.sql, orderBy := order.specs, limit }
  refine ⟨.rows (sc.run (raw.rows t.name)), ?_, ?_⟩
  · rw [sqlOp_exec_of_valid hvalid (by simpa [scanWhereOp, Sql.Op.table] using hr.holds)]
    rfl
  · have h := scanCore_sql_sound t w order none limit hr
    simpa [scanWhereOp, decodeRowList, sc] using h

/-- 7/24: SQL soundness of `TableRef.scanKeysetOp`. -/
theorem scanKeyset_sql_sound {C : Type} (t : TableRef S K V) (w : WhereClause t.codec)
    (order : KeysetOrder t.codec C) (page : KeysetPage C := .first)
    (limit : Nat := Scan.limit_max)
    (hvalid : (t.scanKeysetOp w order page limit).sql.valid = true) :
    (t.scanKeysetOp w order page limit).SqlSound t.Represents := by
  intro s raw hr
  let sc : Sql.Scan :=
    { table := t.table, where_ := w.sql,
      keyset := (order.cursorOfPage page).map (·.bound),
      orderBy := order.toOrderBy.specs, limit }
  refine ⟨.rows (sc.run (raw.rows t.name)), ?_, ?_⟩
  · rw [sqlOp_exec_of_valid hvalid (by simpa [scanKeysetOp, Sql.Op.table] using hr.holds)]
    rfl
  · have h := scanCore_sql_sound t w order.toOrderBy (order.cursorOfPage page) limit hr
    cases page <;> simpa [scanKeysetOp, decodeRowList, sc, TableMap.scanKeyset,
      KeysetOrder.cursorOfPage] using h

private theorem richScan_matchesFilter_toRow {t : TableRef S K V} (f : QueryFilter t)
    (after? : Option (KeysetCursor t.codec)) (order : OrderBy t.codec) (limit : Nat)
    {s : S} {raw : Sql.State} (hr : DbState.Stores raw s) (v : V) :
    ({ table := t.table, keyset := after?.map (·.bound),
       orderBy := order.specs, limit } : Sql.Scan).matchesFilter f.sql raw
      (t.codec.toRow v) =
      (f.eval s v && match after? with | none => true | some c => c.eval v) := by
  simp only [Sql.Scan.matchesFilter, Sql.Scan.matches, Sql.Where.holds, Bool.true_and,
    f.sound raw s hr v]
  cases after? with
  | none => simp
  | some c => simp [c.sound, Bool.and_comm]

private theorem filter_perm_queryFilter {t : TableRef S K V} {s : S} {raw : Sql.State}
    (hr : DbState.Stores raw s) (f : QueryFilter t)
    (after? : Option (KeysetCursor t.codec)) (order : OrderBy t.codec) (limit : Nat) :
    let sc : Sql.Scan :=
      { table := t.table, keyset := after?.map (·.bound),
        orderBy := order.specs, limit }
    let pred v := f.eval s v && match after? with | none => true | some c => c.eval v
    (raw.rows t.name |>.filter (sc.matchesFilter f.sql raw)).Perm
      (((t.getMap s).filter pred).map t.codec.toRow) := by
  intro sc pred
  have hrep := t.stores_get raw s hr
  have h1 := hrep.rowsPerm.filter (sc.matchesFilter f.sql raw)
  have h2 : (((t.getMap s).entries.map fun kv => t.codec.toRow kv.2).filter
        (sc.matchesFilter f.sql raw)) =
      (((t.getMap s).filter pred).map t.codec.toRow) := by
    simp only [TableMap.filter]
    generalize (t.getMap s).entries = l
    induction l with
    | nil => rfl
    | cons kv rest ih =>
      simp only [List.map_cons, List.filter_cons]
      have hm : sc.matchesFilter f.sql raw (t.codec.toRow kv.2) = pred kv.2 :=
        richScan_matchesFilter_toRow f after? order limit hr kv.2
      rw [hm]
      cases pred kv.2 <;> simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, ih]
  rw [h2] at h1
  exact h1

/-- SQL soundness of `TableRef.countFilterOp`. -/
theorem countFilter_sql_sound (t : TableRef S K V) (f : QueryFilter t)
    (hvalid : (t.countFilterOp f).sql.valid = true) :
    (t.countFilterOp f).SqlSound (fun s raw => DbState.Stores raw s) := by
  intro s raw hr
  let sc : Sql.Scan := { table := t.table, limit := 0 }
  refine ⟨.count ((raw.rows t.name).filter (sc.matchesFilter f.sql raw)).length, ?_, ?_⟩
  · rw [sqlOp_exec_of_valid hvalid
      (by simpa [countFilterOp, Sql.Op.table] using (t.stores_get raw s hr).holds)
      (hextra := by simpa [countFilterOp, Sql.Op.extraTables] using f.holdsSub raw s hr)]
    rfl
  · simp only [countFilterOp, decodeCount, TableMap.countWhere]
    have hfp := filter_perm_queryFilter hr f none .pk 0
    have hlen := hfp.length_eq
    simp only [List.length_map, TableMap.filter, Bool.and_true] at hlen
    exact congrArg Except.ok hlen

/-- SQL soundness of `TableRef.existsFilterOp`. -/
theorem existsFilter_sql_sound (t : TableRef S K V) (f : QueryFilter t)
    (hvalid : (t.existsFilterOp f).sql.valid = true) :
    (t.existsFilterOp f).SqlSound (fun s raw => DbState.Stores raw s) := by
  intro s raw hr
  let sc : Sql.Scan := { table := t.table, limit := 1 }
  refine ⟨.bool ((raw.rows t.name).any (sc.matchesFilter f.sql raw)), ?_, ?_⟩
  · rw [sqlOp_exec_of_valid hvalid
      (by simpa [existsFilterOp, Sql.Op.table] using (t.stores_get raw s hr).holds)
      (hextra := by simpa [existsFilterOp, Sql.Op.extraTables] using f.holdsSub raw s hr)]
    rfl
  · simp only [existsFilterOp, decodeBool, TableMap.existsWhere]
    rw [(t.stores_get raw s hr).rowsPerm.any_eq, List.any_map]
    congr 1
    generalize (t.getMap s).entries = l
    induction l with
    | nil => rfl
    | cons kv rest ih =>
      simp only [List.any_cons, Function.comp_apply, sc, Sql.Scan.matchesFilter, Sql.Scan.matches,
        Sql.Where.holds, Option.all_none, Bool.and_true, Bool.true_and, f.sound raw s hr, ih]

private theorem scanFilterCore_sql_sound (t : TableRef S K V) (f : QueryFilter t)
    (order : OrderBy t.codec) (after? : Option (KeysetCursor t.codec)) (limit : Nat)
    {s : S} {raw : Sql.State} (hr : DbState.Stores raw s) :
    let sc : Sql.Scan :=
      { table := t.table, keyset := after?.map (·.bound),
        orderBy := order.specs, limit }
    let pred v := f.eval s v && match after? with | none => true | some c => c.eval v
    decodeRows t.codec (sc.runFilter f.sql raw (raw.rows t.name)) =
      .ok ((t.getMap s).scanInOrder pred order.before limit) := by
  intro sc pred
  have hrep := t.stores_get raw s hr
  have hfp := filter_perm_queryFilter hr f after? order limit
  have hnd_sub : (((t.getMap s).filter pred).map fun v => t.table.keyOf (t.codec.toRow v)).Nodup := by
    have hsub : ((t.getMap s).filter pred).Sublist ((t.getMap s).entries.map Prod.snd) := by
      simp only [TableMap.filter]
      exact List.filter_sublist.map Prod.snd
    exact (keys_nodup_toRow hrep).sublist (hsub.map _)
  have hms := mergeSort_richScan_map_toRow sc order rfl rfl hfp hnd_sub
  simp only [Sql.Scan.runFilter, TableMap.scanInOrder]
  rw [hms, ← List.map_take, decodeRows_map_toRow]

/-- SQL soundness of `TableRef.scanFilterOp`. -/
theorem scanFilter_sql_sound (t : TableRef S K V) (f : QueryFilter t)
    (order : OrderBy t.codec := .pk) (limit : Nat := Scan.limit_max)
    (hvalid : (t.scanFilterOp f order limit).sql.valid = true) :
    (t.scanFilterOp f order limit).SqlSound (fun s raw => DbState.Stores raw s) := by
  intro s raw hr
  let sc : Sql.Scan := { table := t.table, orderBy := order.specs, limit }
  refine ⟨.rows (sc.runFilter f.sql raw (raw.rows t.name)), ?_, ?_⟩
  · rw [sqlOp_exec_of_valid hvalid
      (by simpa [scanFilterOp, Sql.Op.table] using (t.stores_get raw s hr).holds)
      (hextra := by simpa [scanFilterOp, Sql.Op.extraTables] using f.holdsSub raw s hr)]
    rfl
  · have h := scanFilterCore_sql_sound t f order none limit hr
    simpa [scanFilterOp, decodeRowList, sc] using h

/-- SQL soundness of `TableRef.scanKeysetFilterOp`. -/
theorem scanKeysetFilter_sql_sound {C : Type} (t : TableRef S K V) (f : QueryFilter t)
    (order : KeysetOrder t.codec C) (page : KeysetPage C := .first)
    (limit : Nat := Scan.limit_max)
    (hvalid : (t.scanKeysetFilterOp f order page limit).sql.valid = true) :
    (t.scanKeysetFilterOp f order page limit).SqlSound (fun s raw => DbState.Stores raw s) := by
  intro s raw hr
  let sc : Sql.Scan :=
    { table := t.table,
      keyset := (order.cursorOfPage page).map (·.bound),
      orderBy := order.toOrderBy.specs, limit }
  refine ⟨.rows (sc.runFilter f.sql raw (raw.rows t.name)), ?_, ?_⟩
  · rw [sqlOp_exec_of_valid hvalid
      (by simpa [scanKeysetFilterOp, Sql.Op.table] using (t.stores_get raw s hr).holds)
      (hextra := by simpa [scanKeysetFilterOp, Sql.Op.extraTables] using f.holdsSub raw s hr)]
    rfl
  · have h := scanFilterCore_sql_sound t f order.toOrderBy (order.cursorOfPage page) limit hr
    cases page <;> simpa [scanKeysetFilterOp, decodeRowList, sc, TableMap.scanKeyset,
      KeysetOrder.cursorOfPage] using h

private theorem agg_vals_perm (t : TableRef S K V) (w : WhereClause t.codec)
    (col : Column t.codec Int64) (henc : col.encode = ColumnValue.toValue)
    {s : S} {raw : Sql.State} (hr : t.Represents s raw) :
    let sc : Sql.Scan := { table := t.table, where_ := w.sql, limit := 0 }
    ((raw.rows t.name |>.filter sc.matches).filterMap fun r =>
      match r.getD col.index .null with | .int i => some i | _ => none).Perm
      (((t.getMap s).filter w.eval).map col.get) := by
  intro sc
  have hfp := filter_perm_where hr w none .pk 0
  simp only [Bool.and_true] at hfp
  have hf := hfp.filterMap fun r => match r.getD col.index .null with | .int i => some i | _ => none
  have hmap : (((t.getMap s).filter w.eval).map t.codec.toRow).filterMap
      (fun r => match r.getD col.index .null with | .int i => some i | _ => none) =
      ((t.getMap s).filter w.eval).map col.get := by
    generalize ((t.getMap s).filter w.eval) = l
    induction l with
    | nil => rfl
    | cons v rest ih =>
      simp only [List.map_cons, List.filterMap_cons, col.get_encode, henc, ColumnValue.toValue_scalar,
        Scalar.toValue_int64, ih]
  rw [hmap] at hf
  exact hf

private theorem agg_overflows_eq (t : TableRef S K V) (w : WhereClause t.codec)
    (col : Column t.codec Int64) (fn : AggFn) {s : S} {raw : Sql.State}
    (hp : (aggInts { table := t.table, where_ := w.sql, limit := 0 } col.index (raw.rows t.name)).Perm
      (((t.getMap s).filter w.eval).map col.get))
    (hfn : ∀ (sc : Sql.Scan) c rows, (Sql.Op.aggregate sc fn c).overflows rows =
      !fitsInt64 ((aggInts sc c rows).foldl (fun acc x => acc + x.toInt) 0)) :
    (Sql.Op.aggregate { table := t.table, where_ := w.sql, limit := 0 } fn col.index).overflows
        (raw.rows (Sql.Op.aggregate { table := t.table, where_ := w.sql, limit := 0 } fn col.index).table.name) =
      !fitsInt64 ((t.getMap s).sumExact w.eval col.get) := by
  rw [hfn]
  have h := foldl_perm (fun (acc : Int) (x : Int64) => acc + x.toInt) (fun _ _ _ => by omega) hp 0
  rw [List.foldl_map] at h
  simp only [Sql.Op.table, TableMap.sumExact]
  rw [h]

/-- 9/24: SQL soundness of `TableRef.sumWhereOp`. -/
theorem sumWhere_sql_sound (t : TableRef S K V) (w : WhereClause t.codec)
    (col : Column t.codec Int64)
    (hvalid : (t.sumWhereOp w col).sql.valid = true)
    (henc : col.encode = ColumnValue.toValue := by rfl) :
    (t.sumWhereOp w col).SqlSoundOrFails t.Represents := by
  intro s raw hr
  let sc : Sql.Scan := { table := t.table, where_ := w.sql, limit := 0 }
  let vals := (raw.rows t.name |>.filter sc.matches).filterMap fun r =>
    match r.getD col.index .null with | .int i => some i | _ => none
  have hp := agg_vals_perm t w col henc hr
  have hov : (t.sumWhereOp w col).sql.overflows (raw.rows (t.sumWhereOp w col).sql.table.name) =
      (t.sumWhereOp w col).fails s := agg_overflows_eq t w col .sum hp (by intro _ _ _; rfl)
  refine ⟨fun hf => sqlOp_exec_of_overflows (hov.trans hf), fun hf => ?_⟩
  refine ⟨.agg (.sum (vals.foldl (· + ·) 0)), ?_, ?_⟩
  · rw [sqlOp_exec_of_valid hvalid
      (by simpa [sumWhereOp, Sql.Op.table] using hr.holds) (hov.trans hf)]
    rfl
  · simp only [sumWhereOp, TableMap.sumWhere]
    have hf := foldl_perm (· + ·) int64_add_right_comm hp 0
    rw [List.foldl_map] at hf
    exact congrArg Except.ok hf

/-- 10/24: SQL soundness of `TableRef.minWhereOp`. -/
theorem minWhere_sql_sound (t : TableRef S K V) (w : WhereClause t.codec)
    (col : Column t.codec Int64)
    (hvalid : (t.minWhereOp w col).sql.valid = true)
    (henc : col.encode = ColumnValue.toValue := by rfl) :
    (t.minWhereOp w col).SqlSound t.Represents := by
  intro s raw hr
  let sc : Sql.Scan := { table := t.table, where_ := w.sql, limit := 0 }
  let vals := (raw.rows t.name |>.filter sc.matches).filterMap fun r =>
    match r.getD col.index .null with | .int i => some i | _ => none
  refine ⟨.agg (.opt (vals.foldl minInt64Step none)), ?_, ?_⟩
  · rw [sqlOp_exec_of_valid hvalid (by simpa [minWhereOp, Sql.Op.table] using hr.holds)]
    rfl
  · simp only [minWhereOp, TableMap.minWhere]
    have hp := agg_vals_perm t w col henc hr
    have hf := foldl_perm minInt64Step minInt64Step_right_comm hp none
    rw [List.foldl_map] at hf
    exact congrArg Except.ok hf

/-- 11/24: SQL soundness of `TableRef.maxWhereOp`. -/
theorem maxWhere_sql_sound (t : TableRef S K V) (w : WhereClause t.codec)
    (col : Column t.codec Int64)
    (hvalid : (t.maxWhereOp w col).sql.valid = true)
    (henc : col.encode = ColumnValue.toValue := by rfl) :
    (t.maxWhereOp w col).SqlSound t.Represents := by
  intro s raw hr
  let sc : Sql.Scan := { table := t.table, where_ := w.sql, limit := 0 }
  let vals := (raw.rows t.name |>.filter sc.matches).filterMap fun r =>
    match r.getD col.index .null with | .int i => some i | _ => none
  refine ⟨.agg (.opt (vals.foldl maxInt64Step none)), ?_, ?_⟩
  · rw [sqlOp_exec_of_valid hvalid (by simpa [maxWhereOp, Sql.Op.table] using hr.holds)]
    rfl
  · simp only [maxWhereOp, TableMap.maxWhere]
    have hp := agg_vals_perm t w col henc hr
    have hf := foldl_perm maxInt64Step maxInt64Step_right_comm hp none
    rw [List.foldl_map] at hf
    exact congrArg Except.ok hf

/-- 12/24: SQL soundness of `TableRef.avgWhereOp`. -/
theorem avgWhere_sql_sound (t : TableRef S K V) (w : WhereClause t.codec)
    (col : Column t.codec Int64)
    (hvalid : (t.avgWhereOp w col).sql.valid = true)
    (henc : col.encode = ColumnValue.toValue := by rfl) :
    (t.avgWhereOp w col).SqlSoundOrFails t.Represents := by
  intro s raw hr
  let sc : Sql.Scan := { table := t.table, where_ := w.sql, limit := 0 }
  let vals := (raw.rows t.name |>.filter sc.matches).filterMap fun r =>
    match r.getD col.index .null with | .int i => some i | _ => none
  have hp : vals.Perm (((t.getMap s).filter w.eval).map col.get) := agg_vals_perm t w col henc hr
  have hov : (t.avgWhereOp w col).sql.overflows (raw.rows (t.avgWhereOp w col).sql.table.name) =
      (t.avgWhereOp w col).fails s := agg_overflows_eq t w col .avg hp (by intro _ _ _; rfl)
  refine ⟨fun hf => sqlOp_exec_of_overflows (hov.trans hf), fun hf => ?_⟩
  refine ⟨.agg (.avg (if vals.isEmpty then none else some (vals.foldl (· + ·) 0, vals.length))),
    ?_, ?_⟩
  · rw [sqlOp_exec_of_valid hvalid
      (by simpa [avgWhereOp, Sql.Op.table] using hr.holds) (hov.trans hf)]
    rfl
  · simp only [avgWhereOp, TableMap.avgWhere]
    have hlen : vals.length = ((t.getMap s).filter w.eval).length := by
      have h := hp.length_eq
      rw [List.length_map] at h
      exact h
    have hemp : vals.isEmpty = ((t.getMap s).filter w.eval).isEmpty := by
      cases h1 : vals.isEmpty <;> cases h2 : ((t.getMap s).filter w.eval).isEmpty <;> try rfl
      · have hz := List.isEmpty_iff_length_eq_zero.mp h2
        have := List.isEmpty_iff_length_eq_zero.mpr (hlen.trans hz); simp_all
      · have hz := List.isEmpty_iff_length_eq_zero.mp h1
        have := List.isEmpty_iff_length_eq_zero.mpr (hlen.symm.trans hz); simp_all
    have hsum : vals.foldl (· + ·) 0 = ((t.getMap s).filter w.eval).foldl (fun acc v => acc + col.get v) 0 := by
      have h := foldl_perm (· + ·) int64_add_right_comm hp 0
      rw [List.foldl_map] at h
      exact h
    rw [hemp, hlen, hsum]

private theorem nat_compare_swap (a b : Nat) : Ord.compare b a = (Ord.compare a b).swap := by
  by_cases h1 : a < b
  · have h2 : ¬ b < a := by omega
    have h3 : b ≠ a := by omega
    simp [Ord.compare, compareOfLessAndEq, h1, h2, h3]
  · by_cases h2 : a = b
    · subst h2; simp [Ord.compare, compareOfLessAndEq]
    · have h3 : b < a := by omega
      simp [Ord.compare, compareOfLessAndEq, h1, h2, h3]

private theorem groupOrder_compare_swap (o : GroupOrder) (a b : Value × Nat) :
    o.compare b a = (o.compare a b).swap := by
  cases o
  · exact valueCompare_swap a.1 b.1
  · exact valueCompare_swap b.1 a.1
  · simp only [GroupOrder.compare, Ordering.swap_then]
    rw [nat_compare_swap b.2 a.2, valueCompare_swap a.1 b.1]
  · simp only [GroupOrder.compare, Ordering.swap_then]
    rw [nat_compare_swap a.2 b.2, valueCompare_swap a.1 b.1]

private theorem groupOrder_before_total (o : GroupOrder) (a b : Value × Nat) :
    (o.before a b || o.before b a) = true := by
  simp only [GroupOrder.before, groupOrder_compare_swap o a b]
  cases o.compare a b <;> rfl

private theorem nat_compare_eq_lt (m n : Nat) : Ord.compare m n = .lt ↔ m < n := by
  simp only [Ord.compare, compareOfLessAndEq]
  split
  · simp_all
  · split <;> simp_all

private theorem nat_compare_eq_eq (m n : Nat) : Ord.compare m n = .eq ↔ m = n := by
  simp only [Ord.compare, compareOfLessAndEq]
  split
  · constructor
    · intro h; cases h
    · intro h; omega
  · split <;> simp_all

private theorem nat_compare_then_trans {x y z : Nat} {u v w : Value}
    (h1 : ((Ord.compare x y).then (u.compare v)).isLE = true)
    (h2 : ((Ord.compare y z).then (v.compare w)).isLE = true) :
    ((Ord.compare x z).then (u.compare w)).isLE = true := by
  cases hxy : Ord.compare x y <;> cases hyz : Ord.compare y z
  · have : x < z := Nat.lt_trans ((nat_compare_eq_lt x y).mp hxy) ((nat_compare_eq_lt y z).mp hyz)
    rw [(nat_compare_eq_lt x z).mpr this]; rfl
  · have : x < z := (nat_compare_eq_eq y z).mp hyz ▸ (nat_compare_eq_lt x y).mp hxy
    rw [(nat_compare_eq_lt x z).mpr this]; rfl
  · rw [hyz] at h2; simp at h2
  · have : x < z := (nat_compare_eq_eq x y).mp hxy ▸ (nat_compare_eq_lt y z).mp hyz
    rw [(nat_compare_eq_lt x z).mpr this]; rfl
  · have hxz : x = z := ((nat_compare_eq_eq x y).mp hxy).trans ((nat_compare_eq_eq y z).mp hyz)
    rw [hxy] at h1; rw [hyz] at h2; rw [(nat_compare_eq_eq x z).mpr hxz]
    exact valueCompare_trans h1 h2
  · rw [hyz] at h2; simp at h2
  · rw [hxy] at h1; simp at h1
  · rw [hxy] at h1; simp at h1
  · rw [hxy] at h1; simp at h1

private theorem groupOrder_before_trans (o : GroupOrder) (a b c : Value × Nat)
    (h1 : o.before a b = true) (h2 : o.before b c = true) :
    o.before a c = true := by
  have isLE_iff : ∀ x y, o.before x y = true ↔ (o.compare x y).isLE = true := by
    intro x y; simp only [GroupOrder.before]; cases o.compare x y <;> simp
  rw [isLE_iff] at h1 h2 ⊢
  cases o <;> simp only [GroupOrder.compare] at h1 h2 ⊢
  · exact valueCompare_trans h1 h2
  · exact valueCompare_trans h2 h1
  · cases hab : Ord.compare b.2 a.2 <;> cases hbc : Ord.compare c.2 b.2
    · rw [(nat_compare_eq_lt c.2 a.2).mpr
        (Nat.lt_trans ((nat_compare_eq_lt c.2 b.2).mp hbc) ((nat_compare_eq_lt b.2 a.2).mp hab))]; rfl
    · rw [(nat_compare_eq_lt c.2 a.2).mpr
        ((nat_compare_eq_eq c.2 b.2).mp hbc ▸ (nat_compare_eq_lt b.2 a.2).mp hab)]; rfl
    · rw [hbc] at h2; simp at h2
    · rw [(nat_compare_eq_lt c.2 a.2).mpr
        ((nat_compare_eq_eq b.2 a.2).mp hab ▸ (nat_compare_eq_lt c.2 b.2).mp hbc)]; rfl
    · rw [hab] at h1; rw [hbc] at h2
      rw [(nat_compare_eq_eq c.2 a.2).mpr
        (((nat_compare_eq_eq c.2 b.2).mp hbc).trans ((nat_compare_eq_eq b.2 a.2).mp hab))]
      exact valueCompare_trans h1 h2
    · rw [hbc] at h2; simp at h2
    · rw [hab] at h1; simp at h1
    · rw [hab] at h1; simp at h1
    · rw [hab] at h1; simp at h1
  · exact nat_compare_then_trans h1 h2

private theorem groupOrder_before_antisymm (o : GroupOrder) (a b : Value × Nat)
    (h1 : o.before a b = true) (h2 : o.before b a = true) :
    a.1 = b.1 := by
  simp only [GroupOrder.before] at h1 h2
  rw [groupOrder_compare_swap] at h2
  have heq : o.compare a b = .eq := by
    cases h : o.compare a b <;> simp_all
  cases o <;> simp only [GroupOrder.compare, Ordering.then_eq_eq] at heq
  · exact (valueCompare_eq_iff a.1 b.1).mp heq
  · exact ((valueCompare_eq_iff b.1 a.1).mp heq).symm
  · exact (valueCompare_eq_iff a.1 b.1).mp heq.2
  · exact (valueCompare_eq_iff a.1 b.1).mp heq.2

private theorem mergeSort_groupOrder_map {β : Type} (o : GroupOrder) (enc : β → Value)
    {gs : List (Value × Nat)} {bs : List (β × Nat)}
    (hperm : gs.Perm (bs.map fun p => (enc p.1, p.2)))
    (hnd : (gs.map Prod.fst).Nodup) :
    gs.mergeSort o.before = (bs.mergeSort (o.beforeOn enc)).map fun p => (enc p.1, p.2) := by
  have hp1 := List.mergeSort_perm gs o.before
  have hp2 := List.mergeSort_perm bs (o.beforeOn enc)
  have hperm' : (gs.mergeSort o.before).Perm
      ((bs.mergeSort (o.beforeOn enc)).map fun p => (enc p.1, p.2)) :=
    (hp1.trans hperm).trans (hp2.symm.map _)
  have hnd' : ((gs.mergeSort o.before).map Prod.fst).Nodup := (hp1.map Prod.fst).nodup_iff.mpr hnd
  have hs1 : (gs.mergeSort o.before).Pairwise (fun a b => o.before a b = true) :=
    List.pairwise_mergeSort (le := o.before)
      (fun a b c h1 h2 => groupOrder_before_trans o a b c h1 h2)
      (fun a b => by simpa using groupOrder_before_total o a b) gs
  have hs_bs : (bs.mergeSort (o.beforeOn enc)).Pairwise (fun a b => o.beforeOn enc a b = true) :=
    List.pairwise_mergeSort (le := o.beforeOn enc)
      (fun a b c h1 h2 => groupOrder_before_trans o _ _ _ h1 h2)
      (fun a b => by simpa [GroupOrder.beforeOn] using groupOrder_before_total o (enc a.1, a.2) (enc b.1, b.2)) bs
  have hs2 : ((bs.mergeSort (o.beforeOn enc)).map fun p => (enc p.1, p.2)).Pairwise
      (fun a b => o.before a b = true) :=
    List.pairwise_map.mpr (hs_bs.imp fun h => h)
  exact eq_of_sorted_perm (key := Prod.fst) (groupOrder_before_antisymm o) hperm' hnd' hs1 hs2

/-- SQL soundness of `TableRef.countByOp`. -/
theorem countBy_sql_sound {β : Type} [ColumnValue β] [BEq β] [LawfulBEq β]
    (t : TableRef S K V) (col : Column t.codec β)
    (w : WhereClause t.codec := .true_)
    (order : GroupOrder := .keyAsc) (limit : Nat := Scan.limit_max)
    (hvalid : (t.countByOp col w order limit).sql.valid = true)
    (henc : col.encode = ColumnValue.toValue := by rfl) :
    (t.countByOp col w order limit).SqlSound t.Represents := by
  intro s raw hr
  let sc : Sql.Scan := { table := t.table, where_ := w.sql, limit }
  let rawKeys := (raw.rows t.name |>.filter sc.matches).map (·.getD col.index .null)
  let rawGs := ((TableMap.groupCountsOf Value.compare rawKeys).mergeSort order.before).take limit
  let keyCmp : β → β → Ordering := fun a b => Value.compare (col.encode a) (col.encode b)
  haveI : Std.TransCmp Value.compare :=
    { eq_swap := fun {a b} => valueCompare_swap b a, isLE_trans := valueCompare_trans }
  haveI : Std.LawfulEqCmp Value.compare :=
    { compare_self := fun {_} => (valueCompare_eq_iff _ _).mpr rfl
      eq_of_compare := fun h => (valueCompare_eq_iff _ _).mp h }
  have hinj : ∀ a b : β, col.encode a = col.encode b → a = b := by
    intro a b hab
    rw [henc] at hab
    have h1 := congrArg (ColumnValue.ofValue (α := β)) hab
    rw [ColumnValue.ofValue_toValue, ColumnValue.ofValue_toValue] at h1
    exact Option.some.inj h1
  haveI : Std.TransCmp keyCmp :=
    { eq_swap := fun {a b} => valueCompare_swap (col.encode b) (col.encode a)
      isLE_trans := fun h1 h2 => valueCompare_trans h1 h2 }
  haveI : Std.LawfulEqCmp keyCmp :=
    { compare_self := fun {_} => (valueCompare_eq_iff _ _).mpr rfl
      eq_of_compare := fun h => hinj _ _ ((valueCompare_eq_iff _ _).mp h) }
  refine ⟨.groupCounts rawGs, ?_, ?_⟩
  · rw [sqlOp_exec_of_valid hvalid (by simpa [countByOp, Sql.Op.table] using hr.holds)]
    rfl
  · have hfp := filter_perm_where hr w none .pk limit
    simp only [Bool.and_true] at hfp
    have hkeys_perm : rawKeys.Perm ((((t.getMap s).filter w.eval).map col.get).map col.encode) := by
      have hm := hfp.map (·.getD col.index .null)
      have hmap : (((t.getMap s).filter w.eval).map t.codec.toRow).map (·.getD col.index .null) =
          (((t.getMap s).filter w.eval).map col.get).map col.encode := by
        simp only [List.map_map, Function.comp_def, col.get_encode]
      exact hmap ▸ hm
    have hgp : (TableMap.groupCountsOf Value.compare rawKeys).Perm
        ((TableMap.groupCountsOf keyCmp (((t.getMap s).filter w.eval).map col.get)).map
          fun p => (col.encode p.1, p.2)) :=
      (TableMap.groupCountsOf_perm Value.compare hkeys_perm).trans
        (TableMap.groupCountsOf_map_inj_perm keyCmp Value.compare hinj _)
    have hms := mergeSort_groupOrder_map order col.encode hgp
      (TableMap.groupCountsOf_nodup_fst Value.compare rawKeys)
    have htake : rawGs = (((t.getMap s).countBy w.eval col.get keyCmp
        (order.beforeOn col.encode) limit).map fun p => (col.encode p.1, p.2)) := by
      simp only [rawGs, TableMap.countBy, hms, List.map_take]
    simp only [countByOp]
    rw [htake]
    generalize ((t.getMap s).countBy w.eval col.get keyCmp (order.beforeOn col.encode) limit) = out
    rw [henc]
    induction out with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨b, n⟩
      simp only [List.map_cons, List.mapM_cons, ColumnValue.ofValue_toValue, bind, Except.bind,
        pure, Except.pure, ih]

private theorem delete_eq_self_of_not_contains [BEq K] [LawfulBEq K] {m : TableMap K V} {k : K}
    (hc : m.contains k = false) : (m.delete k).entries = m.entries := by
  have hnone : m.get k = none := by
    cases h : m.get k with
    | none => rfl
    | some v => simp [TableMap.contains, h] at hc
  have hnotmem : ∀ kv ∈ m.entries, kv.1 ≠ k := by
    intro kv hkv heq
    have hget := (TableMap.get_some_iff_mem m k kv.2).mpr (heq ▸ hkv)
    rw [hnone] at hget; cases hget
  simp only [TableMap.delete]
  generalize m.entries = l at hnotmem ⊢
  induction l with
  | nil => rfl
  | cons kv rest ih =>
    have h1 := hnotmem kv List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.1 ≠ k := fun x hx => hnotmem x (List.mem_cons_of_mem _ hx)
    simp [beq_eq_false_iff_ne.mpr h1, ih hrest]

private theorem keysMatch_upsert [BEq K] [LawfulBEq K] {t : TableRef S K V} {m : TableMap K V}
    (hk : ∀ kv ∈ m.entries, kv.1 = t.codec.keyOf kv.2) {k : K} {v : V}
    (hkv : k = t.codec.keyOf v) :
    ∀ kv ∈ (m.upsert k v).entries, kv.1 = t.codec.keyOf kv.2 := by
  intro kv hmem
  simp only [TableMap.upsert, List.mem_cons, TableMap.delete, List.mem_filter] at hmem
  rcases hmem with rfl | ⟨hm, _⟩
  · exact hkv
  · exact hk kv hm

/-- 13/24: SQL soundness of `TableRef.insertOp` (exact equality, zero `hnoclash`). -/
theorem insert_sql_sound [BEq K] [LawfulBEq K] (t : TableRef S K V) (v : V)
    (hvalid : (t.insertOp v).sql.valid = true) :
    (t.insertOp v).SqlSoundOn t := by
  intro s raw hr
  have hany : (raw.rows t.name).any (t.table.hasKey (t.table.keyOf (t.codec.toRow v))) =
      (t.getMap s).contains (t.codec.keyOf v) := by
    rw [← t.codec.encodeKey_keyOf]; exact any_hasKey_eq hr (t.codec.keyOf v)
  have hcl := clashes_raw_eq hr v
  have hexec := sqlOp_exec_of_valid (o := (t.insertOp v).sql) (raw := raw)
    hvalid (by simpa [insertOp, Sql.Op.table] using hr.holds)
  by_cases hclash : t.clashes (t.getMap s) v = true
  · refine ⟨.bool false, raw.setRows t.name (raw.rows t.name), t.getMap s, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hexec]; simp [insertOp, Sql.Op.toResult, Sql.Op.onState, Sql.Op.writes, Sql.Op.table,
        hany, hcl, hclash]
    · simp [insertOp, decodeBool, hclash]
    · simp [insertOp, hclash]
    · simp only [insertOp, hclash, ↓reduceIte]
      exact {
        holds := by rw [db_holds_setRows]; exact hr.holds
        keysMatch := hr.keysMatch
        rowsPerm := by rw [Sql.State.rows_setRows_same raw t.name _ hr.holds]; exact hr.rowsPerm
      }
    · exact db_holds_setRows raw t.name _
    · exact fun n hn => Sql.State.rows_setRows_other raw t.name _ hn
  · have hclashF : t.clashes (t.getMap s) v = false := Bool.eq_false_iff.mpr hclash
    cases hc : (t.getMap s).contains (t.codec.keyOf v) with
    | true =>
      refine ⟨.bool false, raw.setRows t.name (raw.rows t.name), t.getMap s, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hexec]; simp [insertOp, Sql.Op.toResult, Sql.Op.onState, Sql.Op.writes, Sql.Op.table,
          hany, hcl, hclashF, hc]
      · simp [insertOp, decodeBool, hclashF, TableMap.insert, hc]
      · simp [insertOp, hclashF, TableMap.insert, hc]
      · simp only [insertOp, hclashF, TableMap.insert, hc, Bool.false_eq_true, ↓reduceIte,
          TableRef.set_get]
        exact {
          holds := by rw [db_holds_setRows]; exact hr.holds
          keysMatch := hr.keysMatch
          rowsPerm := by rw [Sql.State.rows_setRows_same raw t.name _ hr.holds]; exact hr.rowsPerm
        }
      · exact db_holds_setRows raw t.name _
      · exact fun n hn => Sql.State.rows_setRows_other raw t.name _ hn
    | false =>
      let m' := (t.getMap s).upsert (t.codec.keyOf v) v
      let rows' := t.table.insertSorted (t.codec.toRow v) (raw.rows t.name)
      refine ⟨.bool true, raw.setRows t.name rows', m', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hexec]; simp [insertOp, rows', Sql.Op.toResult, Sql.Op.onState, Sql.Op.writes,
          Sql.Op.table, hany, hcl, hclashF, hc]
      · simp [insertOp, decodeBool, hclashF, TableMap.insert, hc]
      · simp [insertOp, hclashF, TableMap.insert, hc, m']
      · simp only [insertOp, hclashF, TableMap.insert, hc, Bool.false_eq_true, ↓reduceIte]
        refine {
          holds := by rw [db_holds_setRows]; exact hr.holds
          keysMatch := by rw [t.get_set]; exact keysMatch_upsert hr.keysMatch rfl
          rowsPerm := ?_
        }
        rw [Sql.State.rows_setRows_same raw t.name _ hr.holds, t.get_set]
        have hdel := delete_eq_self_of_not_contains hc
        simp only [TableMap.upsert, List.map_cons, hdel]
        exact (Table.insertSorted_perm t.table _ _).trans (hr.rowsPerm.cons _)
      · exact db_holds_setRows raw t.name _
      · exact fun n hn => Sql.State.rows_setRows_other raw t.name _ hn

/-- 14/24: SQL soundness of `TableRef.upsertOp` (exact equality, zero `hnoclash`). -/
theorem upsert_sql_sound [BEq K] [LawfulBEq K] (t : TableRef S K V) (v : V)
    (hvalid : (t.upsertOp v).sql.valid = true) :
    (t.upsertOp v).SqlSoundOn t := by
  intro s raw hr
  have hcl := clashes_raw_eq hr v
  have hexec := sqlOp_exec_of_valid (o := (t.upsertOp v).sql) (raw := raw)
    hvalid (by simpa [upsertOp, Sql.Op.table] using hr.holds)
  by_cases hclash : t.clashes (t.getMap s) v = true
  · refine ⟨.bool false, raw.setRows t.name (raw.rows t.name), t.getMap s, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hexec]; simp [upsertOp, Sql.Op.toResult, Sql.Op.onState, Sql.Op.writes, Sql.Op.table,
        hcl, hclash]
    · simp [upsertOp, decodeBool, hclash]
    · simp [upsertOp, hclash]
    · simp only [upsertOp, hclash, ↓reduceIte]
      exact {
        holds := by rw [db_holds_setRows]; exact hr.holds
        keysMatch := hr.keysMatch
        rowsPerm := by rw [Sql.State.rows_setRows_same raw t.name _ hr.holds]; exact hr.rowsPerm
      }
    · exact db_holds_setRows raw t.name _
    · exact fun n hn => Sql.State.rows_setRows_other raw t.name _ hn
  · have hclashF : t.clashes (t.getMap s) v = false := Bool.eq_false_iff.mpr hclash
    let rows' := t.table.insertSorted (t.codec.toRow v)
      (t.table.without (t.table.keyOf (t.codec.toRow v)) (raw.rows t.name))
    refine ⟨.bool true, raw.setRows t.name rows',
      (t.getMap s).upsert (t.codec.keyOf v) v, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hexec]; simp [upsertOp, rows', Sql.Op.toResult, Sql.Op.onState, Sql.Op.writes,
        Sql.Op.table, hcl, hclashF]
    · simp [upsertOp, decodeBool, hclashF]
    · simp [upsertOp, hclashF]
    · simp only [upsertOp, hclashF, Bool.false_eq_true, ↓reduceIte]
      refine {
        holds := by rw [db_holds_setRows]; exact hr.holds
        keysMatch := by rw [t.get_set]; exact keysMatch_upsert hr.keysMatch rfl
        rowsPerm := ?_
      }
      rw [Sql.State.rows_setRows_same raw t.name _ hr.holds, t.get_set]
      have hw : (t.table.without (t.table.keyOf (t.codec.toRow v)) (raw.rows t.name)).Perm
          (((t.getMap s).delete (t.codec.keyOf v)).entries.map fun kv => t.codec.toRow kv.2) := by
        rw [← t.codec.encodeKey_keyOf]
        exact without_perm_delete hr (t.codec.keyOf v)
      simp only [rows', TableMap.upsert, List.map_cons]
      exact (Table.insertSorted_perm t.table _ _).trans (hw.cons _)
    · exact db_holds_setRows raw t.name _
    · exact fun n hn => Sql.State.rows_setRows_other raw t.name _ hn

/-- 15/24: SQL soundness of `TableRef.replaceOp` (exact equality, zero `hnoclash`). -/
theorem replace_sql_sound [BEq K] [LawfulBEq K] (t : TableRef S K V) (v : V)
    (hvalid : (t.replaceOp v).sql.valid = true) :
    (t.replaceOp v).SqlSoundOn t := by
  intro s raw hr
  have hany : (raw.rows t.name).any (t.table.hasKey (t.table.keyOf (t.codec.toRow v))) =
      (t.getMap s).contains (t.codec.keyOf v) := by
    rw [← t.codec.encodeKey_keyOf]; exact any_hasKey_eq hr (t.codec.keyOf v)
  have hcl := clashes_raw_eq hr v
  have hexec := sqlOp_exec_of_valid (o := (t.replaceOp v).sql) (raw := raw)
    hvalid (by simpa [replaceOp, Sql.Op.table] using hr.holds)
  by_cases hclash : t.clashes (t.getMap s) v = true
  · refine ⟨.bool false, raw.setRows t.name (raw.rows t.name), t.getMap s, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hexec]; simp [replaceOp, Sql.Op.toResult, Sql.Op.onState, Sql.Op.writes, Sql.Op.table,
        hany, hcl, hclash]
    · simp [replaceOp, decodeBool, hclash]
    · simp [replaceOp, hclash]
    · simp only [replaceOp, hclash, ↓reduceIte]
      exact {
        holds := by rw [db_holds_setRows]; exact hr.holds
        keysMatch := hr.keysMatch
        rowsPerm := by rw [Sql.State.rows_setRows_same raw t.name _ hr.holds]; exact hr.rowsPerm
      }
    · exact db_holds_setRows raw t.name _
    · exact fun n hn => Sql.State.rows_setRows_other raw t.name _ hn
  · have hclashF : t.clashes (t.getMap s) v = false := Bool.eq_false_iff.mpr hclash
    cases hget : (t.getMap s).get (t.codec.keyOf v) with
    | none =>
      have hc : (t.getMap s).contains (t.codec.keyOf v) = false := by
        simp [TableMap.contains, hget]
      refine ⟨.bool false, raw.setRows t.name (raw.rows t.name), t.getMap s, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hexec]; simp [replaceOp, Sql.Op.toResult, Sql.Op.onState, Sql.Op.writes, Sql.Op.table,
          hany, hcl, hclashF, hc]
      · simp [replaceOp, decodeBool, hclashF, TableMap.update, TableMap.updateReturning, hget]
      · simp [replaceOp, hclashF, TableMap.update, TableMap.updateReturning, hget]
      · simp only [replaceOp, hclashF, TableMap.update, TableMap.updateReturning, hget,
          Bool.false_eq_true, ↓reduceIte, TableRef.set_get]
        exact {
          holds := by rw [db_holds_setRows]; exact hr.holds
          keysMatch := hr.keysMatch
          rowsPerm := by rw [Sql.State.rows_setRows_same raw t.name _ hr.holds]; exact hr.rowsPerm
        }
      · exact db_holds_setRows raw t.name _
      · exact fun n hn => Sql.State.rows_setRows_other raw t.name _ hn
    | some old =>
      have hc : (t.getMap s).contains (t.codec.keyOf v) = true := by
        simp [TableMap.contains, hget]
      let rows' := (raw.rows t.name).map fun x =>
        if t.table.hasKey (t.table.keyOf (t.codec.toRow v)) x then t.codec.toRow v else x
      refine ⟨.bool true, raw.setRows t.name rows',
        (t.getMap s).upsert (t.codec.keyOf v) v, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hexec]; simp [replaceOp, rows', Sql.Op.toResult, Sql.Op.onState, Sql.Op.writes,
          Sql.Op.table, hany, hcl, hclashF, hc]
      · simp [replaceOp, decodeBool, hclashF, TableMap.update, TableMap.updateReturning, hget]
      · simp [replaceOp, hclashF, TableMap.update, TableMap.updateReturning, hget]
      · simp only [replaceOp, hclashF, TableMap.update, TableMap.updateReturning, hget,
          Bool.false_eq_true, ↓reduceIte]
        refine {
          holds := by rw [db_holds_setRows]; exact hr.holds
          keysMatch := by rw [t.get_set]; exact keysMatch_upsert hr.keysMatch rfl
          rowsPerm := ?_
        }
        rw [Sql.State.rows_setRows_same raw t.name _ hr.holds, t.get_set]
        simp only [rows', ← t.codec.encodeKey_keyOf]
        exact map_replace_hasKey_perm hr hget
      · exact db_holds_setRows raw t.name _
      · exact fun n hn => Sql.State.rows_setRows_other raw t.name _ hn

/-- 16/24: SQL soundness of `TableRef.replaceReturningOp` (exact equality, zero `hnoclash`). -/
theorem replaceReturning_sql_sound [BEq K] [LawfulBEq K] (t : TableRef S K V) (v : V)
    (hvalid : (t.replaceReturningOp v).sql.valid = true) :
    (t.replaceReturningOp v).SqlSoundOn t := by
  intro s raw hr
  have hany : (raw.rows t.name).any (t.table.hasKey (t.table.keyOf (t.codec.toRow v))) =
      (t.getMap s).contains (t.codec.keyOf v) := by
    rw [← t.codec.encodeKey_keyOf]; exact any_hasKey_eq hr (t.codec.keyOf v)
  have hcl := clashes_raw_eq hr v
  have hexec := sqlOp_exec_of_valid (o := (t.replaceReturningOp v).sql) (raw := raw)
    hvalid
    (by simpa [replaceReturningOp, Sql.Op.table] using hr.holds)
  by_cases hclash : t.clashes (t.getMap s) v = true
  · refine ⟨.row none, raw.setRows t.name (raw.rows t.name), t.getMap s, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hexec]; simp [replaceReturningOp, Sql.Op.toResult, Sql.Op.onState, Sql.Op.writes,
        Sql.Op.table, hany, hcl, hclash]
    · simp [replaceReturningOp, decodeOptRow, hclash]
    · simp [replaceReturningOp, hclash]
    · simp only [replaceReturningOp, hclash, ↓reduceIte]
      exact {
        holds := by rw [db_holds_setRows]; exact hr.holds
        keysMatch := hr.keysMatch
        rowsPerm := by rw [Sql.State.rows_setRows_same raw t.name _ hr.holds]; exact hr.rowsPerm
      }
    · exact db_holds_setRows raw t.name _
    · exact fun n hn => Sql.State.rows_setRows_other raw t.name _ hn
  · have hclashF : t.clashes (t.getMap s) v = false := Bool.eq_false_iff.mpr hclash
    cases hget : (t.getMap s).get (t.codec.keyOf v) with
    | none =>
      have hc : (t.getMap s).contains (t.codec.keyOf v) = false := by
        simp [TableMap.contains, hget]
      refine ⟨.row none, raw.setRows t.name (raw.rows t.name), t.getMap s, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hexec]; simp [replaceReturningOp, Sql.Op.toResult, Sql.Op.onState, Sql.Op.writes,
          Sql.Op.table, hany, hcl, hclashF, hc]
      · simp [replaceReturningOp, decodeOptRow, hclashF, TableMap.updateReturning, hget]
      · simp [replaceReturningOp, hclashF, TableMap.updateReturning, hget]
      · simp only [replaceReturningOp, hclashF, TableMap.updateReturning, hget,
          Bool.false_eq_true, ↓reduceIte, TableRef.set_get]
        exact {
          holds := by rw [db_holds_setRows]; exact hr.holds
          keysMatch := hr.keysMatch
          rowsPerm := by rw [Sql.State.rows_setRows_same raw t.name _ hr.holds]; exact hr.rowsPerm
        }
      · exact db_holds_setRows raw t.name _
      · exact fun n hn => Sql.State.rows_setRows_other raw t.name _ hn
    | some old =>
      have hc : (t.getMap s).contains (t.codec.keyOf v) = true := by
        simp [TableMap.contains, hget]
      let rows' := (raw.rows t.name).map fun x =>
        if t.table.hasKey (t.table.keyOf (t.codec.toRow v)) x then t.codec.toRow v else x
      refine ⟨.row (some (t.codec.toRow v)), raw.setRows t.name rows',
        (t.getMap s).upsert (t.codec.keyOf v) v, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hexec]; simp [replaceReturningOp, rows', Sql.Op.toResult, Sql.Op.onState, Sql.Op.writes,
          Sql.Op.table, hany, hcl, hclashF, hc]
      · simp [replaceReturningOp, decodeOptRow, decodeRow, t.codec.ofRow_toRow, hclashF,
          TableMap.updateReturning, hget, Except.map]
      · simp [replaceReturningOp, hclashF, TableMap.updateReturning, hget]
      · simp only [replaceReturningOp, hclashF, TableMap.updateReturning, hget,
          Bool.false_eq_true, ↓reduceIte]
        refine {
          holds := by rw [db_holds_setRows]; exact hr.holds
          keysMatch := by rw [t.get_set]; exact keysMatch_upsert hr.keysMatch rfl
          rowsPerm := ?_
        }
        rw [Sql.State.rows_setRows_same raw t.name _ hr.holds, t.get_set]
        simp only [rows', ← t.codec.encodeKey_keyOf]
        exact map_replace_hasKey_perm hr hget
      · exact db_holds_setRows raw t.name _
      · exact fun n hn => Sql.State.rows_setRows_other raw t.name _ hn

/-- 17/24: SQL soundness of `TableRef.patchOp` (exact equality, zero `hnoclash`). -/
theorem patch_sql_sound [BEq K] [LawfulBEq K] (t : TableRef S K V) (k : K)
    (sets : SetClause t.codec)
    (hvalid : (t.patchOp k sets).sql.valid = true) :
    (t.patchOp k sets).SqlSoundOn t := by
  intro s raw hr
  have hfind := find?_hasKey_eq hr k
  have hexec := sqlOp_exec_of_valid (o := (t.patchOp k sets).sql) (raw := raw)
    hvalid (by simpa [patchOp, Sql.Op.table] using hr.holds)
  cases hget : (t.getMap s).get k with
  | none =>
    rw [hget] at hfind
    refine ⟨.bool false, raw.setRows t.name (raw.rows t.name), t.getMap s, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hexec]; simp [patchOp, Sql.Op.toResult, Sql.Op.onState, Sql.Op.writes, Sql.Op.table, hfind]
    · simp [patchOp, decodeBool, patchMap, hget]
    · simp [patchOp, patchMap, hget]
    · simp only [patchOp, patchMap, hget, TableRef.set_get]
      exact {
        holds := by rw [db_holds_setRows]; exact hr.holds
        keysMatch := hr.keysMatch
        rowsPerm := by rw [Sql.State.rows_setRows_same raw t.name _ hr.holds]; exact hr.rowsPerm
      }
    · exact db_holds_setRows raw t.name _
    · exact fun n hn => Sql.State.rows_setRows_other raw t.name _ hn
  | some old =>
    rw [hget] at hfind
    have hcl := clashes_raw_eq hr (sets.apply old)
    by_cases hclash : t.clashes (t.getMap s) (sets.apply old) = true
    · refine ⟨.bool false, raw.setRows t.name (raw.rows t.name), t.getMap s, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hexec]; simp [patchOp, Sql.Op.toResult, Sql.Op.onState, Sql.Op.writes, Sql.Op.table,
          hfind, sets.sound, hcl, hclash]
      · simp [patchOp, decodeBool, patchMap, hget, hclash]
      · simp [patchOp, patchMap, hget, hclash]
      · simp only [patchOp, patchMap, hget, hclash, ↓reduceIte, TableRef.set_get]
        exact {
          holds := by rw [db_holds_setRows]; exact hr.holds
          keysMatch := hr.keysMatch
          rowsPerm := by rw [Sql.State.rows_setRows_same raw t.name _ hr.holds]; exact hr.rowsPerm
        }
      · exact db_holds_setRows raw t.name _
      · exact fun n hn => Sql.State.rows_setRows_other raw t.name _ hn
    · have hclashF : t.clashes (t.getMap s) (sets.apply old) = false := Bool.eq_false_iff.mpr hclash
      let rows' := (raw.rows t.name).map fun x =>
        if t.table.hasKey (t.codec.encodeKey k) x then t.codec.toRow (sets.apply old) else x
      have hk_old : k = t.codec.keyOf (sets.apply old) := by
        rw [t.codec.keyOf_setClause]
        exact hr.keysMatch (k, old) ((TableMap.get_some_iff_mem (t.getMap s) k old).mp hget)
      refine ⟨.bool true, raw.setRows t.name rows', (t.getMap s).upsert k (sets.apply old),
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hexec]; simp [patchOp, rows', Sql.Op.toResult, Sql.Op.onState, Sql.Op.writes, Sql.Op.table,
          hfind, sets.sound, hcl, hclashF]
      · simp [patchOp, decodeBool, patchMap, hget, hclashF]
      · simp [patchOp, patchMap, hget, hclashF]
      · simp only [patchOp, patchMap, hget, hclashF, Bool.false_eq_true, ↓reduceIte]
        refine {
          holds := by rw [db_holds_setRows]; exact hr.holds
          keysMatch := by rw [t.get_set]; exact keysMatch_upsert hr.keysMatch hk_old
          rowsPerm := ?_
        }
        rw [Sql.State.rows_setRows_same raw t.name _ hr.holds, t.get_set]
        exact map_replace_hasKey_perm hr hget
      · exact db_holds_setRows raw t.name _
      · exact fun n hn => Sql.State.rows_setRows_other raw t.name _ hn

/-- 18/24: SQL soundness of `TableRef.patchReturningOp` (exact equality, zero `hnoclash`). -/
theorem patchReturning_sql_sound [BEq K] [LawfulBEq K] (t : TableRef S K V) (k : K)
    (sets : SetClause t.codec)
    (hvalid : (t.patchReturningOp k sets).sql.valid = true) :
    (t.patchReturningOp k sets).SqlSoundOn t := by
  intro s raw hr
  have hfind := find?_hasKey_eq hr k
  have hexec := sqlOp_exec_of_valid (o := (t.patchReturningOp k sets).sql) (raw := raw)
    hvalid
    (by simpa [patchReturningOp, Sql.Op.table] using hr.holds)
  cases hget : (t.getMap s).get k with
  | none =>
    rw [hget] at hfind
    refine ⟨.row none, raw.setRows t.name (raw.rows t.name), t.getMap s, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hexec]; simp [patchReturningOp, Sql.Op.toResult, Sql.Op.onState, Sql.Op.writes, Sql.Op.table,
        hfind]
    · simp [patchReturningOp, decodeOptRow, patchMap, hget]
    · simp [patchReturningOp, patchMap, hget]
    · simp only [patchReturningOp, patchMap, hget, TableRef.set_get]
      exact {
        holds := by rw [db_holds_setRows]; exact hr.holds
        keysMatch := hr.keysMatch
        rowsPerm := by rw [Sql.State.rows_setRows_same raw t.name _ hr.holds]; exact hr.rowsPerm
      }
    · exact db_holds_setRows raw t.name _
    · exact fun n hn => Sql.State.rows_setRows_other raw t.name _ hn
  | some old =>
    rw [hget] at hfind
    have hcl := clashes_raw_eq hr (sets.apply old)
    by_cases hclash : t.clashes (t.getMap s) (sets.apply old) = true
    · refine ⟨.row none, raw.setRows t.name (raw.rows t.name), t.getMap s, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hexec]; simp [patchReturningOp, Sql.Op.toResult, Sql.Op.onState, Sql.Op.writes,
          Sql.Op.table, hfind, sets.sound, hcl, hclash]
      · simp [patchReturningOp, decodeOptRow, patchMap, hget, hclash]
      · simp [patchReturningOp, patchMap, hget, hclash]
      · simp only [patchReturningOp, patchMap, hget, hclash, ↓reduceIte, TableRef.set_get]
        exact {
          holds := by rw [db_holds_setRows]; exact hr.holds
          keysMatch := hr.keysMatch
          rowsPerm := by rw [Sql.State.rows_setRows_same raw t.name _ hr.holds]; exact hr.rowsPerm
        }
      · exact db_holds_setRows raw t.name _
      · exact fun n hn => Sql.State.rows_setRows_other raw t.name _ hn
    · have hclashF : t.clashes (t.getMap s) (sets.apply old) = false := Bool.eq_false_iff.mpr hclash
      let rows' := (raw.rows t.name).map fun x =>
        if t.table.hasKey (t.codec.encodeKey k) x then t.codec.toRow (sets.apply old) else x
      have hk_old : k = t.codec.keyOf (sets.apply old) := by
        rw [t.codec.keyOf_setClause]
        exact hr.keysMatch (k, old) ((TableMap.get_some_iff_mem (t.getMap s) k old).mp hget)
      refine ⟨.row (some (t.codec.toRow (sets.apply old))), raw.setRows t.name rows',
        (t.getMap s).upsert k (sets.apply old), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hexec]; simp [patchReturningOp, rows', Sql.Op.toResult, Sql.Op.onState, Sql.Op.writes,
          Sql.Op.table, hfind, sets.sound, hcl, hclashF]
      · simp [patchReturningOp, decodeOptRow, decodeRow, t.codec.ofRow_toRow, patchMap, hget,
          hclashF, Except.map]
      · simp [patchReturningOp, patchMap, hget, hclashF]
      · simp only [patchReturningOp, patchMap, hget, hclashF, Bool.false_eq_true, ↓reduceIte]
        refine {
          holds := by rw [db_holds_setRows]; exact hr.holds
          keysMatch := by rw [t.get_set]; exact keysMatch_upsert hr.keysMatch hk_old
          rowsPerm := ?_
        }
        rw [Sql.State.rows_setRows_same raw t.name _ hr.holds, t.get_set]
        exact map_replace_hasKey_perm hr hget
      · exact db_holds_setRows raw t.name _
      · exact fun n hn => Sql.State.rows_setRows_other raw t.name _ hn

private theorem updateWhere_core (t : TableRef S K V) (w : WhereClause t.codec)
    (sets : SetClause t.codec)
    {s : S} {raw : Sql.State} (hr : t.Represents s raw) :
    let sc : Sql.Scan := { table := t.table, where_ := w.sql }
    let nextRows := (raw.rows t.name).map fun r => if sc.matches r then applySets r sets.sql else r
    let updated := ((raw.rows t.name).filter sc.matches).map (applySets · sets.sql)
    let (rs, m') := (t.getMap s).updateWhere w.eval sets.apply
    nextRows.Perm (m'.entries.map fun kv => t.codec.toRow kv.2) ∧
    updated.Perm (rs.map t.codec.toRow) ∧
    (!(updated.any fun r => t.table.clashes nextRows r)) =
      !(t.updateWhereClashes (t.getMap s) w sets) ∧
    (∀ kv ∈ m'.entries, kv.1 = t.codec.keyOf kv.2) := by
  intro sc nextRows updated
  have hsc_match : ∀ v, sc.matches (t.codec.toRow v) = w.eval v := fun v => by
    simp [sc, Sql.Scan.matches, w.sound]
  have hnext_perm : nextRows.Perm
      (((t.getMap s).updateWhere w.eval sets.apply).2.entries.map fun kv => t.codec.toRow kv.2) := by
    have h1 := hr.rowsPerm.map fun r => if sc.matches r then applySets r sets.sql else r
    have h2 : (((t.getMap s).entries.map fun kv => t.codec.toRow kv.2).map fun r =>
          if sc.matches r then applySets r sets.sql else r) =
        (((t.getMap s).updateWhere w.eval sets.apply).2.entries.map fun kv => t.codec.toRow kv.2) := by
      simp only [TableMap.updateWhere]
      generalize (t.getMap s).entries = l
      induction l with
      | nil => rfl
      | cons kv rest ih =>
        simp only [List.map_cons, hsc_match, sets.sound]
        cases w.eval kv.2 <;> simp [ih]
    rw [h2] at h1
    exact h1
  have hupd_perm : updated.Perm
      (((t.getMap s).updateWhere w.eval sets.apply).1.map t.codec.toRow) := by
    have h1 := (hr.rowsPerm.filter sc.matches).map (applySets · sets.sql)
    have h2 : ((((t.getMap s).entries.map fun kv => t.codec.toRow kv.2).filter sc.matches).map
          (applySets · sets.sql)) =
        (((t.getMap s).updateWhere w.eval sets.apply).1.map t.codec.toRow) := by
      simp only [TableMap.updateWhere]
      generalize (t.getMap s).entries = l
      induction l with
      | nil => rfl
      | cons kv rest ih =>
        simp only [List.map_cons, List.filter_cons, hsc_match]
        cases w.eval kv.2 <;> simp [sets.sound, ih]
    rw [h2] at h1
    exact h1
  have hcl_eq : (updated.any fun r => t.table.clashes nextRows r) =
      t.updateWhereClashes (t.getMap s) w sets := by
    rw [hupd_perm.any_eq, List.any_map]
    unfold updateWhereClashes
    congr 1
    funext v
    exact Table.clashes_perm t.table hnext_perm (t.codec.toRow v)
  have hkeys' : ∀ kv ∈ ((t.getMap s).updateWhere w.eval sets.apply).2.entries,
      kv.1 = t.codec.keyOf kv.2 := by
    intro kv hkv
    simp only [TableMap.updateWhere, List.mem_map] at hkv
    obtain ⟨kv₀, hmem₀, hmk⟩ := hkv
    split at hmk
    · subst hmk
      simp only [t.codec.keyOf_setClause]
      exact hr.keysMatch kv₀ hmem₀
    · subst hmk
      exact hr.keysMatch kv₀ hmem₀
  exact ⟨hnext_perm, hupd_perm, by simp [hcl_eq], hkeys'⟩

/-- 19/24: SQL soundness of `TableRef.updateWhereOp` (exact equality, zero `hnoclash`). -/
theorem updateWhere_sql_sound (t : TableRef S K V) (w : WhereClause t.codec)
    (sets : SetClause t.codec)
    (hvalid : (t.updateWhereOp w sets).sql.valid = true) :
    (t.updateWhereOp w sets).SqlSoundOn t := by
  intro s raw hr
  obtain ⟨hnext_perm, hupd_perm, hok_eq, hkeys'⟩ := updateWhere_core t w sets hr
  have hexec := sqlOp_exec_of_valid (o := (t.updateWhereOp w sets).sql) (raw := raw)
    hvalid
    (by simpa [updateWhereOp, Sql.Op.table] using hr.holds)
  let sc : Sql.Scan := { table := t.table, where_ := w.sql }
  let nextRows := (raw.rows t.name).map fun r => if sc.matches r then applySets r sets.sql else r
  let updated := ((raw.rows t.name).filter sc.matches).map (applySets · sets.sql)
  by_cases hclash : t.updateWhereClashes (t.getMap s) w sets = true
  · refine ⟨.rows [], raw.setRows t.name (raw.rows t.name), t.getMap s, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hexec]
      simp only [updateWhereOp, Sql.Op.toResult, Sql.Op.onState, Sql.Op.writes, Sql.Op.table, ↓reduceIte]
      change Except.ok (Sql.Result.rows (if (!(updated.any fun r => t.table.clashes nextRows r)) = true then updated else []),
          raw.setRows t.name (if (!(updated.any fun r => t.table.clashes nextRows r)) = true then nextRows else raw.rows t.name)) = _
      rw [hok_eq, hclash]; rfl
    · simp [updateWhereOp, decodeRowList, decodeRows, hclash, Except.map]
    · simp [updateWhereOp, hclash]
    · simp only [updateWhereOp, hclash, ↓reduceIte]
      exact {
        holds := by rw [db_holds_setRows]; exact hr.holds
        keysMatch := hr.keysMatch
        rowsPerm := by rw [Sql.State.rows_setRows_same raw t.name _ hr.holds]; exact hr.rowsPerm
      }
    · exact db_holds_setRows raw t.name _
    · exact fun n hn => Sql.State.rows_setRows_other raw t.name _ hn
  · have hclashF : t.updateWhereClashes (t.getMap s) w sets = false := Bool.eq_false_iff.mpr hclash
    obtain ⟨vs, hdec, hvs_perm⟩ := decodeRows_perm_toRow t.codec hupd_perm
    have hnd_upd : (((t.getMap s).updateWhere w.eval sets.apply).1.map
        fun v => t.table.keyOf (t.codec.toRow v)).Nodup := by
      have hsub : (((t.getMap s).entries.filter fun kv => w.eval kv.2).map Prod.snd).Sublist
          ((t.getMap s).entries.map Prod.snd) := List.filter_sublist.map Prod.snd
      have hnd0 := (keys_nodup_toRow hr).sublist (hsub.map _)
      have heq_map :
          (((t.getMap s).updateWhere w.eval sets.apply).1.map fun v => t.table.keyOf (t.codec.toRow v)) =
          (((t.getMap s).entries.filter fun kv => w.eval kv.2).map Prod.snd).map
            fun v => t.table.keyOf (t.codec.toRow v) := by
        simp only [TableMap.updateWhere, List.map_map, Function.comp_def, sets.apply_preserves_key]
      rw [heq_map]; exact hnd0
    have hsort_eq : vs.mergeSort (OrderBy.pk (t := t.codec)).before =
        ((t.getMap s).updateWhere w.eval sets.apply).1.mergeSort
          (OrderBy.pk (t := t.codec)).before :=
      mergeSort_perm_eq (OrderBy.before_total _) (OrderBy.before_trans _)
        (orderBy_before_antisymm _) hvs_perm ((hvs_perm.map _).nodup_iff.mpr hnd_upd)
    refine ⟨.rows updated, raw.setRows t.name nextRows,
      ((t.getMap s).updateWhere w.eval sets.apply).2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hexec]
      simp only [updateWhereOp, Sql.Op.toResult, Sql.Op.onState, Sql.Op.writes, Sql.Op.table, ↓reduceIte]
      change Except.ok (Sql.Result.rows (if (!(updated.any fun r => t.table.clashes nextRows r)) = true then updated else []),
          raw.setRows t.name (if (!(updated.any fun r => t.table.clashes nextRows r)) = true then nextRows else raw.rows t.name)) = _
      rw [hok_eq, hclashF]; rfl
    · simp only [updateWhereOp, decodeRowList, hclashF, Bool.false_eq_true, ↓reduceIte]
      change (decodeRows t.codec updated).map _ = _
      rw [show decodeRows t.codec updated = .ok vs from hdec]
      simp [Except.map, hsort_eq]
    · simp [updateWhereOp, hclashF]
    · simp only [updateWhereOp, hclashF, Bool.false_eq_true, ↓reduceIte]
      exact {
        holds := by rw [db_holds_setRows]; exact hr.holds
        keysMatch := by rw [t.get_set]; exact hkeys'
        rowsPerm := by rw [Sql.State.rows_setRows_same raw t.name _ hr.holds, t.get_set]; exact hnext_perm
      }
    · exact db_holds_setRows raw t.name _
    · exact fun n hn => Sql.State.rows_setRows_other raw t.name _ hn

/-- 20/24: SQL soundness of `TableRef.updateWhereCountOp` (exact equality, zero `hnoclash`). -/
theorem updateWhereCount_sql_sound (t : TableRef S K V) (w : WhereClause t.codec)
    (sets : SetClause t.codec)
    (hvalid : (t.updateWhereCountOp w sets).sql.valid = true) :
    (t.updateWhereCountOp w sets).SqlSoundOn t := by
  intro s raw hr
  obtain ⟨hnext_perm, hupd_perm, hok_eq, hkeys'⟩ := updateWhere_core t w sets hr
  have hexec := sqlOp_exec_of_valid (o := (t.updateWhereCountOp w sets).sql) (raw := raw)
    hvalid
    (by simpa [updateWhereCountOp, Sql.Op.table] using hr.holds)
  let sc : Sql.Scan := { table := t.table, where_ := w.sql }
  let nextRows := (raw.rows t.name).map fun r => if sc.matches r then applySets r sets.sql else r
  let updated := ((raw.rows t.name).filter sc.matches).map (applySets · sets.sql)
  by_cases hclash : t.updateWhereClashes (t.getMap s) w sets = true
  · refine ⟨.count 0, raw.setRows t.name (raw.rows t.name), t.getMap s, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hexec]
      simp only [updateWhereCountOp, Sql.Op.toResult, Sql.Op.onState, Sql.Op.writes, Sql.Op.table,
        ↓reduceIte]
      change Except.ok (Sql.Result.count (if (!(updated.any fun r => t.table.clashes nextRows r)) = true then updated else []).length,
          raw.setRows t.name (if (!(updated.any fun r => t.table.clashes nextRows r)) = true then nextRows else raw.rows t.name)) = _
      rw [hok_eq, hclash]; rfl
    · simp [updateWhereCountOp, decodeCount, hclash]
    · simp [updateWhereCountOp, hclash]
    · simp only [updateWhereCountOp, hclash, ↓reduceIte]
      exact {
        holds := by rw [db_holds_setRows]; exact hr.holds
        keysMatch := hr.keysMatch
        rowsPerm := by rw [Sql.State.rows_setRows_same raw t.name _ hr.holds]; exact hr.rowsPerm
      }
    · exact db_holds_setRows raw t.name _
    · exact fun n hn => Sql.State.rows_setRows_other raw t.name _ hn
  · have hclashF : t.updateWhereClashes (t.getMap s) w sets = false := Bool.eq_false_iff.mpr hclash
    have hlen : updated.length = ((t.getMap s).updateWhere w.eval sets.apply).1.length := by
      have h : updated.length = (((t.getMap s).updateWhere w.eval sets.apply).1.map t.codec.toRow).length :=
        hupd_perm.length_eq
      exact h.trans (List.length_map ..)
    refine ⟨.count updated.length, raw.setRows t.name nextRows,
      ((t.getMap s).updateWhere w.eval sets.apply).2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hexec]
      simp only [updateWhereCountOp, Sql.Op.toResult, Sql.Op.onState, Sql.Op.writes, Sql.Op.table,
        ↓reduceIte]
      change Except.ok (Sql.Result.count (if (!(updated.any fun r => t.table.clashes nextRows r)) = true then updated else []).length,
          raw.setRows t.name (if (!(updated.any fun r => t.table.clashes nextRows r)) = true then nextRows else raw.rows t.name)) = _
      rw [hok_eq, hclashF]; rfl
    · simp [updateWhereCountOp, decodeCount, hclashF, hlen]
    · simp [updateWhereCountOp, hclashF]
    · simp only [updateWhereCountOp, hclashF, Bool.false_eq_true, ↓reduceIte]
      exact {
        holds := by rw [db_holds_setRows]; exact hr.holds
        keysMatch := by rw [t.get_set]; exact hkeys'
        rowsPerm := by rw [Sql.State.rows_setRows_same raw t.name _ hr.holds, t.get_set]; exact hnext_perm
      }
    · exact db_holds_setRows raw t.name _
    · exact fun n hn => Sql.State.rows_setRows_other raw t.name _ hn

private theorem keysMatch_delete [BEq K] {t : TableRef S K V} {m : TableMap K V}
    (hk : ∀ kv ∈ m.entries, kv.1 = t.codec.keyOf kv.2) (k : K) :
    ∀ kv ∈ (m.delete k).entries, kv.1 = t.codec.keyOf kv.2 := by
  intro kv hmem
  exact hk kv (List.mem_filter.mp hmem).1

/-- 21/24: SQL soundness of `TableRef.deleteOp`. -/
theorem delete_sql_sound [BEq K] [LawfulBEq K] (t : TableRef S K V) (k : K)
    (hvalid : (t.deleteOp k).sql.valid = true) :
    (t.deleteOp k).SqlSoundOn t := by
  intro s raw hr
  let rows' := t.table.without (t.codec.encodeKey k) (raw.rows t.name)
  refine ⟨.bool ((raw.rows t.name).any (t.table.hasKey (t.codec.encodeKey k))),
    raw.setRows t.name rows', (t.getMap s).delete k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sqlOp_exec_of_valid hvalid (by simpa [deleteOp, Sql.Op.table] using hr.holds)]
    rfl
  · simp [deleteOp, decodeBool, any_hasKey_eq hr k, TableMap.deleteReturning, TableMap.contains]
  · simp [deleteOp, TableMap.deleteReturning]
  · simp only [deleteOp, TableMap.deleteReturning]
    exact {
      holds := by rw [db_holds_setRows]; exact hr.holds
      keysMatch := by rw [t.get_set]; exact keysMatch_delete hr.keysMatch k
      rowsPerm := by rw [Sql.State.rows_setRows_same raw t.name _ hr.holds, t.get_set]; exact without_perm_delete hr k
    }
  · exact db_holds_setRows raw t.name _
  · exact fun n hn => Sql.State.rows_setRows_other raw t.name _ hn

/-- 22/24: SQL soundness of `TableRef.deleteReturningOp`. -/
theorem deleteReturning_sql_sound [BEq K] [LawfulBEq K] (t : TableRef S K V) (k : K)
    (hvalid : (t.deleteReturningOp k).sql.valid = true) :
    (t.deleteReturningOp k).SqlSoundOn t := by
  intro s raw hr
  let rows' := t.table.without (t.codec.encodeKey k) (raw.rows t.name)
  refine ⟨.row ((raw.rows t.name).find? (t.table.hasKey (t.codec.encodeKey k))),
    raw.setRows t.name rows', (t.getMap s).delete k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sqlOp_exec_of_valid hvalid (by simpa [deleteReturningOp, Sql.Op.table] using hr.holds)]
    rfl
  · simp only [deleteReturningOp, find?_hasKey_eq hr k, TableMap.deleteReturning]
    cases (t.getMap s).get k with
    | none => rfl
    | some v => simp [decodeOptRow, decodeRow, t.codec.ofRow_toRow, Except.map]
  · simp [deleteReturningOp, TableMap.deleteReturning]
  · simp only [deleteReturningOp, TableMap.deleteReturning]
    exact {
      holds := by rw [db_holds_setRows]; exact hr.holds
      keysMatch := by rw [t.get_set]; exact keysMatch_delete hr.keysMatch k
      rowsPerm := by rw [Sql.State.rows_setRows_same raw t.name _ hr.holds, t.get_set]; exact without_perm_delete hr k
    }
  · exact db_holds_setRows raw t.name _
  · exact fun n hn => Sql.State.rows_setRows_other raw t.name _ hn

private theorem deleteWhere_core (t : TableRef S K V) (w : WhereClause t.codec)
    {s : S} {raw : Sql.State} (hr : t.Represents s raw) :
    let sc : Sql.Scan := { table := t.table, where_ := w.sql }
    let removed := (raw.rows t.name).filter sc.matches
    let kept := (raw.rows t.name).filter (!sc.matches ·)
    let (rs, m') := (t.getMap s).deleteWhere w.eval
    removed.Perm (rs.map t.codec.toRow) ∧
    kept.Perm (m'.entries.map fun kv => t.codec.toRow kv.2) ∧
    (∀ kv ∈ m'.entries, kv.1 = t.codec.keyOf kv.2) := by
  intro sc removed kept
  have hsc_match : ∀ v, sc.matches (t.codec.toRow v) = w.eval v := fun v => by
    simp [sc, Sql.Scan.matches, w.sound]
  have hrem_perm : removed.Perm (((t.getMap s).deleteWhere w.eval).1.map t.codec.toRow) := by
    have h1 := hr.rowsPerm.filter sc.matches
    have h2 : (((t.getMap s).entries.map fun kv => t.codec.toRow kv.2).filter sc.matches) =
        (((t.getMap s).deleteWhere w.eval).1.map t.codec.toRow) := by
      simp only [TableMap.deleteWhere]
      generalize (t.getMap s).entries = l
      induction l with
      | nil => rfl
      | cons kv rest ih =>
        simp only [List.map_cons, List.filter_cons, hsc_match]
        cases w.eval kv.2 <;> simp [ih]
    rw [h2] at h1; exact h1
  have hkept_perm : kept.Perm
      (((t.getMap s).deleteWhere w.eval).2.entries.map fun kv => t.codec.toRow kv.2) := by
    have h1 := hr.rowsPerm.filter (!sc.matches ·)
    have h2 : (((t.getMap s).entries.map fun kv => t.codec.toRow kv.2).filter (!sc.matches ·)) =
        (((t.getMap s).deleteWhere w.eval).2.entries.map fun kv => t.codec.toRow kv.2) := by
      simp only [TableMap.deleteWhere]
      generalize (t.getMap s).entries = l
      induction l with
      | nil => rfl
      | cons kv rest ih =>
        simp only [List.map_cons, List.filter_cons, hsc_match]
        cases w.eval kv.2 <;> simp [ih]
    rw [h2] at h1; exact h1
  have hkeys' : ∀ kv ∈ ((t.getMap s).deleteWhere w.eval).2.entries,
      kv.1 = t.codec.keyOf kv.2 := by
    intro kv hkv
    exact hr.keysMatch kv (List.mem_filter.mp hkv).1
  exact ⟨hrem_perm, hkept_perm, hkeys'⟩

/-- 23/24: SQL soundness of `TableRef.deleteWhereOp`. -/
theorem deleteWhere_sql_sound (t : TableRef S K V) (w : WhereClause t.codec)
    (hvalid : (t.deleteWhereOp w).sql.valid = true) :
    (t.deleteWhereOp w).SqlSoundOn t := by
  intro s raw hr
  obtain ⟨hrem_perm, hkept_perm, hkeys'⟩ := deleteWhere_core t w hr
  let sc : Sql.Scan := { table := t.table, where_ := w.sql }
  let removed := (raw.rows t.name).filter sc.matches
  let kept := (raw.rows t.name).filter (!sc.matches ·)
  obtain ⟨vs, hdec, hvs_perm⟩ := decodeRows_perm_toRow t.codec hrem_perm
  have hnd_rem : (((t.getMap s).deleteWhere w.eval).1.map
      fun v => t.table.keyOf (t.codec.toRow v)).Nodup := by
    have hsub : ((t.getMap s).deleteWhere w.eval).1.Sublist
        ((t.getMap s).entries.map Prod.snd) := List.filter_sublist.map Prod.snd
    exact (keys_nodup_toRow hr).sublist (hsub.map _)
  have hsort_eq : vs.mergeSort (OrderBy.pk (t := t.codec)).before =
      ((t.getMap s).deleteWhere w.eval).1.mergeSort (OrderBy.pk (t := t.codec)).before :=
    mergeSort_perm_eq (OrderBy.before_total _) (OrderBy.before_trans _)
      (orderBy_before_antisymm _) hvs_perm ((hvs_perm.map _).nodup_iff.mpr hnd_rem)
  refine ⟨.rows removed, raw.setRows t.name kept, ((t.getMap s).deleteWhere w.eval).2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sqlOp_exec_of_valid hvalid (by simpa [deleteWhereOp, Sql.Op.table] using hr.holds)]
    rfl
  · simp only [deleteWhereOp, decodeRowList]
    change (decodeRows t.codec removed).map _ = _
    rw [show decodeRows t.codec removed = .ok vs from hdec]
    simp [Except.map, hsort_eq]
  · simp [deleteWhereOp]
  · simp only [deleteWhereOp]
    exact {
      holds := by rw [db_holds_setRows]; exact hr.holds
      keysMatch := by rw [t.get_set]; exact hkeys'
      rowsPerm := by rw [Sql.State.rows_setRows_same raw t.name _ hr.holds, t.get_set]; exact hkept_perm
    }
  · exact db_holds_setRows raw t.name _
  · exact fun n hn => Sql.State.rows_setRows_other raw t.name _ hn

/-- 24/24: SQL soundness of `TableRef.deleteWhereCountOp`. -/
theorem deleteWhereCount_sql_sound (t : TableRef S K V) (w : WhereClause t.codec)
    (hvalid : (t.deleteWhereCountOp w).sql.valid = true) :
    (t.deleteWhereCountOp w).SqlSoundOn t := by
  intro s raw hr
  obtain ⟨hrem_perm, hkept_perm, hkeys'⟩ := deleteWhere_core t w hr
  let sc : Sql.Scan := { table := t.table, where_ := w.sql }
  let removed := (raw.rows t.name).filter sc.matches
  let kept := (raw.rows t.name).filter (!sc.matches ·)
  have hlen : removed.length = ((t.getMap s).deleteWhere w.eval).1.length := by
    have h := hrem_perm.length_eq
    rw [List.length_map] at h
    exact h
  refine ⟨.count removed.length, raw.setRows t.name kept, ((t.getMap s).deleteWhere w.eval).2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sqlOp_exec_of_valid hvalid (by simpa [deleteWhereCountOp, Sql.Op.table] using hr.holds)]
    rfl
  · simp [deleteWhereCountOp, decodeCount, hlen]
  · simp [deleteWhereCountOp]
  · simp only [deleteWhereCountOp]
    exact {
      holds := by rw [db_holds_setRows]; exact hr.holds
      keysMatch := by rw [t.get_set]; exact hkeys'
      rowsPerm := by rw [Sql.State.rows_setRows_same raw t.name _ hr.holds, t.get_set]; exact hkept_perm
    }
  · exact db_holds_setRows raw t.name _
  · exact fun n hn => Sql.State.rows_setRows_other raw t.name _ hn

end Primitives

end TableRef

theorem KeysetOrder.afterRow_eval_lt_iff {K V C : Type} {t : TableCodec K V}
    (ko : KeysetOrder t C) (row v : V) :
    (ko.afterRow row).eval v = true ↔ ko.toOrderBy.cmp row v = .lt := by
  rw [ko.afterRow_eval_strict]
  simp only [KeysetOrder.toOrderBy, compareRows_swap (ko.encodeCursor (ko.cursorOf v))
    (ko.encodeCursor (ko.cursorOf row))]
  cases ko.order <;>
    cases compareRows (ko.encodeCursor (ko.cursorOf v)) (ko.encodeCursor (ko.cursorOf row)) <;>
    simp [flipOrder]

theorem KeysetOrder.afterRow_strict_before {K V C : Type} {t : TableCodec K V}
    (ko : KeysetOrder t C) (row v : V)
    (h : (ko.afterRow row).eval v = true) :
    ko.toOrderBy.before row v = true ∧ ko.toOrderBy.before v row = false := by
  have hlt : ko.toOrderBy.cmp row v = .lt := (ko.afterRow_eval_lt_iff row v).mp h
  have hgt : ko.toOrderBy.cmp v row = .gt := by
    rw [ko.afterRow_eval_strict] at h
    exact beq_iff_eq.mp h
  simp [OrderBy.before, hlt, hgt]

end Lanes.Db
