/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Footprint
public import Lanes.Proof.List.Basic

/-! # Live change/span soundness: disjointness, table-level fallback, bucket-index coverage, and SQL `RETURNING` precision -/

@[expose] public section

namespace Lanes.Db

theorem Change.cell_some {c : Change} {n : Nat} {v : Value} (h : c.cell n = some v) : n < c.cells.length := by
  unfold cell at h
  rcases Nat.lt_or_ge n c.cells.length with hn | hn
  · exact hn
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hn] at h

theorem Change.covers_cell {c : Change} {name : String} {row : Row} (h : c.covers name row = true)
    {n : Nat} {v : Value} (hv : c.cell n = some v) : v = row.getD n .null := by
  simp only [covers, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := h.2 n (cell_some hv)
  simp [hv] at this
  exact this

theorem Change.covers_table {c : Change} {name : String} {row : Row} (h : c.covers name row = true) :
    c.table = name := by
  simp only [covers, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

/-- A row of the key a span names is not one a change that misses the span covers. -/
theorem Change.not_covers_key {c : Change} {t : Table} {k row : Row} (hk : (t.keyOf row == k) = true)
    (hm : c.meets (.key t.name k) = false) : c.covers t.name row = false := by
  cases hc : c.covers t.name row
  · rfl
  · exfalso
    have hrow : t.keyOf row = k := by simpa using hk
    simp only [meets, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq, List.all_eq_false,
      List.mem_range] at hm
    rcases hm with hm | ⟨n, hn, hall⟩
    · exact hm (covers_table hc)
    · cases hv : c.cell n with
      | none => simp [hv] at hall
      | some v =>
        have := covers_cell hc hv
        subst hrow
        simp only [Table.keyOf, List.length_take] at hn
        have h1 := (Nat.lt_min.mp hn).1
        simp [hv, this, Table.keyOf, List.getD_eq_getElem?_getD, h1] at hall

/-- A row matching all conditions of a range span is not one a change that misses the span covers. -/
theorem Change.not_covers_range {c : Change} {t : String} {conds : List (Nat × SqlCond)} {row : Row}
    (hr : conds.all (fun (n, cond) => cond.holds (row.getD n .null)) = true)
    (hm : c.meets (.range t conds) = false) : c.covers t row = false := by
  cases hc : c.covers t row
  · rfl
  · exfalso
    simp only [List.all_eq_true] at hr
    simp only [meets, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq, List.all_eq_false] at hm
    rcases hm with hm | ⟨⟨n, cond⟩, hn, hall⟩
    · exact hm (covers_table hc)
    · cases hv : c.cell n with
      | none => simp [hv] at hall
      | some v =>
        have := covers_cell hc hv
        have := hr (n, cond) hn
        simp_all

theorem Db.Changed.refl (cs : List Change) (db : Db) : Db.Changed cs db db := fun _ => ⟨rfl, rfl⟩

theorem Db.Changed.trans {cs ds : List Change} {db db' db'' : Db} (h1 : Db.Changed cs db db')
    (h2 : Db.Changed ds db' db'') : Db.Changed (cs ++ ds) db db'' := by
  intro name
  refine ⟨(h1 name).1.trans (h2 name).1, ?_⟩
  have e := filter_not_any_append (fun (c : Change) r => c.covers name r) cs ds
  rw [e, e, (h1 name).2, filter_comm, (h2 name).2, filter_comm]

theorem Change.covers_ofRow (t : Table) (r : Row) : (Change.ofRow t r).covers t.name r = true := by
  simp only [covers, ofRow, beq_self_eq_true, Bool.true_and, List.all_eq_true, List.mem_range, List.length_map,
    List.length_range]
  intro n hn
  simp only [cell, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn, Option.map_some,
    Option.getD_some]
  split <;> simp

theorem Change.covers_ofKey {t : Table} {k row : Row} (h : t.hasKey k row = true) :
    (Change.ofKey t k).covers t.name row = true := by
  have hk : row.take t.key = k := by simpa [Table.hasKey, Table.keyOf] using h
  subst hk
  simp only [covers, ofKey, beq_self_eq_true, Bool.true_and, List.all_eq_true, List.mem_range, List.length_map]
  intro n hn
  simp only [List.length_take] at hn
  simp [cell, List.getD_eq_getElem?_getD, (Nat.lt_min.mp hn).1, (Nat.lt_min.mp hn).2]

theorem filter_insertSorted (t : Table) {p : Row → Bool} {r : Row} (hr : p r = false) :
    ∀ rows : List Row, (t.insertSorted r rows).filter p = rows.filter p
  | [] => by simp [Table.insertSorted, hr]
  | x :: rest => by
    simp only [Table.insertSorted]
    split
    · simp [List.filter_cons, hr]
    · by_cases hx : p x <;> simp [hx, filter_insertSorted t hr rest]

theorem filter_without (t : Table) {p : Row → Bool} {k : Row} :
    ∀ rows : List Row, (∀ x ∈ rows, t.hasKey k x = true → p x = false) →
      (t.without k rows).filter p = rows.filter p
  | [], _ => rfl
  | x :: rest, hk => by
    have ih := filter_without t rest fun y hy => hk y (List.mem_cons_of_mem _ hy)
    simp only [Table.without] at ih ⊢
    by_cases h : t.hasKey k x
    · simp [h, hk x List.mem_cons_self h, ih]
    · simp [List.filter_cons, h, ih]

theorem filter_replace (t : Table) {p : Row → Bool} {r k : Row} (hr : p r = false) :
    ∀ rows : List Row, (∀ x ∈ rows, t.hasKey k x = true → p x = false) →
      (rows.map fun x => if t.hasKey k x then r else x).filter p = rows.filter p
  | [], _ => rfl
  | x :: rest, hk => by
    have ih := filter_replace t hr rest fun y hy => hk y (List.mem_cons_of_mem _ hy)
    by_cases h : t.hasKey k x
    · simp [h, hr, hk x List.mem_cons_self h, ih]
    · simp [List.filter_cons, h, ih]

/-- Any `before` function that covers every row of key `k` in `rows` yields a `Change.before` that
covers every such row. -/
theorem Change.covers_before_of (t : Table) {before : Row → Option Change} {k x : Row}
    (hb : ∀ c, before k = some c → c.covers t.name x = true) (hk : t.hasKey k x = true) :
    (Change.before t (before k) k).covers t.name x = true := by
  unfold Change.before
  cases h : before k with
  | none => exact Change.covers_ofKey hk
  | some c => exact hb c h

/-- The row of a key before a write, as the model knows it, covers every row of that key. -/
theorem Change.covers_before (t : Table) {rows : List Row} {k x : Row} (hx : x ∈ rows)
    (hk : t.hasKey k x = true) :
    (Change.before t ((t.only rows k).map (Change.ofRow t)) k).covers t.name x = true := by
  refine Change.covers_before_of t (before := fun k => (t.only rows k).map (Change.ofRow t)) ?_ hk
  intro c hc
  unfold Table.only at hc
  split at hc
  · next r hr =>
    simp only [Option.map_some, Option.some.injEq] at hc
    subst hc
    have : x ∈ rows.filter (t.hasKey k) := List.mem_filter.mpr ⟨hx, hk⟩
    rw [hr, List.mem_singleton] at this
    subst this
    exact Change.covers_ofRow t x
  · cases hc

/-- Every row of `rows` has a unique key under `t`. -/
def Table.UniqueKeys (t : Table) (rows : List Row) : Prop :=
  ∀ x ∈ rows, ∀ y ∈ rows, t.hasKey (t.keyOf x) y = true → x = y

/-- Every entry `Seen.change` finds for a table `t` (with key width `keyOf t.name`) covers every
row of `t` in `db` with that key. -/
def Seen.Valid (keyOf : String → Nat) (s : Seen) (db : Db) : Prop :=
  ∀ t k c, t.key = keyOf t.name → s.change t k = some c →
    ∀ x ∈ db.rows t.name, t.hasKey k x = true → c.covers t.name x = true

theorem Seen.empty_valid (keyOf : String → Nat) (db : Db) : Seen.Valid keyOf [] db := by
  intro _ _ _ _ h
  simp [Seen.change] at h

/-! ## Table-level fallback (`Span.wholeTable`) -/

/-- Any row of `name` is not covered by a change that misses `.wholeTable name`. -/
theorem Change.not_covers_wholeTable {c : Change} {name : String} {row : Row}
    (hm : c.meets (.wholeTable name) = false) : c.covers name row = false := by
  cases hc : c.covers name row
  · rfl
  · exfalso
    simp only [meets, beq_eq_false_iff_ne] at hm
    exact hm (covers_table hc)

/-- If no change in `cs` meets `.wholeTable name`, every row of `name` is identical in `db'` and `db`. -/
theorem Db.Changed.rows_eq_of_disjoint_wholeTable {cs : List Change} {db db' : Db}
    (hc : Db.Changed cs db db') {name : String}
    (hd : ∀ c ∈ cs, c.meets (.wholeTable name) = false) :
    db'.rows name = db.rows name := by
  have hkeep : ∀ r, (!cs.any (·.covers name r)) = true := by
    intro r
    simp only [Bool.not_eq_true', List.any_eq_false]
    intro c hcm
    simp [Change.not_covers_wholeTable (hd c hcm)]
  have h := (hc name).2
  rw [List.filter_eq_self.mpr (fun r _ => hkeep r), List.filter_eq_self.mpr (fun r _ => hkeep r)] at h
  exact h.symm

/-- Any query, aggregate, or predicate (`LIKE`, `!=`, `EXISTS`, join) depending only on `tables`
whose `.wholeTable` spans are disjoint from `cs` sees the exact same table contents on `db'` as on `db`. -/
theorem Db.Changed.tables_eq_of_disjoint_wholeTables {cs : List Change} {db db' : Db}
    (hc : Db.Changed cs db db') {tables : List String}
    (hd : Disjoint cs (tables.map Span.wholeTable)) :
    ∀ name ∈ tables, db'.rows name = db.rows name ∧ db'.holds name = db.holds name := by
  intro name hn
  refine ⟨hc.rows_eq_of_disjoint_wholeTable (fun c hcm => hd c hcm (.wholeTable name)
    (List.mem_map.mpr ⟨name, hn, rfl⟩)), (hc name).1.symm⟩

/-! ## Bucket-index soundness (`SpanBucket`) -/

/-- Whenever a change meets a span, their bucket lists share at least one `SpanBucket`. -/
theorem Change.meets_shares_bucket {c : Change} {s : Span} (h : c.meets s = true) :
    ∃ b, b ∈ c.buckets ∧ b ∈ s.buckets := by
  cases s with
  | wholeTable t =>
    simp only [meets, beq_iff_eq] at h
    subst h
    unfold Change.buckets Span.buckets
    cases h0 : c.cell 0 with
    | none => exact ⟨.tableAll c.table, by simp, by simp⟩
    | some v0 =>
      cases h1 : c.cell 1 with
      | none => exact ⟨.tableRange c.table, by simp, by simp⟩
      | some v1 => exact ⟨.tableRange c.table, by simp, by simp⟩
  | range t conds =>
    simp only [meets, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨ht, _⟩
    subst ht
    unfold Change.buckets Span.buckets
    cases h0 : c.cell 0 with
    | none => exact ⟨.tableAll c.table, by simp, by simp⟩
    | some v0 =>
      cases h1 : c.cell 1 with
      | none => exact ⟨.tableRange c.table, by simp, by simp⟩
      | some v1 => exact ⟨.tableRange c.table, by simp, by simp⟩
  | key t k =>
    simp only [meets, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨ht, hcells⟩ := h
    subst ht
    cases k with
    | nil =>
      unfold Change.buckets Span.buckets
      cases h0 : c.cell 0 with
      | none => exact ⟨.tableAll c.table, by simp, by simp⟩
      | some v0 =>
        cases h1 : c.cell 1 with
        | none => exact ⟨.tableRange c.table, by simp, by simp⟩
        | some v1 => exact ⟨.tableRange c.table, by simp, by simp⟩
    | cons v0 rest =>
      cases rest with
      | nil =>
        unfold Change.buckets Span.buckets
        cases h0 : c.cell 0 with
        | none => exact ⟨.tableAll c.table, by simp, by simp⟩
        | some w0 =>
          have h0eq : w0 = v0 := by
            have := hcells 0 (by simp)
            simp [h0] at this
            exact this
          subst h0eq
          cases h1 : c.cell 1 with
          | none => exact ⟨.key1 c.table w0, by simp, by simp⟩
          | some w1 => exact ⟨.key1 c.table w0, by simp, by simp⟩
      | cons v1 tail =>
        unfold Change.buckets Span.buckets
        cases h0 : c.cell 0 with
        | none => exact ⟨.tableAll c.table, by simp, by simp⟩
        | some w0 =>
          have h0eq : w0 = v0 := by
            have := hcells 0 (by simp)
            simp [h0] at this
            exact this
          subst h0eq
          cases h1 : c.cell 1 with
          | none => exact ⟨.key1Wild c.table w0, by simp, by simp⟩
          | some w1 =>
            have h1eq : w1 = v1 := by
              have := hcells 1 (by simp)
              simp [h1] at this
              exact this
            subst h1eq
            exact ⟨.key2 c.table w0 w1, by simp, by simp⟩

/-- Whenever `Change.touches cs spans = true`, the flattened bucket lists share a `SpanBucket`. -/
theorem Change.touches_shares_bucket {cs : List Change} {spans : List Span}
    (h : Change.touches cs spans = true) :
    ∃ b, b ∈ cs.flatMap Change.buckets ∧ b ∈ spans.flatMap Span.buckets := by
  simp only [Change.touches, List.any_eq_true] at h
  obtain ⟨c, hc, s, hs, hmeets⟩ := h
  obtain ⟨b, hbc, hbs⟩ := Change.meets_shares_bucket hmeets
  exact ⟨b, List.mem_flatMap.mpr ⟨c, hc, hbc⟩, List.mem_flatMap.mpr ⟨s, hs, hbs⟩⟩

/-! ## SQL `RETURNING` footprint capture soundness and precision -/

/-- Any write on table `t` (single-row or multi-row `INSERT`/`UPDATE`/`DELETE ... RETURNING`) whose
removed rows are in `ret.before` and written rows are in `ret.after` changes only rows covered by
`ret.changes t`. -/
theorem Returning.changed_of_eq {t : Table} {ret : Returning} {db db' : Db}
    (hholds : ∀ name, db.holds name = db'.holds name)
    (hother : ∀ name, name ≠ t.name → db.rows name = db'.rows name)
    (hrows : (db.rows t.name).filter (fun r => !ret.before.contains r) =
      (db'.rows t.name).filter (fun r => !ret.after.contains r)) :
    Db.Changed (ret.changes t) db db' := by
  intro name
  refine ⟨hholds name, ?_⟩
  by_cases hn : name = t.name
  · subst hn
    have himpBefore : ∀ r, (!(ret.changes t).any (·.covers t.name r)) = true →
        (!ret.before.contains r) = true := by
      intro r hr
      simp only [Bool.not_eq_true', List.any_eq_false] at hr
      simp only [Bool.not_eq_true']
      cases hcon : ret.before.contains r with
      | false => rfl
      | true =>
        exfalso
        have hmem : r ∈ ret.before := List.contains_iff_mem.mp hcon
        have hcmem : Change.ofRow t r ∈ ret.changes t :=
          List.mem_append_right _ (List.mem_map.mpr ⟨r, hmem, rfl⟩)
        exact hr (Change.ofRow t r) hcmem (Change.covers_ofRow t r)
    have himpAfter : ∀ r, (!(ret.changes t).any (·.covers t.name r)) = true →
        (!ret.after.contains r) = true := by
      intro r hr
      simp only [Bool.not_eq_true', List.any_eq_false] at hr
      simp only [Bool.not_eq_true']
      cases hcon : ret.after.contains r with
      | false => rfl
      | true =>
        exfalso
        have hmem : r ∈ ret.after := List.contains_iff_mem.mp hcon
        have hcmem : Change.ofRow t r ∈ ret.changes t :=
          List.mem_append_left _ (List.mem_map.mpr ⟨r, hmem, rfl⟩)
        exact hr (Change.ofRow t r) hcmem (Change.covers_ofRow t r)
    rw [filter_of_imp himpBefore, hrows, ← filter_of_imp himpAfter]
  · rw [hother name hn]

theorem Value.compare_eq_iff (a b : Value) : a.compare b = .eq ↔ a = b := by
  cases a <;> cases b <;> simp [Value.compare, Value.rank, Int64.toInt_inj]

/-- Precision witness for SQL `RETURNING`: a blind update or delete whose `RETURNING` rows capture
named secondary-index column `col` does not touch a secondary-index equality span for any other
value `vOther` (unlike `Change.ofKey`, which leaves secondary-index columns unknown and causes
table-wide invalidation). -/
theorem Returning.precise_secondary_index {t : Table} {ret : Returning} {col : Nat} {vOther : Value}
    (hnamed : t.named col = true)
    (hbefore : ∀ r ∈ ret.before, col < r.length ∧ r.getD col .null ≠ vOther)
    (hafter : ∀ r ∈ ret.after, col < r.length ∧ r.getD col .null ≠ vOther) :
    Change.touches (ret.changes t) [.range t.name [(col, .eq vOther)]] = false := by
  simp only [Change.touches, Returning.changes, List.any_eq_false, List.mem_append, List.mem_map,
    List.mem_singleton, Bool.not_eq_true]
  intro c hc sp hsp
  subst hsp
  have hrow : ∀ r, col < r.length → r.getD col .null ≠ vOther →
      (Change.ofRow t r).meets (.range t.name [(col, .eq vOther)]) = false := by
    intro r hlt hne
    simp only [Change.meets, Change.ofRow, Change.cell, beq_self_eq_true, Bool.true_and,
      List.all_cons, List.all_nil, Bool.and_true, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.getD_some,
      hnamed, ↓reduceIte, Option.all_some, SqlCond.holds, Bool.and_eq_false_iff,
      beq_eq_false_iff_ne]
    right
    intro hcmp
    exact hne (by simpa [List.getD_eq_getElem?_getD] using (Value.compare_eq_iff _ _).mp hcmp)
  rcases hc with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · exact hrow r (hafter r hr).1 (hafter r hr).2
  · exact hrow r (hbefore r hr).1 (hbefore r hr).2

end Lanes.Db
