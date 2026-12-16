/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Footprint
public import Lanes.Proof.List.Basic

/-! # Live change/span soundness: disjointness, table-level fallback, and bucket-index coverage -/

@[expose] public section

namespace Lanes.Db

open Lanes.Db.Sql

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
theorem Change.not_covers_range {c : Change} {t : String} {conds : List (Nat × Sql.Cond)} {row : Row}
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

theorem Sql.State.Changed.refl (cs : List Change) (db : Sql.State) : Sql.State.Changed cs db db := fun _ => ⟨rfl, rfl⟩

theorem Sql.State.Changed.trans {cs ds : List Change} {db db' db'' : Sql.State} (h1 : Sql.State.Changed cs db db')
    (h2 : Sql.State.Changed ds db' db'') : Sql.State.Changed (cs ++ ds) db db'' := by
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
def Seen.Valid (keyOf : String → Nat) (s : Seen) (db : Sql.State) : Prop :=
  ∀ t k c, t.key = keyOf t.name → s.change t k = some c →
    ∀ x ∈ db.rows t.name, t.hasKey k x = true → c.covers t.name x = true

theorem Seen.empty_valid (keyOf : String → Nat) (db : Sql.State) : Seen.Valid keyOf [] db := by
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
theorem Sql.State.Changed.rows_eq_of_disjoint_wholeTable {cs : List Change} {db db' : Sql.State}
    (hc : Sql.State.Changed cs db db') {name : String}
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
theorem Sql.State.Changed.tables_eq_of_disjoint_wholeTables {cs : List Change} {db db' : Sql.State}
    (hc : Sql.State.Changed cs db db') {tables : List String}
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

theorem Sql.Value.compare_eq_iff (a b : Value) : a.compare b = .eq ↔ a = b := by
  cases a <;> cases b <;> simp [Value.compare, Value.rank, Int64.toInt_inj]

/-! ## Filter and semi-join footprint soundness (`scanFilter`, `countFilter`, `existsFilter`) -/

private theorem filter_filter_of_imp {α : Type} {p q : α → Bool}
    (h : ∀ x, p x = true → q x = true) :
    ∀ l : List α, (l.filter q).filter p = l.filter p
  | [] => rfl
  | x :: xs => by
    have ih := filter_filter_of_imp h xs
    cases hp : p x with
    | true => simp only [List.filter_cons, h x hp, hp, ↓reduceIte, ih]
    | false =>
      cases hq : q x with
      | true => simp only [List.filter_cons, hq, hp, Bool.false_eq_true, ↓reduceIte, ih]
      | false => simp only [List.filter_cons, hq, hp, Bool.false_eq_true, ↓reduceIte, ih]

private theorem any_and_eq_filter_any {α : Type} (p q : α → Bool) :
    ∀ l : List α, (l.any fun x => p x && q x) = (l.filter p).any q
  | [] => rfl
  | x :: xs => by
    have ih := any_and_eq_filter_any p q xs
    cases hp : p x <;> simp only [List.any_cons, List.filter_cons, hp, Bool.true_and,
      Bool.false_and, Bool.false_or, ↓reduceIte, Bool.false_eq_true, ih]

private theorem filter_and_eq_filter_filter {α : Type} (p q : α → Bool) :
    ∀ l : List α, (l.filter fun x => p x && q x) = (l.filter p).filter q
  | [] => rfl
  | x :: xs => by
    have ih := filter_and_eq_filter_filter p q xs
    cases hp : p x <;> simp only [List.filter_cons, hp, Bool.true_and, Bool.false_and,
      ↓reduceIte, Bool.false_eq_true, ih]

theorem Sql.Where.conjuncts?_holds : ∀ {w : Sql.Where} {conds : List (Nat × Sql.Cond)},
    w.conjuncts? = some conds →
    ∀ r, w.holds r = conds.all fun (n, cond) => cond.holds (r.getD n .null)
  | .true_, _, h, _ => by cases h; rfl
  | .atom n c, _, h, r => by cases h; simp [Sql.Where.holds]
  | .and a b, conds, h, r => by
    simp only [Sql.Where.conjuncts?, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨ca, ha, cb, hb, rfl⟩ := h
    simp [Sql.Where.holds, conjuncts?_holds ha r, conjuncts?_holds hb r, List.all_append]
  | .or .., _, h, _ => by cases h
  | .not _, _, h, _ => by cases h

/-- If no change in `cs` meets `Sql.Where.spanFor name w`, the rows of `name` satisfying `w` are
identical in `db'` and `db`. -/
theorem Sql.State.Changed.filter_where_eq_of_disjoint_spanFor {cs : List Change}
    {db db' : Sql.State} (hc : Sql.State.Changed cs db db') {name : String} {w : Sql.Where}
    (hd : ∀ c ∈ cs, c.meets (Sql.Where.spanFor name w) = false) :
    (db'.rows name).filter w.holds = (db.rows name).filter w.holds := by
  unfold Sql.Where.spanFor at hd
  cases hconj : w.conjuncts? with
  | none =>
    simp only [hconj] at hd
    rw [hc.rows_eq_of_disjoint_wholeTable hd]
  | some conds =>
    simp only [hconj] at hd
    by_cases hemp : conds.isEmpty
    · simp only [hemp, ↓reduceIte] at hd
      rw [hc.rows_eq_of_disjoint_wholeTable hd]
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hd
      have hkeep : ∀ r, w.holds r = true → (!cs.any (·.covers name r)) = true := by
        intro r hr
        rw [Sql.Where.conjuncts?_holds hconj r] at hr
        simp only [Bool.not_eq_true', List.any_eq_false]
        intro c hcm
        simp [Change.not_covers_range hr (hd c hcm)]
      rw [← filter_filter_of_imp hkeep (db'.rows name), ← filter_filter_of_imp hkeep (db.rows name),
        (hc name).2]

/-- If no change in `cs` meets any span in `f.subSpans`, then `f.holds` agrees on `db'` and `db`
for every outer row. -/
theorem Sql.Filter.holds_eq_of_disjoint_subSpans {cs : List Change} {db db' : Sql.State}
    (hc : Sql.State.Changed cs db db') : ∀ {f : Sql.Filter},
    Disjoint cs f.subSpans → ∀ r, f.holds db' r = f.holds db r
  | .base _, _, _ => rfl
  | .inSubquery col sub, hd, r => by
    have hspan : ∀ c ∈ cs, c.meets (Sql.Where.spanFor sub.table.name sub.where_) = false :=
      fun c hcm => hd c hcm _ (by simp [Sql.Filter.subSpans])
    have hfilt := hc.filter_where_eq_of_disjoint_spanFor hspan
    simp only [Sql.Filter.holds]
    rw [any_and_eq_filter_any, any_and_eq_filter_any, hfilt]
  | .and a b, hd, r => by
    have hda : Disjoint cs a.subSpans :=
      fun c hcm s hs => hd c hcm s (by simp [Sql.Filter.subSpans, hs])
    have hdb : Disjoint cs b.subSpans :=
      fun c hcm s hs => hd c hcm s (by simp [Sql.Filter.subSpans, hs])
    simp [Sql.Filter.holds, holds_eq_of_disjoint_subSpans hc hda r,
      holds_eq_of_disjoint_subSpans hc hdb r]
  | .or a b, hd, r => by
    have hda : Disjoint cs a.subSpans :=
      fun c hcm s hs => hd c hcm s (by simp [Sql.Filter.subSpans, hs])
    have hdb : Disjoint cs b.subSpans :=
      fun c hcm s hs => hd c hcm s (by simp [Sql.Filter.subSpans, hs])
    simp [Sql.Filter.holds, holds_eq_of_disjoint_subSpans hc hda r,
      holds_eq_of_disjoint_subSpans hc hdb r]
  | .not f, hd, r => by
    have hdf : Disjoint cs f.subSpans :=
      fun c hcm s hs => hd c hcm s (by simpa [Sql.Filter.subSpans] using hs)
    simp [Sql.Filter.holds, holds_eq_of_disjoint_subSpans hc hdf r]

private theorem filter_matchesFilter_eq_of_disjoint {cs : List Change} {db db' : Sql.State}
    (hc : Sql.State.Changed cs db db') {s : Sql.Scan} {f : Sql.Filter}
    (houter : ∀ c ∈ cs, c.meets (match s.keyset with
      | none => Sql.Where.spanFor s.table.name s.where_
      | some _ => .wholeTable s.table.name) = false)
    (hsub : Disjoint cs f.subSpans) :
    (db'.rows s.table.name).filter (s.matchesFilter f db') =
      (db.rows s.table.name).filter (s.matchesFilter f db) := by
  have hf : f.holds db' = f.holds db := funext (Sql.Filter.holds_eq_of_disjoint_subSpans hc hsub)
  have hmf : s.matchesFilter f db' = s.matchesFilter f db := by
    funext r; simp [Sql.Scan.matchesFilter, hf]
  rw [hmf]
  unfold Sql.Scan.matchesFilter
  rw [filter_and_eq_filter_filter, filter_and_eq_filter_filter]
  congr 1
  cases hks : s.keyset with
  | some kb =>
    simp only [hks] at houter
    rw [hc.rows_eq_of_disjoint_wholeTable houter]
  | none =>
    simp only [hks] at houter
    have hm : s.matches = s.where_.holds := by funext r; simp [Sql.Scan.matches, hks]
    rw [hm]
    exact hc.filter_where_eq_of_disjoint_spanFor houter

private theorem holds_extraTables_eq {cs : List Change} {db db' : Sql.State}
    (hc : Sql.State.Changed cs db db') (ts : List Table) :
    ts.all (fun t => db'.holds t.name) = ts.all (fun t => db.holds t.name) := by
  induction ts with
  | nil => rfl
  | cons t rest ih => simp [(hc t.name).1, ih]

/-- **Footprint soundness for `Sql.Op.scanFilter`**: if `db'` differs from `db` only by changes
disjoint from `(Sql.Op.scanFilter s f).spans`, `exec` returns the exact same result on `db'` and `db`. -/
theorem Sql.Op.exec_scanFilter_eq_of_disjoint {cs : List Change} {db db' : Sql.State}
    (hc : Sql.State.Changed cs db db') (s : Sql.Scan) (f : Sql.Filter)
    (hd : Disjoint cs (Sql.Op.scanFilter s f).spans) :
    ((Sql.Op.scanFilter s f).exec db').map Prod.fst =
      ((Sql.Op.scanFilter s f).exec db).map Prod.fst := by
  have hfilt := filter_matchesFilter_eq_of_disjoint (s := s) (f := f) hc
    (fun c hcm => hd c hcm _ (by simp only [Sql.Op.spans]; exact List.mem_cons_self))
    (fun c hcm sp hsp => hd c hcm sp (by simp [Sql.Op.spans, hsp]))
  simp only [Sql.Op.exec, Sql.Op.apply, Sql.Op.table, Sql.Op.extraTables, Sql.Op.writes,
    Sql.Op.onState, Sql.Scan.runFilter, (hc s.table.name).1, holds_extraTables_eq hc, hfilt]
  split <;> rfl

/-- **Footprint soundness for `Sql.Op.countFilter`**: if `db'` differs from `db` only by changes
disjoint from `(Sql.Op.countFilter s f).spans`, `exec` returns the exact same result on `db'` and `db`. -/
theorem Sql.Op.exec_countFilter_eq_of_disjoint {cs : List Change} {db db' : Sql.State}
    (hc : Sql.State.Changed cs db db') (s : Sql.Scan) (f : Sql.Filter)
    (hd : Disjoint cs (Sql.Op.countFilter s f).spans) :
    ((Sql.Op.countFilter s f).exec db').map Prod.fst =
      ((Sql.Op.countFilter s f).exec db).map Prod.fst := by
  have hfilt := filter_matchesFilter_eq_of_disjoint (s := s) (f := f) hc
    (fun c hcm => hd c hcm _ (by simp only [Sql.Op.spans]; exact List.mem_cons_self))
    (fun c hcm sp hsp => hd c hcm sp (by simp [Sql.Op.spans, hsp]))
  simp only [Sql.Op.exec, Sql.Op.apply, Sql.Op.table, Sql.Op.extraTables, Sql.Op.writes,
    Sql.Op.onState, (hc s.table.name).1, holds_extraTables_eq hc, hfilt]
  split <;> rfl

/-- **Footprint soundness for `Sql.Op.existsFilter`**: if `db'` differs from `db` only by changes
disjoint from `(Sql.Op.existsFilter s f).spans`, `exec` returns the exact same result on `db'` and `db`. -/
theorem Sql.Op.exec_existsFilter_eq_of_disjoint {cs : List Change} {db db' : Sql.State}
    (hc : Sql.State.Changed cs db db') (s : Sql.Scan) (f : Sql.Filter)
    (hd : Disjoint cs (Sql.Op.existsFilter s f).spans) :
    ((Sql.Op.existsFilter s f).exec db').map Prod.fst =
      ((Sql.Op.existsFilter s f).exec db).map Prod.fst := by
  have hfilt := filter_matchesFilter_eq_of_disjoint (s := s) (f := f) hc
    (fun c hcm => hd c hcm _ (by simp only [Sql.Op.spans]; exact List.mem_cons_self))
    (fun c hcm sp hsp => hd c hcm sp (by simp [Sql.Op.spans, hsp]))
  have hany : (db'.rows s.table.name).any (s.matchesFilter f db') =
      (db.rows s.table.name).any (s.matchesFilter f db) := by
    have h1 : ∀ (l : List Row) (p : Row → Bool), l.any p = !(l.filter p).isEmpty := by
      intro l p
      induction l with
      | nil => rfl
      | cons x xs ih =>
        cases hp : p x <;> simp only [List.any_cons, List.filter_cons, hp, Bool.true_or,
          Bool.false_or, ↓reduceIte, Bool.false_eq_true, List.isEmpty_cons, Bool.not_false, ih]
    rw [h1, h1, hfilt]
  simp only [Sql.Op.exec, Sql.Op.apply, Sql.Op.table, Sql.Op.extraTables, Sql.Op.writes,
    Sql.Op.onState, (hc s.table.name).1, holds_extraTables_eq hc, hany]
  split <;> rfl

/-- **Footprint soundness for `Sql.Op.countBy`**: if `db'` differs from `db` only by changes
disjoint from `(Sql.Op.countBy s col order).spans`, `exec` returns the exact same result on `db'` and `db`. -/
theorem Sql.Op.exec_countBy_eq_of_disjoint {cs : List Change} {db db' : Sql.State}
    (hc : Sql.State.Changed cs db db') (s : Sql.Scan) (col : Nat) (order : Sql.GroupOrder)
    (hd : Disjoint cs (Sql.Op.countBy s col order).spans) :
    ((Sql.Op.countBy s col order).exec db').map Prod.fst =
      ((Sql.Op.countBy s col order).exec db).map Prod.fst := by
  have hfilt : (db'.rows s.table.name).filter s.matches = (db.rows s.table.name).filter s.matches := by
    cases hks : s.keyset with
    | some kb =>
      have hspan : ∀ c ∈ cs, c.meets (.wholeTable s.table.name) = false :=
        fun c hcm => hd c hcm _ (by simp [Sql.Op.spans, hks])
      rw [hc.rows_eq_of_disjoint_wholeTable hspan]
    | none =>
      have hspan : ∀ c ∈ cs, c.meets (Sql.Where.spanFor s.table.name s.where_) = false :=
        fun c hcm => hd c hcm _ (by simp [Sql.Op.spans, hks])
      have hm : s.matches = s.where_.holds := by funext r; simp [Sql.Scan.matches, hks]
      rw [hm]
      exact hc.filter_where_eq_of_disjoint_spanFor hspan
  simp only [Sql.Op.exec, Sql.Op.apply, Sql.Op.table, Sql.Op.extraTables, Sql.Op.writes,
    Sql.Op.overflows, Sql.Op.onState, List.all_nil, (hc s.table.name).1, hfilt]
  split <;> rfl

end Lanes.Db
