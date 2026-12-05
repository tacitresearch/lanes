/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Footprint
public import Lanes.Db.Sound
public import Lanes.Proof.List.Basic

/-! # A commit whose changes meet none of a query's spans leaves the query's answer as it was, and a transaction changes only rows its changes cover -/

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

/-- A row a scan admits is not one a change that misses the scan's span covers. -/
theorem Change.not_covers_range {c : Change} {s : Scan} {row : Row} (hr : s.matches row = true)
    (hm : c.meets (.range s.table.name s.conds) = false) : c.covers s.table.name row = false := by
  cases hc : c.covers s.table.name row
  · rfl
  · exfalso
    simp only [Scan.matches, List.all_eq_true] at hr
    simp only [meets, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq, List.all_eq_false] at hm
    rcases hm with hm | ⟨⟨n, cond⟩, hn, hall⟩
    · exact hm (covers_table hc)
    · cases hv : c.cell n with
      | none => simp [hv] at hall
      | some v =>
        have := covers_cell hc hv
        have := hr (n, cond) hn
        simp_all

/-- What a key read or a scan answers on two databases that differ only in rows changes cover,
none of which meets its span, is the same. -/
theorem Read.apply_of_disjoint {cs : List Change} {db db' : Db} (hc : Db.Changed cs db db') (r : Read)
    (hd : ∀ c ∈ cs, c.meets r.span = false) :
    (r.op.apply db).map (·.1) = (r.op.apply db').map (·.1) := by
  have hheld := fun name => (hc name).1
  have hrows := fun name => (hc name).2
  cases r with
  | get t k =>
    simp only [Read.op, Op.apply, Op.writes, Op.table, hheld]
    by_cases hv : ((Op.get t k).valid && db'.holds t.name) = true
    · simp only [hv, ite_true, Except.map, Op.onRows]
      have himp : ∀ row, t.hasKey k row = true → (!cs.any (·.covers t.name row)) = true := by
        intro row hrow
        simp only [Bool.not_eq_true', List.any_eq_false]
        intro c hcs
        simp only [Bool.not_eq_true]
        exact Change.not_covers_key (by simpa [Table.hasKey] using hrow) (hd c hcs)
      rw [find?_of_imp himp, find?_of_imp himp (db'.rows t.name), hrows]
    · simp [hv]
  | scan s =>
    simp only [Read.op, Op.apply, Op.writes, Op.table, hheld]
    by_cases hv : ((Op.scan s).valid && db'.holds s.table.name) = true
    · simp only [hv, ite_true, Except.map, Op.onRows, Scan.run]
      have himp : ∀ row, s.matches row = true → (!cs.any (·.covers s.table.name row)) = true := by
        intro row hrow
        simp only [Bool.not_eq_true', List.any_eq_false]
        intro c hcs
        simp only [Bool.not_eq_true]
        exact Change.not_covers_range hrow (hd c hcs)
      rw [filter_of_imp himp, filter_of_imp himp (db'.rows s.table.name), hrows]
    · simp [hv]
  | count s =>
    simp only [Read.op, Op.apply, Op.writes, Op.table, hheld]
    by_cases hv : ((Op.count s).valid && db'.holds s.table.name) = true
    · simp only [hv, ite_true, Except.map, Op.onRows]
      have himp : ∀ row, s.matches row = true → (!cs.any (·.covers s.table.name row)) = true := by
        intro row hrow
        simp only [Bool.not_eq_true', List.any_eq_false]
        intro c hcs
        simp only [Bool.not_eq_true]
        exact Change.not_covers_range hrow (hd c hcs)
      rw [filter_of_imp himp, filter_of_imp himp (db'.rows s.table.name), hrows]
    · simp [hv]
  | scanCols s cols =>
    simp only [Read.op, Op.apply, Op.writes, Op.table, hheld]
    by_cases hv : ((Op.scanCols s cols).valid && db'.holds s.table.name) = true
    · simp only [hv, ite_true, Except.map, Op.onRows, Scan.run]
      have himp : ∀ row, s.matches row = true → (!cs.any (·.covers s.table.name row)) = true := by
        intro row hrow
        simp only [Bool.not_eq_true', List.any_eq_false]
        intro c hcs
        simp only [Bool.not_eq_true]
        exact Change.not_covers_range hrow (hd c hcs)
      rw [filter_of_imp himp, filter_of_imp himp (db'.rows s.table.name), hrows]
    · simp [hv]

/-- A query whose spans on `db` no change of a commit meets answers on the database after the
commit as on `db`. -/
theorem Query.run_of_disjoint {α : Type} {cs : List Change} {db db' : Db} (hc : Db.Changed cs db db') :
    ∀ q : Query α, Disjoint cs (q.reads db) → q.run db' = q.run db
  | .pure _, _ => rfl
  | .abort _, _ => rfl
  | .read r k, hd => by
    have hr : ∀ c ∈ cs, c.meets r.span = false := fun c hcs => hd c hcs r.span (by
      simp only [Query.reads]; split <;> simp)
    have heq := Read.apply_of_disjoint hc r hr
    simp only [Query.run]
    cases h : r.op.apply db with
    | error e =>
      cases h' : r.op.apply db' with
      | error e' => simp [h, h', Except.map] at heq; simp [heq]
      | ok p => simp [h, h', Except.map] at heq
    | ok p =>
      cases h' : r.op.apply db' with
      | error e' => simp [h, h', Except.map] at heq
      | ok p' =>
        simp only [h, h', Except.map, Except.ok.injEq] at heq
        simp only
        rw [heq]
        refine Query.run_of_disjoint hc (k p'.1) fun c hcs s hs => hd c hcs s ?_
        simp only [Query.reads, h]
        exact List.mem_cons_of_mem _ (heq ▸ hs)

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

theorem rows_changed_of (o : Op) (hw : o.writes = true) (rows : List Row)
    {before : Row → Option Change}
    (hb : ∀ k c, before k = some c → ∀ x ∈ rows, o.table.hasKey k x = true → c.covers o.table.name x = true) :
    (o.onRows rows).2.filter
        (fun x => !(o.changes before (o.onRows rows).1).any (·.covers o.table.name x)) =
      rows.filter (fun x => !(o.changes before (o.onRows rows).1).any (·.covers o.table.name x)) := by
  cases o with
  | get _ _ | getForUpdate _ _ | scan _ | count _ | scanCols _ _ => simp [Op.writes] at hw
  | insert t r =>
    simp only [Op.onRows, Op.table]
    split
    · rfl
    · exact filter_insertSorted t (by simp [Op.changes, Change.covers_ofRow]) _
  | update t r =>
    simp only [Op.onRows, Op.table]
    split
    · rfl
    · exact filter_replace t (by simp [Op.changes, Change.covers_ofRow]) _
        (fun x hx hk => by simp [Op.changes, Change.covers_before_of t (fun c hc => hb _ c hc x hx hk) hk])
  | upsert t r =>
    simp only [Op.onRows, Op.table]
    split
    · rfl
    · rw [filter_insertSorted t (by simp [Op.changes, Change.covers_ofRow]),
        filter_without t _ (fun x hx hk => by simp [Op.changes, Change.covers_before_of t (fun c hc => hb _ c hc x hx hk) hk])]
  | delete t k =>
    simp only [Op.onRows, Op.table]
    by_cases hk : rows.any (t.hasKey k) = true
    · simp only [hk]
      exact filter_without t _ (fun x hx hxk => by simp [Op.changes, Change.covers_before_of t (fun c hc => hb _ c hc x hx hxk) hxk])
    · have hnone : t.without k rows = rows := by
        simp only [Table.without]
        rw [List.filter_eq_self]
        intro x hx
        simp only [List.any_eq_true, not_exists, not_and] at hk
        simpa using hk x hx
      simp [hk, hnone, Op.changes]

theorem Op.changed_of {o : Op} {db db' : Db} {r : o.Ret} {before : Row → Option Change}
    (hb : ∀ k c, before k = some c → ∀ x ∈ db.rows o.table.name, o.table.hasKey k x = true → c.covers o.table.name x = true)
    (h : o.apply db = .ok (r, db')) :
    Db.Changed (o.changes before r) db db' := by
  unfold Op.apply at h
  split at h
  · next hv =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    split
    · next hw =>
      intro name
      refine ⟨(Db.holds_setRows ..).symm, ?_⟩
      have held : db.holds o.table.name = true := by simp_all
      rw [Db.rows_setRows held]
      by_cases hn : name = o.table.name
      · subst hn
        simp only [ite_true]
        exact (rows_changed_of o hw _ hb).symm
      · simp [hn]
    · exact Db.Changed.refl _ _
  · cases h

/-- One operation changes only rows its changes cover. -/
theorem Op.changed {o : Op} {db db' : Db} {r : o.Ret} (h : o.apply db = .ok (r, db')) :
    Db.Changed (o.changes (fun key => (o.table.only (db.rows o.table.name) key).map (Change.ofRow o.table)) r) db db' :=
  Op.changed_of (fun k c hc x hx hk => by
    unfold Table.only at hc
    split at hc
    · next r' hr =>
      simp only [Option.map_some, Option.some.injEq] at hc
      subst hc
      have : x ∈ (db.rows o.table.name).filter (o.table.hasKey k) := List.mem_filter.mpr ⟨hx, hk⟩
      rw [hr, List.mem_singleton] at this
      subst this
      exact Change.covers_ofRow o.table x
    · cases hc) h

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

private theorem find?_take_some {α : Type} {p : α → Bool} :
    ∀ {l : List α} {n : Nat} {a : α}, (l.take n).find? p = some a → l.find? p = some a
  | [], _, _, h => by simp at h
  | x :: xs, 0, _, h => by simp at h
  | x :: xs, n + 1, a, h => by
    simp only [List.take_succ_cons, List.find?_cons] at h ⊢
    cases hp : p x with
    | true => simpa [hp] using h
    | false =>
      simp only [hp] at h
      exact find?_take_some h

private theorem mem_insertSorted_iff (t : Table) (r : Row) :
    ∀ (rows : List Row) (x : Row), x ∈ t.insertSorted r rows ↔ x = r ∨ x ∈ rows
  | [], x => by simp [Table.insertSorted]
  | y :: rest, x => by
    simp only [Table.insertSorted]
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, mem_insertSorted_iff t r rest x]
      constructor <;> (rintro (h | h | h) <;> simp [h])

private theorem mem_without_iff (t : Table) (k : Row) (rows : List Row) (x : Row) :
    x ∈ t.without k rows ↔ x ∈ rows ∧ t.hasKey k x = false := by
  simp [Table.without, List.mem_filter]

private theorem hasKey_eq_of_key {t u : Table} (h : t.key = u.key) (k x : Row) :
    t.hasKey k x = u.hasKey k x := by
  simp [Table.hasKey, Table.keyOf, h]

private theorem mem_scan_run {sc : Scan} {rows : List Row} {r : Row} (h : r ∈ sc.run rows) : r ∈ rows := by
  unfold Scan.run at h
  exact (List.mem_filter.mp ((List.mem_mergeSort (le := sc.before)).mp (List.mem_of_mem_take h))).1

/-- One operation with valid `Seen` changes only rows `Op.changes (s.change o.table)` covers. -/
theorem Op.changed_of_seen {keyOf : String → Nat} {s : Seen} {o : Op} {db db' : Db} {r : o.Ret}
    (hs : s.Valid keyOf db) (hk : o.table.key = keyOf o.table.name) (h : o.apply db = .ok (r, db')) :
    Db.Changed (o.changes (s.change o.table) r) db db' :=
  Op.changed_of (fun k c hc => hs o.table k c hk hc) h

/-- `Seen.after` preserves `Seen.Valid` when the operation's table has unique keys and matches
`keyOf`. -/
theorem Seen.after_valid {keyOf : String → Nat} {s : Seen} {o : Op} {db db' : Db} {ret : o.Ret}
    (hs : s.Valid keyOf db) (huniq : o.table.UniqueKeys (db.rows o.table.name))
    (ho : o.table.key = keyOf o.table.name) (h : o.apply db = .ok (ret, db')) :
    (s.after o ret).Valid keyOf db' := by
  unfold Op.apply at h
  split at h
  · next hv =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have held : db.holds o.table.name = true := by simp_all
    intro t k c ht hc x hx hkx
    cases o with
    | get u k0 =>
      simp only [Op.table] at ho huniq
      simp only [Op.writes, Bool.false_eq_true, ite_false] at hx
      simp only [Op.table, Seen.after, Seen.change, Option.map_eq_some_iff] at hc
      obtain ⟨⟨name, k', c'⟩, hfind, rfl⟩ := hc
      have hfind' := find?_take_some hfind
      rw [List.find?_append] at hfind'
      cases hf1 : (((show Option Row from (Op.get u k0).onRows (db.rows u.name) |>.1).toList.map (Seen.entry u)).find?
          (fun p => p.1 == t.name && p.2.1 == k)) with
      | some p =>
        simp only [hf1, Option.some_or, Option.some.injEq] at hfind'
        subst hfind'
        have hp_pred := List.find?_some hf1
        have hp_mem := List.mem_of_find?_eq_some hf1
        simp only [Bool.and_eq_true, beq_iff_eq] at hp_pred
        obtain ⟨r, hr_mem, hp_eq⟩ := List.mem_map.mp hp_mem
        simp only [Seen.entry, Prod.mk.injEq] at hp_eq
        obtain ⟨hname, hk_eq, hc_eq⟩ := hp_eq
        have hr_find : (db.rows u.name).find? (u.hasKey k0) = some r := by
          simpa [Op.onRows, Option.mem_toList] using hr_mem
        have hr_in := List.mem_of_find?_eq_some hr_find
        have htn : u.name = t.name := hname.trans hp_pred.1
        have htk : t.key = u.key := ht.trans (by rw [← htn, ho])
        have hux : u.hasKey (u.keyOf r) x = true := by
          rw [← hasKey_eq_of_key htk, hk_eq, hp_pred.2]; exact hkx
        have hxr : r = x := huniq r hr_in x (htn ▸ hx) hux
        subst hxr
        rw [← hc_eq, ← htn]
        exact Change.covers_ofRow u r
      | none =>
        simp only [hf1, Option.none_or] at hfind'
        exact hs t k c' ht (by simp [Seen.change, hfind']) x hx hkx
    | getForUpdate u k0 =>
      simp only [Op.table] at ho huniq
      simp only [Op.writes, Bool.false_eq_true, ite_false] at hx
      simp only [Op.table, Seen.after, Seen.change, Option.map_eq_some_iff] at hc
      obtain ⟨⟨name, k', c'⟩, hfind, rfl⟩ := hc
      have hfind' := find?_take_some hfind
      rw [List.find?_append] at hfind'
      cases hf1 : (((show Option Row from (Op.getForUpdate u k0).onRows (db.rows u.name) |>.1).toList.map (Seen.entry u)).find?
          (fun p => p.1 == t.name && p.2.1 == k)) with
      | some p =>
        simp only [hf1, Option.some_or, Option.some.injEq] at hfind'
        subst hfind'
        have hp_pred := List.find?_some hf1
        have hp_mem := List.mem_of_find?_eq_some hf1
        simp only [Bool.and_eq_true, beq_iff_eq] at hp_pred
        obtain ⟨r, hr_mem, hp_eq⟩ := List.mem_map.mp hp_mem
        simp only [Seen.entry, Prod.mk.injEq] at hp_eq
        obtain ⟨hname, hk_eq, hc_eq⟩ := hp_eq
        have hr_find : (db.rows u.name).find? (u.hasKey k0) = some r := by
          simpa [Op.onRows, Option.mem_toList] using hr_mem
        have hr_in := List.mem_of_find?_eq_some hr_find
        have htn : u.name = t.name := hname.trans hp_pred.1
        have htk : t.key = u.key := ht.trans (by rw [← htn, ho])
        have hux : u.hasKey (u.keyOf r) x = true := by
          rw [← hasKey_eq_of_key htk, hk_eq, hp_pred.2]; exact hkx
        have hxr : r = x := huniq r hr_in x (htn ▸ hx) hux
        subst hxr
        rw [← hc_eq, ← htn]
        exact Change.covers_ofRow u r
      | none =>
        simp only [hf1, Option.none_or] at hfind'
        exact hs t k c' ht (by simp [Seen.change, hfind']) x hx hkx
    | count _ | scanCols _ _ =>
      simp only [Op.writes, Bool.false_eq_true, ite_false] at hx
      simp only [Seen.after] at hc
      exact hs t k c ht hc x hx hkx
    | scan sc =>
      simp only [Op.table] at ho huniq
      simp only [Op.writes, Bool.false_eq_true, ite_false] at hx
      simp only [Op.table, Seen.after, Seen.change, Option.map_eq_some_iff] at hc
      obtain ⟨⟨name, k', c'⟩, hfind, rfl⟩ := hc
      have hfind' := find?_take_some hfind
      rw [List.find?_append] at hfind'
      cases hf1 : (((show List Row from (Op.scan sc).onRows (db.rows sc.table.name) |>.1).map (Seen.entry sc.table)).find?
          (fun p => p.1 == t.name && p.2.1 == k)) with
      | some p =>
        simp only [hf1, Option.some_or, Option.some.injEq] at hfind'
        subst hfind'
        have hp_pred := List.find?_some hf1
        have hp_mem := List.mem_of_find?_eq_some hf1
        simp only [Bool.and_eq_true, beq_iff_eq] at hp_pred
        obtain ⟨r, hr_mem, hp_eq⟩ := List.mem_map.mp hp_mem
        simp only [Seen.entry, Prod.mk.injEq] at hp_eq
        obtain ⟨hname, hk_eq, hc_eq⟩ := hp_eq
        have hr_in : r ∈ db.rows sc.table.name := mem_scan_run hr_mem
        have htn : sc.table.name = t.name := hname.trans hp_pred.1
        have htk : t.key = sc.table.key := ht.trans (by rw [← htn, ho])
        have hux : sc.table.hasKey (sc.table.keyOf r) x = true := by
          rw [← hasKey_eq_of_key htk, hk_eq, hp_pred.2]; exact hkx
        have hxr : r = x := huniq r hr_in x (htn ▸ hx) hux
        subst hxr
        rw [← hc_eq, ← htn]
        exact Change.covers_ofRow sc.table r
      | none =>
        simp only [hf1, Option.none_or] at hfind'
        exact hs t k c' ht (by simp [Seen.change, hfind']) x hx hkx
    | insert u r =>
      simp only [Op.table] at held ho
      simp only [Op.writes, ↓reduceIte, Op.table] at hx hc
      rw [Db.rows_setRows held] at hx
      simp only [Op.onRows, Seen.after] at hx hc
      by_cases hfail : ((db.rows u.name).any (u.hasKey (u.keyOf r)) || u.clashes (db.rows u.name) r) = true
      · simp only [hfail, ite_true, Bool.false_eq_true, ite_false] at hx hc
        by_cases htn : t.name = u.name
        · simp only [htn, ↓reduceIte] at hx; exact hs t k c ht hc x (htn ▸ hx) hkx
        · simp only [htn, ↓reduceIte] at hx; exact hs t k c ht hc x hx hkx
      · simp only [eq_false hfail, ite_false, ite_true, Seen.change, Option.map_eq_some_iff] at hx hc
        obtain ⟨⟨name, k', c'⟩, hfind, rfl⟩ := hc
        have hfind' := find?_take_some hfind
        simp only [List.find?_cons, Seen.entry] at hfind'
        by_cases hhit : (u.name == t.name && u.keyOf r == k) = true
        · simp only [hhit, Option.some.injEq] at hfind'
          obtain ⟨rfl, rfl, rfl⟩ := hfind'
          simp only [Bool.and_eq_true, beq_iff_eq] at hhit
          obtain ⟨htn, hk_eq⟩ := hhit
          simp only [← htn, ↓reduceIte] at hx
          rcases (mem_insertSorted_iff u r _ x).mp hx with rfl | hx_old
          · rw [← htn]; exact Change.covers_ofRow u x
          · exfalso
            have htk : t.key = u.key := ht.trans (by rw [← htn, ho])
            have hux : u.hasKey (u.keyOf r) x = true := by
              rw [← hasKey_eq_of_key htk, hk_eq]; exact hkx
            have ha : (db.rows u.name).any (u.hasKey (u.keyOf r)) = true :=
              List.any_eq_true.mpr ⟨x, hx_old, hux⟩
            exact hfail (by simp [ha])
        · have hhit_f : (u.name == t.name && u.keyOf r == k) = false := Bool.eq_false_iff.mpr hhit
          simp only [hhit_f] at hfind'
          have hmem : x ∈ db.rows t.name := by
            by_cases htn : t.name = u.name
            · simp only [htn, ↓reduceIte] at hx
              rcases (mem_insertSorted_iff u r _ x).mp hx with rfl | hx_old
              · exfalso
                have htk : t.key = u.key := ht.trans (by rw [htn, ho])
                have hk_eq : u.keyOf x = k := by
                  simpa [Table.hasKey, Table.keyOf, htk] using hkx
                simp [htn, hk_eq] at hhit
              · exact htn ▸ hx_old
            · simp only [htn, ↓reduceIte] at hx; exact hx
          exact hs t k c' ht (by simp [Seen.change, hfind']) x hmem hkx
    | update u r =>
      simp only [Op.table] at held ho
      simp only [Op.writes, ↓reduceIte, Op.table] at hx hc
      rw [Db.rows_setRows held] at hx
      simp only [Op.onRows, Seen.after] at hx hc
      by_cases hfail : (!(db.rows u.name).any (u.hasKey (u.keyOf r)) || u.clashes (db.rows u.name) r) = true
      · simp only [hfail, ite_true, Bool.false_eq_true, ite_false] at hx hc
        by_cases htn : t.name = u.name
        · simp only [htn, ↓reduceIte] at hx; exact hs t k c ht hc x (htn ▸ hx) hkx
        · simp only [htn, ↓reduceIte] at hx; exact hs t k c ht hc x hx hkx
      · simp only [eq_false hfail, ite_false, ite_true, Seen.change, Option.map_eq_some_iff] at hx hc
        obtain ⟨⟨name, k', c'⟩, hfind, rfl⟩ := hc
        have hfind' := find?_take_some hfind
        simp only [List.find?_cons, Seen.entry] at hfind'
        by_cases hhit : (u.name == t.name && u.keyOf r == k) = true
        · simp only [hhit, Option.some.injEq] at hfind'
          obtain ⟨rfl, rfl, rfl⟩ := hfind'
          simp only [Bool.and_eq_true, beq_iff_eq] at hhit
          obtain ⟨htn, hk_eq⟩ := hhit
          simp only [← htn, ↓reduceIte] at hx
          obtain ⟨y, _, hxy⟩ := List.mem_map.mp hx
          by_cases hyk : u.hasKey (u.keyOf r) y = true
          · simp only [hyk, ↓reduceIte] at hxy
            subst hxy
            rw [← htn]; exact Change.covers_ofRow u r
          · exfalso
            have hyk_f : u.hasKey (u.keyOf r) y = false := Bool.eq_false_iff.mpr hyk
            simp only [hyk_f, Bool.false_eq_true, ↓reduceIte] at hxy
            subst hxy
            have htk : t.key = u.key := ht.trans (by rw [← htn, ho])
            have : u.hasKey (u.keyOf r) y = true := by rw [← hasKey_eq_of_key htk, hk_eq]; exact hkx
            exact hyk this
        · have hhit_f : (u.name == t.name && u.keyOf r == k) = false := Bool.eq_false_iff.mpr hhit
          simp only [hhit_f] at hfind'
          have hmem : x ∈ db.rows t.name := by
            by_cases htn : t.name = u.name
            · simp only [htn, ↓reduceIte] at hx
              obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hx
              by_cases hyk : u.hasKey (u.keyOf r) y = true
              · exfalso
                simp only [hyk, ↓reduceIte] at hxy
                subst hxy
                have htk : t.key = u.key := ht.trans (by rw [htn, ho])
                have hk_eq : u.keyOf r = k := by simpa [Table.hasKey, Table.keyOf, htk] using hkx
                simp [htn, hk_eq] at hhit
              · have hyk_f : u.hasKey (u.keyOf r) y = false := Bool.eq_false_iff.mpr hyk
                simp only [hyk_f, Bool.false_eq_true, ↓reduceIte] at hxy
                subst hxy
                exact htn ▸ hy
            · simp only [htn, ↓reduceIte] at hx; exact hx
          exact hs t k c' ht (by simp [Seen.change, hfind']) x hmem hkx
    | upsert u r =>
      simp only [Op.table] at held ho
      simp only [Op.writes, ↓reduceIte, Op.table] at hx hc
      rw [Db.rows_setRows held] at hx
      simp only [Op.onRows, Seen.after] at hx hc
      by_cases hfail : u.clashes (db.rows u.name) r = true
      · simp only [hfail, ite_true, Bool.false_eq_true, ite_false] at hx hc
        by_cases htn : t.name = u.name
        · simp only [htn, ↓reduceIte] at hx; exact hs t k c ht hc x (htn ▸ hx) hkx
        · simp only [htn, ↓reduceIte] at hx; exact hs t k c ht hc x hx hkx
      · simp only [eq_false hfail, ite_false, ite_true, Seen.change, Option.map_eq_some_iff] at hx hc
        obtain ⟨⟨name, k', c'⟩, hfind, rfl⟩ := hc
        have hfind' := find?_take_some hfind
        simp only [List.find?_cons, Seen.entry] at hfind'
        by_cases hhit : (u.name == t.name && u.keyOf r == k) = true
        · simp only [hhit, Option.some.injEq] at hfind'
          obtain ⟨rfl, rfl, rfl⟩ := hfind'
          simp only [Bool.and_eq_true, beq_iff_eq] at hhit
          obtain ⟨htn, hk_eq⟩ := hhit
          simp only [← htn, ↓reduceIte] at hx
          rcases (mem_insertSorted_iff u r _ x).mp hx with rfl | hx_wo
          · rw [← htn]; exact Change.covers_ofRow u x
          · exfalso
            have hx_wo' := (mem_without_iff u (u.keyOf r) _ x).mp hx_wo
            have htk : t.key = u.key := ht.trans (by rw [← htn, ho])
            have : u.hasKey (u.keyOf r) x = true := by rw [← hasKey_eq_of_key htk, hk_eq]; exact hkx
            simp [this] at hx_wo'
        · have hhit_f : (u.name == t.name && u.keyOf r == k) = false := Bool.eq_false_iff.mpr hhit
          simp only [hhit_f] at hfind'
          have hmem : x ∈ db.rows t.name := by
            by_cases htn : t.name = u.name
            · simp only [htn, ↓reduceIte] at hx
              rcases (mem_insertSorted_iff u r _ x).mp hx with rfl | hx_wo
              · exfalso
                have htk : t.key = u.key := ht.trans (by rw [htn, ho])
                have hk_eq : u.keyOf x = k := by simpa [Table.hasKey, Table.keyOf, htk] using hkx
                simp [htn, hk_eq] at hhit
              · exact htn ▸ ((mem_without_iff u (u.keyOf r) _ x).mp hx_wo).1
            · simp only [htn, ↓reduceIte] at hx; exact hx
          exact hs t k c' ht (by simp [Seen.change, hfind']) x hmem hkx
    | delete u k0 =>
      simp only [Op.table] at held
      simp only [Op.writes, ↓reduceIte, Op.table] at hx
      rw [Db.rows_setRows held] at hx
      simp only [Op.onRows, Seen.after] at hx hc
      have hmem : x ∈ db.rows t.name := by
        by_cases htn : t.name = u.name
        · simp only [htn, ↓reduceIte] at hx
          exact htn ▸ ((mem_without_iff u k0 _ x).mp hx).1
        · simp only [htn, ↓reduceIte] at hx; exact hx
      exact hs t k c ht hc x hmem hkx
  · cases h

/-- A transaction changes only rows its changes cover. -/
theorem Txn.runChanges_changed {α : Type} :
    ∀ (t : Txn α) {db db' : Db} {a : α} {cs : List Change}, t.runChanges db = .ok (a, db', cs) → Db.Changed cs db db'
  | .pure _, _, _, _, _, h => by simp only [Txn.runChanges, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl, rfl⟩ := h; exact Db.Changed.refl _ _
  | .abort _, _, _, _, _, h => by simp [Txn.runChanges] at h
  | .op o k, db, _, _, _, h => by
    simp only [Txn.runChanges] at h
    split at h
    · next r db1 ho =>
      cases hk : (k r).runChanges db1 with
      | error e => simp [hk, Except.map] at h
      | ok p =>
        obtain ⟨a', db2, cs'⟩ := p
        simp only [hk, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        exact (Op.changed ho).trans (Txn.runChanges_changed (k r) hk)
    · cases h

/-- `runChanges` is the transaction's run, with its changes beside it. -/
theorem Txn.runChanges_run {α : Type} :
    ∀ (t : Txn α) (db : Db), (t.runChanges db).map (fun (a, db', _) => (a, db')) = t.run db
  | .pure _, _ => rfl
  | .abort _, _ => rfl
  | .op o k, db => by
    simp only [Txn.runChanges, Txn.run]
    cases o.apply db with
    | error e => rfl
    | ok p =>
      obtain ⟨r, db1⟩ := p
      simp only
      rw [← Txn.runChanges_run (k r) db1]
      cases (k r).runChanges db1 <;> rfl

/-- A query whose spans on `db` meet none of the changes of a transaction that ran on `db`
answers on the database after it as on `db`. -/
theorem Query.run_after {α β : Type} (q : Query α) (t : Txn β) {db db' : Db} {b : β} {cs : List Change}
    (ht : t.runChanges db = .ok (b, db', cs)) (hd : Change.touches cs (q.reads db) = false) :
    q.run db' = q.run db :=
  Query.run_of_disjoint (Txn.runChanges_changed t ht) q (Change.touches_false hd)

/-- A query reads the same spans on two databases that differ only in rows changes cover, none of
which meets its spans on the first. -/
theorem Query.reads_of_disjoint {α : Type} {cs : List Change} {db db' : Db} (hc : Db.Changed cs db db') :
    ∀ q : Query α, Disjoint cs (q.reads db) → q.reads db' = q.reads db
  | .pure _, _ => rfl
  | .abort _, _ => rfl
  | .read r k, hd => by
    have hr : ∀ c ∈ cs, c.meets r.span = false := fun c hcs => hd c hcs r.span (by
      simp only [Query.reads]; split <;> simp)
    have heq := Read.apply_of_disjoint hc r hr
    simp only [Query.reads]
    cases h : r.op.apply db with
    | error e =>
      cases h' : r.op.apply db' with
      | error e' => rfl
      | ok p => simp [h, h', Except.map] at heq
    | ok p =>
      cases h' : r.op.apply db' with
      | error e' => simp [h, h', Except.map] at heq
      | ok p' =>
        simp only [h, h', Except.map, Except.ok.injEq] at heq
        simp only
        rw [heq]
        congr 1
        refine Query.reads_of_disjoint hc (k p'.1) fun c hcs s hs => hd c hcs s ?_
        simp only [Query.reads, h]
        exact List.mem_cons_of_mem _ (heq ▸ hs)

/-- Transactions committed one after another from a database, each run on the one before, with
the changes of each. -/
inductive Commits : Db → Db → List (List Change) → Prop where
  | nil (db : Db) : Commits db db []
  | cons {β : Type} {db db' db'' : Db} {cs : List Change} {css : List (List Change)} (t : Txn β) (b : β)
      (ht : t.runChanges db = .ok (b, db', cs)) (rest : Commits db' db'' css) : Commits db db'' (cs :: css)

/-- A query none of whose spans on `db` meets a change of any of the commits after `db` answers
after them as on `db`, and reads the same spans. -/
theorem Query.run_after_commits {α : Type} (q : Query α) {db db' : Db} {css : List (List Change)}
    (hcs : Commits db db' css) (hd : ∀ cs ∈ css, Change.touches cs (q.reads db) = false) :
    q.run db' = q.run db ∧ q.reads db' = q.reads db := by
  induction hcs with
  | nil => exact ⟨rfl, rfl⟩
  | cons t b ht rest ih =>
    have h1 := Change.touches_false (hd _ List.mem_cons_self)
    have hc := Txn.runChanges_changed t ht
    have hreads := Query.reads_of_disjoint hc q h1
    have hrun := Query.run_of_disjoint hc q h1
    have := ih (fun cs hm => by rw [hreads]; exact hd cs (List.mem_cons_of_mem _ hm))
    exact ⟨this.1.trans hrun, this.2.trans hreads⟩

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

/-- When SQL `RETURNING` supplies all rows of the affected key present before an `Op`,
`Op.changesReturning` soundly covers the state transition without needing a client `Seen` cache. -/
theorem Op.changed_of_returning {o : Op} {db db' : Db} {r : o.Ret} {olds : List Row}
    {before : Row → Option Change}
    (holds_cover : ∀ x ∈ db.rows o.table.name,
      (match o with
        | .update t row | .upsert t row => t.hasKey (t.keyOf row) x
        | .delete t k => t.hasKey k x
        | _ => false) = true → x ∈ olds)
    (h : o.apply db = .ok (r, db')) :
    Db.Changed (o.changesReturning (some olds) before r) db db' := by
  unfold Op.apply at h
  split at h
  · next hv =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    split
    · next hw =>
      intro name
      refine ⟨(Db.holds_setRows ..).symm, ?_⟩
      have held : db.holds o.table.name = true := by simp_all
      rw [Db.rows_setRows held]
      by_cases hn : name = o.table.name
      · subst hn
        simp only [ite_true]
        cases o with
        | get _ _ | getForUpdate _ _ | scan _ | count _ | scanCols _ _ => simp [Op.writes] at hw
        | insert t row =>
          simp only [Op.onRows, Op.table]
          by_cases hc : ((db.rows t.name).any (t.hasKey (t.keyOf row)) || t.clashes (db.rows t.name) row) = true
          · simp [hc]
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            exact (filter_insertSorted t (by simp [Op.changesReturning, Change.covers_ofRow]) _).symm
        | update t row =>
          simp only [Op.onRows, Op.table]
          by_cases hc : (!(db.rows t.name).any (t.hasKey (t.keyOf row)) || t.clashes (db.rows t.name) row) = true
          · simp [hc]
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            refine (filter_replace t (by simp [Op.changesReturning, Change.covers_ofRow]) _
              (fun x hx hk => ?_)).symm
            have hmem : x ∈ olds := holds_cover x hx hk
            simp only [Op.changesReturning, ↓reduceIte, List.any_cons, Bool.not_eq_false',
              Bool.or_eq_true, List.any_eq_true]
            right
            exact ⟨Change.ofRow t x, List.mem_map.mpr ⟨x, hmem, rfl⟩, Change.covers_ofRow t x⟩
        | upsert t row =>
          simp only [Op.onRows, Op.table]
          by_cases hc : t.clashes (db.rows t.name) row = true
          · simp [hc]
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            rw [filter_insertSorted t (by simp [Op.changesReturning, Change.covers_ofRow]),
              filter_without t _ (fun x hx hk => ?_)]
            have hmem : x ∈ olds := holds_cover x hx hk
            simp only [Op.changesReturning, ↓reduceIte, List.any_cons, Bool.not_eq_false',
              Bool.or_eq_true, List.any_eq_true]
            right
            exact ⟨Change.ofRow t x, List.mem_map.mpr ⟨x, hmem, rfl⟩, Change.covers_ofRow t x⟩
        | delete t k =>
          simp only [Op.onRows, Op.table]
          by_cases hk : (db.rows t.name).any (t.hasKey k) = true
          · simp only [hk]
            refine (filter_without t _ (fun x hx hxk => ?_)).symm
            have hmem : x ∈ olds := holds_cover x hx hxk
            simp only [Op.changesReturning, ↓reduceIte, Bool.not_eq_false', List.any_eq_true]
            exact ⟨Change.ofRow t x, List.mem_map.mpr ⟨x, hmem, rfl⟩, Change.covers_ofRow t x⟩
          · have hnone : t.without k (db.rows t.name) = db.rows t.name := by
              simp only [Table.without]
              rw [List.filter_eq_self]
              intro x hx
              simp only [List.any_eq_true, not_exists, not_and] at hk
              simpa using hk x hx
            simp [hk, hnone]
      · simp [hn]
    · exact Db.Changed.refl _ _
  · cases h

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
      hnamed, ↓reduceIte, Option.all_some, Cond.holds]
    rw [beq_eq_false_iff_ne]
    intro hcmp
    exact hne (by simpa [List.getD_eq_getElem?_getD] using (Value.compare_eq_iff _ _).mp hcmp)
  rcases hc with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · exact hrow r (hafter r hr).1 (hafter r hr).2
  · exact hrow r (hbefore r hr).1 (hbefore r hr).2

end Lanes.Db
