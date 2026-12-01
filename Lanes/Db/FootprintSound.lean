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

/-- The row of a key before a write, as the model knows it, covers every row of that key. -/
theorem Change.covers_before (t : Table) {rows : List Row} {k x : Row} (hx : x ∈ rows)
    (hk : t.hasKey k x = true) : (Change.before t (t.only rows k) k).covers t.name x = true := by
  unfold Table.only
  split
  · next r hr =>
    have : x ∈ rows.filter (t.hasKey k) := List.mem_filter.mpr ⟨hx, hk⟩
    rw [hr, List.mem_singleton] at this
    subst this
    exact Change.covers_ofRow t x
  · exact Change.covers_ofKey hk

theorem rows_changed (o : Op) (hw : o.writes = true) (rows : List Row) :
    (o.onRows rows).2.filter
        (fun x => !(o.changes (o.table.only rows) (o.onRows rows).1).any (·.covers o.table.name x)) =
      rows.filter (fun x => !(o.changes (o.table.only rows) (o.onRows rows).1).any (·.covers o.table.name x)) := by
  cases o with
  | get _ _ => simp [Op.writes] at hw
  | scan _ => simp [Op.writes] at hw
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
        (fun x hx hk => by simp [Op.changes, Change.covers_before t hx hk])
  | upsert t r =>
    simp only [Op.onRows, Op.table]
    split
    · rfl
    · rw [filter_insertSorted t (by simp [Op.changes, Change.covers_ofRow]),
        filter_without t _ (fun x hx hk => by simp [Op.changes, Change.covers_before t hx hk])]
  | delete t k =>
    simp only [Op.onRows, Op.table]
    by_cases hk : rows.any (t.hasKey k) = true
    · simp only [hk]
      exact filter_without t _ (fun x hx hxk => by simp [Op.changes, Change.covers_before t hx hxk])
    · have hnone : t.without k rows = rows := by
        simp only [Table.without]
        rw [List.filter_eq_self]
        intro x hx
        simp only [List.any_eq_true, not_exists, not_and] at hk
        simpa using hk x hx
      simp [hk, hnone, Op.changes]

/-- One operation changes only rows its changes cover. -/
theorem Op.changed {o : Op} {db db' : Db} {r : o.Ret} (h : o.apply db = .ok (r, db')) :
    Db.Changed (o.changes (o.table.only (db.rows o.table.name)) r) db db' := by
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
        exact (rows_changed o hw _).symm
      · simp [hn]
    · exact Db.Changed.refl _ _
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

end Lanes.Db
