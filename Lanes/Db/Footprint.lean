/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.ReadOnly

/-! # Footprints: what a query reads, as keys and index ranges, and what a transaction's writes may have changed, from its typed operations -/

@[expose] public section

namespace Lanes.Db

/-- What one read of a query covers: the row of a key, the rows a scan's conditions admit, or a
conservative whole-table fallback for complex predicates (`LIKE`, `!=`, aggregates, `EXISTS`). -/
inductive Span where
  | key (table : String) (key : Row)
  | range (table : String) (conds : List (Nat × Cond))
  | wholeTable (table : String)
  deriving DecidableEq, Repr, Hashable

/-- A row a write may have changed: each column's value, or `none` where it is not known. -/
structure Change where
  table : String
  cells : List (Option Value)
  deriving DecidableEq, Repr, Hashable

namespace Change

def cell (c : Change) (n : Nat) : Option Value := c.cells.getD n none

/-- Whether `row` of `name` may be the row `c` changed: it agrees with every cell known. -/
def covers (c : Change) (name : String) (row : Row) : Bool :=
  c.table == name && (List.range c.cells.length).all fun n => (c.cell n).all (· == row.getD n .null)

/-- Whether a row the change may have changed is one the span covers. -/
def meets (c : Change) : Span → Bool
  | .key t k => c.table == t && (List.range k.length).all fun n => (c.cell n).all (· == k.getD n .null)
  | .range t conds => c.table == t && conds.all fun (n, cond) => (c.cell n).all cond.holds
  | .wholeTable t => c.table == t

end Change

/-- Bucket keys for indexed live-watch matching: partitions watches by table and leading key values
so `commit` visits only candidate watches instead of scanning all watches. -/
inductive SpanBucket where
  | key1 (table : String) (v0 : Value)
  | key2 (table : String) (v0 v1 : Value)
  | key1Wild (table : String) (v0 : Value)
  | tableRange (table : String)
  | tableAll (table : String)
  deriving DecidableEq, Repr, Hashable

def Span.buckets : Span → List SpanBucket
  | .key t [] => [.tableRange t, .tableAll t]
  | .key t [v0] => [.key1 t v0, .tableAll t]
  | .key t (v0 :: v1 :: _) => [.key2 t v0 v1, .key1Wild t v0, .tableAll t]
  | .range t _ => [.tableRange t, .tableAll t]
  | .wholeTable t => [.tableRange t, .tableAll t]

def Change.buckets (c : Change) : List SpanBucket :=
  match c.cell 0, c.cell 1 with
  | none, _ => [.tableAll c.table]
  | some v0, none => [.key1 c.table v0, .key1Wild c.table v0, .tableRange c.table]
  | some v0, some v1 => [.key1 c.table v0, .key2 c.table v0 v1, .tableRange c.table]

def Change.ofRow (t : Table) (row : Row) : Change :=
  { table := t.name, cells := (List.range row.length).map fun n => if t.named n then some (row.getD n .null) else none }

/-- The row of a key, nothing else known. -/
def Change.ofKey (t : Table) (key : Row) : Change :=
  { table := t.name, cells := key.map some }

/-- The row of `key` a write replaced or deleted: its projected change where the row is known. -/
def Change.before (t : Table) (old : Option Change) (key : Row) : Change :=
  old.getD (.ofKey t key)

/-- The one row of `key` among `rows`, if there is exactly one. -/
def Table.only (t : Table) (rows : List Row) (key : Row) : Option Row :=
  match rows.filter (t.hasKey key) with
  | [r] => some r
  | _ => none

def Read.span : Read → Span
  | .get t k => .key t.name k
  | .scan s | .count s | .scanCols s _ => .range s.table.name s.conds

/-- What a write that answered `done` may have changed: the row it writes, and the row of its key
before, as `before` knows it; nothing, if it did nothing. -/
def Op.changes (before : Row → Option Change) : (o : Op) → o.Ret → List Change
  | .get .., _ | .getForUpdate .., _ | .scan _, _ | .count _, _ | .scanCols .., _ => []
  | .insert t r, done => if (show Bool from done) then [.ofRow t r] else []
  | .update t r, done | .upsert t r, done =>
    if (show Bool from done) then [.ofRow t r, .before t (before (t.keyOf r)) (t.keyOf r)] else []
  | .delete t k, done => if (show Bool from done) then [.before t (before k) k] else []

/-- Rows captured directly by a SQL `RETURNING` clause on a write (`INSERT`, `UPDATE`, `DELETE`). -/
structure Returning where
  before : List Row := []
  after : List Row := []
  deriving DecidableEq, Repr, Hashable

/-- Exact PK and secondary-index `Change`s computed from SQL `RETURNING` rows without needing
the client `Seen` cache or blind-write table-wide invalidation. -/
def Returning.changes (t : Table) (ret : Returning) : List Change :=
  ret.after.map (Change.ofRow t) ++ ret.before.map (Change.ofRow t)

/-- Exact `Change`s for a typed `Op` when SQL `RETURNING` supplies the old row(s) replaced or
deleted (`oldRows`), falling back to `before` only when `RETURNING` rows are unavailable. -/
def Op.changesReturning (oldRows : Option (List Row)) (before : Row → Option Change) :
    (o : Op) → o.Ret → List Change
  | .get .., _ | .getForUpdate .., _ | .scan _, _ | .count _, _ | .scanCols .., _ => []
  | .insert t r, done => if (show Bool from done) then [.ofRow t r] else []
  | .update t r, done | .upsert t r, done =>
    if (show Bool from done) then
      match oldRows with
      | some olds => .ofRow t r :: olds.map (Change.ofRow t)
      | none => [.ofRow t r, .before t (before (t.keyOf r)) (t.keyOf r)]
    else []
  | .delete t k, done =>
    if (show Bool from done) then
      match oldRows with
      | some olds => olds.map (Change.ofRow t)
      | none => [.before t (before k) k]
    else []

/-- Maximum rows remembered during one transaction. -/
def Seen.seen_max : Nat := 128

/-- Rows a transaction read or wrote, each as its table name, key, and projected change (key and
index columns only, latest first), capped at `Seen.seen_max`. -/
abbrev Seen := List (String × Row × Change)

namespace Seen

def change (s : Seen) (t : Table) (key : Row) : Option Change :=
  (s.find? fun (name, k, _) => name == t.name && k == key).map (·.2.2)

def entry (t : Table) (r : Row) : String × Row × Change :=
  (t.name, t.keyOf r, Change.ofRow t r)

def after (s : Seen) : (o : Op) → o.Ret → Seen
  | .get t _, found | .getForUpdate t _, found => ((show Option Row from found).toList.map (entry t) ++ s).take seen_max
  | .scan sc, rows => ((show List Row from rows).map (entry sc.table) ++ s).take seen_max
  | .count _, _ | .scanCols .., _ => s
  | .insert t r, done | .update t r, done | .upsert t r, done =>
    if (show Bool from done) then (entry t r :: s).take seen_max else s
  | .delete .., _ => s

end Seen

/-- What the query reads on `db`: a span for each read it makes there. -/
def Query.reads {α : Type} : Query α → Db → List Span
  | .pure _, _ | .abort _, _ => []
  | .read r k, db =>
    match r.op.apply db with
    | .ok (x, _) => r.span :: (k x).reads db
    | .error _ => [r.span]

/-- The transaction's run, with what its writes may have changed. -/
def Txn.runChanges {α : Type} : Txn α → Db → Except String (α × Db × List Change)
  | .pure a, db => .ok (a, db, [])
  | .abort why, _ => .error why
  | .op o k, db =>
    match o.apply db with
    | .ok (r, db') =>
      ((k r).runChanges db').map fun (a, db'', cs) =>
        (a, db'', o.changes (fun key => (o.table.only (db.rows o.table.name) key).map (Change.ofRow o.table)) r ++ cs)
    | .error e => .error e

/-- `db'` differs from `db` only in rows some change covers: the same tables, and in each the
same rows no change covers, in the same order. -/
def Db.Changed (cs : List Change) (db db' : Db) : Prop :=
  ∀ name, db.holds name = db'.holds name ∧
    (db.rows name).filter (fun r => !cs.any (·.covers name r)) =
      (db'.rows name).filter (fun r => !cs.any (·.covers name r))

/-- No change meets a span. -/
def Disjoint (cs : List Change) (spans : List Span) : Prop := ∀ c ∈ cs, ∀ s ∈ spans, c.meets s = false

/-- Whether some change meets some span: a commit of `cs` may change what `spans` read. -/
def Change.touches (cs : List Change) (spans : List Span) : Bool := cs.any fun c => spans.any c.meets

theorem Change.touches_false {cs : List Change} {spans : List Span} (h : touches cs spans = false) :
    Disjoint cs spans := by
  intro c hc s hs
  simp only [touches, List.any_eq_false, Bool.not_eq_true] at h
  exact h c hc s hs

end Lanes.Db
