/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Query

/-! # Footprints: what a query reads, as keys and index ranges, and what a transaction's writes may have changed, from its typed operations -/

@[expose] public section

namespace Lanes.Db

/-- What one read of a query covers: the row of a key, the rows a scan's conditions admit, or a
conservative whole-table fallback for complex predicates (`OR`, `NOT`, keyset cursors, aggregates, `EXISTS`). -/
inductive Span where
  | key (table : String) (key : Row)
  | range (table : String) (conds : List (Nat × SqlCond))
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

/-- Flatten a conjunctive `SqlWhere` (no `OR`/`NOT`) into column conditions for `Span.range`. -/
def SqlWhere.conjuncts? : SqlWhere → Option (List (Nat × SqlCond))
  | .true_ => some []
  | .atom n c => some [(n, c)]
  | .and a b => do return (← a.conjuncts?) ++ (← b.conjuncts?)
  | .or .. | .not _ => none

/-- Read footprint `Span`s covered by a `SqlOp` (shared by PostgreSQL, SQLite, and Memory drivers).
Typed reads yield exact `.key`/`.range`/`.wholeTable` spans; `.rawRead` invalidates every declared
table (or `liveTables` when `tables` is empty). -/
def SqlOp.spans (liveTables : List String := []) : SqlOp → List Span
  | .get t k | .getForUpdate t k _ => [.key t.name k]
  | .scan s | .count s =>
    match s.keyset, s.where_.conjuncts? with
    | none, some cs2 => [.range s.table.name (s.conds ++ cs2)]
    | some _, _ | none, none => [.wholeTable s.table.name]
  | .exists_ s | .aggregate s _ _ => [.wholeTable s.table.name]
  | .rawRead tables _ _ =>
    (if tables.isEmpty then liveTables else tables).map Span.wholeTable
  | .insert .. | .upsert .. | .update .. | .patch .. | .updateWhere ..
  | .delete .. | .deleteWhere .. => []

/-- Rows captured directly by a SQL `RETURNING` clause on a write (`INSERT`, `UPDATE`, `DELETE`). -/
structure Returning where
  before : List Row := []
  after : List Row := []
  deriving DecidableEq, Repr, Hashable

/-- Exact PK and secondary-index `Change`s computed from SQL `RETURNING` rows without needing
the client `Seen` cache or blind-write table-wide invalidation. -/
def Returning.changes (t : Table) (ret : Returning) : List Change :=
  ret.after.map (Change.ofRow t) ++ ret.before.map (Change.ofRow t)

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

end Seen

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
