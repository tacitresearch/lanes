/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Query

/-! # Footprints: what a query reads, as keys and index ranges, and what a transaction's writes may have changed, from its typed operations -/

@[expose] public section

namespace Lanes.Db

open Lanes.Db.Sql

/-- What one read of a query covers: the row of a key, the rows a scan's conditions admit, or a
conservative whole-table fallback for complex predicates (`OR`, `NOT`, keyset cursors, aggregates, `EXISTS`). -/
inductive Span where
  | key (table : String) (key : Row)
  | range (table : String) (conds : List (Nat × Sql.Cond))
  | wholeTable (table : String)
  deriving DecidableEq, Repr, Hashable

def Span.table : Span → String
  | .key t _ | .range t _ | .wholeTable t => t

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
def Sql.Table.only (t : Table) (rows : List Row) (key : Row) : Option Row :=
  match rows.filter (t.hasKey key) with
  | [r] => some r
  | _ => none

/-- Flatten a conjunctive `Sql.Where` (no `OR`/`NOT`) into column conditions for `Span.range`. -/
def Sql.Where.conjuncts? : Sql.Where → Option (List (Nat × Sql.Cond))
  | .true_ => some []
  | .atom n c => some [(n, c)]
  | .and a b => do return (← a.conjuncts?) ++ (← b.conjuncts?)
  | .or .. | .not _ => none

/-- Span for a `Sql.Where` over `table`: a `.range` when conjunctive and non-empty, else `.wholeTable`. -/
def Sql.Where.spanFor (table : String) (w : Sql.Where) : Span :=
  match w.conjuncts? with
  | some cs => if cs.isEmpty then .wholeTable table else .range table cs
  | none => .wholeTable table

/-- Spans of every subquery table referenced by a `Sql.Filter`. -/
def Sql.Filter.subSpans : Sql.Filter → List Span
  | .base _ => []
  | .inSubquery _ sub => [Sql.Where.spanFor sub.table.name sub.where_]
  | .and a b | .or a b => a.subSpans ++ b.subSpans
  | .not f => f.subSpans

/-- Read footprint `Span`s covered by a `Sql.Op` (shared by PostgreSQL, SQLite, and Memory drivers).
Reads yield exact `.key`/`.range`/`.wholeTable` spans. -/
def Sql.Op.spans : Sql.Op → List Span
  | .get t k => [.key t.name k]
  | .scan s | .count s =>
    match s.keyset, s.where_.conjuncts? with
    | none, some cs => [.range s.table.name cs]
    | some _, _ | none, none => [.wholeTable s.table.name]
  | .scanFilter s f | .countFilter s f | .existsFilter s f =>
    let outer := match s.keyset with
      | none => Sql.Where.spanFor s.table.name s.where_
      | some _ => .wholeTable s.table.name
    outer :: f.subSpans
  | .exists_ s | .aggregate s _ _ => [.wholeTable s.table.name]
  | .countBy s _ _ =>
    match s.keyset with
    | none => [Sql.Where.spanFor s.table.name s.where_]
    | some _ => [.wholeTable s.table.name]
  | .insert .. | .upsert .. | .update .. | .patch .. | .updateWhere ..
  | .delete .. | .deleteWhere .. => []

/-- Maximum rows remembered during one transaction. -/
private def Seen.seen_max : Nat := 128

/-- Rows a transaction read or wrote, each as its table name, key, and projected change (key and
index columns only, latest first), capped at `Seen.seen_max`. -/
abbrev Seen := List (String × Row × Change)

namespace Seen

def change (s : Seen) (t : Table) (key : Row) : Option Change :=
  (s.find? fun (name, k, _) => name == t.name && k == key).map (·.2.2)

def entry (t : Table) (r : Row) : String × Row × Change :=
  (t.name, t.keyOf r, Change.ofRow t r)

end Seen

/-- Whether a write's answer says it changed a row. -/
def Sql.Result.wrote : Sql.Result → Bool
  | .bool b => b
  | .row r => r.isSome
  | .rows rs => !rs.isEmpty
  | .count n => n > 0
  | .agg _ | .groupCounts _ => false

/-- The rows an answer carries. -/
def Sql.Result.returned : Sql.Result → List Row
  | .row (some r) => [r]
  | .rows rs => rs
  | .row none | .count _ | .bool _ | .agg _ | .groupCounts _ => []

/-- The rows a write on `db` would return with `RETURNING`: the new row of each row a `patch` or
an `updateWhere` changes, and the old row of each a `delete` or a `deleteWhere` removes. -/
def Sql.Op.returned (db : Sql.State) : Sql.Op → List Row
  | .patch t k sets _ => ((t.only (db.rows t.name) k).map (applySets · sets)).toList
  | .updateWhere t sets _ where_ =>
    let sc : Sql.Scan := { table := t, where_ }
    ((db.rows t.name).filter sc.matches).map (applySets · sets)
  | .delete t k _ => (t.only (db.rows t.name) k).toList
  | .deleteWhere t _ where_ =>
    let sc : Sql.Scan := { table := t, where_ }
    (db.rows t.name).filter sc.matches
  | .get .. | .scan _ | .count _ | .exists_ _
  | .scanFilter _ _ | .countFilter _ _ | .existsFilter _ _ | .aggregate .. | .countBy ..
  | .insert .. | .upsert .. | .update .. => []

/-- The changes one `Sql.Op` made (shared by the PostgreSQL, SQLite and memory drivers), from its
answer `res`, the rows it returned, and `old`, what is known of the row of a key before it. A
write whose rows are not returned changes its whole table. -/
def Sql.Op.changes (old : Table → Row → Option Change) (o : Sql.Op) (res : Sql.Result)
    (returned : List Row) : List Change :=
  let before (t : Table) (k : Row) : Change := Change.before t (old t k) k
  if !res.wrote then [] else
  match o with
  | .get .. | .scan _ | .count _ | .exists_ _
  | .scanFilter _ _ | .countFilter _ _ | .existsFilter _ _ | .aggregate .. | .countBy .. => []
  | .insert t r => [Change.ofRow t r]
  | .upsert t r | .update t r _ => [Change.ofRow t r, before t (t.keyOf r)]
  | .patch t k _ _ =>
    match returned with
    | r :: _ => [Change.ofRow t r, before t k]
    | [] => [before t k]
  | .updateWhere t _ _ _ =>
    match returned with
    | [] => [{ table := t.name, cells := [] }]
    | rs => rs.flatMap fun r => [Change.ofRow t r, before t (t.keyOf r)]
  | .delete t k _ =>
    match returned with
    | r :: _ => [Change.ofRow t r]
    | [] => [before t k]
  | .deleteWhere t _ _ =>
    match returned with
    | [] => [{ table := t.name, cells := [] }]
    | rs => rs.map (Change.ofRow t)

/-- The rows seen after a `Sql.Op`: those it read, wrote or returned, before those seen. -/
@[no_expose] def Seen.after (s : Seen) (o : Sql.Op) (res : Sql.Result) (returned : List Row) : Seen :=
  match o with
  | .get t _ => ((res.returned.map (Seen.entry t)) ++ s).take Seen.seen_max
  | .scan sc | .scanFilter sc _ => ((res.returned.map (Seen.entry sc.table)) ++ s).take Seen.seen_max
  | .insert t r | .upsert t r | .update t r _ =>
    if res.wrote then (Seen.entry t r :: s).take Seen.seen_max else s
  | .patch t _ _ _ | .updateWhere t _ _ _ => (returned.map (Seen.entry t) ++ s).take Seen.seen_max
  | .count _ | .exists_ _ | .countFilter _ _ | .existsFilter _ _
  | .aggregate .. | .countBy .. | .delete .. | .deleteWhere .. => s

/-- `db'` differs from `db` only in rows some change covers: the same tables, and in each the
same rows no change covers, in the same order. -/
def Sql.State.Changed (cs : List Change) (db db' : Sql.State) : Prop :=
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
