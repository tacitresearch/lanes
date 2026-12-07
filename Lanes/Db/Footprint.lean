/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Query
import all Lanes.Db.Basic
import all Lanes.Db.Query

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
private def covers (c : Change) (name : String) (row : Row) : Bool :=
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

@[no_expose] def Change.ofRow (t : Table) (row : Row) : Change :=
  { table := t.name, cells := (List.range row.length).map fun n => if t.named n then some (row.getD n .null) else none }

/-- The row of a key, nothing else known. -/
def Change.ofKey (t : Table) (key : Row) : Change :=
  { table := t.name, cells := key.map some }

/-- The row of `key` a write replaced or deleted: its projected change where the row is known. -/
private def Change.before (t : Table) (old : Option Change) (key : Row) : Change :=
  old.getD (.ofKey t key)

/-- The one row of `key` among `rows`, if there is exactly one. -/
@[no_expose] def Table.only (t : Table) (rows : List Row) (key : Row) : Option Row :=
  match rows.filter (t.hasKey key) with
  | [r] => some r
  | _ => none

/-- Flatten a conjunctive `SqlWhere` (no `OR`/`NOT`) into column conditions for `Span.range`. -/
private def SqlWhere.conjuncts? : SqlWhere → Option (List (Nat × SqlCond))
  | .true_ => some []
  | .atom n c => some [(n, c)]
  | .and a b => do return (← a.conjuncts?) ++ (← b.conjuncts?)
  | .or .. | .not _ => none

/-- Read footprint `Span`s covered by a `SqlOp` (shared by PostgreSQL, SQLite, and Memory drivers).
Typed reads yield exact `.key`/`.range`/`.wholeTable` spans; `.rawRead` invalidates every declared
table (or `liveTables` when `tables` is empty). -/
@[no_expose] def SqlOp.spans (liveTables : List String := []) : SqlOp → List Span
  | .get t k => [.key t.name k]
  | .scan s | .count s =>
    match s.keyset, s.where_.conjuncts? with
    | none, some cs2 => [.range s.table.name (s.conds ++ cs2)]
    | some _, _ | none, none => [.wholeTable s.table.name]
  | .exists_ s | .aggregate s _ _ => [.wholeTable s.table.name]
  | .rawRead tables _ _ =>
    (if tables.isEmpty then liveTables else tables).map Span.wholeTable
  | .insert .. | .upsert .. | .update .. | .patch .. | .updateWhere ..
  | .delete .. | .deleteWhere .. => []

/-- Maximum rows remembered during one transaction. -/
def Seen.seen_max : Nat := 128

/-- Rows a transaction read or wrote, each as its table name, key, and projected change (key and
index columns only, latest first), capped at `Seen.seen_max`. -/
abbrev Seen := List (String × Row × Change)

namespace Seen

def change (s : Seen) (t : Table) (key : Row) : Option Change :=
  (s.find? fun (name, k, _) => name == t.name && k == key).map (·.2.2)

private def entry (t : Table) (r : Row) : String × Row × Change :=
  (t.name, t.keyOf r, Change.ofRow t r)

end Seen

/-- Whether a write's answer says it changed a row. -/
private def SqlResult.wrote : SqlResult → Bool
  | .bool b => b
  | .row r => r.isSome
  | .rows rs => !rs.isEmpty
  | .count n => n > 0
  | .agg _ | .unit => false

/-- The rows an answer carries. -/
def SqlResult.returned : SqlResult → List Row
  | .row (some r) => [r]
  | .rows rs => rs
  | .row none | .count _ | .bool _ | .agg _ | .unit => []

/-- The rows a write on `db` would return with `RETURNING`: the new row of each row a `patch` or
an `updateWhere` changes, and the old row of each a `delete` or a `deleteWhere` removes. -/
@[no_expose] def SqlOp.returned (db : Db) : SqlOp → List Row
  | .patch t k sets _ => ((t.only (db.rows t.name) k).map (applySets · sets)).toList
  | .updateWhere t conds sets _ extraWhere =>
    let sc : RichScan := { table := t, conds, where_ := extraWhere }
    ((db.rows t.name).filter sc.matches).map (applySets · sets)
  | .delete t k _ => (t.only (db.rows t.name) k).toList
  | .deleteWhere t conds _ extraWhere =>
    let sc : RichScan := { table := t, conds, where_ := extraWhere }
    (db.rows t.name).filter sc.matches
  | .get .. | .scan _ | .count _ | .exists_ _ | .aggregate .. | .rawRead ..
  | .insert .. | .upsert .. | .update .. => []

/-- The changes one `SqlOp` made (shared by the PostgreSQL, SQLite and memory drivers), from its
answer `res`, the rows it returned, and `old`, what is known of the row of a key before it. A
write whose rows are not returned changes its whole table. -/
@[no_expose] def SqlOp.changes (old : Table → Row → Option Change) (o : SqlOp) (res : SqlResult)
    (returned : List Row) : List Change :=
  let before (t : Table) (k : Row) : Change := Change.before t (old t k) k
  if !res.wrote then [] else
  match o with
  | .get .. | .scan _ | .count _ | .exists_ _ | .aggregate .. | .rawRead .. => []
  | .insert t r => [Change.ofRow t r]
  | .upsert t r | .update t r _ => [Change.ofRow t r, before t (t.keyOf r)]
  | .patch t k _ _ =>
    match returned with
    | r :: _ => [Change.ofRow t r, before t k]
    | [] => [before t k]
  | .updateWhere t _ _ _ _ =>
    match returned with
    | [] => [{ table := t.name, cells := [] }]
    | rs => rs.flatMap fun r => [Change.ofRow t r, before t (t.keyOf r)]
  | .delete t k _ =>
    match returned with
    | r :: _ => [Change.ofRow t r]
    | [] => [before t k]
  | .deleteWhere t _ _ _ =>
    match returned with
    | [] => [{ table := t.name, cells := [] }]
    | rs => rs.map (Change.ofRow t)

/-- The rows seen after a `SqlOp`: those it read, wrote or returned, before those seen. -/
@[no_expose] def Seen.after (s : Seen) (o : SqlOp) (res : SqlResult) (returned : List Row) : Seen :=
  match o with
  | .get t _ => ((res.returned.map (Seen.entry t)) ++ s).take Seen.seen_max
  | .scan sc => ((res.returned.map (Seen.entry sc.table)) ++ s).take Seen.seen_max
  | .insert t r | .upsert t r | .update t r _ =>
    if res.wrote then (Seen.entry t r :: s).take Seen.seen_max else s
  | .patch t _ _ _ | .updateWhere t _ _ _ _ => (returned.map (Seen.entry t) ++ s).take Seen.seen_max
  | .count _ | .exists_ _ | .aggregate .. | .delete .. | .deleteWhere .. | .rawRead .. => s

/-- `db'` differs from `db` only in rows some change covers: the same tables, and in each the
same rows no change covers, in the same order. -/
@[no_expose] def Db.Changed (cs : List Change) (db db' : Db) : Prop :=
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
