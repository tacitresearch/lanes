/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.ReadOnly

/-! # Footprints: what a query reads, as keys and index ranges, and what a transaction's writes may have changed, from its typed operations -/

@[expose] public section

namespace Lanes.Db

/-- What one read of a query covers: the row of a key, or the rows a scan's conditions admit. -/
inductive Span where
  | key (table : String) (key : Row)
  | range (table : String) (conds : List (Nat × Cond))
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

end Change

/-- The cells a scan or a key read may name: the key's and every index's columns. Others are left
unknown, so that a change stays small. -/
def Table.named (t : Table) (n : Nat) : Bool := n < t.key || t.indexes.any (·.columns.contains n)

def Change.ofRow (t : Table) (row : Row) : Change :=
  { table := t.name, cells := (List.range row.length).map fun n => if t.named n then some (row.getD n .null) else none }

/-- The row of a key, nothing else known. -/
def Change.ofKey (t : Table) (key : Row) : Change :=
  { table := t.name, cells := key.map some }

def Read.span : Read → Span
  | .get t k => .key t.name k
  | .scan s => .range s.table.name s.conds

/-- What a write may change: the row it writes, and the row of its key before. -/
def Op.changes : Op → List Change
  | .get .. | .scan _ => []
  | .insert t r => [.ofRow t r]
  | .update t r | .upsert t r => [.ofRow t r, .ofKey t (t.keyOf r)]
  | .delete t k => [.ofKey t k]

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
    | .ok (r, db') => ((k r).runChanges db').map fun (a, db'', cs) => (a, db'', o.changes ++ cs)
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
