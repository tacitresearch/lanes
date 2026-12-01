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

/-- The cells a scan or a key read may name: the key's and every index's columns. -/
def Table.named (t : Table) (n : Nat) : Bool := n < t.key || t.indexes.any (·.columns.contains n)

def Change.ofRow (t : Table) (row : Row) : Change :=
  { table := t.name, cells := (List.range row.length).map fun n => if t.named n then some (row.getD n .null) else none }

/-- The row of a key, nothing else known. -/
def Change.ofKey (t : Table) (key : Row) : Change :=
  { table := t.name, cells := key.map some }

/-- The row of `key` a write replaced or deleted: its cells where the row is known. -/
def Change.before (t : Table) (old : Option Row) (key : Row) : Change :=
  match old with
  | some r => .ofRow t r
  | none => .ofKey t key

/-- The one row of `key` among `rows`, if there is exactly one. -/
def Table.only (t : Table) (rows : List Row) (key : Row) : Option Row :=
  match rows.filter (t.hasKey key) with
  | [r] => some r
  | _ => none

def Read.span : Read → Span
  | .get t k => .key t.name k
  | .scan s => .range s.table.name s.conds

/-- What a write that answered `done` may have changed: the row it writes, and the row of its key
before, as `before` knows it; nothing, if it did nothing. -/
def Op.changes (before : Row → Option Row) : (o : Op) → o.Ret → List Change
  | .get .., _ | .scan _, _ => []
  | .insert t r, done => if (show Bool from done) then [.ofRow t r] else []
  | .update t r, done | .upsert t r, done =>
    if (show Bool from done) then [.ofRow t r, .before t (before (t.keyOf r)) (t.keyOf r)] else []
  | .delete t k, done => if (show Bool from done) then [.before t (before k) k] else []

/-- Rows a transaction read or wrote, each with its table, the latest first. -/
abbrev Seen := List (Table × Row)

namespace Seen

def row (s : Seen) (t : Table) (key : Row) : Option Row :=
  (s.find? fun (u, r) => u == t && t.hasKey key r).map (·.2)

def after (s : Seen) : (o : Op) → o.Ret → Seen
  | .get t _, found => (show Option Row from found).toList.map (t, ·) ++ s
  | .scan sc, rows => (show List Row from rows).map (sc.table, ·) ++ s
  | .insert t r, done | .update t r, done | .upsert t r, done => if (show Bool from done) then (t, r) :: s else s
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
      ((k r).runChanges db').map fun (a, db'', cs) => (a, db'', o.changes (o.table.only (db.rows o.table.name)) r ++ cs)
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
