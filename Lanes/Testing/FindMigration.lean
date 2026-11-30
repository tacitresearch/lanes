/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Testing.FindDb
public import Lanes.Db.Migration

/-! The databases an old invariant holds of, each migrated, searched for one the new invariant does not hold of. -/

@[expose] public section

namespace Lanes.Find.Migration

open Db

/-- A database the old clauses hold of, which the migration makes one the new clauses do not. -/
structure Counterexample (m : Db.Migration) (before after : List (Clause Db)) where
  db : Db
  holds : All before db
  breaks : ¬ All after (m.apply db)

/-- The sublists of `rows` of at most `k` rows. -/
def choose : List Row → Nat → List (List Row)
  | [], _ => [[]]
  | r :: rs, k => choose rs k ++ match k with
    | 0 => []
    | k + 1 => (choose rs k).map (r :: ·)

/-- A sublist of each list of rows, at most `k` rows in all. -/
def selections : List (List Row) → Nat → List (List (List Row))
  | [], _ => [[]]
  | rows :: rest, k => (choose rows k).flatMap fun chosen =>
    (selections rest (k - chosen.length)).map (chosen :: ·)

/-- No two rows of the selection for a table have one primary key, or one value of a unique
index. -/
def keyedRows (t : Table) : List Row → Bool
  | [] => true
  | r :: rs => rs.all (!Group.clash t r ·) && keyedRows t rs

/-- A search for a counterexample to a migration's obligation, among the databases made of the
candidate rows of the tables before it. -/
structure Problem where
  migration : Db.Migration
  before : List (Clause Db)
  after : List (Clause Db)
  /-- The candidate rows of each table before the migration. -/
  tables : List Group
  /-- Each must hold of some migrated database: what the search shows is reached (rule 5.3). -/
  reaches : List (Clause Db) := []
  /-- The most rows in a database, over all its tables. -/
  rows_max : Nat := 3
  work_max : Nat := 200000
  /-- Only databases whose primary keys and unique indexes are, as in a real store. -/
  keyed : Bool := true
  pools : Pools := {}

namespace Problem

variable (p : Problem)

abbrev Found := Tally (Counterexample p.migration p.before p.after)

def candidates : List (List Row) := p.tables.map fun g => g.cells.map (·.row)

/-- The database of one selection. -/
def dbOf (sel : List (List Row)) : Db :=
  { tables := (p.tables.zip sel).map fun (g, rows) => (g.table.name, rows) }

def keyedSel (sel : List (List Row)) : Bool :=
  !p.keyed || (p.tables.zip sel).all fun (g, rows) => keyedRows g.table rows

def reachKind (c : Clause Db) : String := s!"reaches: {c.name}"

/-- The migration, on one database. -/
def leaf (t : p.Found) (sel : List (List Row)) : p.Found :=
  if t.over || !p.keyedSel sel then t
  else
    let t := t.spend p.work_max
    if t.over then t
    else
      let db := p.dbOf sel
      let t := { t with states := t.states + 1 }
      if holds : All p.before db then
        let after := p.migration.apply db
        let t := { t with satisfied := t.satisfied + 1 }
        let t := t.count p.migration.name true (after != db)
        let t := p.reaches.foldl (init := t) fun t c =>
          if c.holds after then t.count (reachKind c) true true else t
        if breaks : All p.after after then t
        else { t with found := some ⟨db, holds, breaks⟩ }
      else t

def search : p.Found :=
  (selections p.candidates p.rows_max).foldl p.leaf
    { kinds := { kind := p.migration.name } :: p.reaches.map fun c => { kind := reachKind c } }

/-- The tables after the migration, holding no candidate row: how a database after it is shown. -/
def afterTables : List Group :=
  (p.migration.schema (p.tables.map (·.table))).map fun t => { table := t, cells := [] }

def shown (e : Counterexample p.migration p.before p.after) : Shown where
  before := showDb p.tables e.db
  step := s!"migration {p.migration.name}"
  ops := []
  after := showDb p.afterTables (p.migration.apply e.db) e.db
  broken := broken p.after (p.migration.apply e.db)

def run : Report :=
  p.search.report p.shown
    [("rows", toString p.rows_max), ("work", toString p.work_max), ("keyed", toString p.keyed),
      ("candidate rows", ", ".intercalate (p.tables.map fun g => s!"{g.table.name} {g.cells.length}")),
      ("ints", toString p.pools.ints), ("texts", toString (p.pools.texts.map String.quote))]

/-- The search under `name`, at the problem's bounds unless `find` gives others. -/
def toSearch (name : String) : Search where
  name
  bounds := { rows_max := some p.rows_max, work_max := p.work_max }
  run b := Problem.run { p with rows_max := b.rows_max.getD p.rows_max, work_max := b.work_max }

end Problem

/-- The search for a migration: the candidate rows of each table before it are the pools'
values for each column's type, or those `only` gives a column by name, or those `tables` gives
a table. -/
def Problem.of (m : Db.Migration) (before after : List (Clause Db)) (schema : Schema)
    (reaches : List (Clause Db) := []) (only : List (String × List (String × List Value)) := [])
    (tables : List Group := []) (pools : Pools := {}) : Problem :=
  { migration := m, before, after, reaches, pools
    tables := schema.map fun t => (tables.find? (·.table.name == t.name)).getD
      (Group.ofTable pools t ((only.lookup t.name).getD [])) }

end Lanes.Find.Migration
