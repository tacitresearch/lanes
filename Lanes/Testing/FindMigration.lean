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

/-- A database the old invariants hold of, which the migration makes one the new do not. -/
structure Counterexample (m : Db.Migration) (before after : List (Db.Invariant Db)) where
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

/-- Every table in `schema` is held by `db`, every row of each table is one the table admits,
no two rows share a primary key or unique index value, and `db` holds no stray table absent from
`schema`. -/
def fits (schema : Schema) (db : Db) : Bool :=
  schema.all (fun t => db.holds t.name && (db.rows t.name).all t.admits && keyedRows t (db.rows t.name)) &&
    db.tables.all (fun entry => schema.any (·.name == entry.1))

def fitsClause (schema : Schema) : Db.Invariant Db where
  name := "the rows fit the tables after the migration"
  holds db := fits schema db = true

/-- `n` choose `k`: each step's product is divisible by its `i + 1`. -/
def binomial (n k : Nat) : Nat := (List.range k).foldl (fun acc i => acc * (n - i) / (i + 1)) 1

/-- How many sublists of at most `k` rows in all, one of each list, lists of these lengths
have: databases whose keys are taken twice included. -/
def count : List Nat → Nat → Nat
  | [], _ => 1
  | n :: rest, k => ((List.range (min n k + 1)).map fun c => binomial n c * count rest (k - c)).sum

/-- A search for a migration's obligation, among the databases made of the
candidate rows of the tables before it. -/
structure Problem where
  migration : Db.Migration
  before : List (Db.Invariant Db)
  after : List (Db.Invariant Db)
  /-- The candidate rows of each table before the migration. -/
  tables : List Group
  /-- Each must hold of some migrated database: what the search shows is reached. -/
  reaches : List (Db.Invariant Db) := []
  /-- The most rows in a database, over all its tables. -/
  rows_max : Nat := 3
  work_max : Nat := 200000
  /-- Only databases in which no two rows of a table have one primary key or one value of a unique
  index, as in a real store. -/
  keyed : Bool := true
  /-- Whether the migration changes rows: one that changes only the schema need not change a
  database to show something. -/
  rewrites : Bool := true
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

def reachKind (c : Db.Invariant Db) : String := s!"reaches: {c.name}"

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

def start : p.Found :=
  { kinds := { kind := p.migration.name, reads := !p.rewrites } :: p.reaches.map fun c => { kind := reachKind c } }

/-- Lazily enumerate keyed row subsets for one table `g`, passing each completed table selection
to `cont` and stopping as soon as `t.over` becomes `true`. -/
def exploreTable (g : Group) (cont : List Row → Nat → p.Found → p.Found) :
    List Cell → List Row → Nat → p.Found → p.Found
  | _, chosen, 0, t =>
    if t.over then t else cont chosen.reverse 0 t
  | [], chosen, rem + 1, t =>
    if t.over then t else cont chosen.reverse (rem + 1) t
  | c :: cs, chosen, rem + 1, t =>
    if t.over then t
    else
      let t := exploreTable g cont cs chosen (rem + 1) t
      if t.over then t
      else if !p.keyed || chosen.all (!Group.clash g.table · c.row) then
        exploreTable g cont cs (c.row :: chosen) rem t
      else t

/-- Lazily enumerate keyed selections across `gs`, checking combinations up to `work_max` without
materializing the unkeyed Cartesian product or bailing at 0 states when unkeyed `count > work_max`. -/
def exploreTables : List Group → List (List Row) → Nat → p.Found → p.Found
  | [], acc, _, t => p.leaf t acc.reverse
  | g :: gs, acc, rem, t =>
    if t.over then t
    else p.exploreTable g (fun chosen rem' t' => exploreTables gs (chosen :: acc) rem' t') g.cells [] rem t

/-- Lazily check every keyed selection of at most `rows_max` rows up to `work_max`. -/
def search : p.Found :=
  p.exploreTables p.tables [] p.rows_max p.start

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
a table. The invariants after it include that its rows fit the tables after it (`fitsClause`). -/
def Problem.of (m : Db.Migration) (before after : List (Db.Invariant Db)) (schema : Schema)
    (reaches : List (Db.Invariant Db) := []) (only : List (String × List (String × List Value)) := [])
    (tables : List Group := []) (pools : Pools := {}) (rewrites : Bool := true) : Problem :=
  { migration := m, before, after := after ++ [fitsClause (m.schema schema)], reaches, pools, rewrites
    tables := schema.map fun t => (tables.find? (·.table.name == t.name)).getD
      (Group.ofTable pools t ((only.lookup t.name).getD [])) }

end Lanes.Find.Migration
