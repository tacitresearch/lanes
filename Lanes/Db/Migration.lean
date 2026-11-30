/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Basic

/-!
# A migration, as a step on the rows that exist

A migration is the tables it makes or changes and a pure function of the database before it:
what the rows of each table are after it (`Migration`). Its obligation is that every database
the old invariant holds of, migrated, is one the new invariant holds of (`Migration.Keeps`).
The checker tries it on generated rows (`Lanes/Testing/FindMigration.lean`); a proof discharges
it. Each store runs its own text for it, found by its name: PostgreSQL its SQL file, the store in
memory this function (`Memory.Held.migrate`).

A migration keeps the tables the database holds and adds those it makes: it changes rows, never
which tables there are (`Migration.holds_apply`).
-/

@[expose] public section

namespace Lanes.Db

/-- A migration as Lean sees it. -/
structure Migration where
  /-- The name of its file, which a store records it under. -/
  name : String
  /-- The tables it makes or changes, as they are after it. -/
  tables : Schema := []
  /-- The rows of each table after it, from the database before it, which holds each table of
  `tables`, empty if it did not hold it. -/
  rows : Db → Db := id

namespace Db

/-- The database with an empty table for each of `schema` it does not hold. -/
def create (db : Db) (schema : Schema) : Db :=
  { tables := db.tables ++ ((schema.map (·.name)).eraseDups.filter (!db.holds ·)).map (·, []) }

/-- Each row of the table `name`, changed by `f`. -/
def mapRows (name : String) (f : Row → Row) (db : Db) : Db :=
  db.setRows name ((db.rows name).map f)

end Db

namespace Migration

variable (m : Migration)

/-- The database after the migration: the tables of the database before, with those it makes,
each holding the rows `rows` gives it. -/
def apply (db : Db) : Db :=
  let made := db.create m.tables
  { tables := made.tables.map fun (name, _) => (name, (m.rows made).rows name) }

/-- The schema after the migration: the tables of `before` it does not name, then its own. -/
def schema (before : Schema) : Schema :=
  before.filter (fun t => !m.tables.any (·.name == t.name)) ++ m.tables

/-- **The obligation of a migration.** Every database `before` holds of, migrated, is one
`after` holds of. -/
def Keeps (before after : Db → Prop) : Prop := ∀ db, before db → after (m.apply db)

/-- The migration that adds the column `c` to the table `before`, after its columns, holding
`value` in every row: `ALTER TABLE … ADD COLUMN … DEFAULT …`. -/
def addColumn (name : String) (before : Table) (c : Column) (value : Value) : Migration :=
  { name, tables := [{ before with columns := before.columns ++ [c] }]
    rows := Db.mapRows before.name (· ++ [value]) }

theorem holds_apply (db : Db) (name : String) :
    (m.apply db).holds name = (db.create m.tables).holds name := by
  simp only [apply, Db.holds, List.any_map]
  rfl

end Migration

end Lanes.Db
