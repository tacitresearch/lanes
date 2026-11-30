/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Basic
public import Lanes.Db.MigrationText

/-! A migration as a step on the rows that exist: the tables it makes or changes, and a pure function of the rows, with its obligation (`Migration.Keeps`). Each store runs its own text for it, found by its name. -/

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

/-! ## A migration that ran may not change -/

/-- What a start does with its migrations, from what its store records of those that ran. -/
inductive Plan where
  | refused (why : List String)
  /-- Record the hash of each migration recorded without one, then run and record the others. -/
  | run (fill : List (String × String)) (pending : List (String × String))
  deriving DecidableEq, Repr

def editedMessage (name : String) : String :=
  s!"migration {name} is not the text that ran: a migration that ran may not change, so make the \
    change a new migration"

/-- From each migration a store records, with its hash if one was recorded, and the migrations,
each a name and a text: refuse the migrations whose text is not the one recorded, in the order of
their names, or run the others. A migration recorded without a hash, by an instance from before
hashes were recorded, is taken to have run as its text is now. `digest` is the store's hash,
`Sha256.hexOf`. -/
def plan (digest : String → String) (recorded : List (String × Option String))
    (files : List (String × String)) : Plan :=
  let edited := files.filter fun (name, text) => match recorded.lookup name with
    | some (some hash) => hash != digest text
    | some none | none => false
  if edited.isEmpty then
    .run (files.filterMap fun (name, text) =>
        if recorded.lookup name == some none then some (name, digest text) else none)
      (MigrationText.pending (recorded.map (·.1)) files)
  else .refused (((edited.map (·.1)).mergeSort fun a b => decide (a ≤ b)).map editedMessage)

end Migration

end Lanes.Db
