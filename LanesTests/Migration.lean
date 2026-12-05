/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes
public import Lanes.Testing
public import Lanes.Proofs
public import Lanes.Testing.FindMigrationSound

/-!
A migration that adds a column to the rows that exist: its obligation proved
(`LanesTests.Migration.addStars_keeps`), and the search for a counterexample to it, which finds one in
a migration that breaks the new invariant and says when it shows nothing. The store in memory
runs the migration's function, and then refuses the table as it was before.
-/

@[expose] public section

namespace LanesTests.Migration

open Lanes Lanes.Db Lanes.Find

def notesV1 : Table :=
  { name := "notes", key := 1, columns := [{ name := "id", ty := .int }, { name := "body", ty := .text }] }

def notesV2 : Table := { notesV1 with columns := notesV1.columns ++ [{ name := "stars", ty := .int }] }

def addStars : Db.Migration := .addColumn "0002_stars.sql" notesV1 { name := "stars", ty := .int } (.int 0)

/-- Every note has its two columns. -/
def Before (db : Db) : Prop := ∀ r ∈ db.rows "notes", r.length = 2

/-- Every note has its three columns, and stars of 0. -/
def After (db : Db) : Prop := ∀ r ∈ db.rows "notes", r.length = 3 ∧ r[2]? = some (.int 0)

instance : DecidablePred Before := fun db => inferInstanceAs (Decidable (∀ r ∈ db.rows "notes", _))
instance : DecidablePred After := fun db => inferInstanceAs (Decidable (∀ r ∈ db.rows "notes", _))

theorem addStars_keeps : addStars.Keeps Before After := by
  intro db hb r hr
  rw [show "notes" = notesV1.name from rfl, addStars, Migration.rows_addColumn] at hr
  obtain ⟨r0, h0, rfl⟩ := List.mem_map.mp hr
  have hl := hb r0 h0
  refine ⟨by simp [hl], ?_⟩
  rw [List.getElem?_append_right (by omega), hl]
  rfl

def before : Clause Db := { name := "every note has two columns", holds := Before }
def after : Clause Db := { name := "every note has three columns, and stars of 0", holds := After }

def aNote : Clause Db := { name := "a note is kept", holds := fun db => (db.rows "notes").length ≥ 1 }

def problem (m : Db.Migration) (reaches : List (Clause Db) := [aNote]) : Migration.Problem :=
  .of m [before] [after] [notesV1] (reaches := reaches)

def kept : Report := (problem addStars).run

def negative : Report :=
  (problem { addStars with rows := Db.mapRows "notes" (· ++ [.int (-1)]) }).run

/-- Every note given the id 0, which PostgreSQL refuses for a key taken twice. -/
def oneKey : Report :=
  (problem { addStars with rows := Db.mapRows "notes" fun r => .int 0 :: r.drop 1 ++ [.int 0] }).run

/-- A migration that changes no row of a database the old invariant holds of. -/
def nothing : Report := (Migration.Problem.of { addStars with tables := [], rows := id } [before] [before] [notesV1]).run

def unreached : Report :=
  (problem addStars [{ name := "nine notes", holds := fun db => (db.rows "notes").length ≥ 9 }]).run

/-- Notes whose bodies are unique: an index, and nothing else, added. -/
def notesUnique : Table := { notesV1 with indexes := [{ name := "by_body", columns := [1], unique := true }] }

def uniqueBodies : Clause Db where
  name := "no two notes have one body"
  holds db := ((db.rows "notes").map (·[1]?)).eraseDups.length == (db.rows "notes").length

/-- A unique index added to bodies that are unique. -/
def indexed : Report :=
  (Migration.Problem.of { name := "0003_index.sql", tables := [notesUnique] } [before, uniqueBodies]
    [uniqueBodies] [notesV1] (rewrites := false)).run

/-- The same, from bodies that may repeat: the rows then do not fit the index. -/
def indexedRepeats : Report :=
  (Migration.Problem.of { name := "0003_index.sql", tables := [notesUnique] } [before] []
    [notesV1] (rewrites := false)).run

/-- A column added to the table, and none to its rows. -/
def unchanged : Report := (problem { addStars with rows := id }).run

/-- Six columns of integers: more databases than the work allowed. -/
def wide : Table :=
  { name := "wide", key := 1, columns := (List.range 6).map fun i => { name := s!"c{i}", ty := .int } }

def tooMany : Report := (Migration.Problem.of { name := "0004_wide.sql" } [] [] [wide]).run

def notesFirst : Db.Migration := { name := "0001_notes.sql", tables := [notesV1] }

def migrated : Memory.Held := Memory.Held.migrate [addStars] { state := { db := {}, next := 0 } }

def migratedBoth : Memory.Held := Memory.Held.migrate [addStars, notesFirst] { state := { db := {}, next := 0 } }

def tests : List (String × Bool) :=
  [ ("migration search: a migration that keeps the new invariant passes, and reaches a note",
      kept.status == .passed && kept.satisfied > 1),
    ("migration search: one that gives a row stars other than 0 is found, from one note",
      match negative.found with
      | some s => s.before.length == 1 && s.broken == [after.name]
      | none => false),
    ("migration search: one whose rows take one key twice is found, as not fitting its tables",
      match oneKey.found with
      | some s => s.broken == ["the rows fit the tables after the migration"]
      | none => false),
    ("migration search: one that changes no row shows nothing, and does not pass",
      nothing.status == .failed && nothing.found.isNone && nothing.idle == [addStars.name]),
    ("migration search: a state to reach that is not reached does not pass",
      unreached.status == .failed && unreached.idle == ["reaches: nine notes"]),
    ("migration search: a unique index added to unique bodies passes",
      indexed.status == .passed),
    ("migration search: a unique index added to bodies that may repeat is found, as not fitting",
      match indexedRepeats.found with
      | some s => s.broken == ["the rows fit the tables after the migration"]
      | none => false),
    ("migration search: a column added to the table and not to its rows is found, as not fitting",
      match unchanged.found with
      | some s => s.broken.contains "the rows fit the tables after the migration"
      | none => false),
    ("migration search: more databases than its work stops it at once, bounded",
      tooMany.status == .bounded && tooMany.states == 0),
    ("migration: the database after holds the tables it made, and the rows it changed",
      (addStars.apply { tables := [("notes", [[.int 1, .text "a"]])] }).rows "notes"
          == [[.int 1, .text "a", .int 0]]
        && (({ name := "0001_tags.sql", tables := [{ name := "tags", key := 1, columns := [{ name := "id", ty := .int }] }] }
            : Db.Migration).apply {}).holds "tags"),
    ("memory store: the migrations' functions run, and their tables are taken",
      migrated.tables == [notesV2] && migrated.state.db.holds "notes"
        && (migrated.declare [notesV2]).1.isEmpty),
    ("memory store: migrations given out of order run in the order of their names",
      migratedBoth.tables == [notesV2]),
    ("memory store: after the migrations, the table as it was before is refused",
      !(migrated.declare [notesV1]).1.isEmpty) ]

end LanesTests.Migration
