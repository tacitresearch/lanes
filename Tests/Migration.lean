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
(`Tests.Migration.addStars_keeps`), and the search for a counterexample to it, which finds one in
a migration that breaks the new invariant and says when it shows nothing. The store in memory
runs the migration's function, and then refuses the table as it was before.
-/

@[expose] public section

namespace Tests.Migration

open Lanes Lanes.Db Lanes.Find

def notesV1 : Table :=
  { name := "notes", key := 1, columns := [{ name := "id", ty := .int }, { name := "body", ty := .text }] }

def notesV2 : Table := { notesV1 with columns := notesV1.columns ++ [{ name := "stars", ty := .int }] }

def addStars : Db.Migration := .addColumn "0002_stars.sql" notesV1 { name := "stars", ty := .int } (.int 0)

/-- Every note has its two columns. -/
def Before (db : Db) : Prop := ∀ r ∈ db.rows "notes", r.length = 2

/-- Every note has its three columns, and no stars. -/
def After (db : Db) : Prop := ∀ r ∈ db.rows "notes", r.length = 3 ∧ r[2]? = some (.int 0)

theorem addStars_keeps : addStars.Keeps Before After := by
  intro db hb r hr
  rw [show "notes" = notesV1.name from rfl, addStars, Migration.rows_addColumn] at hr
  obtain ⟨r0, h0, rfl⟩ := List.mem_map.mp hr
  have hl := hb r0 h0
  refine ⟨by simp [hl], ?_⟩
  rw [List.getElem?_append_right (by omega), hl]
  rfl

def before : Clause Db where
  name := "every note has two columns"
  holds db := ∀ r ∈ db.rows "notes", r.length = 2

def unstarred : Option Value → Bool
  | some (.int s) => 0 ≤ s
  | _ => false

/-- Every note has its three columns, and its stars are not below zero. -/
def after : Clause Db where
  name := "every note has three columns, and stars not below zero"
  holds db := ∀ r ∈ db.rows "notes", r.length = 3 ∧ unstarred r[2]?

def starred : Clause Db where
  name := "a note is kept"
  holds db := (db.rows "notes").length ≥ 1

def problem (m : Db.Migration) (reaches : List (Clause Db) := [starred]) : Migration.Problem :=
  .of m [before] [after] [notesV1] (reaches := reaches)

def kept : Report := (problem addStars).run

def negative : Report :=
  (problem { addStars with rows := Db.mapRows "notes" (· ++ [.int (-1)]) }).run

/-- A migration that changes no row of a database the old invariant holds of. -/
def nothing : Report := (Migration.Problem.of { addStars with tables := [], rows := id } [before] [before] [notesV1]).run

def unreached : Report :=
  (problem addStars [{ name := "three notes", holds := fun db => (db.rows "notes").length ≥ 9 }]).run

def migrated : Memory.Held := Memory.Held.migrate [addStars] { state := { db := {}, next := 0 } }

def tests : List (String × Bool) :=
  [ ("migration search: a migration that keeps the new invariant passes, and reaches a note",
      kept.status == .passed && kept.satisfied > 1),
    ("migration search: one that gives a row stars below zero is found, from one note",
      match negative.found with
      | some s => s.before.length == 1 && s.broken == [after.name]
      | none => false),
    ("migration search: one that changes no row shows nothing, and does not pass",
      nothing.status == .failed && nothing.found.isNone && nothing.idle == [addStars.name]),
    ("migration search: a state to reach that is not reached does not pass",
      unreached.status == .failed && unreached.idle == ["reaches: three notes"]),
    ("migration: the database after holds the tables it made, and the rows it changed",
      (addStars.apply { tables := [("notes", [[.int 1, .text "a"]])] }).rows "notes"
          == [[.int 1, .text "a", .int 0]]
        && (({ name := "0001_tags.sql", tables := [{ name := "tags", key := 1, columns := [{ name := "id", ty := .int }] }] }
            : Db.Migration).apply {}).holds "tags"),
    ("memory store: the migrations' functions run, and their tables are taken",
      migrated.tables == [notesV2] && migrated.state.db.holds "notes"
        && (migrated.declare [notesV2]).1.isEmpty),
    ("memory store: after the migrations, the table as it was before is refused",
      !(migrated.declare [notesV1]).1.isEmpty) ]

end Tests.Migration
