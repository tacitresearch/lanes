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

def before : Db.Invariant Db := { name := "every note has two columns", holds := Before }
def after : Db.Invariant Db := { name := "every note has three columns, and stars of 0", holds := After }

def aNote : Db.Invariant Db := { name := "a note is kept", holds := fun db => (db.rows "notes").length ≥ 1 }

def problem (m : Db.Migration) (reaches : List (Db.Invariant Db) := [aNote]) : Migration.Problem :=
  .of m [before] [after] [notesV1] (reaches := reaches)

def kept : Report := (problem addStars).run

def negative : Report :=
  (problem { addStars with ops := [.addColumn notesV1.name { name := "stars", ty := .int } (.int (-1))] }).run

/-- Every note given the id 0, which PostgreSQL refuses for a key taken twice. -/
def oneKey : Report :=
  (problem { addStars with
    ops := [.addColumn notesV1.name { name := "stars", ty := .int } (.int 0),
            .transformRows notesV1.name (fun r => .int 0 :: r.drop 1) "" ""] }).run

/-- A migration that changes no row of a database the old invariant holds of. -/
def nothing : Report := (Migration.Problem.of { name := addStars.name, tables := [] } [before] [before] [notesV1]).run

def unreached : Report :=
  (problem addStars [{ name := "nine notes", holds := fun db => (db.rows "notes").length ≥ 9 }]).run

/-- Notes whose bodies are unique: an index, and nothing else, added. -/
def notesUnique : Table := { notesV1 with indexes := [{ name := "by_body", columns := [1], unique := true }] }

def uniqueBodies : Db.Invariant Db where
  name := "no two notes have one body"
  holds db := ((db.rows "notes").map (·[1]?)).eraseDups.length == (db.rows "notes").length

/-- A unique index added to bodies that are unique. -/
def indexed : Report :=
  (Migration.Problem.of
    (Db.Migration.ofOps "0003_index.sql"
      [.addIndex notesV1.name { name := "by_body", columns := [1], unique := true }] [notesV1])
    [before, uniqueBodies] [uniqueBodies] [notesV1] (rewrites := false)).run

/-- The same, from bodies that may repeat: the rows then do not fit the index. -/
def indexedRepeats : Report :=
  (Migration.Problem.of
    (Db.Migration.ofOps "0003_index.sql"
      [.addIndex notesV1.name { name := "by_body", columns := [1], unique := true }] [notesV1])
    [before] [] [notesV1] (rewrites := false)).run

/-- A column added to the table, and none to its rows. -/
def unchanged : Report :=
  (problem (Db.Migration.ofOps addStars.name [.createTable notesV2] [notesV1])).run

/-- Six columns of integers: more databases than the work allowed. -/
def wide : Table :=
  { name := "wide", key := 1, columns := (List.range 6).map fun i => { name := s!"c{i}", ty := .int } }

def tooMany : Report :=
  let p : Migration.Problem :=
    { Migration.Problem.of { name := "0004_wide.sql" } [] [] [wide] (rewrites := false) with
      work_max := 5000 }
  p.run

/-- A table with 100 candidate rows that all share 2 primary keys: unkeyed binomial `count` exceeds
`work_max := 5000`, yet the lazy keyed DFS finishes all keyed combinations and passes! -/
def highUnkeyedKeyedFits : Report :=
  let rows := (List.range 100).map fun i => [.int (Int64.ofNat (i % 2)), .text s!"v{i}"]
  let p : Migration.Problem :=
    { Migration.Problem.of { name := "0005_noop.sql" } [] [] [notesV1]
        (tables := [.sorted notesV1 rows]) (rewrites := false) with
      work_max := 5000 }
  p.run

/-- A migration whose target schema drops `legacy` while `apply` leaves `legacy` in `db.tables` is
caught by `fits` as a stray un-dropped table. -/
def strayTable : Report :=
  let legacy : Table := { name := "legacy", key := 1, columns := [{ name := "id", ty := .int }] }
  let noop : Db.Migration := { name := "0006_forgot_drop.sql" }
  let p : Migration.Problem :=
    { migration := noop
      before := []
      after := [Migration.fitsClause [notesV1]]
      tables := [Group.ofTable {} notesV1, Group.ofTable {} legacy]
      rewrites := false }
  p.run

def notesFirst : Db.Migration := Db.Migration.ofOps "0001_notes.sql" [.createTable notesV1]

def migrated : Memory.Held := Memory.Held.migrate [notesFirst, addStars] { state := { db := {}, next := 0 } }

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
    ("migration search: more databases than work_max checks up to work_max and stops bounded",
      tooMany.status == .bounded && tooMany.states > 0),
    ("migration search: high unkeyed count with few keyed combinations completes instead of bailing",
      highUnkeyedKeyedFits.status == .passed && highUnkeyedKeyedFits.states > 0),
    ("migration search: stray un-dropped table is caught by fits",
      !Migration.fits [notesV1] { tables := [("notes", []), ("stray", [])] }
        && match strayTable.found with
          | some s => s.broken.contains "the rows fit the tables after the migration"
          | none => false),
    ("migration: the database after holds the tables it made, and the rows it changed",
      (addStars.apply { tables := [("notes", [[.int 1, .text "a"]])] }).rows "notes"
          == [[.int 1, .text "a", .int 0]]
        && ((Db.Migration.ofOps "0001_tags.sql"
              [.createTable { name := "tags", key := 1, columns := [{ name := "id", ty := .int }] }]).apply {}
            |>.holds "tags")),
    ("memory store: the migrations' functions run, and their tables are taken",
      migrated.tables == [notesV2] && migrated.state.db.holds "notes"
        && (migrated.declare [notesV2]).1.isEmpty),
    ("memory store: migrations given out of order run in the order of their names",
      migratedBoth.tables == [notesV2]),
    ("memory store: after the migrations, the table as it was before is refused",
      !(migrated.declare [notesV1]).1.isEmpty),
    ("migration: MigrationOp.createSequence compiles CREATE SEQUENCE for PostgreSQL and empty SQL for SQLite without altering schema or Db",
      let mSeq := Db.Migration.ofOps "0001_seq.sql" [.createSequence, .createSequence "custom_ids" 256]
      let pg := Db.Migration.postgresFiles [mSeq]
      let sq := Db.Migration.sqliteFiles [mSeq]
      let seed : Db := { tables := [("notes", [[.int 1, .text "a"]])] }
      pg == [("0001_seq.sql",
        "CREATE SEQUENCE \"lanes_ids\" AS bigint INCREMENT BY 1024 MINVALUE 1 NO CYCLE;\n" ++
        "CREATE SEQUENCE \"custom_ids\" AS bigint INCREMENT BY 256 MINVALUE 1 NO CYCLE;\n")]
        && sq == [("0001_seq.sql", "")]
        && mSeq.schema [notesV1] == [notesV1]
        && mSeq.apply seed == seed) ]

end LanesTests.Migration
