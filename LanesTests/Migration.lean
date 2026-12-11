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

open Lanes Lanes.Db Lanes.Db.Sql Lanes.Find

def notesV1 : Table :=
  { name := "notes", key := 1, columns := [{ name := "id", ty := .int }, { name := "body", ty := .text }] }

def notesV2 : Table := { notesV1 with columns := notesV1.columns ++ [{ name := "stars", ty := .int }] }

def addStars : Db.Migration := .addColumn "0002_stars.sql" notesV1 { name := "stars", ty := .int } (.int 0)

/-- Every note has its two columns. -/
def Before (db : Sql.State) : Prop := ∀ r ∈ db.rows "notes", r.length = 2

/-- Every note has its three columns, and stars of 0. -/
def After (db : Sql.State) : Prop := ∀ r ∈ db.rows "notes", r.length = 3 ∧ r[2]? = some (.int 0)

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

def before : Db.Invariant Sql.State := { name := "every note has two columns", holds := Before }
def after : Db.Invariant Sql.State := { name := "every note has three columns, and stars of 0", holds := After }

def aNote : Db.Invariant Sql.State := { name := "a note is kept", holds := fun db => (db.rows "notes").length ≥ 1 }

def problem (m : Db.Migration) (reaches : List (Db.Invariant Sql.State) := [aNote]) : Migration.Problem :=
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
def nothing : Report := (Migration.Problem.of { name := addStars.name, before := [] } [before] [before] [notesV1]).run

def unreached : Report :=
  (problem addStars [{ name := "nine notes", holds := fun db => (db.rows "notes").length ≥ 9 }]).run

/-- Notes whose bodies are unique: an index, and nothing else, added. -/
def notesUnique : Table := { notesV1 with indexes := [{ name := "by_body", columns := [1], unique := true }] }

def uniqueBodies : Db.Invariant Sql.State where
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

lanes_data structure NoteV1 where
  id : Int64
  body : String
  deriving DecidableEq, Repr, Hashable
  table notesV1Table "notes" key id

lanes_data schema NotesV1Db where
  notes : notesV1Table

lanes_data structure NoteV2 where
  id : Int64
  body : String
  stars : Int64
  deriving DecidableEq, Repr, Hashable
  table notesV2Table "notes" key id

lanes_data schema NotesV2Db where
  notes : notesV2Table

theorem notesV1Table_eq : notesV1Table.table = notesV1 := rfl
theorem notesV2Table_eq : notesV2Table.table = notesV2 := rfl

def InvV1 (s : NotesV1Db) : Prop :=
  ∀ k n, s.notes.get k = some n → n.id = k ∧ n.body.length ≤ 100

lanes_data inductive CmdV1 : Type → Type where
  | add (body : String) : CmdV1 NoteV1
  deriving CmdKind

def runCmdV1 : ∀ {R : Type}, CmdV1 R → TxnM NotesV1Db String R
  | _, .add body =>
    if body.length ≤ 100 then do
      let id ← DbM.freshId
      let note : NoteV1 := { id, body }
      NotesV1Db.notesRef.upsert_ note
      return note
    else DbM.abort "too long"

def specV1 : App.Spec NotesV1Db String CmdV1 where
  handler := { run := runCmdV1 }

theorem specV1_preserves : specV1.Preserves InvV1 := by
  refine App.Spec.Preserves.of_commands rfl rfl ?_
  intro _ cmd m db hinv
  cases cmd with
  | add body =>
    unfold specV1 runCmdV1
    db_wp [NotesV1Db.notesRef_setMap, NotesV1Db.notesRef_getMap, NotesV1Db.notesRef_codec,
      notesV1Table.keyOf_eq]
    intro hlen id k n hget
    by_cases heq : k = id
    · subst heq
      simp only [TableMap.get_upsert, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
      subst hget
      exact ⟨rfl, hlen⟩
    · simp only [TableMap.get_upsert, beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte] at hget
      exact hinv k n hget

def InvV2 (s : NotesV2Db) : Prop :=
  ∀ k n, s.notes.get k = some n → n.id = k ∧ n.body.length ≤ 100 ∧ 0 ≤ n.stars.toInt

lanes_data inductive CmdV2 : Type → Type where
  | add (body : String) : CmdV2 NoteV2
  | star (id : Int64) : CmdV2 NoteV2
  deriving CmdKind

def runCmdV2 : ∀ {R : Type}, CmdV2 R → TxnM NotesV2Db String R
  | _, .add body =>
    if body.length ≤ 100 then do
      let id ← DbM.freshId
      let note : NoteV2 := { id, body, stars := 0 }
      NotesV2Db.notesRef.upsert_ note
      return note
    else DbM.abort "too long"
  | _, .star id => do
    match ← NotesV2Db.notesRef.get id with
    | none => DbM.abort "missing"
    | some n =>
      if n.stars < 1000 then
        let updated : NoteV2 := { n with stars := n.stars + 1 }
        NotesV2Db.notesRef.upsert_ updated
        return updated
      else DbM.abort "max stars"

def specV2 : App.Spec NotesV2Db String CmdV2 where
  handler := { run := runCmdV2 }

theorem specV2_preserves : specV2.Preserves InvV2 := by
  refine App.Spec.Preserves.of_commands rfl rfl ?_
  intro _ cmd m db hinv
  cases cmd with
  | add body =>
    unfold specV2 runCmdV2
    db_wp [NotesV2Db.notesRef_setMap, NotesV2Db.notesRef_getMap, NotesV2Db.notesRef_codec,
      notesV2Table.keyOf_eq]
    intro hlen id k n hget
    by_cases heq : k = id
    · subst heq
      simp only [TableMap.get_upsert, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
      subst hget
      exact ⟨rfl, hlen, Int.le_refl 0⟩
    · simp only [TableMap.get_upsert, beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte] at hget
      exact hinv k n hget
  | star id =>
    unfold specV2 runCmdV2
    db_wp [NotesV2Db.notesRef_getMap]
    cases hg : db.notes.get id with
    | none => trivial
    | some cur =>
      db_wp [NotesV2Db.notesRef_setMap, NotesV2Db.notesRef_getMap, NotesV2Db.notesRef_codec,
        notesV2Table.keyOf_eq]
      intro hlt k n hget
      obtain ⟨hcid, hclen, hcstars⟩ := hinv id cur hg
      by_cases heq : k = cur.id
      · subst heq
        simp only [TableMap.get_upsert, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
        subst hget
        have hadd := Int64.toInt_add_one_of_lt hlt
        exact ⟨rfl, hclen, by dsimp; omega⟩
      · simp only [TableMap.get_upsert, beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte] at hget
        exact hinv k n hget

def evolveNote (n : NoteV1) : NoteV2 :=
  { id := n.id, body := n.body, stars := 0 }

def evolveNotesDb (s₁ : NotesV1Db) : NotesV2Db where
  notes :=
    { entries := s₁.notes.entries.map fun (k, n) => (k, evolveNote n)
      nodup := by
        rw [List.map_map]
        exact s₁.notes.nodup }

theorem addStars_typed_keeps :
    addStars.Keeps
      (fun raw => ∃ s₁ : NotesV1Db, DbState.Stores raw s₁ ∧ InvV1 s₁)
      (fun raw => ∃ s₂ : NotesV2Db, DbState.Stores raw s₂ ∧ InvV2 s₂) := by
  rintro raw ⟨s₁, hrep₁, hinv₁⟩
  refine ⟨evolveNotesDb s₁, ⟨⟨?_, ?_, ?_⟩⟩, ?_⟩
  · rw [notesV2Table.table_name, addStars.holds_apply]
    have htab : ∀ u ∈ ([notesV1] : Schema), raw.holds u.name = true := by
      intro u hu
      simp only [List.mem_singleton] at hu
      subst hu
      exact hrep₁.notes.holds
    exact MigrationOp.tabled_applyLayoutAll addStars.ops htab notesV2 (by decide)
  · intro kv hmem
    simp only [evolveNotesDb, List.mem_map] at hmem
    obtain ⟨⟨k, n⟩, hkmem, rfl⟩ := hmem
    have hk := hrep₁.notes.keysMatch (k, n) hkmem
    simpa [evolveNote] using hk
  · rw [notesV2Table.table_name, show "notes" = notesV1.name from rfl, addStars,
      Migration.rows_addColumn]
    have hp := hrep₁.notes.rowsPerm.map (· ++ [Value.int 0])
    have hmap :
        ((s₁.notes.entries.map fun kv => notesV1Table.toRow kv.2).map (· ++ [Value.int 0])) =
          ((evolveNotesDb s₁).notes.entries.map fun kv => notesV2Table.toRow kv.2) := by
      simp only [evolveNotesDb, List.map_map]
      rfl
    rw [← hmap]
    exact hp
  · intro k n₂ hget₂
    have hmem₂ := (TableMap.get_some_iff_mem (evolveNotesDb s₁).notes k n₂).mp hget₂
    simp only [evolveNotesDb, List.mem_map] at hmem₂
    obtain ⟨⟨k', n₁⟩, hmem₁, heq⟩ := hmem₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hget₁ := (TableMap.get_some_iff_mem s₁.notes k' n₁).mpr hmem₁
    obtain ⟨hid, hlen⟩ := hinv₁ k' n₁ hget₁
    exact ⟨hid, hlen, Int.le_refl 0⟩

theorem notesV2_invariant_sql_after_migration {w₀ : DbM.Semantics.Snapshot Sql.State}
    (hreach₁ : (DbM.Semantics.sqlSpec specV1.alphabet (Sql.State.empty NotesV1Db.schema)).Reachable w₀) :
    (DbM.Semantics.sqlSpec specV2.alphabet (addStars.apply w₀.db)).Invariant
      (fun w => ∃ s₂ : NotesV2Db, DbState.Stores w.db s₂ ∧ InvV2 s₂) :=
  App.Spec.invariant_sql_after_migration
    NotesV1Db.stores_empty (fun _ _ h => nomatch h) specV1_preserves
    hreach₁ addStars_typed_keeps specV2_preserves
    (fun s h => by cases s; exact h)
    (fun s h => by cases s; exact h)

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
    ("memory store: Day-1 NotesV1Db commits, migrates via addStars, and Day-2 NotesV2Db stars the migrated row",
      let h0 : Memory.Held := Memory.Held.migrate [notesFirst] { state := { db := {}, next := 0 } }
      let (errs1, h1) := h0.declare NotesV1Db.schema
      match h1.txn false {} (specV1.handler.run (.add "day-one note")) with
      | (.committed n1, _, h2) =>
        let h3 := Memory.Held.migrate [addStars] h2
        let (errs2, h4) := h3.declare NotesV2Db.schema
        let (refused1, _) := h4.declare NotesV1Db.schema
        match h4.txn false {} (specV2.handler.run (.star n1.id)) with
        | (.committed n2, _, h5) =>
          let gotOk :=
            match (NotesV2Db.notesRef.get (E := String) n1.id).runQueryViaSql {} h5.state.db with
            | .ok (some got) => got == n2
            | _ => false
          errs1.isEmpty && errs2.isEmpty && !refused1.isEmpty
            && n2 == { id := n1.id, body := "day-one note", stars := 1 }
            && gotOk
        | _ => false
      | _ => false),
    ("migration: MigrationOp.createSequence compiles CREATE SEQUENCE for PostgreSQL and empty SQL for SQLite without altering schema or Sql.State",
      let mSeq := Db.Migration.ofOps "0001_seq.sql" [.createSequence, .createSequence "custom_ids" 256]
      let pg := Db.Migration.postgresFiles [mSeq]
      let sq := Db.Migration.sqliteFiles [mSeq]
      let seed : Sql.State := { tables := [("notes", [[.int 1, .text "a"]])] }
      pg == [("0001_seq.sql",
        "CREATE SEQUENCE \"lanes_ids\" AS bigint INCREMENT BY 1024 MINVALUE 1 NO CYCLE;\n" ++
        "CREATE SEQUENCE \"custom_ids\" AS bigint INCREMENT BY 256 MINVALUE 1 NO CYCLE;\n")]
        && sq == [("0001_seq.sql", "")]
        && mSeq.schema [notesV1] == [notesV1]
        && mSeq.apply seed == seed),
    ("migration: Db.Migration.ofSchema matches DbState.schema under runSchema and Memory.Held.declare",
      let m := Db.Migration.ofSchema "0001_init.sql" NotesV2Db.schema [.createSequence]
      let h := Memory.Held.migrate [m] { state := { db := {}, next := 0 } }
      Db.Migration.runSchema [m] == NotesV2Db.schema
        && h.tables == NotesV2Db.schema
        && (h.declare NotesV2Db.schema).1.isEmpty) ]

end LanesTests.Migration
