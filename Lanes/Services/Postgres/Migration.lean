/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.Script
public import Lanes.Db.Migration

/-!
A migration's SQL against its function (`Db.Migration`), pure: the statements that make the
tables before it and write a database's rows (`seed`), the read of each table after it (`read`),
and how what PostgreSQL holds then differs from what the function gives (`differs`), and the run
itself (`Postgres.runMigration`), a `Script` in one transaction that is rolled back.
-/

@[expose] public section

namespace Lanes.Postgres.Migration

open Lanes.Db Lanes.Db.Sql

/-- The schema the run happens in, made inside its transaction and rolled back with it. -/
def schemaName : String := "lanes_migration_oracle"

def setup : List String :=
  [s!"DROP SCHEMA IF EXISTS {schemaName} CASCADE", s!"CREATE SCHEMA {schemaName}",
    s!"SET LOCAL search_path TO {schemaName}"]

/-- The text without the whitespace and comments it begins with, `/* */` and `--`. -/
private def uncommented : Nat → List Char → List Char
  | 0, cs => cs
  | fuel + 1, c :: cs =>
    if c.isWhitespace then uncommented fuel cs
    else match c, cs with
      | '/', '*' :: rest =>
        let rec close : List Char → List Char
          | '*' :: '/' :: after => after
          | _ :: more => close more
          | [] => []
        uncommented fuel (close rest)
      | '-', '-' :: rest => uncommented fuel (rest.dropWhile (· != '\n'))
      | _, _ => c :: cs
  | _, [] => []

/-- A statement that ends or opens a transaction would take the run out of the one it rolls
back. -/
@[no_expose] def controlsTransaction (sql : String) : Bool :=
  let text := String.ofList (uncommented sql.length sql.toList)
  let words := ((text.toUpper.split fun c => c.isWhitespace || c == ';' || c == '/').toList.map (·.toString)).filter (· ≠ "")
  match words.head? with
  | some w => ["BEGIN", "COMMIT", "ROLLBACK", "END", "ABORT", "START", "SAVEPOINT", "RELEASE",
      "PREPARE"].contains w
  | none => false

def leftOverQuery : String := s!"SELECT count(*)::text FROM pg_namespace WHERE nspname = '{schemaName}'"

/-- Whether the run's schema outlived its rollback: a statement committed it. -/
def leftOver (r : Rows) : Bool := r.rows != [[some "0"]]

def seed (before : Schema) (db : Sql.State) : List Statement :=
  before.flatMap Sql.create ++ before.flatMap fun t =>
    (db.rows t.name).map fun r => Sql.sqlOpStatement (.insert t r)

private def scanAll (t : Db.Sql.Table) : Sql.Scan := { table := t, limit := Scan.limit_max }

@[no_expose] def read (t : Db.Sql.Table) : Statement := Sql.sqlOpStatement (.scan (scanAll t))

def ran (what : String) : Reply → Except String Rows
  | .rows r => .ok r
  | .batchRows _ => .error s!"{what}: unexpected batch reply"
  | .batchCommitted _ => .error s!"{what}: committed, in the run's transaction"
  | .error fields => .error s!"{what}: refused, {Sql.sqlstate fields}"
  | .committed => .error s!"{what}: committed, in the run's transaction"
  | .rolledBack => .error s!"{what}: rolled back"
  | .tooLarge => .error s!"{what}: more rows than the client reads"
  | .refused why => .error s!"{what}: not sent, {repr why}"
  | .stale fields => .error s!"{what}: stale, {Sql.sqlstate fields}"
  | .unknown => .error s!"{what}: the connection ended"

@[no_expose] def rowsOf (t : Db.Sql.Table) (r : Rows) : Option (List Db.Sql.Row) :=
  match Sql.sqlOpAnswer (.scan (scanAll t)) r with
  | some (.rows rs) => some rs
  | _ => none

def sorted (t : Db.Sql.Table) (rows : List Row) : List Row :=
  rows.mergeSort fun a b => compareRows (t.keyOf a) (t.keyOf b) != .gt

/-- `none` is a reply that does not decode as the table. -/
def differs (m : Db.Migration) (db : Sql.State) (got : List (Db.Sql.Table × Option (List Db.Sql.Row))) : List String :=
  got.filterMap fun (t, rows) =>
    let want := sorted t ((m.apply db).rows t.name)
    match rows with
    | none => some s!"{t.name}: the rows PostgreSQL holds do not decode as the table"
    | some rows =>
      if sorted t rows == want then none
      else some s!"{t.name}: PostgreSQL holds {repr rows}, the function gives {repr want}"

/-- Compile a sequence of `Db.Migration`s (`MigrationOp`-backed) into `(name, sql)` pairs ready
for `Postgres.migrateOnce` / `Postgres.prepare`. -/
def files (ms : List Db.Migration) (before : Schema := []) : List (String × String) :=
  Db.Migration.postgresFiles ms before

end Lanes.Postgres.Migration

namespace Lanes.Postgres

open Lanes.Db

/-- A migration's SQL run from a database's rows, in one transaction that is rolled back: how its
catalog differs from `after`, and the tables after it as PostgreSQL holds them. A migration's
text that controls the transaction is refused unsent. -/
def runMigration (before : Db.Sql.Schema) (db : Db.Sql.State) (sql : String) (after : Db.Sql.Schema) :
    Script (Except String (List String × List (Db.Sql.Table × Option (List Db.Sql.Row)))) := do
  let migration := MigrationText.statements sql
  if let some stmt := migration.find? Migration.controlsTransaction then
    return .error s!"{stmt}: a migration run here may not end or open a transaction"
  if let .error e := Migration.ran "BEGIN" (← Script.exec (.begin .readCommitted)) then
    return .error e
  let steps := (Migration.setup.map fun sql => ({ sql := sql } : Statement))
    ++ Migration.seed before db ++ migration.map fun sql => { sql := sql }
  for stmt in steps do
    if let .error e := Migration.ran stmt.sql (← Script.statement stmt) then
      discard <| Script.exec .rollback
      return .error e
  let mut got := []
  for t in after do
    match Migration.ran s!"the rows of {t.name}" (← Script.statement (Migration.read t)) with
    | .ok r => got := got ++ [(t, Migration.rowsOf t r)]
    | .error e =>
      discard <| Script.exec .rollback
      return .error e
  let catalog ← checkSchema after
  discard <| Script.exec .rollback
  match Migration.ran "the schema left" (← Script.statement { sql := Migration.leftOverQuery }) with
  | .ok r =>
    if Migration.leftOver r then
      discard <| Script.statement { sql := s!"DROP SCHEMA IF EXISTS {Migration.schemaName} CASCADE" }
      return .error "the migration committed its run, which is dropped"
    else return .ok (catalog, got)
  | .error e => return .error e

end Lanes.Postgres
