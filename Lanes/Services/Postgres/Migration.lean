/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.Sql
public import Lanes.Db.Migration

/-!
A migration's SQL against its function (`Db.Migration`), pure: the statements that make the
tables before it and write a database's rows (`seed`), the read of each table after it (`read`),
and how what PostgreSQL holds then differs from what the function gives (`differs`). The run is
`Typed.runMigration` (`Lanes/Services/Postgres/IO/Migration.lean`).
-/

@[expose] public section

namespace Lanes.Postgres.Migration

open Lanes.Db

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

def seed (before : Schema) (db : Db) : List Statement :=
  before.flatMap Sql.create ++ before.flatMap fun t =>
    (db.rows t.name).map fun r => Sql.sqlOpStatement (.insert t r)

private def scanAll (t : Db.Table) : RichScan := { table := t, limit := Scan.limit_max }

@[no_expose] def read (t : Db.Table) : Statement := Sql.sqlOpStatement (.scan (scanAll t))

def ran (what : String) : Reply → Except String Rows
  | .rows r => .ok r
  | .batchRows _ => .error s!"{what}: unexpected batch reply"
  | .error fields => .error s!"{what}: refused, {Sql.sqlstate fields}"
  | .committed => .error s!"{what}: committed, in the run's transaction"
  | .rolledBack => .error s!"{what}: rolled back"
  | .tooLarge => .error s!"{what}: more rows than the client reads"
  | .refused why => .error s!"{what}: not sent, {repr why}"
  | .stale fields => .error s!"{what}: stale, {Sql.sqlstate fields}"
  | .unknown => .error s!"{what}: the connection ended"

@[no_expose] def rowsOf (t : Db.Table) (r : Rows) : Option (List Row) :=
  match Sql.sqlOpAnswer (.scan (scanAll t)) r with
  | some (.rows rs) => some rs
  | _ => none

def sorted (t : Db.Table) (rows : List Row) : List Row :=
  rows.mergeSort fun a b => compareRows (t.keyOf a) (t.keyOf b) != .gt

/-- `none` is a reply that does not decode as the table. -/
def differs (m : Db.Migration) (db : Db) (got : List (Db.Table × Option (List Row))) : List String :=
  got.filterMap fun (t, rows) =>
    let want := sorted t ((m.apply db).rows t.name)
    match rows with
    | none => some s!"{t.name}: the rows PostgreSQL holds do not decode as the table"
    | some rows =>
      if sorted t rows == want then none
      else some s!"{t.name}: PostgreSQL holds {repr rows}, the function gives {repr want}"

/-- Compile a sequence of `Db.Migration`s (`MigrationOp`-backed) into `(name, sql)` pairs ready
for `Postgres.Typed.migrateOnce` / `Postgres.Typed.prepare`. -/
def files (ms : List Db.Migration) (before : Schema := []) : List (String × String) :=
  Db.Migration.postgresFiles ms before

end Lanes.Postgres.Migration
