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

/-- The schema the run happens in, made and dropped inside its transaction. -/
def schemaName : String := "lanes_migration_oracle"

def setup : List String :=
  [s!"CREATE SCHEMA {schemaName}", s!"SET LOCAL search_path TO {schemaName}"]

def seed (before : Schema) (db : Db) : List Statement :=
  before.flatMap Sql.create ++ before.flatMap fun t =>
    (db.rows t.name).map fun r => Sql.statement (.insert t r)

def scanAll (t : Db.Table) : Scan := { table := t, limit := Scan.limit_max }

def read (t : Db.Table) : Statement := Sql.statement (.scan (scanAll t))

/-- The rows a statement of the run answered, or why it failed, naming `what` it was. -/
def ran (what : String) : Reply → Except String Rows
  | .rows r => .ok r
  | .error fields => .error s!"{what}: refused, {Sql.sqlstate fields}"
  | .committed => .error s!"{what}: committed, in the run's transaction"
  | .rolledBack => .error s!"{what}: rolled back"
  | .tooLarge => .error s!"{what}: more rows than the client reads"
  | .refused why => .error s!"{what}: not sent, {repr why}"
  | .stale fields => .error s!"{what}: stale, {Sql.sqlstate fields}"
  | .unknown => .error s!"{what}: the connection ended"

def rowsOf (t : Db.Table) (r : Rows) : Option (List Row) := Sql.answer (.scan (scanAll t)) r

/-- The rows sorted by primary key, as a scan of the table orders them. -/
def sorted (t : Db.Table) (rows : List Row) : List Row :=
  rows.mergeSort fun a b => compareRows (t.keyOf a) (t.keyOf b) != .gt

/-- How the tables after the migration, each with what PostgreSQL held (`none` for a reply that
does not decode), differ from what its function gives from `db`. Empty when they agree. -/
def differs (m : Db.Migration) (db : Db) (got : List (Db.Table × Option (List Row))) : List String :=
  got.filterMap fun (t, rows) =>
    let want := sorted t ((m.apply db).rows t.name)
    match rows with
    | none => some s!"{t.name}: the rows PostgreSQL holds do not decode as the table"
    | some rows =>
      if sorted t rows == want then none
      else some s!"{t.name}: PostgreSQL holds {repr rows}, the function gives {repr want}"

end Lanes.Postgres.Migration
