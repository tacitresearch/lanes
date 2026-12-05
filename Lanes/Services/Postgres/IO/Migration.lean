/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.IO.Core
public import Lanes.Services.Postgres.Migration

/-! A migration's SQL run on PostgreSQL from a database's rows, in one transaction that is rolled back: the tables after it as PostgreSQL holds them, and how its catalog differs from them. -/

public section

namespace Lanes.Postgres.Typed

open Std.Async Lanes.Db

/-- A migration's text that controls the transaction is refused unsent. -/
def runMigration (s : Session) (before : Schema) (db : Db) (sql : String) (after : Schema) :
    Async (Except String (List String × List (Db.Table × Option (List Row)))) := do
  let migration := MigrationText.statements sql
  if let some stmt := migration.find? Migration.controlsTransaction then
    return .error s!"{stmt}: a migration run here may not end or open a transaction"
  match Migration.ran "BEGIN" (← s.exec (.begin .readCommitted)) with
  | .ok _ => pure ()
  | .error e => return .error e
  let steps := (Migration.setup.map fun sql => ({ sql := sql } : Statement))
    ++ Migration.seed before db ++ migration.map fun sql => { sql := sql }
  for stmt in steps do
    match Migration.ran stmt.sql (← s.exec (.statement stmt)) with
    | .ok _ => pure ()
    | .error e =>
      discard <| s.exec .rollback
      return .error e
  let mut got := []
  for t in after do
    match Migration.ran s!"the rows of {t.name}" (← s.exec (.statement (Migration.read t))) with
    | .ok r => got := got ++ [(t, Migration.rowsOf t r)]
    | .error e =>
      discard <| s.exec .rollback
      return .error e
  let catalog ← checkSchema s after
  discard <| s.exec .rollback
  match Migration.ran "the schema left" (← s.exec (.statement { sql := Migration.leftOverQuery })) with
  | .ok r =>
    if Migration.leftOver r then
      discard <| s.exec (.statement { sql := s!"DROP SCHEMA IF EXISTS {Migration.schemaName} CASCADE" })
      return .error "the migration committed its run, which is dropped"
    else return .ok (catalog, got)
  | .error e => return .error e

end Lanes.Postgres.Typed
