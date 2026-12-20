/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Db.Ddl
import Lanes.Db.MigrationText
import Lanes.Db.Idempotency
import Lanes.Web.Auth.Rows
import LanesCli.Args

/-! `lanes schema`: generate canonical built-in framework DDL (`ddl`), diff SQL schema/migration
files (`diff`), and validate migration directories (`check`). -/

namespace Lanes.Cli.Schema

open Lanes.Db
open Lanes.Db.Sql

def usage : String :=
  "lanes schema: inspect and validate database schemas and migrations

Usage:
  lanes schema initial <Module> <qualified.schema> [--ids]
      Print a frozen Lean migration preview for a built schema in this trusted project.
      Use --ids to include the default ID sequence. Review other non-table operations separately.
  lanes schema ddl [--dialect postgres|sqlite] [--builtin auth|jobs|once|announced|all] [--if-not-exists]
      Print canonical PostgreSQL or SQLite DDL for Lanes's built-in framework tables.
      Applications render their own `Db.Sql.Schema` via `Lanes.Db.Ddl.postgresSchemaDdl` / `sqliteSchemaDdl`.
  lanes schema diff <before.sql> <after.sql>
      Compare two SQL files statement-by-statement (ignoring comments and formatting) plus
      `-- lanes: no-transaction` directives. Exits 0 when equivalent, 1 when differences exist.
  lanes schema check <migrations-dir>
      Validate every `.sql` file in `<migrations-dir>` with `MigrationText.statements`, checking
      for empty migrations and `CONCURRENTLY` statements missing `-- lanes: no-transaction`.
"

def authTables : Schema :=
  [(Auth.Rows.Failures.table {}).table, (Auth.Rows.Sessions.table {}).table]

def jobsTables : Schema := [Jobs.JobRow.table "jobs"]

def onceTables : Schema := [IdempotencyKeys.Entry.table "once_keys"]

def builtinTables : SchemaBuiltin → Schema
  | .auth => authTables
  | .jobs => jobsTables
  | .once => onceTables
  | .announced => []
  | .all => authTables ++ jobsTables ++ onceTables

def builtinSequences : SchemaBuiltin → List (String × Nat)
  | .all => [("lanes_ids", 1024)]
  | .auth | .jobs | .once | .announced => []

def builtinAnnounced : SchemaBuiltin → Bool
  | .announced | .all => true
  | .auth | .jobs | .once => false

def renderBuiltinDdl (dialect : SchemaDialect) (builtin : SchemaBuiltin)
    (ifAbsent : Bool := false) : String :=
  match dialect with
  | .postgres =>
    Ddl.postgresSchemaDdl (builtinTables builtin) (builtinSequences builtin) (builtinAnnounced builtin)
      ifAbsent
  | .sqlite => Ddl.sqliteSchemaDdl (builtinTables builtin) ifAbsent

/-- Pure statement-level diff between two SQL texts. Empty when equivalent. -/
def diffTexts (beforeText afterText : String) : List String :=
  let beforeNoTx := MigrationText.noTransaction beforeText
  let afterNoTx := MigrationText.noTransaction afterText
  let modeDiff :=
    if beforeNoTx == afterNoTx then []
    else [s!"~ transaction mode: {if beforeNoTx then "no-transaction" else "transactional"} -> {if afterNoTx then "no-transaction" else "transactional"}"]
  let beforeStmts := MigrationText.statements beforeText
  let afterStmts := MigrationText.statements afterText
  let removed := (beforeStmts.filter (!afterStmts.contains ·)).map (s!"- {·}")
  let added := (afterStmts.filter (!beforeStmts.contains ·)).map (s!"+ {·}")
  modeDiff ++ removed ++ added

/-- Pure validation of one migration file `(name, text)`. Returns findings (empty when valid). -/
def checkMigration (name text : String) : List String :=
  let stmts := MigrationText.statements text
  let noTx := MigrationText.noTransaction text
  let emptyErr := if stmts.isEmpty then [s!"{name}: migration contains no SQL statements"] else []
  let concErr :=
    if !noTx && stmts.any MigrationText.usesConcurrently then
      [s!"{name}: uses CONCURRENTLY without `{MigrationText.noTransactionDirective}` directive"]
    else []
  emptyErr ++ concErr

private def columnLiteral (c : Sql.Column) : String :=
  let ty := match c.ty with
    | .int => ".int" | .text => ".text" | .bytes => ".bytes" | .bool => ".bool"
  "{ name := " ++ reprStr c.name ++ ", ty := " ++ ty ++
    (if c.nullable then ", nullable := true" else "") ++ " }"

private def indexLiteral (i : Sql.Index) : String :=
  "{ name := " ++ reprStr i.name ++ ", columns := " ++ reprStr i.columns ++
    (if i.unique then ", unique := true" else "") ++ " }"

private def tableLiteral (t : Table) : String :=
  ".createTable\n    { name := " ++ reprStr t.name ++ ", key := " ++ toString t.key ++
    "\n      columns := [" ++ ",\n                  ".intercalate (t.columns.map columnLiteral) ++ "]" ++
    (if t.indexes.isEmpty then "" else
      "\n      indexes := [" ++ ",\n                  ".intercalate (t.indexes.map indexLiteral) ++ "]") ++
    (if t.live then "\n      live := true" else "") ++
    (if t.unlogged then "\n      unlogged := true" else "") ++ " }"

/-- A first migration contains literals only. The table schema cannot tell us whether
the application uses a sequence, raw SQL or other non-table operations. -/
def initial (schema : Schema) (ids : Bool) : String :=
  let ops := schema.map tableLiteral ++ (if ids then [".createSequence"] else [])
  "Lanes.Db.Migration.ofOps \"0001_initial\"\n  [" ++ ",\n   ".intercalate ops ++ "]\n"

/-- Run the preview in the application's own Lake environment. Only the temporary module
is written. Forward the generated source to stdout only after successful elaboration. -/
private def preview (mod decl : String) (ids : Bool) : IO UInt32 := do
  let dir ← IO.FS.createTempDir
  try
    let file := dir / "Preview.lean"
    IO.FS.writeFile file s!"import LanesCli.Schema\nimport {mod}\n#eval IO.print (Lanes.Cli.Schema.initial {decl} {ids})\n"
    let out ← IO.Process.output { cmd := "lake", args := #["env", "lean", "-DwarningAsError=true", file.toString] }
    IO.eprint out.stderr
    if out.exitCode != 0 then IO.eprint out.stdout
    else
      IO.eprintln "Preview only. Review sequences and any custom SQL before committing."
      IO.print out.stdout
    return out.exitCode
  finally IO.FS.removeDirAll dir

def run : SchemaCommand → IO UInt32
  | .initial mod decl ids => preview mod decl ids
  | .help => do
    IO.print usage
    return 0
  | .ddl dialect builtin ifAbsent => do
    let out := renderBuiltinDdl dialect builtin ifAbsent
    if out.isEmpty then
      IO.println "-- (no statements for this dialect/selection)"
    else
      IO.print out
    return 0
  | .diff beforePath afterPath => do
    let beforeText ← IO.FS.readFile beforePath
    let afterText ← IO.FS.readFile afterPath
    let diffs := diffTexts beforeText afterText
    if diffs.isEmpty then
      IO.println "No schema differences."
      return 0
    for d in diffs do
      IO.println d
    return 1
  | .check dirPath => do
    let entries ← (System.FilePath.mk dirPath).readDir
    let sqlFiles := (entries.toList.filter (·.fileName.endsWith ".sql")).mergeSort
      fun a b => decide (a.fileName ≤ b.fileName)
    let mut findings : List String := []
    for entry in sqlFiles do
      let text ← IO.FS.readFile entry.path
      let stmts := MigrationText.statements text
      let mode := if MigrationText.noTransaction text then "no-transaction" else "transactional"
      IO.println s!"{entry.fileName}: {stmts.length} statement(s) [{mode}]"
      findings := findings ++ checkMigration entry.fileName text
    for f in findings do
      IO.eprintln s!"error: {f}"
    return if findings.isEmpty then 0 else 1

end Lanes.Cli.Schema
