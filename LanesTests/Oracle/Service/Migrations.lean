/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Services.Postgres.Testing
import Lanes.Testing
import LanesTests.Oracle.Service.Db

/-!
Each migration's SQL against its function (`Db.Migration`), on PostgreSQL: from every
database of at most three candidate rows of the tables before it (two for two of them), the SQL
is run (`Postgres.runMigration`) and the tables after it are compared with the function's
(`Postgres.Migration.differs`). The migrations: a column added with a default, a nullable column
added, `runs` added to a jobs table, a table made and filled from
another, and rows rewritten where a condition holds. Each run is kept in
`oracles/postgres/migrations.jsonl`, with its SQL, the rows before and the rows PostgreSQL held
after, and `lake test` compares them with the function again.
-/

namespace LanesTests.Oracle.Service.Migrations

open Lanes Lanes.Db Lanes.Db.Sql Lanes.Find LanesTests.Oracle.Service.Typed

def notes : Table :=
  { name := "lanes_notes", key := 1, columns := [{ name := "id", ty := .int }, { name := "body", ty := .text }] }

def jobsTable : Table := Jobs.JobRow.table "lanes_mig_jobs"

def jobsBeforeRuns : Table := { jobsTable with columns := jobsTable.columns.dropLast }

def tags : Table :=
  { name := "lanes_tags", key := 1, columns := [{ name := "id", ty := .int }, { name := "label", ty := .text }] }

def exclaim : Row → Row
  | [.int i, .text b] => if 0 < i then [.int i, .text (b ++ "!")] else [.int i, .text b]
  | r => r

structure Case where
  name : String
  before : Schema
  migration : Db.Migration
  sql : String
  /-- Values for columns by name, else the pools' values for each column's type. -/
  only : List (String × List (String × List Value)) := []
  rows_max : Nat := 3

def cases : List Case :=
  [ { name := "a column added with a default", before := [notes]
      migration := .addColumn "stars" notes { name := "stars", ty := .int } (.int 7)
      sql := "ALTER TABLE lanes_notes ADD COLUMN stars bigint NOT NULL DEFAULT 7;\n" },
    { name := "a nullable column added", before := [notes], rows_max := 2
      migration := .addColumn "note" notes { name := "note", ty := .text, nullable := true } .null
      sql := "ALTER TABLE lanes_notes ADD COLUMN note text COLLATE \"C\";\n" },
    { name := "runs added to a jobs table", before := [jobsBeforeRuns]
      migration := .addColumn "runs" jobsBeforeRuns { name := "runs", ty := .int } (.int 0)
      sql := "ALTER TABLE lanes_mig_jobs ADD COLUMN runs bigint NOT NULL DEFAULT 0;\n"
      only := [(jobsTable.name, [("work", [.text "w"]), ("due_ms", [.int 5]), ("status", [.int 0, .int 2]),
        ("attempts", [.int 1]), ("lease", [.int 0]), ("every_ms", [.int 0]), ("note", [.text ""]),
        ("created_at_ms", [.int 0])])]
      rows_max := 2 },
    { name := "a table made and filled from another", before := [notes]
      migration := Migration.ofOps "tags"
        [.createTable tags,
         .rawSql "INSERT INTO lanes_tags (id, label) SELECT id, body FROM lanes_notes;"
                 "INSERT INTO lanes_tags (id, label) SELECT id, body FROM lanes_notes;"
                 (fun db => db.setRows tags.name (db.rows notes.name))] [notes]
      sql := "CREATE TABLE lanes_tags (id bigint NOT NULL PRIMARY KEY, label text COLLATE \"C\" NOT NULL);\n\
        INSERT INTO lanes_tags (id, label) SELECT id, body FROM lanes_notes;\n" },
    { name := "rows rewritten where a condition holds", before := [notes]
      migration := Migration.ofOps "exclaim"
        [.transformRows notes.name exclaim
          "UPDATE lanes_notes SET body = body || '!' WHERE id > 0;"
          "UPDATE lanes_notes SET body = body || '!' WHERE id > 0;"] [notes]
      sql := "UPDATE lanes_notes SET body = body || '!' WHERE id > 0;\n" } ]

def Case.after (c : Case) : Schema := c.migration.schema c.before

/-- Each column's type at its edges: a negative id against `id > 0`, the largest, the empty text
and one not in ASCII against `||`. -/
def pools : Pools := { ints := [-1, 0, 1, 9223372036854775807], texts := ["", "a", "é"] }

def Case.databases (c : Case) : List Sql.State :=
  let p := Migration.Problem.of c.migration [] [] c.before (only := c.only) (pools := pools)
  ((Migration.selections p.candidates c.rows_max).filter p.keyedSel).map p.dbOf

def tablesJson (schema : Schema) (rows : String → List Row) : Json :=
  .arr (schema.map fun t => Json.arr #[.str t.name, .arr ((rows t.name).map rowJson).toArray]).toArray

def runJson (c : Case) (db : Sql.State) (after : List (Table × List Row)) : Json :=
  .mkObj [("case", .str c.name), ("sql", .str c.sql), ("before", tablesJson c.before db.rows),
    ("after", tablesJson c.after fun n => ((after.find? (·.1.name == n)).map (·.2)).getD [])]

def readTables (j : Json) : Option (List (String × List Row)) := do
  (← j.getArr?.toOption).toList.mapM fun t => do
    let pair ← t.getArr?.toOption
    let name ← (pair[0]? >>= (·.getStr?.toOption))
    let rows ← (pair[1]? >>= (·.getArr?.toOption))
    return (name, ← rows.toList.mapM readRow)

def replayLine (j : Json) : Except String (String × List String) := do
  let some name := str? j "case" | .error "no case"
  let some c := cases.find? (·.name == name) | .error s!"no case {name}"
  unless str? j "sql" == some c.sql do .error s!"{name}: recorded with other SQL"
  let some before := (j.getObjVal? "before").toOption >>= readTables | .error s!"{name}: before"
  let some after := (j.getObjVal? "after").toOption >>= readTables | .error s!"{name}: after"
  let got := c.after.map fun t => (t, after.lookup t.name)
  return (name, Postgres.Migration.differs c.migration { tables := before } got)

def live (host : String) (port : UInt16) : IO (List (String × Bool) × List Json) := do
  let cfg := LanesTests.PostgresLive.config host port "lanes_trust" none
  let pg ← Lanes.Postgres.Database.open { pool := ← Lanes.Postgres.Pool.new cfg { max := 1 } }
  let mut checks := []
  let mut lines := []
  for c in cases do
    let dbs := c.databases
    let mut wrong := []
    for db in dbs do
      match ← (pg.script (Lanes.Postgres.runMigration c.before db c.sql c.after)).block with
      | .failed _ | .unknown _ => wrong := wrong ++ ["the run did not reach PostgreSQL"]
      | .aborted e => nomatch e
      | .ok (.error e) => wrong := wrong ++ [e]
      | .ok (.ok (catalog, got)) =>
        wrong := wrong ++ catalog ++ Postgres.Migration.differs c.migration db got
        lines := lines ++ [runJson c db (got.map fun (t, rows) => (t, rows.getD []))]
    for w in wrong.take 3 do IO.println s!"  {c.name}: {w}"
    checks := checks ++ [(s!"migrations on postgres, {c.name}: the SQL leaves the tables and rows the \
      function gives, from each of {dbs.length} databases", wrong.isEmpty && dbs.length > 1)]
  pg.close.block
  return (checks, lines)

def everywhere : Db.Migration :=
  Migration.ofOps "exclaim"
    [.transformRows notes.name (fun
        | [.int i, .text b] => [.int i, .text (b ++ "!")]
        | r => r)
      "UPDATE lanes_notes SET body = body || '!';"
      "UPDATE lanes_notes SET body = body || '!';"] [notes]

def refutes (m : Db.Migration) (j : Json) : Bool :=
  match (j.getObjVal? "before").toOption >>= readTables, (j.getObjVal? "after").toOption >>= readTables with
  | some before, some after =>
    !(Postgres.Migration.differs m { tables := before } ([notes].map fun t => (t, after.lookup t.name))).isEmpty
  | _, _ => false

def replay (lines : List Json) : List (String × Bool) :=
  let read := lines.map replayLine
  let ok := read.filterMap fun | .ok r => some r | .error _ => none
  [ (s!"migrations on postgres, recorded: {ok.length} runs read", ok.length == lines.length && !lines.isEmpty) ]
    ++ (cases.map fun c =>
      let runs := ok.filter (·.1 == c.name)
      (s!"migrations on postgres, recorded, {c.name}: a run from each of its {c.databases.length} databases, \
        each what the function gives", runs.length == c.databases.length && runs.all (·.2.isEmpty)))
    ++ [("migrations on postgres: a migration's statement that ends or opens a transaction is refused unsent",
      ["COMMIT", "commit;", "BEGIN", "begin\ntransaction", "ROLLBACK", "END", "START TRANSACTION",
          "SAVEPOINT a", "RELEASE a", "PREPARE TRANSACTION 'x'", "abort", "/* x */ COMMIT",
          "/* a */ /* b */\n-- c\n commit", "/*x*/commit"].all Postgres.Migration.controlsTransaction
        && !(["ALTER TABLE t ADD COLUMN c bigint", "UPDATE t SET b = 'commit'", "INSERT INTO t SELECT 1",
          "CREATE TABLE beginning (id bigint)", "/* commit */ ALTER TABLE t ADD COLUMN c bigint"].any
            Postgres.Migration.controlsTransaction))]
    ++ [("migrations on postgres: a schema left after the rollback fails the run",
      Postgres.Migration.leftOver { rows := [[some "1"]] } && !Postgres.Migration.leftOver { rows := [[some "0"]] })]
    ++ [("migrations on postgres: a statement of the run that answers anything but rows fails it",
      (Postgres.Migration.ran "s" (.rows {})).isOk
        && ([Lanes.Postgres.Reply.error [], .committed, .rolledBack, .tooLarge, .refused .busy, .stale [],
            .unknown].all fun r => !(Postgres.Migration.ran "s" r).isOk))]
    ++ [("migrations on postgres, recorded: the rewrite without its condition is refuted by a run",
      lines.any fun j => str? j "case" == some "rows rewritten where a condition holds" && refutes everywhere j)]

def oracle : Oracle where
  name := "migrations"
  reference := "postgres"
  envVar := "LANES_POSTGRES"
  live := live
  replay := replay

end LanesTests.Oracle.Service.Migrations
