/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Services.Postgres
import Lanes.Services.Sqlite.Store
import LanesCli.Args
import LanesCli.Schema
import LanesTests.PostgresLive

/-!
A migration that ran may not change: each arm of `Postgres.Sql.plan` and the core's `Db.Migration.plan` it calls,
schema-generated PostgreSQL & SQLite DDL (`Db.Ddl`), typed `MigrationOp` AST compilation, strict `indexesDiff`,
opt-in `allowExtraColumns` rolling deploys, non-transactional migration planning (`-- lanes: no-transaction`),
`lanes schema` CLI parsing/checking, and `Postgres.migrateOnce` on a real PostgreSQL when `LANES_POSTGRES` names one.
-/

namespace LanesTests.PostgresMigrations

open Lanes Lanes.Db Lanes.Db.Sql Lanes.Postgres Std.Async

def one : String × String := ("0001_a.sql", "CREATE TABLE lanes_mig_a (id bigint PRIMARY KEY);\n")
def two : String × String := ("0002_b.sql", "CREATE TABLE lanes_mig_b (id bigint PRIMARY KEY);\n")
def edited : String × String := ("0001_a.sql", "CREATE TABLE lanes_mig_a (id bigint PRIMARY KEY, n bigint);\n")

def hashed : List String := ["name", "sha256"]

def row (name : String) (hash : Option String) : List (Option String) := [some name, hash]

/-! ## P2-B: Schema validation, DDL, MigrationOp, strict indexesDiff, allowExtraColumns, no-transaction -/

private def membersTbl : Table :=
  { name := "members", key := 1,
    columns := [{ name := "id", ty := .int }, { name := "handle", ty := .text }, { name := "active", ty := .bool }],
    indexes := [{ name := "by_handle", columns := [1], unique := true }],
    live := true }

private def postsTbl : Table :=
  { name := "posts", key := 1,
    columns := [{ name := "id", ty := .int }, { name := "author_id", ty := .int },
                { name := "title", ty := .text }, { name := "parent_id", ty := .int, nullable := true }],
    indexes := [{ name := "by_author", columns := [1] }] }

private def validationTests : List (String × Bool) :=
  let longName := String.ofList (List.replicate 50 'a')
  let tooLongIdxTbl : Table :=
    { name := longName, key := 1,
      columns := [{ name := "id", ty := .int }, { name := "v", ty := .int }],
      indexes := [{ name := "by_very_long_index", columns := [1] }] }
  let sysColBad := Db.Sql.reservedColumns.all fun col =>
    !({ name := "t", key := 1, columns := [{ name := "id", ty := .int }, { name := col, ty := .int }] } : Table).valid
  [ ("table valid: rejects Postgres system columns xmin/xmax/ctid/cmin/cmax/tableoid", sysColBad),
    ("table valid: rejects combined table_name + '_' + index_name > 63 bytes", !tooLongIdxTbl.valid),
    ("table and schema valid: accepts valid tables and schemas",
      membersTbl.valid && postsTbl.valid && Schema.valid [membersTbl, postsTbl]) ]

private def ddlTests : List (String × Bool) :=
  let pgDdl := Ddl.postgresSchemaDdl [membersTbl, postsTbl] [("lanes_ids", 1024)]
  let sqDdl := Ddl.sqliteSchemaDdl [membersTbl, postsTbl]
  let fwPg := Lanes.Cli.Schema.renderBuiltinDdl .postgres .all
  let fwSq := Lanes.Cli.Schema.renderBuiltinDdl .sqlite .all
  [ ("ddl: postgres schema DDL includes COLLATE \"C\", NOT NULL, indexes, sequences, and lanes_announced when live",
      pgDdl.contains "CREATE TABLE \"members\""
        && pgDdl.contains "\"handle\" text COLLATE \"C\" NOT NULL"
        && pgDdl.contains "CREATE UNIQUE INDEX \"members_by_handle\" ON \"members\" (\"handle\")"
        && pgDdl.contains "CREATE SEQUENCE \"lanes_ids\" AS bigint INCREMENT BY 1024 MINVALUE 1 NO CYCLE"
        && pgDdl.contains "CREATE TABLE IF NOT EXISTS lanes_announced"),
    ("ddl: sqlite schema DDL includes STRICT WITHOUT ROWID, COLLATE BINARY, bool CHECK, and indexes",
      sqDdl.contains "CREATE TABLE \"members\""
        && sqDdl.contains "\"handle\" TEXT COLLATE BINARY NOT NULL"
        && sqDdl.contains "\"active\" INT NOT NULL CHECK (\"active\" IN (0, 1))"
        && sqDdl.contains ") STRICT, WITHOUT ROWID;"
        && sqDdl.contains "CREATE INDEX \"posts_by_author\" ON \"posts\" (\"author_id\")"),
    ("ddl: the built-in DDL is of the tables the framework reads and writes",
      Lanes.Cli.Schema.builtinTables .all ==
          [(Auth.Rows.Failures.table {}).table, (Auth.Rows.Sessions.table {}).table,
           Jobs.JobRow.table "jobs", IdempotencyKeys.Entry.table "once_keys"]
        && (Lanes.Cli.Schema.renderBuiltinDdl .postgres .once).contains "\"request_hash\""
        && fwPg.contains "\"login_attempts\""
        && fwPg.contains "\"sessions\""
        && fwPg.contains "\"jobs\""
        && fwPg.contains "\"once_keys\""
        && fwPg.contains "lanes_announced"
        && fwSq.contains "\"login_attempts\""
        && fwSq.contains "\"jobs\""
        && fwSq.contains "\"request_hash\"") ]

private def migrationOpTests : List (String × Bool) :=
  let v1Tbl : Table :=
    { name := "notes", key := 1,
      columns := [{ name := "id", ty := .int }, { name := "body", ty := .text }] }
  let ops : List MigrationOp :=
    [ .createTable v1Tbl,
      .addColumn "notes" { name := "stars", ty := .int } (.int 0),
      .addIndex "notes" { name := "by_stars", columns := [2] } (concurrently := true),
      .transformRows "notes" (fun r => r) "UPDATE \"notes\" SET \"stars\" = 1;" "UPDATE \"notes\" SET \"stars\" = 1;",
      .renameTable "notes" "articles",
      .dropIndex "articles" "by_stars" (concurrently := true),
      .dropColumn "articles" "stars",
      .dropTable "articles" ]
  let pgCompiled := MigrationOp.compilePostgres ops
  let sqCompiled := MigrationOp.compileSqlite ops
  let pgText := pgCompiled.text
  -- Check Lean Sql.State semantics across createTable, addColumn, dropColumn, renameTable, dropTable
  let seedDb : Sql.State := { tables := [("notes", [[.int 1, .text "hi"]])] }
  let mAddDrop := Db.Migration.ofOps "0002_evolve.sql"
    [ .addColumn "notes" { name := "stars", ty := .int } (.int 5),
      .transformRows "notes" (fun r => match r with | [id, body, .int s] => [id, body, .int (s + 1)] | other => other) "" "",
      .renameTable "notes" "articles",
      .dropColumn "articles" "body" ] [v1Tbl]
  let afterEvolve := mAddDrop.apply seedDb
  let mDrop := Db.Migration.ofOps "0003_drop.sql" [.dropTable "articles"] (mAddDrop.schema [v1Tbl])
  let afterDrop := mDrop.apply afterEvolve
  let heldAfter := Memory.Held.migrate [mAddDrop]
    { state := { db := seedDb, next := 0 }, tables := [v1Tbl] }
  let heldDropped := Memory.Held.migrate [mDrop] heldAfter
  [ ("migration op: compiles Postgres SQL with CONCURRENTLY and -- lanes: no-transaction directive",
      pgCompiled.noTransaction
        && MigrationText.noTransaction pgText
        && pgText.contains "CREATE TABLE \"notes\""
        && pgText.contains "ALTER TABLE \"notes\" ADD COLUMN \"stars\" bigint NOT NULL DEFAULT 0;"
        && pgText.contains "CREATE INDEX CONCURRENTLY \"notes_by_stars\" ON \"notes\" (\"stars\");"
        && pgText.contains "ALTER TABLE \"notes\" RENAME TO \"articles\";"
        && pgText.contains "DROP INDEX CONCURRENTLY \"articles_by_stars\";"
        && pgText.contains "ALTER TABLE \"articles\" DROP COLUMN \"stars\";"
        && pgText.contains "DROP TABLE \"articles\";"),
    ("migration op: compiles SQLite SQL without CONCURRENTLY and with STRICT",
      !sqCompiled.noTransaction
        && sqCompiled.text.contains "STRICT, WITHOUT ROWID;"
        && sqCompiled.text.contains "ALTER TABLE \"notes\" ADD COLUMN \"stars\" INTEGER NOT NULL DEFAULT 0;"
        && sqCompiled.text.contains "CREATE INDEX \"notes_by_stars\" ON \"notes\" (\"stars\");"
        && !sqCompiled.text.contains "CONCURRENTLY"
        && sqCompiled.text.contains "ALTER TABLE \"notes\" RENAME TO \"articles\";"
        && sqCompiled.text.contains "DROP INDEX \"articles_by_stars\";"
        && sqCompiled.text.contains "ALTER TABLE \"articles\" DROP COLUMN \"stars\";"
        && sqCompiled.text.contains "DROP TABLE \"articles\";"),
    ("migration op: Migration.ofOps applies addColumn, transformRows, renameTable, dropColumn, and dropTable to Lean Sql.State and Memory.Held",
      !afterEvolve.holds "notes"
        && afterEvolve.holds "articles"
        && afterEvolve.rows "articles" == [[.int 1, .int 6]]
        && !afterDrop.holds "articles"
        && heldAfter.tables.map (·.name) == ["articles"]
        && heldDropped.tables == []) ]

private def strictIndexAndRollingTests : List (String × Bool) :=
  let t : Table :=
    { name := "items", key := 1,
      columns := [{ name := "id", ty := .int }, { name := "owner", ty := .int }, { name := "tag", ty := .text }],
      indexes := [{ name := "by_owner", columns := [1], unique := false },
                  { name := "by_tag", columns := [2], unique := true }] }
  let goodIdxRows :=
    [ [some "items", some "items_by_owner", some "false", some "owner", some "true"],
      [some "items", some "items_by_tag", some "true", some "tag", some "true"] ]
  let uniqForNonUniq :=
    [ [some "items", some "items_by_owner", some "true", some "owner", some "true"],
      [some "items", some "items_by_tag", some "true", some "tag", some "true"] ]
  let extraPartialUniq :=
    goodIdxRows ++ [[some "items", some "items_partial_u", some "true", some "owner", some "false"]]
  let extraExprUniq :=
    goodIdxRows ++ [[some "items", some "items_expr_u", some "true", some "", some "false"]]
  let baseCols := (Sql.expectedColumns [t]).map (· ++ [none])
  let baseKeys := Sql.expectedKeys [t]
  let withExtraNullable := baseCols ++ [[some "items", some "bio", some "text", some "YES", some "C", some "UTF8", none]]
  let withExtraDefault := baseCols ++ [[some "items", some "rank", some "bigint", some "NO", none, none, some "0"]]
  let withExtraNotNullNoDef := baseCols ++ [[some "items", some "broken", some "bigint", some "NO", none, none, none]]
  let withTypeMismatch :=
    [ [some "items", some "id", some "bigint", some "NO", none, none, none],
      [some "items", some "owner", some "text", some "NO", some "C", some "UTF8", none],
      [some "items", some "tag", some "text", some "NO", some "C", some "UTF8", none] ]
  let withMissingCol := baseCols.take 2
  -- SQLite parity checks for strict indexesDiff and allowExtraColumns
  let sqGoodIdx : List Lanes.Sqlite.Store.HeldIndex :=
    [ { table := "items", name := "items_by_owner", unique := false, columns := ["owner"] },
      { table := "items", name := "items_by_tag", unique := true, columns := ["tag"] } ]
  let sqUniqForNonUniq : List Lanes.Sqlite.Store.HeldIndex :=
    [ { table := "items", name := "items_by_owner", unique := true, columns := ["owner"] },
      { table := "items", name := "items_by_tag", unique := true, columns := ["tag"] } ]
  let sqExtraExprUniq :=
    sqGoodIdx ++ [{ table := "items", name := "items_expr_u", unique := true, columns := [], isExpression := true }]
  let sqBaseHeld : List Lanes.Sqlite.Store.Held :=
    [ { table := "items", column := "id", type := "INTEGER", nullable := false, key := 1 },
      { table := "items", column := "owner", type := "INTEGER", nullable := false, key := 0 },
      { table := "items", column := "tag", type := "TEXT", nullable := false, key := 0 } ]
  let sqExtraNull := sqBaseHeld ++ [{ table := "items", column := "bio", type := "TEXT", nullable := true, key := 0 }]
  let sqExtraDef := sqBaseHeld ++ [{ table := "items", column := "rank", type := "INTEGER", nullable := false, key := 0, hasDefault := true }]
  let sqExtraReq := sqBaseHeld ++ [{ table := "items", column := "broken", type := "INTEGER", nullable := false, key := 0, hasDefault := false }]
  let sqTypeBad :=
    [ { table := "items", column := "id", type := "INTEGER", nullable := false, key := 1 },
      { table := "items", column := "owner", type := "TEXT", nullable := false, key := 0 },
      { table := "items", column := "tag", type := "TEXT", nullable := false, key := 0 } ]
  [ ("postgres strict indexesDiff: rejects UNIQUE standing in for non-unique, partial unique, and expression unique indexes",
      Sql.indexesDiff [t] goodIdxRows == []
        && !(Sql.indexesDiff [t] uniqForNonUniq).isEmpty
        && (Sql.indexesDiff [t] uniqForNonUniq).any (·.contains "index missing: items, by_owner")
        && (Sql.indexesDiff [t] uniqForNonUniq).any (·.contains "unique index not declared")
        && (Sql.indexesDiff [t] extraPartialUniq).any (·.contains "partial or expression")
        && (Sql.indexesDiff [t] extraExprUniq).any (·.contains "partial or expression")),
    ("sqlite strict indexesDiff: rejects UNIQUE standing in for non-unique and undeclared expression unique indexes",
      Lanes.Sqlite.Store.indexesDiff [t] sqGoodIdx == []
        && !(Lanes.Sqlite.Store.indexesDiff [t] sqUniqForNonUniq).isEmpty
        && (Lanes.Sqlite.Store.indexesDiff [t] sqUniqForNonUniq).any (·.contains "unique index not declared")
        && (Lanes.Sqlite.Store.indexesDiff [t] sqExtraExprUniq).any (·.contains "(expression)")),
    ("postgres allowExtraColumns: strict by default, opt-in accepts nullable/defaulted extras and still refuses NOT NULL without default, type mismatch, and missing column",
      !(Sql.tablesDiff [t] withExtraNullable baseKeys (some goodIdxRows) false).isEmpty
        && (Sql.tablesDiff [t] withExtraNullable baseKeys (some goodIdxRows) true).isEmpty
        && (Sql.tablesDiff [t] withExtraDefault baseKeys (some goodIdxRows) true).isEmpty
        && !(Sql.tablesDiff [t] withExtraNotNullNoDef baseKeys (some goodIdxRows) true).isEmpty
        && !(Sql.tablesDiff [t] withTypeMismatch baseKeys (some goodIdxRows) true).isEmpty
        && !(Sql.tablesDiff [t] withMissingCol baseKeys (some goodIdxRows) true).isEmpty),
    ("sqlite allowExtraColumns: strict by default, opt-in accepts nullable/defaulted extras and still refuses NOT NULL without default or type mismatch",
      !(Lanes.Sqlite.Store.tablesDiff [t] sqExtraNull false).isEmpty
        && (Lanes.Sqlite.Store.tablesDiff [t] sqExtraNull true).isEmpty
        && (Lanes.Sqlite.Store.tablesDiff [t] sqExtraDef true).isEmpty
        && !(Lanes.Sqlite.Store.tablesDiff [t] sqExtraReq true).isEmpty
        && !(Lanes.Sqlite.Store.tablesDiff [t] sqTypeBad true).isEmpty),
    ("postgres persistenceDiff & tablesDiff: catches logged table created as UNLOGGED and unlogged table created as logged while accepting matching persistence",
      let tUnlogged : Table := { t with unlogged := true }
      let persLogged := [[some "items", some "p"], [some "other_app", some "u"]]
      let persUnlogged := [[some "items", some "u"], [some "other_app", some "p"]]
      (Sql.tablesDiff [t] baseCols baseKeys (some goodIdxRows) false (some persLogged)).isEmpty
        && (Sql.tablesDiff [tUnlogged] baseCols baseKeys (some goodIdxRows) false (some persUnlogged)).isEmpty
        && (Sql.tablesDiff [t] baseCols baseKeys (some goodIdxRows) false (some persUnlogged)).any
          (·.contains "persistence of items: unlogged (u), declared logged (p)")
        && (Sql.tablesDiff [tUnlogged] baseCols baseKeys (some goodIdxRows) false (some persLogged)).any
          (·.contains "persistence of items: logged (p), declared unlogged (u)")) ]

private def nonTransactionalAndCliTests : List (String × Bool) :=
  let noTxMig : String × String :=
    ("0002_idx.sql", "-- lanes: no-transaction\nCREATE INDEX CONCURRENTLY idx_a ON lanes_mig_a (id);\n")
  let units := Sql.Plan.units true [] [one, noTxMig, two]
  let isParseOk (args : List String) (want : Lanes.Cli.Command) : Bool :=
    match Lanes.Cli.parseArgs args with
    | .ok got => got == want
    | .error _ => false
  let cliOk :=
    isParseOk ["schema", "ddl", "--dialect", "sqlite", "--builtin", "auth"]
      (.schema (.ddl .sqlite .auth false))
    && isParseOk ["schema", "diff", "a.sql", "b.sql"]
      (.schema (.diff "a.sql" "b.sql"))
    && isParseOk ["schema", "check", "migrations"]
      (.schema (.check "migrations"))
    && isParseOk ["schema", "initial", "Shop.Schema", "Shop.ShopDb.schema", "--ids"]
      (.schema (.initial "Shop.Schema" "Shop.ShopDb.schema" true))
    && (Lanes.Cli.parseArgs ["schema", "initial", "App\n#eval", "X.schema"]).toOption.isNone
    && (Lanes.Cli.parseArgs ["schema", "initial", "App", "X..schema"]).toOption.isNone
    && (Lanes.Cli.parseArgs ["schema", "initial", "App", "X.schema", "--write"]).toOption.isNone
  let diffSame := Lanes.Cli.Schema.diffTexts
    "-- comment\nCREATE TABLE a (id bigint);\n"
    "CREATE TABLE a (id bigint);\n"
  let diffChanged := Lanes.Cli.Schema.diffTexts
    "CREATE TABLE a (id bigint);\n"
    "-- lanes: no-transaction\nCREATE INDEX CONCURRENTLY i ON a (id);\n"
  let checkBadConc := Lanes.Cli.Schema.checkMigration "0002.sql" "CREATE INDEX CONCURRENTLY i ON a (id);\n"
  let checkGoodConc := Lanes.Cli.Schema.checkMigration "0002.sql"
    "-- lanes: no-transaction\nCREATE INDEX CONCURRENTLY i ON a (id);\n"
  [ ("migrations: Plan.units splits regular transactional migrations and -- lanes: no-transaction migrations in order",
      MigrationText.noTransaction noTxMig.2
        && !MigrationText.noTransaction one.2
        && match units with
          | [.transactional _, .nonTransactional "0002_idx.sql" _ _, .transactional _] => true
          | _ => false),
    ("cli schema: parses ddl/diff/check, diffs statements ignoring comments, and flags CONCURRENTLY without directive",
      cliOk
        && diffSame.isEmpty
        && !diffChanged.isEmpty
        && !checkBadConc.isEmpty
        && checkGoodConc.isEmpty
        && (Lanes.Cli.Schema.renderBuiltinDdl .postgres .all).contains "\"login_attempts\""
        && (Lanes.Cli.Schema.renderBuiltinDdl .sqlite .jobs).contains "\"jobs\"") ]

def tests : List (String × Bool) :=
  [ ("migrations: the core plan takes the store's hash, and refuses or runs as PostgreSQL's does",
      Db.Migration.plan String.toUpper [("0001_a.sql", some "X;")] [("0001_a.sql", "x;"), two]
          == .run [] [two]
        && Db.Migration.plan String.toUpper [("0001_a.sql", some "x;")] [("0001_a.sql", "x;")]
          == .refused [Db.Migration.editedMessage "0001_a.sql"]),
    ("migrations: the hash of a text is its SHA-256 in lowercase hex",
      Sha256.hexOf "" == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
    ("migrations: none recorded, every migration runs, in the order of their names",
      Sql.plan hashed [] [two, one] == .run true [] [one, two]),
    ("migrations: one recorded with the hash of its text does not run again",
      Sql.plan hashed [row one.1 (some (Sha256.hexOf one.2))] [two, one] == .run true [] [two]),
    ("migrations: one recorded without a hash gets the hash of its text, and does not run again",
      Sql.plan hashed [row one.1 none] [one, two] == .run true [(one.1, Sha256.hexOf one.2)] [two]),
    ("migrations: a table without the hash column gets it, and each row the hash of its text",
      Sql.plan ["name"] [[some one.1]] [one, two] == .run false [(one.1, Sha256.hexOf one.2)] [two]),
    ("migrations: one recorded with the hash of another text refuses the start, and nothing runs",
      Sql.plan hashed [row one.1 (some (Sha256.hexOf one.2))] [edited, two]
        == .refused [Db.Migration.editedMessage one.1]),
    ("migrations: the migrations refused are named in the order of their names",
      Sql.plan hashed [row two.1 (some "00"), row one.1 (some "00")] [two, one]
        == .refused [Db.Migration.editedMessage one.1, Db.Migration.editedMessage two.1]),
    ("migrations: a row without a name refuses the start",
      Sql.plan hashed [[none, some "00"]] [one] == .refused ["lanes_migrations holds a row without a name"]),
    ("migrations: one recorded that is not among the migrations is left as it is",
      Sql.plan hashed [row "0000_gone.sql" (some "00")] [one] == .run true [] [one]),
    ("migrations: the refusal names the migration and says a change is a new migration",
      Db.Migration.editedMessage one.1 == "migration 0001_a.sql is not the text that ran: a migration that \
        ran may not change, so make the change a new migration"),
    ("migrations: a run adds the hash column only when it is missing",
      (Sql.Plan.steps false [] []).map (·.2.1) == ["ALTER TABLE lanes_migrations ADD COLUMN sha256 text COLLATE \"C\""]
        && Sql.Plan.steps true [] [] == []),
    ("migrations: a run records each migration with its hash, after its statements",
      Sql.Plan.steps true [("0000_old.sql", "ab")] [one] ==
        [("0000_old.sql", "UPDATE lanes_migrations SET sha256 = $2 WHERE name = $1", [some "0000_old.sql", some "ab"]),
         ("0001_a.sql: CREATE TABLE lanes_mig_a (id bigint PRIMARY KEY);",
           "CREATE TABLE lanes_mig_a (id bigint PRIMARY KEY);", []),
         ("0001_a.sql", "INSERT INTO lanes_migrations (name, sha256) VALUES ($1, $2)",
           [some "0001_a.sql", some (Sha256.hexOf one.2)])]) ]
    ++ validationTests ++ ddlTests ++ migrationOpTests ++ strictIndexAndRollingTests
    ++ nonTransactionalAndCliTests

def recorded (db : Database) : Async (List (List (Option String))) := do
  return (← db.exec { sql := "SELECT name, sha256 FROM lanes_migrations ORDER BY name" }).getD []

def made (db : Database) (table : String) : Async Bool := do
  return (← db.exec { sql := "SELECT to_regclass($1)::text", params := [some table] }) == some [[some table]]

def lockTaken (cfg : Client.Config) : IO Bool := do
  let sql := s!"SELECT pg_try_advisory_lock({Postgres.migrationsLock}), pg_advisory_unlock_all()"
  return match ← LanesTests.PostgresLive.onOne cfg (Script.statement { sql }) with
    | .ok (.rows r) => r.rows.head?.bind (·.head?) == some (some "t")
    | _ => false

/-- `cfg` whose sessions start in the schema `lanes_mig`. -/
def inMig (cfg : Client.Config) : Client.Config :=
  { cfg with conn := { cfg.conn with parameters := cfg.conn.parameters ++ [("options", "-c search_path=lanes_mig")] } }

/-- A database of one connection on `cfg`, in `lanes_mig`. -/
def openMig (cfg : Client.Config) : IO Database := do
  Database.open { pool := ← Pool.new (inMig cfg) { max := 1 }, attempts_max := 1 }

def notOwnerStarts (cfg : Client.Config) : IO (List String) := do
  let db ← openMig cfg
  let errors ← (db.problems (Postgres.migrateOnce [one, two])).block
  db.close.block
  return errors

namespace DayOne

lanes_data structure Item where
  id : Int64
  name : String
  deriving DecidableEq, Repr
  table items "lanes_day_items" key id

lanes_data schema ItemDb where
  items

def initialTable : Table :=
  { name := "lanes_day_items", key := 1
    columns := [{ name := "id", ty := .int }, { name := "name", ty := .text }] }

def m1 : Migration :=
  Migration.ofOps "0001_initial" [.createSequence, .createTable initialTable]

end DayOne

namespace DayTwo

lanes_data structure Item where
  id : Int64
  name : String
  note : String
  deriving DecidableEq, Repr
  table items "lanes_day_items" key id

lanes_data schema ItemDb where
  items

def m2 : Migration :=
  Migration.ofOps "0002_add_note"
    [.addColumn "lanes_day_items" { name := "note", ty := .text } (.text "default")]

end DayTwo

def live : IO (List (String × Bool)) := do
  let some base ← LanesTests.PostgresLive.server
    | return ← Lanes.Testing.skip "postgres migrations" .postgres
  let cfg := base
  let db ← openMig cfg
  let run := fun (sql : String) => discard <| (db.exec { sql }).block
  for sql in ["DROP SCHEMA IF EXISTS lanes_mig CASCADE", "CREATE SCHEMA lanes_mig",
      "CREATE TABLE lanes_migrations (name text COLLATE \"C\" NOT NULL PRIMARY KEY)",
      "CREATE TABLE lanes_mig_a (id bigint PRIMARY KEY)",
      "INSERT INTO lanes_migrations (name) VALUES ('0001_a.sql')"] do
    run sql
  let migrateOnce := fun files => (db.problems (Postgres.migrateOnce files)).block
  let first ← migrateOnce [one, two]
  let afterFirst ← (recorded db).block
  let refused ← migrateOnce [edited, two, ("0003_c.sql", "CREATE TABLE lanes_mig_c (id bigint);\n")]
  let lockFree ← lockTaken cfg
  let again ← migrateOnce [edited]
  let madeC ← (made db "lanes_mig_c").block
  let same ← migrateOnce [one, two]
  let afterSame ← (recorded db).block
  let concurrentIdx : String × String :=
    ("0003_conc_idx.sql",
     "-- lanes: no-transaction\nCREATE INDEX CONCURRENTLY lanes_mig_b_id_idx ON lanes_mig_b (id);\n")
  let concRes ← migrateOnce [one, two, concurrentIdx]
  let concLockFree ← lockTaken cfg
  run "CREATE TABLE lanes_pers_logged (id bigint NOT NULL PRIMARY KEY)"
  run "CREATE UNLOGGED TABLE lanes_pers_unlogged (id bigint NOT NULL PRIMARY KEY)"
  let tLogged : Table := { name := "lanes_pers_logged", key := 1, columns := [{ name := "id", ty := .int }] }
  let tUnlogged : Table := { name := "lanes_pers_unlogged", key := 1, columns := [{ name := "id", ty := .int }], unlogged := true }
  let persGood ← (db.problems (Postgres.checkTables [tLogged, tUnlogged])).block
  let persBad1 ← (db.problems (Postgres.checkTables [{ tLogged with unlogged := true }])).block
  let persBad2 ← (db.problems (Postgres.checkTables [{ tUnlogged with unlogged := false }])).block
  for sql in ["GRANT USAGE, CREATE ON SCHEMA lanes_mig TO lanes_clear",
      "GRANT SELECT, INSERT, UPDATE ON lanes_migrations TO lanes_clear"] do
    run sql
  let notOwner ← notOwnerStarts (LanesTests.PostgresLive.config base "lanes_clear" (some "clear-pw")
    (allowCleartext := true) (legacy := true))
  run "DROP SCHEMA lanes_mig CASCADE"
  run "CREATE SCHEMA lanes_mig"
  db.close.block
  let dayOneDb ← Database.open
    { pool := ← Pool.new (inMig cfg) { max := 1 }
      migrations := Migration.postgresFiles [DayOne.m1]
      source := some ⟨{}⟩ }
  let dayOnePrep ← (dayOneDb.prepareSchema DayOne.ItemDb.schema).block
  let dayOneIns ← ((dayOneDb.store DayOne.ItemDb String).txn "ins" (← Moment.read)
    (DayOne.ItemDb.itemsRef.insert { id := 1, name := "alpha" })).block
  dayOneDb.close.block
  let dayTwoDb ← Database.open
    { pool := ← Pool.new (inMig cfg) { max := 1 }
      migrations := Migration.postgresFiles [DayOne.m1, DayTwo.m2]
      source := some ⟨{}⟩ }
  let dayTwoPrep ← (dayTwoDb.prepareSchema DayTwo.ItemDb.schema).block
  let dayTwoGot ← ((dayTwoDb.store DayTwo.ItemDb String).query "get" (← Moment.read)
    (DayTwo.ItemDb.itemsRef.get 1)).block
  discard <| (dayTwoDb.exec { sql := "DROP SCHEMA lanes_mig CASCADE" }).block
  dayTwoDb.close.block
  let hashed := [[some one.1, some (Sha256.hexOf one.2)], [some two.1, some (Sha256.hexOf two.2)]]
  return [
    ("postgres migrations: a table from before the hash column gets its hashes at the first start, \
      and the new migration runs", first.isEmpty && afterFirst == hashed),
    ("postgres migrations: an edited migration refuses the start, naming it",
      refused == [Db.Migration.editedMessage one.1]),
    ("postgres migrations: a refused start leaves no transaction open", lockFree),
    ("postgres migrations: it refuses every start after, alike", again == [Db.Migration.editedMessage one.1]),
    ("postgres migrations: a refused start runs no migration", !madeC),
    ("postgres migrations: -- lanes: no-transaction runs CREATE INDEX CONCURRENTLY and releases advisory lock",
      concRes.isEmpty && concLockFree),
    ("postgres migrations: checkTables verifies relpersistence for logged and UNLOGGED tables",
      persGood.isEmpty
        && persBad1.any (·.contains "persistence of lanes_pers_logged")
        && persBad2.any (·.contains "persistence of lanes_pers_unlogged")),
    ("postgres migrations: a role that does not own the table starts", notOwner.isEmpty),
    ("postgres migrations: the text that ran starts again, and nothing is recorded twice",
      same.isEmpty && afterSame == hashed),
    ("postgres migrations: Day-2 Migration.ofOps addColumn keeps 0001_initial hash unchanged and reads defaulted row (#990)",
      dayOnePrep.isEmpty && dayOneIns == .ok true && dayTwoPrep.isEmpty
        && dayTwoGot == .ok (some { id := 1, name := "alpha", note := "default" })) ]

end LanesTests.PostgresMigrations
