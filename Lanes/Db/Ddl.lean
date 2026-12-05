/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Basic

/-! Deterministic PostgreSQL and SQLite DDL generation directly from `Db.Schema`, including foreign keys and built-in framework tables. -/

@[expose] public section

namespace Lanes.Db.Ddl

/-- Quote a SQL identifier with double quotes, doubling any embedded double quotes. -/
def quote (name : String) : String :=
  "\"" ++ name.replace "\"" "\"\"" ++ "\""

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + (n - 10))

/-- Lowercase hex encoding of a byte array for SQL byte literals. -/
def hexBytes (b : ByteArray) : String :=
  String.ofList <| b.data.toList.flatMap fun byte =>
    let n := byte.toNat
    [hexDigit (n / 16), hexDigit (n % 16)]

/-- SQL `ON DELETE` action clause for a foreign key. -/
def onDeleteSql : OnDelete → String
  | .restrict => "RESTRICT"
  | .cascade => "CASCADE"
  | .setNull => "SET NULL"
  | .noAction => "NO ACTION"

def colName (t : Table) (n : Nat) : String :=
  quote ((t.columns[n]?.map (·.name)).getD "")

def keyCols (t : Table) : List Nat :=
  List.range t.key

def indexSqlName (tableName indexName : String) : String :=
  if tableName.isEmpty then indexName else tableName ++ "_" ++ indexName

/-- Render a foreign key table constraint (standard SQL shared by PostgreSQL and SQLite). -/
def foreignKeyClause (t : Table) (fk : ForeignKey) : String :=
  let prefix_ := match fk.name with
    | some n => s!"CONSTRAINT {quote n} "
    | none => ""
  let cols := ", ".intercalate (fk.columns.map (colName t))
  let refs := ", ".intercalate (fk.refColumns.map quote)
  s!"{prefix_}FOREIGN KEY ({cols}) REFERENCES {quote fk.refTable} ({refs}) ON DELETE {onDeleteSql fk.onDelete}"

/-- Render a list of SQL statements separated by `;\n`, or `""` when empty. -/
def renderStmts (stmts : List String) : String :=
  if stmts.isEmpty then "" else "\n".intercalate (stmts.map (· ++ ";")) ++ "\n"

/-! ## PostgreSQL DDL -/

def postgresTy : Ty → String
  | .int => "bigint"
  | .bytes => "bytea"
  | .text => "text COLLATE \"C\""
  | .bool => "boolean"

def postgresLiteral : Value → String
  | .null => "NULL"
  | .int i => toString i.toInt
  | .bytes b => s!"'\\x{hexBytes b}'::bytea"
  | .text s => "'" ++ s.replace "'" "''" ++ "'"
  | .bool b => if b then "TRUE" else "FALSE"

def postgresColumn (c : Column) : String :=
  s!"{quote c.name} {postgresTy c.ty}{if c.nullable then "" else " NOT NULL"}"

def postgresCreateTable (t : Table) (ifAbsent : Bool := false) : String :=
  let absent := if ifAbsent then "IF NOT EXISTS " else ""
  let cols := t.columns.map postgresColumn
  let key := s!"PRIMARY KEY ({", ".intercalate ((keyCols t).map (colName t))})"
  let fks := t.foreignKeys.map (foreignKeyClause t)
  s!"CREATE TABLE {absent}{quote t.name} ({", ".intercalate (cols ++ [key] ++ fks)})"

def postgresCreateIndex (t : Table) (i : Index) (ifAbsent : Bool := false)
    (concurrently : Bool := false) : String :=
  let uniq := if i.unique then "UNIQUE " else ""
  let conc := if concurrently then "CONCURRENTLY " else ""
  let absent := if ifAbsent then "IF NOT EXISTS " else ""
  let idxName := quote (indexSqlName t.name i.name)
  let cols := ", ".intercalate (i.columns.map (colName t))
  s!"CREATE {uniq}INDEX {conc}{absent}{idxName} ON {quote t.name} ({cols})"

def postgresTableStmts (t : Table) (ifAbsent : Bool := false) : List String :=
  postgresCreateTable t ifAbsent :: t.indexes.map (postgresCreateIndex t · ifAbsent)

def postgresSequence (name : String := "lanes_ids") (block : Nat := 1024) : String :=
  s!"CREATE SEQUENCE {quote name} AS bigint INCREMENT BY {block} MINVALUE 1 NO CYCLE"

/-- PostgreSQL DDL for `lanes_announced`, used by live queries (`Postgres.Live`). -/
def postgresAnnouncedTable : String :=
  "CREATE TABLE IF NOT EXISTS lanes_announced (xid xid8 NOT NULL PRIMARY KEY, changes text NOT NULL)"

/-- PostgreSQL DDL for `lanes_migrations`. -/
def postgresMigrationsTable : String :=
  "CREATE TABLE IF NOT EXISTS lanes_migrations (name text COLLATE \"C\" NOT NULL PRIMARY KEY, sha256 text COLLATE \"C\")"

def postgresSchemaStmts (schema : Schema) (sequences : List (String × Nat) := [])
    (includeAnnounced : Bool := false) (ifAbsent : Bool := false) : List String :=
  let tables := schema.flatMap (postgresTableStmts · ifAbsent)
  let seqs := sequences.map fun (name, block) => postgresSequence name block
  let ann := if includeAnnounced || schema.any (·.live) then [postgresAnnouncedTable] else []
  tables ++ seqs ++ ann

/-- Deterministic PostgreSQL DDL script for `schema`, optional sequences, and `lanes_announced`
when requested or when any table sets `live := true`. -/
def postgresSchemaDdl (schema : Schema) (sequences : List (String × Nat) := [])
    (includeAnnounced : Bool := false) (ifAbsent : Bool := false) : String :=
  renderStmts (postgresSchemaStmts schema sequences includeAnnounced ifAbsent)

/-! ## SQLite DDL -/

def sqliteTy : Ty → String
  | .int => "INTEGER"
  | .bytes => "BLOB"
  | .text => "TEXT COLLATE BINARY"
  | .bool => "INT"

def sqliteLiteral : Value → String
  | .null => "NULL"
  | .int i => toString i.toInt
  | .bytes b => s!"X'{hexBytes b}'"
  | .text s => "'" ++ s.replace "'" "''" ++ "'"
  | .bool b => if b then "1" else "0"

def sqliteColumn (c : Column) : String :=
  let check := if c.ty == .bool then s!" CHECK ({quote c.name} IN (0, 1))" else ""
  s!"{quote c.name} {sqliteTy c.ty}{if c.nullable then "" else " NOT NULL"}{check}"

def sqliteCreateTable (t : Table) (ifAbsent : Bool := false) : String :=
  let absent := if ifAbsent then "IF NOT EXISTS " else ""
  let cols := t.columns.map sqliteColumn
  let key := s!"PRIMARY KEY ({", ".intercalate ((keyCols t).map (colName t))})"
  let fks := t.foreignKeys.map (foreignKeyClause t)
  s!"CREATE TABLE {absent}{quote t.name} ({", ".intercalate (cols ++ [key] ++ fks)}) STRICT, WITHOUT ROWID"

def sqliteCreateIndex (t : Table) (i : Index) (ifAbsent : Bool := false) : String :=
  let uniq := if i.unique then "UNIQUE " else ""
  let absent := if ifAbsent then "IF NOT EXISTS " else ""
  let idxName := quote (indexSqlName t.name i.name)
  let cols := ", ".intercalate (i.columns.map (colName t))
  s!"CREATE {uniq}INDEX {absent}{idxName} ON {quote t.name} ({cols})"

def sqliteTableStmts (t : Table) (ifAbsent : Bool := false) : List String :=
  sqliteCreateTable t ifAbsent :: t.indexes.map (sqliteCreateIndex t · ifAbsent)

/-- SQLite DDL for `lanes_migrations`. -/
def sqliteMigrationsTable : String :=
  "CREATE TABLE IF NOT EXISTS lanes_migrations (name TEXT COLLATE BINARY NOT NULL PRIMARY KEY, sha256 TEXT) STRICT"

def sqliteSchemaStmts (schema : Schema) (ifAbsent : Bool := false) : List String :=
  schema.flatMap (sqliteTableStmts · ifAbsent)

/-- Deterministic SQLite `STRICT, WITHOUT ROWID` DDL script for `schema`. -/
def sqliteSchemaDdl (schema : Schema) (ifAbsent : Bool := false) : String :=
  renderStmts (sqliteSchemaStmts schema ifAbsent)

/-! ## Built-in framework tables -/

namespace Builtin

/-- Built-in login attempts table matching `Auth.Rows.Failures.table`. -/
def loginAttempts (name : String := "login_attempts") : Table :=
  { name, key := 1,
    columns := [{ name := "account", ty := .text }, { name := "failures", ty := .int },
                { name := "locked", ty := .bool }, { name := "locked_at_s", ty := .int }] }

/-- Built-in sessions table matching `Auth.Rows.Sessions.table`. -/
def sessions (name : String := "sessions") : Table :=
  { name, key := 1,
    columns := [{ name := "id", ty := .int }, { name := "account", ty := .text },
                { name := "started_s", ty := .int }, { name := "used_s", ty := .int }],
    indexes := [{ name := "by_user", columns := [1] }] }

/-- Built-in durable jobs queue table matching `Jobs.Queue.table`. -/
def jobs (name : String := "jobs") : Table :=
  { name, key := 1,
    columns := [{ name := "id", ty := .int }, { name := "key", ty := .text },
                { name := "work", ty := .text }, { name := "due_ms", ty := .int },
                { name := "status", ty := .int }, { name := "attempts", ty := .int },
                { name := "lease", ty := .int }, { name := "every_ms", ty := .int },
                { name := "note", ty := .text }, { name := "created_at_ms", ty := .int },
                { name := "runs", ty := .int }],
    indexes := [{ name := "by_key", columns := [1], unique := true },
                { name := "by_due", columns := [4, 3, 0] }] }

/-- Built-in idempotency keys table matching `Once.Keys.table`. -/
def onceKeys (name : String := "once_keys") : Table :=
  { name, key := 1,
    columns := [{ name := "key", ty := .text }, { name := "answer", ty := .text },
                { name := "created_at_ms", ty := .int }],
    indexes := [{ name := "by_created", columns := [2] }] }

/-- Built-in SQLite sequence table matching `Sqlite.Store.idsTable`. -/
def sqliteIds : Table :=
  { name := "lanes_ids", key := 1,
    columns := [{ name := "id", ty := .int }, { name := "next", ty := .int }] }

/-- Selection of built-in framework tables to include alongside an application schema. -/
structure Framework where
  loginAttempts : Option String := none
  sessions : Option String := none
  jobs : List String := []
  onceKeys : List String := []
  announced : Bool := false
  sequences : List (String × Nat) := []
  deriving DecidableEq, Repr

def Framework.tables (f : Framework) : Schema :=
  f.loginAttempts.toList.map (fun n => Builtin.loginAttempts n)
    ++ f.sessions.toList.map (fun n => Builtin.sessions n)
    ++ f.jobs.map (fun n => Builtin.jobs n)
    ++ f.onceKeys.map (fun n => Builtin.onceKeys n)

def Framework.postgresDdl (f : Framework) (app : Schema := []) (ifAbsent : Bool := false) : String :=
  postgresSchemaDdl (app ++ f.tables) f.sequences f.announced ifAbsent

def Framework.sqliteDdl (f : Framework) (app : Schema := []) (ifAbsent : Bool := false) : String :=
  sqliteSchemaDdl (app ++ f.tables) ifAbsent

end Builtin

/-! ## Structural properties -/

theorem postgresTableStmts_length (t : Table) (ifAbsent : Bool := false) :
    (postgresTableStmts t ifAbsent).length = 1 + t.indexes.length := by
  simp [postgresTableStmts, Nat.add_comm]

theorem sqliteTableStmts_length (t : Table) (ifAbsent : Bool := false) :
    (sqliteTableStmts t ifAbsent).length = 1 + t.indexes.length := by
  simp [sqliteTableStmts, Nat.add_comm]

theorem postgresCreateTable_mem_tableStmts (t : Table) (ifAbsent : Bool := false) :
    postgresCreateTable t ifAbsent ∈ postgresTableStmts t ifAbsent := by
  simp [postgresTableStmts]

theorem sqliteCreateTable_mem_tableStmts (t : Table) (ifAbsent : Bool := false) :
    sqliteCreateTable t ifAbsent ∈ sqliteTableStmts t ifAbsent := by
  simp [sqliteTableStmts]

theorem postgresCreateIndex_mem_tableStmts (t : Table) {i : Index} (h : i ∈ t.indexes)
    (ifAbsent : Bool := false) :
    postgresCreateIndex t i ifAbsent ∈ postgresTableStmts t ifAbsent := by
  simp [postgresTableStmts, List.mem_map]
  exact .inr ⟨i, h, rfl⟩

theorem sqliteCreateIndex_mem_tableStmts (t : Table) {i : Index} (h : i ∈ t.indexes)
    (ifAbsent : Bool := false) :
    sqliteCreateIndex t i ifAbsent ∈ sqliteTableStmts t ifAbsent := by
  simp [sqliteTableStmts, List.mem_map]
  exact .inr ⟨i, h, rfl⟩

theorem postgresCreateTable_mem_schemaStmts {schema : Schema} {t : Table} (ht : t ∈ schema)
    (sequences : List (String × Nat) := []) (includeAnnounced : Bool := false)
    (ifAbsent : Bool := false) :
    postgresCreateTable t ifAbsent ∈ postgresSchemaStmts schema sequences includeAnnounced ifAbsent := by
  simp only [postgresSchemaStmts, List.mem_append, List.mem_flatMap]
  exact .inl (.inl ⟨t, ht, postgresCreateTable_mem_tableStmts t ifAbsent⟩)

theorem postgresCreateIndex_mem_schemaStmts {schema : Schema} {t : Table} {i : Index}
    (ht : t ∈ schema) (hi : i ∈ t.indexes)
    (sequences : List (String × Nat) := []) (includeAnnounced : Bool := false)
    (ifAbsent : Bool := false) :
    postgresCreateIndex t i ifAbsent ∈ postgresSchemaStmts schema sequences includeAnnounced ifAbsent := by
  simp only [postgresSchemaStmts, List.mem_append, List.mem_flatMap]
  exact .inl (.inl ⟨t, ht, postgresCreateIndex_mem_tableStmts t hi ifAbsent⟩)

theorem sqliteCreateTable_mem_schemaStmts {schema : Schema} {t : Table} (ht : t ∈ schema)
    (ifAbsent : Bool := false) :
    sqliteCreateTable t ifAbsent ∈ sqliteSchemaStmts schema ifAbsent := by
  simp only [sqliteSchemaStmts, List.mem_flatMap]
  exact ⟨t, ht, sqliteCreateTable_mem_tableStmts t ifAbsent⟩

theorem sqliteCreateIndex_mem_schemaStmts {schema : Schema} {t : Table} {i : Index}
    (ht : t ∈ schema) (hi : i ∈ t.indexes) (ifAbsent : Bool := false) :
    sqliteCreateIndex t i ifAbsent ∈ sqliteSchemaStmts schema ifAbsent := by
  simp only [sqliteSchemaStmts, List.mem_flatMap]
  exact ⟨t, ht, sqliteCreateIndex_mem_tableStmts t hi ifAbsent⟩

theorem renderStmts_ne_empty {stmts : List String} (h : stmts ≠ []) :
    renderStmts stmts ≠ "" := by
  cases stmts with
  | nil => exact absurd rfl h
  | cons s ss =>
    intro hempty
    have h1 := congrArg String.utf8ByteSize hempty
    simp [renderStmts] at h1

theorem postgresSchemaDdl_nonempty {schema : Schema} (h : schema ≠ [])
    (sequences : List (String × Nat) := []) (includeAnnounced : Bool := false)
    (ifAbsent : Bool := false) :
    postgresSchemaDdl schema sequences includeAnnounced ifAbsent ≠ "" := by
  apply renderStmts_ne_empty
  cases schema with
  | nil => exact absurd rfl h
  | cons t ts => simp [postgresSchemaStmts, postgresTableStmts]

theorem sqliteSchemaDdl_nonempty {schema : Schema} (h : schema ≠ [])
    (ifAbsent : Bool := false) :
    sqliteSchemaDdl schema ifAbsent ≠ "" := by
  apply renderStmts_ne_empty
  cases schema with
  | nil => exact absurd rfl h
  | cons t ts => simp [sqliteSchemaStmts, sqliteTableStmts]

end Lanes.Db.Ddl
