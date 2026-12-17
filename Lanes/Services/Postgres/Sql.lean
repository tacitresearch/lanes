/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.Conn
public import Lanes.Lib.Crypto.Hmac
public import Lanes.Lib.Crypto.Native
public import Lanes.Db.Migration
public import Lanes.Db.Query
public import Lanes.Lib.Encoding.Digits
public import Lanes.Db.Retry
public import Lanes.Db.MigrationText

/-!
# The typed store in SQL

The query subset of `Lanes/Db/Query.lean` (`Op` and v0.1 `Sql.Op`) as PostgreSQL statements with
parameters, and what their replies mean, pure, so that the driver (`Lanes/Services/Postgres/IO/Core.lean`)
decides nothing.

- **Tables.** `create` gives a table's `CREATE TABLE` and `CREATE INDEX` statements: `bigint`,
  `bytea`, `text COLLATE "C"` (so that text compares byte by byte, as `Value.compare` does, in
  a database encoded in UTF-8, which the catalog's comparison with the schema requires) and
  `boolean`, `NOT NULL` unless the column is nullable, the primary key, and each index.
- **Values.** Parameters and results are in text: integers in decimal, bytes as `\x` and
  lowercase hex, booleans as `t` and `f`. A value reads back from its parameter
  (`decode_param`), so the format the driver sends is the one it reads.
- **Writes never fail.** An insert first reads, in the same statement, that its key is free. An
  insert, an update and an upsert first read that no row of another key has its values in a
  unique index. Each answers a row when it wrote, so that its answer is whether it did.
- **An update that keeps a unique index's values does not read that index.** Its row has the
  values already, so no other row has them; the statement compares the row's own values first,
  and PostgreSQL then leaves the index's page unread and unlocked.
- **A write's answer is read under a predicate lock.** Those reads are plain reads of the
  statement's snapshot, which `SERIALIZABLE` tracks, so a transaction may branch on the answer.
  An insert is not `ON CONFLICT DO NOTHING`: a PostgreSQL without the fix "Fix missing SIREAD
  lock on the row found by ON CONFLICT" takes no predicate lock on the row that clause finds.
  An upsert's `DO UPDATE` has no `WHERE`, so it writes every row it finds.
- **Texts.** An operation's values (including a scan's limit) are parameters, so its text is the
  same at every use, and `statement` asks the connection to keep it parsed (`Statement.prepare`).
- **Conflicts.** A row that a transaction the statement could not see wrote first is a
  serialization failure or a unique violation, and the driver retries both.
- **Queries.** `isolationOf` says how an attempt begins: read only for a `QueryM`
  (`Lanes/Db/DbM.lean`, `Lanes/Services/Postgres/CoreState.lean`).
- **Replies.** `classify` says what a reply means for an attempt, an error by its SQLSTATE:
  - rows;
  - a conflict (`retryable`), which is rolled back and tried again;
  - dropped, which is tried again on another connection: the connection was lost or not open,
    or the server could not serve the statement now (`unavailable`);
  - another error, which is rolled back and ends the call. A statement the connection does not
    send because it passes `message_max`, and a reply past `rows_max` or `replyBytes_max`, are
    the error `54000`, PostgreSQL's `program_limit_exceeded`.

  `reply` says how the attempt goes on after an operation's statement: with the operation's
  answer, or to its end.
- **`COMMIT`.** `committed` says how an attempt ended by the reply to its `COMMIT`. Once
  `COMMIT` is sent the attempt is tried again only for a conflict (`committed_retried`): a
  server that answers it could not serve now may have committed, so the attempt is unknown.
- **How an attempt begins.** `start` says what is sent first: nothing for a transaction with no
  operation, which ends as it runs on any database (`start_committed`, `start_aborted`), else
  `BEGIN` with the first operation's statement (`Request.beginThen`), whose reply `reply` reads
  as that statement's.
-/

@[expose] public section

namespace Lanes.Postgres.Sql

open Lanes.Db
open Lanes.Db.Sql

def quote (name : String) : String := "\"" ++ name.replace "\"" "\"\"" ++ "\""

def tySql : Ty → String
  | .int => "bigint"
  | .bytes => "bytea"
  | .text => "text COLLATE \"C\""
  | .bool => "boolean"

private def tyCast : Ty → String
  | .int => "bigint"
  | .bytes => "bytea"
  | .text => "text"
  | .bool => "boolean"

/-! ## Values -/

def param : Value → Option String
  | .null => none
  | .int i => some i.toInt.repr
  | .bytes b => some ("\\x" ++ Bytes.hex b)
  | .text s => some s
  | .bool b => some (if b then "t" else "f")

def decodeInt (s : String) : Option Int64 := do
  let n ← s.toInt?
  if h : Int64.minValue.toInt ≤ n ∧ n ≤ Int64.maxValue.toInt then some (Int64.ofIntLE n h.1 h.2)
  else none

private def decodeBytes (s : String) : Option ByteArray :=
  match s.toList with
  | '\\' :: 'x' :: rest => Bytes.unhex? (String.ofList rest)
  | _ => none

/-- A value of a column, from its text; `none` if it is not one. -/
@[no_expose] def decode (c : Db.Sql.Column) : Option String → Option Value
  | none => if c.nullable then some .null else none
  | some s =>
    match c.ty with
    | .int => (decodeInt s).map .int
    | .bytes => (decodeBytes s).map .bytes
    | .text => if s.toList.contains '\x00' then none else some (.text s)
    | .bool => if s == "t" then some (.bool true) else if s == "f" then some (.bool false) else none

def decodeRow (t : Table) (r : List (Option String)) : Option Row :=
  if r.length = t.columns.length then (t.columns.zip r).mapM fun (c, v) => decode c v else none

def decodeCols (t : Table) (cols : List Nat) (r : List (Option String)) : Option Row :=
  if r.length = cols.length then (cols.zip r).mapM fun (n, v) => t.columns[n]?.bind (decode · v)
  else none

/-! ## Statements -/

/-- A statement being written: its parameters so far. -/
abbrev Build := StateM (List (Option String))

private def arg (ty : Ty) (v : Value) : Build String := do
  modify (· ++ [param v])
  return s!"${(← get).length}::{tyCast ty}"

private def argNat (n : Nat) : Build String := do
  modify (· ++ [some (toString n)])
  return s!"${(← get).length}::bigint"

private def colName (t : Table) (n : Nat) : String := quote ((t.columns[n]?.map (·.name)).getD "")

private def colTy (t : Table) (n : Nat) : Ty := (t.columns[n]?.map (·.ty)).getD .int

private def columnList (t : Table) : String := ", ".intercalate (t.columns.map (quote ·.name))

/-- `"c" = $n AND …` for the columns `cols` and the values `vals`, prefixed by `pre`. -/
private def eqs (t : Table) (pre : String) (cols : List Nat) (vals : Row) : Build String := do
  let parts ← (cols.zip vals).mapM fun (n, v) => do
    return s!"{pre}{colName t n} = {← arg (colTy t n) v}"
  return " AND ".intercalate parts

private def keyCols (t : Table) : List Nat := List.range t.key

private def whereClause (parts : List String) : String :=
  if parts.isEmpty then "" else " WHERE " ++ " AND ".intercalate parts

/-- `NOT EXISTS` a row of another key with the values of `row` in the unique index `i` of `t`. -/
private def noClashIn (t : Table) (row : Row) (i : Index) : Build String := do
  let sameKey ← eqs t "o." (keyCols t) (t.keyOf row)
  return s!"NOT EXISTS (SELECT 1 FROM {quote t.name} AS o WHERE NOT ({sameKey}) AND ({← eqs t "o." i.columns (i.project row)}))"

/-- `NOT EXISTS` a row of another key with the values of `row` in a unique index of `t`; none if
`t` has no unique index. -/
private def noClash (t : Table) (row : Row) : Build (Option String) := do
  let unique := t.indexes.filter (·.unique)
  if unique.isEmpty then return none
  let sameKey ← eqs t "o." (keyCols t) (t.keyOf row)
  let clauses ← unique.mapM fun i => do return s!"({← eqs t "o." i.columns (i.project row)})"
  return some s!"NOT EXISTS (SELECT 1 FROM {quote t.name} AS o WHERE NOT ({sameKey}) AND ({" OR ".intercalate clauses}))"

/-- For each unique index of `t`: the row being updated has the values of `row` in it already,
or no row of another key has them. -/
private def keepsOrNoClash (t : Table) (row : Row) : Build (List String) :=
  (t.indexes.filter (·.unique)).mapM fun i => do
    return s!"(({← eqs t "" i.columns (i.project row)}) OR {← noClashIn t row i})"

private def selectSql (t : Table) (conds : List String) (suffix : String) : String :=
  s!"SELECT {columnList t} FROM {quote t.name}{whereClause conds}{suffix}"

@[no_expose] def values (t : Table) (row : Row) : Build (List String) :=
  (t.columns.zip row).mapM fun (c, v) => arg c.ty v

/-- A table's `CREATE TABLE`, then a `CREATE INDEX` for each of its indexes. -/
def create (t : Table) : List Statement :=
  (Db.Ddl.postgresTableStmts t).map fun sql => { sql }

/-! ## Migrations, checked against the schema -/

/-- The columns of the tables of the current schema, from the catalog, in order; for a text
column, its collation and the database's encoding, which together give its order; plus the
column's default expression for rolling-deploy compatibility checks (`allowExtraColumns`). -/
def columnsQuery : Statement :=
  { sql := "SELECT table_name::text, column_name::text, data_type::text, is_nullable::text, collation_name::text, CASE WHEN data_type = 'text' THEN current_setting('server_encoding') END, column_default::text FROM information_schema.columns WHERE table_schema = current_schema() ORDER BY table_name, ordinal_position" }

/-- The primary keys' columns, in order. -/
def keysQuery : Statement :=
  { sql := "SELECT tc.table_name::text, kcu.column_name::text FROM information_schema.table_constraints tc JOIN information_schema.key_column_usage kcu ON kcu.constraint_schema = tc.constraint_schema AND kcu.constraint_name = tc.constraint_name WHERE tc.constraint_type = 'PRIMARY KEY' AND tc.table_schema = current_schema() ORDER BY tc.table_name, kcu.ordinal_position" }

/-- The secondary and unique indexes of the current schema, with their key column names in order
(excluding `INCLUDE` non-key columns) and a 5th boolean flag indicating whether the index is plain
(neither partial nor an expression index). -/
def indexesQuery : Statement :=
  { sql := "SELECT t.relname::text, i.relname::text, ix.indisunique::text, COALESCE(string_agg(a.attname, ',' ORDER BY k.ord), '')::text, (ix.indpred IS NULL AND ix.indexprs IS NULL AND NOT (0 = ANY(ix.indkey::int2[])))::text FROM pg_index ix JOIN pg_class t ON t.oid = ix.indrelid JOIN pg_class i ON i.oid = ix.indexrelid JOIN pg_namespace n ON n.oid = t.relnamespace LEFT JOIN LATERAL unnest(ix.indkey) WITH ORDINALITY AS k(attnum, ord) ON k.ord <= ix.indnkeyatts AND k.attnum > 0 LEFT JOIN pg_attribute a ON a.attrelid = t.oid AND a.attnum = k.attnum WHERE n.nspname = current_schema() AND NOT ix.indisprimary AND ix.indisvalid GROUP BY t.relname, i.relname, ix.indisunique, (ix.indpred IS NULL), (ix.indexprs IS NULL), (0 = ANY(ix.indkey::int2[])) ORDER BY t.relname, i.relname" }

/-- Table persistence (`'p'` permanent/logged, `'u'` unlogged, `'t'` temporary) of ordinary tables
in the current schema. -/
def persistenceQuery : Statement :=
  { sql := "SELECT c.relname::text, c.relpersistence::text FROM pg_class c JOIN pg_namespace n ON n.oid = c.relnamespace WHERE n.nspname = current_schema() AND c.relkind = 'r' ORDER BY c.relname" }

private def catalogType : Ty → String
  | .int => "bigint"
  | .bytes => "bytea"
  | .text => "text"
  | .bool => "boolean"

/-- What `columnsQuery` answers for the schema, tables sorted by name. -/
@[no_expose] def expectedColumns (schema : Schema) : List (List (Option String)) :=
  ((schema.map (·.name)).mergeSort (fun a b => decide (a ≤ b))).flatMap fun name =>
    ((schema.find? (·.name == name)).map (·.columns)).getD [] |>.map fun c =>
      [some name, some c.name, some (catalogType c.ty), some (if c.nullable then "YES" else "NO"),
       if c.ty == .text then some "C" else none, if c.ty == .text then some "UTF8" else none]

/-- What `keysQuery` answers for the schema. -/
def expectedKeys (schema : Schema) : List (List (Option String)) :=
  ((schema.map (·.name)).mergeSort (fun a b => decide (a ≤ b))).flatMap fun name =>
    ((schema.find? (·.name == name)).map fun t => (t.columns.take t.key).map fun c => [some name, some c.name]).getD []

/-- The table in which `Postgres.migrateOnce` records the migrations it ran. It belongs to
no schema, and `catalogDiff` leaves it out. -/
def migrationsTable : String := "lanes_migrations"

/-- The table in which `Postgres.Live` announces committed changes. It belongs to no schema, and
`catalogDiff` leaves it out. -/
private def announcedTable : String := "lanes_announced"

def migrationsCreate : String :=
  s!"CREATE TABLE IF NOT EXISTS {migrationsTable} (name text COLLATE \"C\" NOT NULL PRIMARY KEY, \
    sha256 text COLLATE \"C\")"

def migrationsRecorded : String := s!"SELECT * FROM {migrationsTable}"

inductive Plan where
  | refused (why : List String)
  | run (hashColumn : Bool) (fill : List (String × String)) (pending : List (String × String))
  deriving DecidableEq, Repr

private def recordedOf (columns : List String) (rows : List (List (Option String))) :
    Option (List (String × Option String)) :=
  let at_ (column : String) (row : List (Option String)) : Option String :=
    (columns.idxOf? column).bind fun i => (row[i]?).join
  rows.mapM fun row => (at_ "name" row).map fun name => (name, at_ "sha256" row)

/-- `Db.Migration.plan`, on what `SELECT *` of `lanes_migrations` answered, and whether the table
has the hash column. -/
@[no_expose] def plan (columns : List String) (rows : List (List (Option String)))
    (files : List (String × String)) : Plan :=
  match recordedOf columns rows with
  | none => .refused [s!"{migrationsTable} holds a row without a name"]
  | some recorded =>
    match Db.Migration.plan Sha256.hexOf recorded files with
    | .refused why => .refused why
    | .run fill pending => .run (columns.contains "sha256") fill pending

def Plan.steps (hashColumn : Bool) (fill pending : List (String × String)) :
    List (String × String × List (Option String)) :=
  -- `ALTER TABLE` needs the table's owner, even with `IF NOT EXISTS`.
  (if hashColumn then [] else
    [("the hash column", s!"ALTER TABLE {migrationsTable} ADD COLUMN sha256 text COLLATE \"C\"", [])])
    ++ fill.map (fun (name, hash) =>
      (name, s!"UPDATE {migrationsTable} SET sha256 = $2 WHERE name = $1", [some name, some hash]))
    ++ pending.flatMap fun (name, text) =>
      (MigrationText.statements text).map (fun sql => (s!"{name}: {sql}", sql, []))
        ++ [(name, s!"INSERT INTO {migrationsTable} (name, sha256) VALUES ($1, $2)",
          [some name, some (Sha256.hexOf text)])]

/-- One unit of migration execution: either atomic inside a single transaction or
non-transactional (autocommit, e.g. for `-- lanes: no-transaction` / `CREATE INDEX CONCURRENTLY`). -/
inductive Plan.Unit where
  | transactional (steps : List (String × String × List (Option String)))
  | nonTransactional (name : String) (statements : List (String × String))
      (record : String × String × List (Option String))
  deriving DecidableEq, Repr

/-- Partition a migration run into transactional batches and individual non-transactional
migrations (marked with `-- lanes: no-transaction`), preserving migration order. -/
def Plan.units (hashColumn : Bool) (fill pending : List (String × String)) : List Plan.Unit :=
  let setup : List (String × String × List (Option String)) :=
    (if hashColumn then [] else
      [("the hash column", s!"ALTER TABLE {migrationsTable} ADD COLUMN sha256 text COLLATE \"C\"", [])])
      ++ fill.map (fun (name, hash) =>
        (name, s!"UPDATE {migrationsTable} SET sha256 = $2 WHERE name = $1", [some name, some hash]))
  let rec go (curTx : List (String × String × List (Option String))) (acc : List Plan.Unit) :
      List (String × String) → List Plan.Unit
    | [] =>
      let final := if curTx.isEmpty then acc else acc ++ [.transactional curTx]
      final
    | (name, text) :: rest =>
      let record := (name, s!"INSERT INTO {migrationsTable} (name, sha256) VALUES ($1, $2)",
        [some name, some (Sha256.hexOf text)])
      if MigrationText.noTransaction text then
        let acc := if curTx.isEmpty then acc else acc ++ [.transactional curTx]
        let stmts := (MigrationText.statements text).map fun sql => (s!"{name}: {sql}", sql)
        go [] (acc ++ [.nonTransactional name stmts record]) rest
      else
        let txStmts := (MigrationText.statements text).map (fun sql => (s!"{name}: {sql}", sql, []))
          ++ [record]
        go (curTx ++ txStmts) acc rest
  go setup [] pending

private def isPgTrue (s : String) : Bool := s == "true" || s == "t"

structure ParsedIndex where
  table : String
  name : String
  unique : Bool
  cols : String
  plain : Bool

private def parseIndexRow : List (Option String) → Option ParsedIndex
  | [some tbl, some idxName, some uniq, some gotCols] =>
    some { table := tbl, name := idxName, unique := isPgTrue uniq, cols := gotCols, plain := true }
  | [some tbl, some idxName, some uniq, some gotCols, some plain] =>
    some { table := tbl, name := idxName, unique := isPgTrue uniq, cols := gotCols, plain := isPgTrue plain }
  | _ => none

/-- Every declared secondary and unique index of `schema` must exist in the catalog as a plain
index with the exact same column order and uniqueness (a `UNIQUE` index does not satisfy a
declared non-unique index), and no undeclared (including partial or expression) `UNIQUE` index
may exist on any declared table. -/
@[no_expose] def indexesDiff (schema : Schema) (rows : List (List (Option String))) : List String :=
  let parsed := rows.filterMap parseIndexRow
  schema.flatMap fun t =>
    let ours := parsed.filter (·.table == t.name)
    let colStr (idx : Index) : String :=
      ",".intercalate (idx.columns.map fun n => (t.columns[n]?.map (·.name)).getD "")
    let missing := t.indexes.filterMap fun idx =>
      let cols := colStr idx
      let found := ours.any fun r => r.plain && r.cols == cols && r.unique == idx.unique
      if found then none
      else some s!"index missing: {t.name}, {idx.name} ({cols}){if idx.unique then ", UNIQUE" else ""}"
    let declaredUniques := (t.indexes.filter (·.unique)).map colStr
    let extraUniques := ours.filterMap fun r =>
      if !r.unique then none
      else if r.plain && declaredUniques.contains r.cols then none
      else
        let detail := if r.plain then "" else " (partial or expression)"
        some s!"unique index not declared: {t.name}, {r.name} ({r.cols}){detail}"
    missing ++ extraUniques

private def persistenceDesc : String → String
  | "p" => "logged (p)"
  | "u" => "unlogged (u)"
  | "t" => "temporary (t)"
  | other => other

/-- Every declared table of `schema` found in `persistenceQuery` must match its declared
`unlogged` persistence (`"u"` when `t.unlogged`, `"p"` otherwise). -/
@[no_expose] def persistenceDiff (schema : Schema) (rows : List (List (Option String))) : List String :=
  schema.filterMap fun t =>
    let want := if t.unlogged then "u" else "p"
    let got? := rows.findSome? fun
      | [some tbl, some relp] => if tbl == t.name then some relp else none
      | _ => none
    match got? with
    | none => none
    | some got =>
      if got == want then none
      else some s!"persistence of {t.name}: {persistenceDesc got}, declared {persistenceDesc want}"

/-- How the catalog's answers differ from the schema's: rows the schema has and the database
not, and rows the database has and the schema not, including primary-key column order and table
persistence (`relpersistence`). Empty when they agree. The internal tables (`migrationsTable`,
`announcedTable`) are left out. When `allowExtraColumns` is true (opt-in for rolling deploys), extra
nullable or defaulted columns on declared tables are accepted while missing declared columns,
type/nullability mismatches, key mismatches, index mismatches, and persistence mismatches are still
refused. -/
@[no_expose] def catalogDiff (schema : Schema) (columns keys : List (List (Option String)))
    (indexes : Option (List (List (Option String))) := none)
    (allowExtraColumns : Bool := false)
    (persistence : Option (List (List (Option String))) := none) : List String :=
  let render := fun (r : List (Option String)) => ", ".intercalate (r.map fun v => v.getD "NULL")
  let ours := fun (rows : List (List (Option String))) =>
    rows.filter fun r => r.head? != some (some migrationsTable) && r.head? != some (some announcedTable)
  let normCols := (ours columns).map fun r =>
    if r.length == 7 then (r.take 6, (r[6]?).join.isSome) else (r, false)
  let wantCols := expectedColumns schema
  let gotBaseCols := normCols.map (·.1)
  let missingCols := (wantCols.filter (!gotBaseCols.contains ·)).map (s!"column missing: " ++ render ·)
  let extraCols := normCols.filterMap fun (base, hasDefault) =>
    if wantCols.contains base then none
    else if !allowExtraColumns then some ("column not declared: " ++ render base)
    else
      match base with
      | [some tbl, some colName, _, some nullable, _, _] =>
        match schema.find? (·.name == tbl) with
        | some t =>
          if !t.columns.any (·.name == colName) && (nullable == "YES" || hasDefault) then none
          else some ("column not declared: " ++ render base)
        | none => some ("column not declared: " ++ render base)
      | _ => some ("column not declared: " ++ render base)
  let gotKeys := ours keys
  let keyOrderDiffs := schema.filterMap fun t =>
    let want := (t.columns.take t.key).map (·.name)
    let got := gotKeys.filterMap fun
      | [some tbl, some col] => if tbl == t.name then some col else none
      | _ => none
    if got == want then none
    else some s!"key of {t.name}: ({", ".intercalate got}), declared ({", ".intercalate want})"
  let extraKeys := (gotKeys.filter fun r =>
    match r with
    | [some tbl, some _] => !schema.any (·.name == tbl)
    | _ => true).map (s!"key not declared: " ++ render ·)
  missingCols ++ extraCols
    ++ keyOrderDiffs ++ extraKeys
    ++ (indexes.map (indexesDiff schema) |>.getD [])
    ++ (persistence.map (persistenceDiff schema) |>.getD [])

/-- `catalogDiff` of the schema's own tables: a table of the database that the schema does not
name is left out, as another application's may share the database. -/
def tablesDiff (schema : Schema) (columns keys : List (List (Option String)))
    (indexes : Option (List (List (Option String))) := none)
    (allowExtraColumns : Bool := false)
    (persistence : Option (List (List (Option String))) := none) : List String :=
  let declared := fun (rows : List (List (Option String))) =>
    rows.filter fun r => schema.any fun t => r.head? == some (some t.name)
  catalogDiff schema (declared columns) (declared keys) (indexes.map declared) allowExtraColumns
    (persistence.map declared)

/-! ## The sequence ids are drawn from -/

/-- A sequence whose increment is `block`: a `nextval` answers `v`, and the caller alone is
given the `block` ids from `v`. -/
structure Sequence where
  name : String := "lanes_ids"
  block : Nat := 1024
  deriving DecidableEq, Repr

namespace Sequence

def create (q : Sequence) : Statement :=
  { sql := s!"CREATE SEQUENCE {quote q.name} AS bigint INCREMENT BY {q.block} MINVALUE 1 NO CYCLE" }

def next (q : Sequence) : Statement :=
  { sql := s!"SELECT nextval('{(quote q.name).replace "'" "''"}')::text" }

/-- Where the block starts. -/
def fetched (r : Rows) : Option Nat :=
  match r.rows with
  | [[some v]] => v.toNat?.filter (0 < ·)
  | _ => none

end Sequence

/-- Full PostgreSQL DDL for a schema and its sequences, suitable for writing a migration file. -/
def ddl (schema : Schema) (sequences : List Sequence := []) : String :=
  let stmts := schema.flatMap create ++ sequences.map (·.create)
  if stmts.isEmpty then "" else "\n".intercalate (stmts.map fun s => s.sql ++ ";") ++ "\n"

def sequencesQuery : Statement :=
  { sql := "SELECT sequencename::text, increment_by::text, cycle::text, cache_size::text FROM pg_sequences WHERE schemaname = current_schema() ORDER BY sequencename" }

/-- A sequence that cycles would give an id twice, and one whose sessions cache values gives them
out of the order it was asked in (`Program.ordered`). One the database has and the application does
not declare is left out, as a table is (`tablesDiff`). -/
def sequencesDiff (declared : List Sequence) (rows : List (List (Option String))) : List String :=
  declared.flatMap fun q =>
    let want := [some q.name, some (toString q.block), some "false", some "1"]
    match rows.find? (·.head? == some (some q.name)) with
    | none => [s!"sequence missing: {q.name}, increment {q.block}"]
    | some got =>
      if got == want then []
      else [s!"sequence not as declared: {", ".intercalate (got.map (·.getD "NULL"))}; declared: {q.name}, {q.block}, false, 1"]

/-! ## Replies -/

def sqlstate (fields : List Field) : String :=
  ((fields.find? (·.code == 'C'.toNat.toUInt8)).map (·.value)).getD ""

/-- What a reply to a statement of an attempt means. -/
inductive Verdict where
  | rows (rows : Rows)
  /-- A serialization failure or a deadlock: the attempt is rolled back, and may be tried again. -/
  | conflict
  /-- Not sent, the connection was lost, or the server could not serve it now: the attempt did
  not commit, and may be tried again on another connection. -/
  | dropped
  | error (sqlstate : String)
  deriving DecidableEq, Repr

/-- A serialization failure, a deadlock, or a unique violation. A write checks its unique indexes
in the statement's snapshot, so a unique violation means a transaction it could not see took
the values first, which PostgreSQL does not always report as a serialization failure. Trying a
pure transaction again is safe in every case; these are the ones a new attempt can change. -/
def retryable (code : String) : Bool := code == "40001" || code == "40P01" || code == "23505"

/-- The server could not serve the statement now: a connection exception (class `08`),
insufficient resources (class `53`), or a server shutting down, crashing or starting (`57P01`,
`57P02`, `57P03`). -/
def unavailable (code : String) : Bool :=
  code.startsWith "08" || code.startsWith "53" || code == "57P01" || code == "57P02" || code == "57P03"

/-- A reply to `BEGIN` or to a statement. A request refused as not ready or busy was not sent
and may be sent on another connection; one refused as invalid would be refused again. -/
def classify : Reply → Verdict
  | .rows r => .rows r
  | .error fields =>
    if retryable (sqlstate fields) then .conflict
    else if unavailable (sqlstate fields) then .dropped
    else .error (sqlstate fields)
  | .unknown | .stale _ | .refused .notReady | .refused .busy => .dropped
  | .tooLarge | .refused .invalid => .error "54000"
  | .batchRows _ | .batchCommitted _ | .committed | .rolledBack => .error ""

/-- The rows of a reply to a statement sent alone, outside an attempt; `none` for every other
verdict, which the caller reports with the reply. -/
def rowsOf (r : Reply) : Option Rows :=
  match classify r with
  | .rows rows => some rows
  | .conflict | .dropped | .error _ => none

/-- How an attempt whose transaction answered `a` ended, by the reply to its `COMMIT`. A
`COMMIT` refused was not sent. -/
def committed {E A : Type} (a : A) : Reply → Attempt E A
  | .committed => .committed a
  | .error fields =>
    if retryable (sqlstate fields) then .conflict
    else if unavailable (sqlstate fields) then .unknown
    else .error (sqlstate fields)
  | .refused _ => .dropped
  | .unknown => .unknown
  | .rows _ | .batchRows _ | .batchCommitted _ | .rolledBack | .tooLarge | .stale _ => .error ""

/-- An attempt whose `COMMIT` was sent is tried again only when the server answered it with a
conflict. -/
theorem committed_retried {E A : Type} {a : A} {r : Reply} {attempts_max n : Nat}
    (h : Retry.next attempts_max n (committed (E := E) a r) = none) :
    (∃ why, r = .refused why) ∨ ∃ fields, r = .error fields ∧ retryable (sqlstate fields) = true := by
  cases r with
  | refused why => exact .inl ⟨why, rfl⟩
  | error fields =>
    refine .inr ⟨fields, rfl, ?_⟩
    simp only [committed] at h
    split at h
    · assumption
    · split at h <;> simp [Retry.next] at h
  | _ => simp [committed, Retry.next] at h

/-! ## v0.1 Rich `Sql.Op` compilation (`RETURNING`, `= ANY`, keyset, aggregates) -/

/-- Encode one non-null `Value` as a PostgreSQL text array element literal. -/
private def pgArrayElement (ty : Ty) (v : Value) : String :=
  match ty, v with
  | .int, .int i => i.toInt.repr
  | .bool, .bool b => if b then "t" else "f"
  | .bytes, .bytes b => "\"\\\\x" ++ Bytes.hex b ++ "\""
  | .text, .text s => "\"" ++ (s.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\""
  | _, _ => ""

/-- Encode a list of non-null values as a PostgreSQL array literal (`{...}`) for `= ANY($n::ty[])`. -/
private def pgArrayParam (ty : Ty) (vs : List Value) : String :=
  "{" ++ ",".intercalate (vs.map (pgArrayElement ty)) ++ "}"

private def argArray (ty : Ty) (vs : List Value) : Build String := do
  modify (· ++ [some (pgArrayParam ty vs)])
  return s!"${(← get).length}::{tyCast ty}[]"

private def sqlCondSql (t : Table) (pre : String) (n : Nat) : Sql.Cond → Build String
  | .eq v => do return s!"{pre}{colName t n} = {← arg (colTy t n) v}"
  | .ne v => do return s!"{pre}{colName t n} <> {← arg (colTy t n) v}"
  | .gt v => do return s!"{pre}{colName t n} > {← arg (colTy t n) v}"
  | .ge v => do return s!"{pre}{colName t n} >= {← arg (colTy t n) v}"
  | .lt v => do return s!"{pre}{colName t n} < {← arg (colTy t n) v}"
  | .le v => do return s!"{pre}{colName t n} <= {← arg (colTy t n) v}"
  | .isNull => pure s!"{pre}{colName t n} IS NULL"
  | .isNotNull => pure s!"{pre}{colName t n} IS NOT NULL"
  -- `ESCAPE ''` disables backslash escaping so trailing `\` matches Lean `sqlLike` and avoids 22025.
  | .like pat => do return s!"{pre}{colName t n} LIKE {← arg .text (.text pat)} ESCAPE ''"
  | .ilike pat => do return s!"{pre}{colName t n} ILIKE {← arg .text (.text pat)} ESCAPE ''"
  | .anyOf vs => do return s!"{pre}{colName t n} = ANY({← argArray (colTy t n) vs})"

private def sqlWhereSql (t : Table) (pre : String := "") : Sql.Where → Build String
  | .true_ => pure "TRUE"
  | .atom col cond => sqlCondSql t pre col cond
  | .and a b => do return s!"({← sqlWhereSql t pre a} AND {← sqlWhereSql t pre b})"
  | .or a b => do return s!"({← sqlWhereSql t pre a} OR {← sqlWhereSql t pre b})"
  -- Wrap in COALESCE(..., FALSE) so SQL three-valued NOT matches 2-valued `Sql.Where.holds` on NULLs.
  | .not w => do return s!"NOT COALESCE(({← sqlWhereSql t pre w}), FALSE)"

/-- Lower `Sql.Filter` to two-valued PostgreSQL boolean SQL. -/
private def sqlFilterSql (t : Table) : Sql.Filter → Build String
  | .base w => sqlWhereSql t "" w
  | .inSubquery col sub => do
    let innerWhere ← match sub.where_ with
      | .true_ => pure ""
      | w => do pure s!" WHERE {← sqlWhereSql sub.table "" w}"
    return s!"COALESCE({colName t col} IN (SELECT {colName sub.table sub.col} FROM {quote sub.table.name}{innerWhere}), FALSE)"
  | .and a b => do return s!"({← sqlFilterSql t a} AND {← sqlFilterSql t b})"
  | .or a b => do return s!"({← sqlFilterSql t a} OR {← sqlFilterSql t b})"
  | .not f => do return s!"NOT COALESCE(({← sqlFilterSql t f}), FALSE)"

private def keysetSql (t : Table) (pre : String) (kb : KeysetBound) : Build String := do
  let lhs := ", ".intercalate (kb.columns.map fun n => s!"{pre}{colName t n}")
  let rhs ← (kb.columns.zip kb.values).mapM fun (n, v) => arg (colTy t n) v
  let op := match kb.order, kb.inclusive with
    | .asc, false => ">"
    | .asc, true => ">="
    | .desc, false => "<"
    | .desc, true => "<="
  return s!"({lhs}) {op} ({", ".intercalate rhs})"

private def richWhereParts (t : Table) (where_ : Sql.Where)
    (keyset : Option KeysetBound := none) (pre : String := "") : Build (List String) := do
  let extra ← match where_ with
    | .true_ => pure []
    | w => do pure [← sqlWhereSql t pre w]
  let ks ← match keyset with
    | none => pure []
    | some kb => do pure [← keysetSql t pre kb]
  return extra ++ ks

private def richFilterParts (t : Table) (where_ : Sql.Where) (keyset : Option KeysetBound)
    (filter : Sql.Filter) : Build (List String) := do
  let base ← richWhereParts t where_ keyset
  match filter with
  | .base .true_ => pure base
  | f => do pure (base ++ [← sqlFilterSql t f])

private def richOrderLimitSql (s : Sql.Scan) : Build String := do
  let explicit := s.orderBy.map fun sp =>
    s!"{colName s.table sp.column} {if sp.order == .asc then "ASC NULLS FIRST" else "DESC NULLS LAST"}"
  let pkTie := (keyCols s.table).map fun n => s!"{colName s.table n} ASC NULLS FIRST"
  let lim ← argNat s.limit
  return s!" ORDER BY {", ".intercalate (explicit ++ pkTie)} LIMIT {lim}"

/-- Deduplicate column assignments keeping the last write per column (matching `applySets` and
preventing PostgreSQL `42701` duplicate-column assignment errors). -/
private def dedupSets (sets : List (Nat × Value)) : List (Nat × Value) :=
  sets.foldl (fun acc (n, v) => (acc.filter (·.1 != n)) ++ [(n, v)]) []

private def patchUniqueGuards (t : Table) (setsWithArgs : List (Nat × String)) : List String :=
  let unique := t.indexes.filter fun i =>
    i.unique && i.columns.any fun c => setsWithArgs.any (·.1 == c)
  unique.map fun i =>
    let valExpr (c : Nat) : String :=
      match setsWithArgs.find? (·.1 == c) with
      | some (_, p) => p
      | none => s!"{quote t.name}.{colName t c}"
    let sameKey := " AND ".intercalate ((keyCols t).map fun k =>
      s!"o.{colName t k} = {quote t.name}.{colName t k}")
    let sameIdx := " AND ".intercalate (i.columns.map fun c => s!"o.{colName t c} = {valExpr c}")
    s!"NOT EXISTS (SELECT 1 FROM {quote t.name} AS o WHERE NOT ({sameKey}) AND ({sameIdx}))"

/-- Guard bulk `UPDATE ... WHERE` against unique secondary-index collisions (both against unchanged
rows and between two updated rows), matching `Sql.Op.onState` and SQLite's `noClashUpdateWhere`. -/
private def noClashUpdateWhere (t : Table) (where_ : Sql.Where)
    (eff : List (Nat × Value)) : Build (List String) :=
  let touched := t.indexes.filter fun i => i.unique && i.columns.any fun n => eff.any (·.1 == n)
  touched.mapM fun i => do
    let sameKey := " AND ".intercalate ((keyCols t).map fun n => s!"o1.{colName t n} = o2.{colName t n}")
    let p1 ← richWhereParts t where_ none "o1."
    let p2 ← richWhereParts t where_ none "o2."
    let w1 := if p1.isEmpty then "TRUE" else " AND ".intercalate p1
    let w2 := if p2.isEmpty then "TRUE" else " AND ".intercalate p2
    let colEqs ← i.columns.mapM fun n => do
      match eff.lookup n with
      | some v =>
        let v1 ← arg (colTy t n) v
        let v2 ← arg (colTy t n) v
        return s!"(CASE WHEN ({w1}) THEN {v1} ELSE o1.{colName t n} END) = (CASE WHEN ({w2}) THEN {v2} ELSE o2.{colName t n} END)"
      | none => return s!"o1.{colName t n} = o2.{colName t n}"
    return s!"NOT EXISTS (SELECT 1 FROM {quote t.name} AS o1 JOIN {quote t.name} AS o2 ON NOT ({sameKey}) WHERE (({w1}) OR ({w2})) AND ({" AND ".intercalate colEqs}))"

private def sqlOpSql : Sql.Op → Build String
  | .get t k => do return selectSql t [← eqs t "" (keyCols t) k] ""
  | .scan s => do
    let parts ← richWhereParts s.table s.where_ s.keyset
    return selectSql s.table parts (← richOrderLimitSql s)
  | .count s => do
    let parts ← richWhereParts s.table s.where_ s.keyset
    return s!"SELECT COUNT(*)::text FROM {quote s.table.name}{whereClause parts}"
  | .exists_ s => do
    let parts ← richWhereParts s.table s.where_ s.keyset
    return s!"SELECT 1 FROM {quote s.table.name}{whereClause parts} LIMIT 1"
  | .scanFilter s f => do
    let parts ← richFilterParts s.table s.where_ s.keyset f
    return selectSql s.table parts (← richOrderLimitSql s)
  | .countFilter s f => do
    let parts ← richFilterParts s.table s.where_ s.keyset f
    return s!"SELECT COUNT(*)::text FROM {quote s.table.name}{whereClause parts}"
  | .existsFilter s f => do
    let parts ← richFilterParts s.table s.where_ s.keyset f
    return s!"SELECT 1 FROM {quote s.table.name}{whereClause parts} LIMIT 1"
  | .aggregate s fn col => do
    let parts ← richWhereParts s.table s.where_ s.keyset
    let c := colName s.table col
    let proj := match fn with
      | .sum => s!"COALESCE(SUM({c}), 0)::bigint::text"
      | .min => s!"MIN({c})::text"
      | .max => s!"MAX({c})::text"
      | .avg => s!"SUM({c})::bigint::text, COUNT({c})::text"
    return s!"SELECT {proj} FROM {quote s.table.name}{whereClause parts}"
  | .countBy s col order => do
    let parts ← richWhereParts s.table s.where_ s.keyset
    let tbl := quote s.table.name
    let c := s!"{tbl}.{colName s.table col}"
    let ord := match order with
      | .keyAsc => s!"{c} ASC NULLS FIRST"
      | .keyDesc => s!"{c} DESC NULLS LAST"
      | .countDesc => s!"COUNT(*) DESC, {c} ASC NULLS FIRST"
      | .countAsc => s!"COUNT(*) ASC, {c} ASC NULLS FIRST"
    let lim ← argNat s.limit
    return s!"SELECT {c}, COUNT(*)::text FROM {tbl}{whereClause parts} GROUP BY {c} ORDER BY {ord} LIMIT {lim}"
  | .insert t r => do
    let vals ← values t r
    let free := s!"NOT EXISTS (SELECT 1 FROM {quote t.name} WHERE {← eqs t "" (keyCols t) (t.keyOf r)})"
    let guard ← noClash t r
    return s!"INSERT INTO {quote t.name} ({columnList t}) SELECT {", ".intercalate vals}{whereClause (free :: guard.toList)} RETURNING 1"
  | .upsert t r => do
    let vals ← values t r
    let guard ← noClash t r
    let sets := t.columns.map fun c => s!"{quote c.name} = EXCLUDED.{quote c.name}"
    let keys := ", ".intercalate ((keyCols t).map (colName t))
    return s!"INSERT INTO {quote t.name} ({columnList t}) SELECT {", ".intercalate vals}{whereClause guard.toList} ON CONFLICT ({keys}) DO UPDATE SET {", ".intercalate sets} RETURNING 1"
  | .update t r returning => do
    let cols := (List.range t.columns.length).drop t.key
    let sets ← if cols.isEmpty then pure [s!"{colName t 0} = {colName t 0}"]
      else cols.mapM fun n => do return s!"{colName t n} = {← arg (colTy t n) (r.getD n .null)}"
    let key ← eqs t "" (keyCols t) (t.keyOf r)
    let guards ← keepsOrNoClash t r
    let ret := if returning then columnList t else "1"
    return s!"UPDATE {quote t.name} SET {", ".intercalate sets}{whereClause (key :: guards)} RETURNING {ret}"
  | .patch t k sets returning => do
    let eff := dedupSets sets
    let setsWithArgs ← eff.mapM fun (n, v) => do return (n, ← arg (colTy t n) v)
    let setClauses := setsWithArgs.map fun (n, p) => s!"{colName t n} = {p}"
    let key ← eqs t "" (keyCols t) k
    let guards := patchUniqueGuards t setsWithArgs
    let ret := if returning then columnList t else "1"
    return s!"UPDATE {quote t.name} SET {", ".intercalate setClauses}{whereClause (key :: guards)} RETURNING {ret}"
  | .updateWhere t sets returning where_ => do
    let eff := dedupSets sets
    let setsWithArgs ← eff.mapM fun (n, v) => do return (n, ← arg (colTy t n) v)
    let setClauses := setsWithArgs.map fun (n, p) => s!"{colName t n} = {p}"
    let parts ← richWhereParts t where_
    let guards ← noClashUpdateWhere t where_ eff
    let ret := if returning then columnList t else "1"
    return s!"UPDATE {quote t.name} SET {", ".intercalate setClauses}{whereClause (parts ++ guards)} RETURNING {ret}"
  | .delete t k returning => do
    let ret := if returning then columnList t else "1"
    return s!"DELETE FROM {quote t.name}{whereClause [← eqs t "" (keyCols t) k]} RETURNING {ret}"
  | .deleteWhere t returning where_ => do
    let parts ← richWhereParts t where_
    let ret := if returning then columnList t else "1"
    return s!"DELETE FROM {quote t.name}{whereClause parts} RETURNING {ret}"

/-- Compile a v0.1 `Sql.Op` to a prepared PostgreSQL `Statement`. -/
@[no_expose] def sqlOpStatement (o : Sql.Op) : Statement :=
  let (sql, params) := (sqlOpSql o).run []
  { sql, params, prepare := true }

/-- Decode PostgreSQL `Rows` for a v0.1 `Sql.Op` into a uniform `Sql.Result`. -/
def sqlOpAnswer : Sql.Op → Rows → Option Sql.Result
  | .get t _, r =>
    match r.rows with
    | [] => some (.row none)
    | [row] => (decodeRow t row).map (fun d => .row (some d))
    | _ :: _ :: _ => none
  | .scan s, r | .scanFilter s _, r =>
    if r.rows.length ≤ s.limit then (r.rows.mapM (decodeRow s.table)).map .rows else none
  | .count _, r | .countFilter _ _, r =>
    match r.rows with
    | [[some n]] => n.toNat?.map .count
    | [] | [[]] | [[none]] | [_ :: _ :: _] | _ :: _ :: _ => none
  | .exists_ _, r | .existsFilter _ _, r =>
    match r.rows with
    | [] => some (.bool false)
    | [_] => some (.bool true)
    | _ :: _ :: _ => none
  | .aggregate _ fn _, r =>
    match fn, r.rows with
    | .sum, [[some v]] => (decodeInt v).map fun i => .agg (.sum i)
    | .min, [[none]] | .max, [[none]] => some (.agg (.opt none))
    | .min, [[some v]] | .max, [[some v]] => (decodeInt v).map fun i => .agg (.opt (some i))
    | .avg, [[sumOpt, some cntStr]] =>
      match cntStr.toNat? with
      | some 0 => some (.agg (.avg none))
      | some cnt => sumOpt.bind fun s => (decodeInt s).map fun i => .agg (.avg (some (i, cnt)))
      | none => none
    | _, _ => none
  | .countBy s col _, r =>
    if r.rows.length ≤ s.limit then
      match s.table.columns[col]? with
      | none => none
      | some c =>
        (r.rows.mapM fun row =>
          match row with
          | [vOpt, some nStr] => do
            let v ← decode c vOpt
            let n ← nStr.toNat?
            some (v, n)
          | _ => none).map .groupCounts
    else none
  | .insert .., r | .upsert .., r
  | .update _ _ false, r | .patch _ _ _ false, r | .delete _ _ false, r =>
    match r.rows with
    | [] => some (.bool false)
    | [_] => some (.bool true)
    | _ :: _ :: _ => none
  | .update t _ true, r | .patch t _ _ true, r | .delete t _ true, r =>
    match r.rows with
    | [] => some (.row none)
    | [row] => (decodeRow t row).map (fun d => .row (some d))
    | _ :: _ :: _ => none
  | .updateWhere t _ true _, r | .deleteWhere t true _, r =>
    (r.rows.mapM (decodeRow t)).map .rows
  | .updateWhere _ _ false _, r | .deleteWhere _ false _, r =>
    some (.count r.rows.length)

/-- Classify a `Reply` to a single `Sql.Op` statement. -/
def replySqlOp {E A : Type} (o : Sql.Op) (r : Reply) : Except (Attempt E A) Sql.Result :=
  match classify r with
  | .rows rows =>
    match sqlOpAnswer o rows with
    | some res => .ok res
    | none => .error (.error "")
  | .conflict => .error .conflict
  | .dropped => .error .dropped
  | .error code => .error (.error code)

/-- Classify a `Reply` to a pipelined `Request.batch` of `ops`. -/
def replyBatch {E A : Type} (ops : List Sql.Op) (r : Reply) :
    Except (Attempt E A) (List Sql.Result) :=
  match r with
  | .batchRows rss =>
    if rss.length != ops.length then .error (.error "")
    else
      match (ops.zip rss).mapM (fun (o, rows) => sqlOpAnswer o rows) with
      | some results => .ok results
      | none => .error (.error "")
  | .error fields =>
    if retryable (sqlstate fields) then .error .conflict
    else if unavailable (sqlstate fields) then .error .dropped
    else .error (.error (sqlstate fields))
  | .unknown | .stale _ | .refused .notReady | .refused .busy => .error .dropped
  | .tooLarge | .refused .invalid => .error (.error "54000")
  | .rows _ | .batchCommitted _ | .committed | .rolledBack => .error (.error "")

/-- Classify a `Reply` to a commit-coalesced `Request.batch _ _ true` of `ops`.
Because `COMMIT` was pipelined in the same `Sync`, connection drops, `unavailable` SQLSTATEs,
`tooLarge`, and unexpected replies return `.error .unknown` (never retried), whereas retryable
SQL errors (`40001`/`40P01`/`23505`) and pre-send refusals (`refused`/`stale`) did not commit. -/
def replyBatchCommitted {E A : Type} (ops : List Sql.Op) (r : Reply) :
    Except (Attempt E A) (List Sql.Result) :=
  match r with
  | .batchCommitted rss =>
    if rss.length != ops.length then .error .unknown
    else
      match (ops.zip rss).mapM (fun (o, rows) => sqlOpAnswer o rows) with
      | some results => .ok results
      | none => .error .unknown
  | .error fields =>
    if retryable (sqlstate fields) then .error .conflict
    else if unavailable (sqlstate fields) then .error .unknown
    else .error (.error (sqlstate fields))
  | .refused .notReady | .refused .busy | .stale _ => .error .dropped
  | .refused .invalid => .error (.error "54000")
  | .unknown | .tooLarge | .rows _ | .batchRows _ | .committed | .rolledBack => .error .unknown

/-! ## A value reads back from its parameter -/

theorem decodeInt_repr (i : Int64) : decodeInt i.toInt.repr = some i := by
  simp only [decodeInt, Int.toInt?_repr, Option.bind_eq_bind, Option.bind_some]
  have := i.le_toInt
  simp [Int64.toInt_le]
  omega

private theorem decodeBytes_param (b : ByteArray) : decodeBytes ("\\x" ++ Bytes.hex b) = some b := by
  simp [decodeBytes, String.toList_append, Bytes.unhex?_hex]

theorem decode_param (c : Db.Sql.Column) (v : Value) (h : c.admits v = true) : decode c (param v) = some v := by
  cases v with
  | null => simpa [param, decode, Db.Sql.Column.admits] using h
  | int i => cases hc : c.ty <;> simp_all [param, decode, Db.Sql.Column.admits, Value.hasTy, decodeInt_repr]
  | bytes b => cases hc : c.ty <;> simp_all [param, decode, Db.Sql.Column.admits, Value.hasTy, decodeBytes_param]
  | text s => cases hc : c.ty <;> simp_all [param, decode, Db.Sql.Column.admits, Value.hasTy]
  | bool b => cases hc : c.ty <;> cases b <;> simp_all [param, decode, Db.Sql.Column.admits, Value.hasTy] <;> decide
theorem mapM_decode (cs : List Db.Sql.Column) (r : Row) (hlen : r.length = cs.length)
    (h : (cs.zip r).all (fun (c, v) => c.admits v) = true) :
    (cs.zip (r.map param)).mapM (fun (c, v) => decode c v) = some r := by
  induction cs generalizing r with
  | nil => cases r <;> simp_all
  | cons c cs ih =>
    cases r with
    | nil => simp at hlen
    | cons v r =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
      simp [List.map_cons, List.zip_cons_cons, List.mapM_cons, decode_param c v h.1,
        ih r (by simpa using hlen) h.2]

theorem decodeRow_param (t : Table) (r : Row) (h : t.admits r = true) :
    decodeRow t (r.map param) = some r := by
  simp only [Table.admits, Bool.and_eq_true, beq_iff_eq] at h
  simp [decodeRow, h.1.1, mapM_decode t.columns r h.1.1 h.1.2]

/-! ## Jobs `FOR UPDATE SKIP LOCKED` claim statement -/

/-- PostgreSQL `READ COMMITTED` single-statement `FOR UPDATE SKIP LOCKED` hot-path claim:
locks up to `min limit Scan.limit_max` pending due rows (skipping any row locked by another
concurrent claimer), atomically increments `attempts` and `lease` and advances `due_ms` to
`nextDue` on unspent rows with `lease < Int64.maxValue` (`0 <= attempts < maxAttempts`), and
returns each leased row tagged `'leased'` plus each spent or max-lease due row's id tagged
`'spent'` (left untouched so the caller runs `SERIALIZABLE` `Lease.claimEach` with Lean's exact
`Int64` semantics and `onEnd` hook). -/
def claimSkipLockedStmt (tableName : String) (now_ms maxAttempts nextDue : Int64)
    (limit : Nat) : Statement :=
  let t := quote tableName
  let effLimit := min limit Db.Sql.Scan.limit_max
  let sql :=
    s!"WITH picked AS (" ++
    s!"SELECT \"id\", \"attempts\", \"lease\" FROM {t} " ++
    s!"WHERE \"status\" = 0 AND \"due_ms\" <= $1::bigint " ++
    s!"ORDER BY \"due_ms\" ASC NULLS FIRST, \"id\" ASC NULLS FIRST " ++
    s!"LIMIT $3::bigint " ++
    s!"FOR UPDATE SKIP LOCKED), " ++
    s!"leased AS (" ++
    s!"UPDATE {t} AS j " ++
    s!"SET \"attempts\" = j.\"attempts\" + 1, " ++
    s!"\"lease\" = j.\"lease\" + 1, " ++
    s!"\"due_ms\" = $4::bigint " ++
    s!"FROM picked " ++
    s!"WHERE j.\"id\" = picked.\"id\" AND picked.\"attempts\" >= 0 AND picked.\"attempts\" < $2::bigint " ++
    s!"AND picked.\"lease\" < 9223372036854775807 " ++
    s!"RETURNING j.\"id\", j.\"key\", j.\"work\", j.\"due_ms\", j.\"status\", j.\"attempts\", " ++
    s!"j.\"lease\", j.\"every_ms\", j.\"note\", j.\"created_at_ms\", j.\"runs\") " ++
    s!"SELECT \"id\", \"key\", \"work\", \"due_ms\", \"status\", \"attempts\", \"lease\", " ++
    s!"\"every_ms\", \"note\", \"created_at_ms\", \"runs\", 'leased'::text FROM leased " ++
    s!"UNION ALL " ++
    s!"SELECT p.\"id\", NULL::text, NULL::text, NULL::bigint, NULL::bigint, NULL::bigint, NULL::bigint, " ++
    s!"NULL::bigint, NULL::text, NULL::bigint, NULL::bigint, 'spent'::text " ++
    s!"FROM picked AS p " ++
    s!"WHERE p.\"attempts\" < 0 OR p.\"attempts\" >= $2::bigint OR p.\"lease\" >= 9223372036854775807"
  { sql
    params := [param (.int now_ms), param (.int maxAttempts), some (toString effLimit), param (.int nextDue)]
    prepare := true }

/-- Decode the tagged rows returned by `claimSkipLockedStmt` into `(leasedRows, spentIds)`.
Returns `none` if any row has an unexpected column count, tag, or value encoding. -/
def decodeClaimSkipLockedRows (table : Table) (rows : Rows) :
    Option (List Row × List Int64) :=
  rows.rows.foldlM (init := ([], [])) fun (leased, spent) row =>
    match row with
    | [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, some "leased"] => do
      let decoded ← decodeRow table [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10]
      some (leased ++ [decoded], spent)
    | [some idStr, _, _, _, _, _, _, _, _, _, _, some "spent"] => do
      let id ← decodeInt idStr
      some (leased, spent ++ [id])
    | _ => none

theorem claimSkipLockedStmt_prepare (tableName : String) (now_ms maxAttempts nextDue : Int64)
    (limit : Nat) :
    (claimSkipLockedStmt tableName now_ms maxAttempts nextDue limit).prepare = true := rfl

theorem decodeClaimSkipLockedRows_empty (table : Table) (cols : List String) :
    decodeClaimSkipLockedRows table { columns := cols, rows := [] } = some ([], []) := rfl

/-- Classify the reply to an autocommit `claimSkipLockedStmt`: unlike `classify` (which assumes
an open transaction that rolls back on disconnect), an autocommit `UPDATE ... RETURNING` may have
committed before the reply was lost, so `.unknown` and `unavailable` SQLSTATEs map to `.unknown`
(never retried). Only failures known to precede commit (`.refused .notReady`, `.refused .busy`,
`.stale _`, or a retryable SQLSTATE) are retried. -/
def claimSkipLockedAttempt {E : Type} (table : Table) :
    Reply → Attempt E (List Row × List Int64)
  | .rows r =>
    match decodeClaimSkipLockedRows table r with
    | some res => .committed res
    | none => .unknown
  | .error fields =>
    if retryable (sqlstate fields) then .conflict
    else if unavailable (sqlstate fields) then .unknown
    else .error (sqlstate fields)
  | .refused .notReady | .refused .busy | .stale _ => .dropped
  | .refused .invalid => .error "54000"
  | .tooLarge | .unknown => .unknown
  | .batchRows _ | .batchCommitted _ | .committed | .rolledBack => .error ""

/-- **An autocommit `claimSkipLockedStmt` is never retried after a possible commit**: `Retry.next`
retries only on failures known to precede commit (`.refused .notReady`, `.refused .busy`, `.stale`,
or a retryable SQLSTATE), never on `.unknown` or an `unavailable` SQLSTATE. -/
theorem claimSkipLockedAttempt_retried {E : Type} {table : Table} {r : Reply} {attempts_max n : Nat}
    (h : Retry.next attempts_max n (claimSkipLockedAttempt (E := E) table r) = none) :
    r = .refused .notReady ∨ r = .refused .busy ∨ (∃ s, r = .stale s) ∨
      ∃ fields, r = .error fields ∧ retryable (sqlstate fields) = true := by
  cases r with
  | refused why =>
    cases why with
    | notReady => exact .inl rfl
    | busy => exact .inr (.inl rfl)
    | invalid => simp [claimSkipLockedAttempt, Retry.next] at h
  | stale s => exact .inr (.inr (.inl ⟨s, rfl⟩))
  | error fields =>
    refine .inr (.inr (.inr ⟨fields, rfl, ?_⟩))
    simp only [claimSkipLockedAttempt] at h
    split at h
    · assumption
    · split at h <;> simp [Retry.next] at h
  | rows r =>
    simp only [claimSkipLockedAttempt] at h
    split at h <;> simp [Retry.next] at h
  | _ => simp [claimSkipLockedAttempt, Retry.next] at h

end Lanes.Postgres.Sql
