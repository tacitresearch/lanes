/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Sqlite.Sql
public import Lanes.Db.DbM
public import Lanes.Db.Migration
public import Lanes.Lib.Crypto.Digest

/-!
What SQLite as a store decides, pure, so that `Lanes/Services/Sqlite/IO/Database.lean` only
performs.

- **Two tables of the store's own**, which belong to no schema and `tablesDiff` leaves out:
  `lanes_migrations`, the migrations run with the hash of each one's text (`migrationSteps`, which
  refuses a start when a migration that ran has changed), and `lanes_ids`, the store's one source of ids.
- **Ids.** `lanes_ids` holds one row: the first id no call was given. `take` moves it past a
  block in a transaction of its own, which commits before any id of the block is given, so no
  block is given twice in any life of a file. A database in memory begins it where `seed` says.
- **The tables.** `catalogQuery` reads each table's columns, in order, with their types, whether
  they may be `NULL`, and their places in the primary key. `tablesDiff` compares them with the
  tables a program declares, as PostgreSQL's are compared (`Postgres.Sql.tablesDiff`): columns
  by name, type and nullability, then the key, not the indexes.
-/

@[expose] public section

namespace Lanes.Sqlite.Store

open Lanes.Db

private def migrationsTable : String := "lanes_migrations"

@[no_expose] def migrationsCreate : String :=
  s!"CREATE TABLE IF NOT EXISTS {migrationsTable} (name TEXT COLLATE BINARY NOT NULL PRIMARY KEY, sha256 TEXT) STRICT"

/-- Whether the table of migrations has the column of hashes: a file whose migrations ran before
hashes were recorded has none. -/
@[no_expose] def hashColumnQuery : String :=
  s!"SELECT count(*) FROM pragma_table_info('{migrationsTable}') WHERE name = 'sha256'"

def hashColumn (rows : Array (Array Value)) : Option Bool :=
  match rows.toList.map (·.toList) with
  | [[Value.int 1]] => some true
  | [[Value.int 0]] => some false
  | _ => none

@[no_expose] def migrationsRead (hashColumn : Bool) : String :=
  s!"SELECT name, {if hashColumn then "sha256" else "NULL"} FROM {migrationsTable}"

/-- Each migration recorded, with its hash if one was recorded; `none` if a row is not of that
shape. -/
private def recordedOf (rows : Array (Array Value)) : Option (List (String × Option String)) :=
  rows.toList.mapM fun row => match row.toList with
    | [.text name, .text hash] => some (name, some hash)
    | [.text name, .null] => some (name, none)
    | _ => none

/-- What a start sends for its migrations (`Db.Migration.plan`), each statement with what it is
and its parameters: the column of hashes if it is missing, the hash of each migration recorded
without one, then each migration not yet run and its record. Or why the start is refused. -/
@[no_expose] def migrationSteps (hashColumn : Bool) (rows : Array (Array Value)) (files : List (String × String)) :
    Except (List String) (List (String × String × Array Value)) :=
  match recordedOf rows with
  | none => .error [s!"{migrationsTable} holds a row not of a name and a hash"]
  | some recorded =>
    match Migration.plan Sha256.hexOf recorded files with
    | .refused why => .error why
    | .run fill pending =>
      .ok ((if hashColumn then [] else
          [("the hash column", s!"ALTER TABLE {migrationsTable} ADD COLUMN sha256 TEXT", #[])])
        ++ fill.map (fun (name, hash) =>
          (name, s!"UPDATE {migrationsTable} SET sha256 = ?2 WHERE name = ?1", #[.text name, .text hash]))
        ++ pending.flatMap fun (name, text) =>
          (MigrationText.statements text).map (fun sql => (s!"{name}: {sql}", sql, #[]))
            ++ [(name, s!"INSERT INTO {migrationsTable} (name, sha256) VALUES (?1, ?2)",
              #[.text name, .text (Sha256.hexOf text)])])

/-- Compile typed `Migration`s (including `Migration.ofOps`) into `(name, sqliteSqlText)` files
in name-sorted order, threading the evolving `Schema` through each migration. -/
def migrationFiles (ms : List Migration) (before : Schema := []) : List (String × String) :=
  let sorted := ms.mergeSort fun a b => decide (a.name ≤ b.name)
  let rec go (schema : Schema) : List Migration → List (String × String)
    | [] => []
    | m :: rest => m.sqliteFile schema :: go (m.schema schema) rest
  go before sorted

/-! ## Ids -/

def idsTable : Table :=
  { name := "lanes_ids", key := 1, columns := [{ name := "id", ty := .int }, { name := "next", ty := .int }] }

structure IdRow where
  id : Int64
  next : Int64
  deriving DecidableEq, Repr

private def idsOf : TableOf IdRow where
  table := idsTable
  toRow r := [.int r.id, .int r.next]
  ofRow
    | [.int id, .int next] => some { id, next }
    | _ => none
  ofRow_toRow _ := rfl

private def idsKey : KeyOf idsOf Int64 where
  encode i := [.int i]
  decode
    | [.int i] => some i
    | _ => none
  keyOf r := r.id
  decode_encode _ := rfl
  encode_decode {r k} h := by cases r with | nil => cases h | cons v rs => cases v <;> cases rs <;> simp_all
  encode_keyOf _ := rfl

@[no_expose] def idsCodec : TableCodec Int64 IdRow where
  of := idsOf
  key := idsKey
  toRow_of_ofRow {r v} h := by
    dsimp only [idsOf] at h
    split at h
    · cases h; rfl
    · cases h

abbrev IdsDb := OneTable idsCodec

private def ids : TableRef IdsDb Int64 IdRow := OneTable.ref idsCodec

/-- Put the first id at `first`, if the table holds no row. -/
@[no_expose] def seed (first : Nat) : TxnM IdsDb String Unit := do
  discard <| ids.insert { id := 0, next := Int64.ofNat first }

/-- Take `block` ids: the first of them, the row moved past them. It aborts when the row is not
there, or when the ids would pass `Int64.maxValue`. -/
@[no_expose] def take (block : Nat) : TxnM IdsDb String Nat := do
  match ← ids.get 0 with
  | none => DbM.abort "the source of ids holds no row"
  | some row =>
    if 0 < row.next.toInt ∧ row.next.toInt + block ≤ Int64.maxValue.toInt then
      if ← ids.replace { id := 0, next := Int64.ofInt (row.next.toInt + block) } then
        pure row.next.toInt.toNat
      else DbM.abort "the source of ids was not moved"
    else DbM.abort "the source of ids is spent"

/-! ## The tables -/

def catalogQuery : String :=
  "SELECT m.name, p.name, p.type, p.\"notnull\", p.pk, p.dflt_value FROM sqlite_schema AS m JOIN pragma_table_info(m.name) AS p WHERE m.type = 'table' ORDER BY m.name, p.cid"

/-- One column of a table, as the catalog says. -/
structure Held where
  table : String
  column : String
  type : String
  nullable : Bool
  /-- Its place in the primary key, from 1; 0 if it is not in the key. -/
  key : Nat
  /-- Whether the column declares a `DEFAULT` value (`dflt_value IS NOT NULL`). -/
  hasDefault : Bool := false
  deriving DecidableEq, Repr

def readCatalog (rows : Array (Array Value)) : Option (List Held) :=
  rows.toList.mapM fun row => match row.toList with
    | [.text table, .text column, .text type, .int notnull, .int key] =>
      some { table, column, type := type.toUpper, nullable := notnull == 0, key := key.toInt.toNat }
    | [.text table, .text column, .text type, .int notnull, .int key, dflt] =>
      some { table, column, type := type.toUpper, nullable := notnull == 0, key := key.toInt.toNat,
             hasDefault := dflt != .null }
    | _ => none

/-- How the tables `schema` declares differ from those the catalog holds: a table missing, a
column missing or not declared, or another key. A table the schema does not name is left out,
as another application's may share the file. When `allowExtraColumns` is true (opt-in for rolling
deploys), extra nullable or defaulted columns on declared tables are accepted while missing
declared columns, type/nullability mismatches, and key mismatches are still refused. -/
def tablesDiff (schema : Schema) (held : List Held) (allowExtraColumns : Bool := false) : List String :=
  schema.flatMap fun t =>
    let ours := held.filter (·.table == t.name)
    if ours.isEmpty then [s!"table missing: {t.name}"]
    else
      let want := t.columns.map fun c => (c.name, Sql.catalogType c.ty, c.nullable)
      let got := ours.map fun h => (h.column, h.type, h.nullable)
      let render := fun ((n, ty, nullable) : String × String × Bool) =>
        s!"{t.name}, {n}, {ty}, {if nullable then "NULL" else "NOT NULL"}"
      let key := (ours.filter (0 < ·.key)).mergeSort (fun a b => decide (a.key ≤ b.key)) |>.map (·.column)
      let declared := (t.columns.take t.key).map (·.name)
      let missing := (want.filter (!got.contains ·)).map (s!"column missing: " ++ render ·)
      let extra := ours.filterMap fun h =>
        let tup := (h.column, h.type, h.nullable)
        if want.contains tup then none
        else if allowExtraColumns && !t.columns.any (·.name == h.column) && (h.nullable || h.hasDefault) then
          none
        else some ("column not declared: " ++ render tup)
      missing ++ extra
        ++ (if key == declared then []
            else [s!"key of {t.name}: ({", ".intercalate key}), declared ({", ".intercalate declared})"])

/-- The collation of each column of an index of a table, the primary key's included: of a
table without rowid, every column's. -/
def collationsQuery : String :=
  "SELECT m.name, x.name, x.coll FROM sqlite_schema AS m JOIN pragma_index_list(m.name) AS l JOIN pragma_index_xinfo(l.name) AS x WHERE m.type = 'table' AND x.cid >= 0 AND x.name IS NOT NULL"

/-- The columns of the tables `schema` declares that an index compares otherwise than byte by
byte, as `Value.compare` does: a key, an index or a unique guard would then find another row. -/
def collationsDiff (schema : Schema) (rows : Array (Array Value)) : List String :=
  (rows.toList.filterMap fun row => match row.toList with
    | [.text table, .text column, .text coll] =>
      if schema.any (·.name == table) && coll.toUpper != "BINARY" then
        some s!"column {table}.{column} is compared by the collation {coll}, not BINARY"
      else none
    | _ => none).eraseDups

/-- Secondary and unique indexes of every table in the catalog (excluding primary keys; non-unique
partial indexes are filtered with `l.partial = 0` while all unique indexes—including partial and
expression unique indexes—are returned so `indexesDiff` rejects undeclared uniqueness constraints). -/
def indexesQuery : String :=
  "SELECT m.name, l.name, l.\"unique\", l.partial, x.seqno, x.name FROM sqlite_schema AS m JOIN pragma_index_list(m.name) AS l JOIN pragma_index_info(l.name) AS x WHERE m.type = 'table' AND l.origin != 'pk' AND (l.partial = 0 OR l.\"unique\" != 0) ORDER BY m.name, l.name, x.seqno"

/-- One non-primary index read from SQLite's catalog. -/
structure HeldIndex where
  table : String
  name : String
  unique : Bool
  columns : List String
  isPartial : Bool := false
  isExpression : Bool := false
  deriving DecidableEq, Repr

/-- Group catalog index column rows into one `HeldIndex` per `(table, index)`. -/
def readIndexes (rows : Array (Array Value)) : Option (List HeldIndex) := do
  let entries ← rows.toList.mapM fun row => match row.toList with
    | [.text table, .text name, .int uniq, .int part, .int _, .text col] =>
      some (table, name, uniq != 0, part != 0, some col)
    | [.text table, .text name, .int uniq, .int part, .int _, .null] =>
      some (table, name, uniq != 0, part != 0, none)
    | _ => none
  let rec group (acc : List HeldIndex) : List (String × String × Bool × Bool × Option String) → List HeldIndex
    | [] => acc.reverse
    | (table, name, unique, part, colOpt) :: rest =>
      let (cols, isExpr) := match colOpt with
        | some col => ([col], false)
        | none => ([], true)
      match acc with
      | cur :: more =>
        if cur.table == table && cur.name == name then
          group ({ cur with columns := cur.columns ++ cols, isExpression := cur.isExpression || isExpr } :: more) rest
        else
          group ({ table, name, unique, columns := cols, isPartial := part, isExpression := isExpr } :: acc) rest
      | [] => group [{ table, name, unique, columns := cols, isPartial := part, isExpression := isExpr }] rest
  return group [] entries

/-- How the secondary and unique indexes `schema` declares differ from those the catalog holds:
every declared index must exist as a plain (non-partial, non-expression) index with exact column
order and exact uniqueness (a `UNIQUE` index does not stand in for a declared non-unique index),
and no undeclared `UNIQUE` index (plain, partial, or expression) may exist on any declared table. -/
def indexesDiff (schema : Schema) (held : List HeldIndex) : List String :=
  schema.flatMap fun t =>
    let ours := held.filter (·.table == t.name)
    let wantColsOf (i : Index) : List String :=
      i.columns.map fun n => (t.columns[n]?.map (·.name)).getD ""
    let missing := t.indexes.filterMap fun i =>
      let wantCols := wantColsOf i
      let matched := ours.any fun h =>
        !h.isPartial && !h.isExpression && h.columns == wantCols && h.unique == i.unique
      if matched then none
      else
        let kind := if i.unique then "unique index" else "index"
        some s!"{kind} missing: {t.name}.{i.name} ({", ".intercalate wantCols})"
    let declaredUniques := (t.indexes.filter (·.unique)).map wantColsOf
    let extraUniques := ours.filterMap fun h =>
      if !h.unique then none
      else if !h.isPartial && !h.isExpression && declaredUniques.contains h.columns then none
      else if h.isPartial && !h.isExpression && declaredUniques.contains h.columns
          && !(ours.any fun h' => !h'.isPartial && !h'.isExpression && h'.unique && h'.columns == h.columns) then
        none
      else
        let detail :=
          if h.isPartial && h.isExpression then " (partial, expression)"
          else if h.isPartial then " (partial)"
          else if h.isExpression then " (expression)"
          else ""
        some s!"unique index not declared: {t.name}.{h.name} ({", ".intercalate h.columns}){detail}"
    missing ++ extraUniques

/-- Foreign keys of every table in the catalog (`PRAGMA foreign_key_list`). -/
def foreignKeysQuery : String :=
  "SELECT m.name, f.id, f.seq, f.\"table\", f.\"from\", f.\"to\", f.on_delete FROM sqlite_schema AS m JOIN pragma_foreign_key_list(m.name) AS f WHERE m.type = 'table' ORDER BY m.name, f.id, f.seq"

/-- One foreign-key constraint read from `pragma_foreign_key_list`. -/
structure HeldForeignKey where
  table : String
  id : Int64
  refTable : String
  columns : List String
  refColumns : List String
  onDelete : String
  deriving DecidableEq, Repr

/-- Group catalog foreign-key rows into one `HeldForeignKey` per `(table, id)`. -/
def readForeignKeys (rows : Array (Array Value)) : Option (List HeldForeignKey) := do
  let entries ← rows.toList.mapM fun row => match row.toList with
    | [.text table, .int id, .int _, .text refTable, .text fromCol, .text toCol, .text onDel] =>
      some (table, id, refTable, fromCol, toCol, onDel)
    | _ => none
  let rec group (acc : List HeldForeignKey) :
      List (String × Int64 × String × String × String × String) → List HeldForeignKey
    | [] => acc.reverse
    | (table, id, refTable, fromCol, toCol, onDel) :: rest =>
      match acc with
      | cur :: more =>
        if cur.table == table && cur.id == id then
          group ({ cur with columns := cur.columns ++ [fromCol],
                            refColumns := cur.refColumns ++ [toCol] } :: more) rest
        else
          group ({ table, id, refTable, columns := [fromCol], refColumns := [toCol],
                   onDelete := onDel } :: acc) rest
      | [] =>
        group [{ table, id, refTable, columns := [fromCol], refColumns := [toCol],
                 onDelete := onDel }] rest
  return group [] entries

/-- Verify declared foreign keys of `schema` against `PRAGMA foreign_key_list` metadata. -/
def foreignKeysDiff (schema : Schema) (held : List HeldForeignKey) : List String :=
  schema.flatMap fun t =>
    let ours := held.filter (·.table == t.name)
    t.foreignKeys.filterMap fun fk =>
      let wantCols := fk.columns.map fun n => (t.columns[n]?.map (·.name)).getD ""
      let wantDel := Ddl.onDeleteSql fk.onDelete
      let matched := ours.any fun h =>
        h.refTable == fk.refTable && h.columns == wantCols && h.refColumns == fk.refColumns
          && h.onDelete.toUpper == wantDel
      if matched then none
      else some s!"foreign key missing: {t.name} ({", ".intercalate wantCols}) -> {fk.refTable} ({", ".intercalate fk.refColumns}) ON DELETE {wantDel}"

/-- Each table's `WITHOUT ROWID` and `STRICT` flags together with its `CREATE TABLE` SQL. -/
def tableDefsQuery : String :=
  "SELECT l.name, l.wr, l.strict, m.sql FROM pragma_table_list AS l JOIN sqlite_schema AS m ON m.type = 'table' AND m.name = l.name WHERE l.schema = 'main' AND l.type = 'table' ORDER BY l.name"

/-- Table-level metadata read from `pragma_table_list` and `sqlite_schema`. -/
structure HeldTable where
  table : String
  withoutRowid : Bool
  strict : Bool
  sql : String
  deriving DecidableEq, Repr

def readTables (rows : Array (Array Value)) : Option (List HeldTable) :=
  rows.toList.mapM fun row => match row.toList with
    | [.text table, .int wr, .int strict, .text sql] =>
      some { table, withoutRowid := wr != 0, strict := strict != 0, sql }
    | _ => none

/-- Normalize a SQLite DDL snippet: strip comments and identifier quotes, space punctuation, and
collapse whitespace so canonical clauses (matching `Ddl.sqliteColumn`) compare directly. -/
private def normSqlWords (sql : String) : List String := Id.run do
  let cs := sql.toList.toArray
  let mut words : Array String := #[]
  let mut buf : Array Char := #[]
  let mut i := 0
  let flush (w : Array String) (b : Array Char) :=
    if b.isEmpty then (w, b) else (w.push (String.ofList b.toList), #[])
  while i < cs.size do
    let c := cs[i]!
    if c == '-' && cs[i + 1]? == some '-' then
      (words, buf) := flush words buf; i := i + 2
      while i < cs.size && cs[i]! != '\n' do i := i + 1
    else if c == '/' && cs[i + 1]? == some '*' then
      (words, buf) := flush words buf; i := i + 2
      while i + 1 < cs.size && !(cs[i]! == '*' && cs[i + 1]! == '/') do i := i + 1
      i := i + 2
    else if c == '\'' then
      (words, buf) := flush words buf; i := i + 1
      while i < cs.size do
        if cs[i]! == '\'' then
          if cs[i + 1]? == some '\'' then i := i + 2 else i := i + 1; break
        else i := i + 1
      words := words.push "''"
    else if c == '(' || c == ')' || c == ',' || c == '=' then
      (words, buf) := flush words buf; words := words.push (String.singleton c); i := i + 1
    else if c.isWhitespace || c == '"' || c == '`' || c == '[' || c == ']' then
      (words, buf) := flush words buf; i := i + 1
    else
      buf := buf.push c; i := i + 1
  (words, buf) := flush words buf
  return words.toList

/-- Split top-level comma-separated clauses inside the outer `(...)` of a `CREATE TABLE` DDL. -/
private def tableClauses (sql : String) : List (List String) := Id.run do
  let body := (normSqlWords sql).dropWhile (· != "(") |>.drop 1
  let mut items : Array (List String) := #[]
  let mut cur : Array String := #[]
  let mut depth := 0
  for w in body do
    if w == "(" then depth := depth + 1; cur := cur.push w
    else if w == ")" then
      if depth == 0 then items := items.push cur.toList; break
      else depth := depth - 1; cur := cur.push w
    else if w == "," && depth == 0 then items := items.push cur.toList; cur := #[]
    else cur := cur.push w
  return items.toList

/-- Whether `sql` contains a boolean `CHECK` constraint for `col` (matching `Ddl.sqliteColumn`). -/
private def hasBoolCheck (sql col : String) : Bool :=
  let flat := " ".intercalate ((normSqlWords sql).map String.toUpper)
  let c := col.toUpper
  let pats := [
    s!"CHECK ( {c} IN ( 0 , 1 ) )", s!"CHECK ( {c} IN ( 1 , 0 ) )",
    s!"CHECK ( ( {c} IN ( 0 , 1 ) ) )", s!"CHECK ( ( {c} IN ( 1 , 0 ) ) )",
    s!"CHECK ( {c} = 0 OR {c} = 1 )", s!"CHECK ( {c} = 1 OR {c} = 0 )" ]
  pats.any fun p => (flat.splitOn p).length > 1

/-- If column `col` in `sql` declares a top-level collation other than `BINARY`, return it. -/
private def nonBinaryCollation (sql col : String) : Option String :=
  let heads := ["CONSTRAINT", "PRIMARY", "UNIQUE", "CHECK", "FOREIGN"]
  match (tableClauses sql).find? fun
      | first :: _ => !heads.contains first.toUpper && first.toUpper == col.toUpper
      | [] => false with
  | none => none
  | some (_ :: rest) => Id.run do
    let arr := rest.toArray
    let mut depth := 0
    let mut lastColl : Option String := none
    for h : i in [0:arr.size] do
      let w := arr[i]
      if w == "(" then depth := depth + 1
      else if w == ")" then depth := depth - 1
      else if depth == 0 && w.toUpper == "COLLATE" then
        if let some name := arr[i + 1]? then lastColl := some name
    lastColl.filter (·.toUpper != "BINARY")
  | some [] => none

/-- Verify table options (`STRICT`, `WITHOUT ROWID`), boolean `CHECK` constraints, and `TEXT`
column collations (including non-indexed columns) against `schema`. -/
@[no_expose] def tableDefsDiff (schema : Schema) (held : List HeldTable) : List String :=
  schema.flatMap fun t =>
    match held.find? (·.table == t.name) with
    | none => []
    | some h =>
      let optDiffs :=
        (if h.strict then [] else [s!"table {t.name} is not STRICT"])
          ++ (if h.withoutRowid then [] else [s!"table {t.name} is not WITHOUT ROWID"])
      let boolDiffs := t.columns.filterMap fun c =>
        if c.ty == .bool && !hasBoolCheck h.sql c.name then
          some s!"boolean column {t.name}.{c.name} lacks CHECK ({c.name} IN (0, 1))"
        else none
      let textDiffs := t.columns.filterMap fun c =>
        if c.ty == .text then
          (nonBinaryCollation h.sql c.name).map fun coll =>
            s!"column {t.name}.{c.name} is compared by the collation {coll}, not BINARY"
        else none
      optDiffs ++ boolDiffs ++ textDiffs

/-- What a connection is set to before its first call, and the answer each must give: foreign-key
enforcement on every connection (`foreign_keys` 1), plus for files write-ahead logging so readers
wait for no writer and every commit reaches disk before it is answered (`synchronous` 2, `FULL`). -/
def pragmas (memory : Bool) : List (String × Option (Array (Array Value))) :=
  let fk := [("PRAGMA foreign_keys = ON", none), ("PRAGMA foreign_keys", some #[#[.int 1]])]
  if memory then fk
  else fk ++ [("PRAGMA journal_mode = WAL", some #[#[.text "wal"]]), ("PRAGMA synchronous = FULL", none),
    ("PRAGMA synchronous", some #[#[.int 2]])]

end Lanes.Sqlite.Store
