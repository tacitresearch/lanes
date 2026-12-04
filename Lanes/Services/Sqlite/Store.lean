/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Sqlite.Sql
public import Lanes.Db.Txn
public import Lanes.Db.Migration
public import Lanes.Lib.Crypto.Digest

/-!
What SQLite as a store decides, pure, so that `Lanes/Services/Sqlite/IO/Database.lean` only
performs (rule 3.9).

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

def migrationsTable : String := "lanes_migrations"

def migrationsCreate : String :=
  s!"CREATE TABLE IF NOT EXISTS {migrationsTable} (name TEXT COLLATE BINARY NOT NULL PRIMARY KEY, sha256 TEXT) STRICT"

/-- Whether the table of migrations has the column of hashes: a file whose migrations ran before
hashes were recorded has none. -/
def hashColumnQuery : String :=
  s!"SELECT count(*) FROM pragma_table_info('{migrationsTable}') WHERE name = 'sha256'"

def hashColumn (rows : Array (Array Value)) : Option Bool :=
  match rows.toList.map (·.toList) with
  | [[Value.int 1]] => some true
  | [[Value.int 0]] => some false
  | _ => none

def migrationsRead (hashColumn : Bool) : String :=
  s!"SELECT name, {if hashColumn then "sha256" else "NULL"} FROM {migrationsTable}"

/-- Each migration recorded, with its hash if one was recorded; `none` if a row is not of that
shape. -/
def recordedOf (rows : Array (Array Value)) : Option (List (String × Option String)) :=
  rows.toList.mapM fun row => match row.toList with
    | [.text name, .text hash] => some (name, some hash)
    | [.text name, .null] => some (name, none)
    | _ => none

/-- What a start sends for its migrations (`Db.Migration.plan`), each statement with what it is
and its parameters: the column of hashes if it is missing, the hash of each migration recorded
without one, then each migration not yet run and its record. Or why the start is refused. -/
def migrationSteps (hashColumn : Bool) (rows : Array (Array Value)) (files : List (String × String)) :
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

/-! ## Ids -/

def idsTable : Table :=
  { name := "lanes_ids", key := 1, columns := [{ name := "id", ty := .int }, { name := "next", ty := .int }] }

/-- Put the first id at `first`, if the table holds no row. -/
def seed (first : Nat) : Txn Unit := do
  discard <| Txn.insert idsTable [.int 0, .int (Int64.ofNat first)]

/-- Take `block` ids: the first of them, the row moved past them. It aborts when the row is not
there, or when the ids would pass `Int64.maxValue`. -/
def take (block : Nat) : Txn Nat := do
  match ← Txn.get idsTable [.int 0] with
  | some [.int 0, .int next] =>
    if 0 < next.toInt ∧ next.toInt + block ≤ Int64.maxValue.toInt then
      if ← Txn.update idsTable [.int 0, .int (Int64.ofInt (next.toInt + block))] then
        return next.toInt.toNat
      else Txn.abort "the source of ids was not moved"
    else Txn.abort "the source of ids is spent"
  | _ => Txn.abort "the source of ids holds no row"

/-! ## The tables -/

def catalogQuery : String :=
  "SELECT m.name, p.name, p.type, p.\"notnull\", p.pk FROM sqlite_schema AS m JOIN pragma_table_info(m.name) AS p WHERE m.type = 'table' ORDER BY m.name, p.cid"

/-- One column of a table, as the catalog says. -/
structure Held where
  table : String
  column : String
  type : String
  nullable : Bool
  /-- Its place in the primary key, from 1; 0 if it is not in the key. -/
  key : Nat
  deriving DecidableEq, Repr

def readCatalog (rows : Array (Array Value)) : Option (List Held) :=
  rows.toList.mapM fun row => match row.toList with
    | [.text table, .text column, .text type, .int notnull, .int key] =>
      some { table, column, type := type.toUpper, nullable := notnull == 0, key := key.toInt.toNat }
    | _ => none

/-- How the tables `schema` declares differ from those the catalog holds: a table missing, a
column missing or not declared, or another key. A table the schema does not name is left out,
as another application's may share the file. -/
def tablesDiff (schema : Schema) (held : List Held) : List String :=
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
      (want.filter (!got.contains ·)).map (s!"column missing: " ++ render ·)
        ++ (got.filter (!want.contains ·)).map (s!"column not declared: " ++ render ·)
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

/-- Secondary and unique indexes of every table in the catalog (excluding the primary key). -/
def indexesQuery : String :=
  "SELECT m.name, l.name, l.\"unique\", x.seqno, x.name FROM sqlite_schema AS m JOIN pragma_index_list(m.name) AS l JOIN pragma_index_info(l.name) AS x WHERE m.type = 'table' AND l.origin != 'pk' AND x.name IS NOT NULL ORDER BY m.name, l.name, x.seqno"

/-- One non-primary index read from SQLite's catalog. -/
structure HeldIndex where
  table : String
  name : String
  unique : Bool
  columns : List String
  deriving DecidableEq, Repr

/-- Group catalog index column rows into one `HeldIndex` per `(table, index)`. -/
def readIndexes (rows : Array (Array Value)) : Option (List HeldIndex) := do
  let entries ← rows.toList.mapM fun row => match row.toList with
    | [.text table, .text name, .int uniq, .int _, .text col] =>
      some (table, name, uniq != 0, col)
    | _ => none
  let rec group (acc : List HeldIndex) : List (String × String × Bool × String) → List HeldIndex
    | [] => acc.reverse
    | (table, name, unique, col) :: rest =>
      match acc with
      | cur :: more =>
        if cur.table == table && cur.name == name then
          group ({ cur with columns := cur.columns ++ [col] } :: more) rest
        else
          group ({ table, name, unique, columns := [col] } :: acc) rest
      | [] => group [{ table, name, unique, columns := [col] }] rest
  return group [] entries

/-- How the secondary and unique indexes `schema` declares differ from those the catalog holds. -/
def indexesDiff (schema : Schema) (held : List HeldIndex) : List String :=
  schema.flatMap fun t =>
    let ours := held.filter (·.table == t.name)
    t.indexes.filterMap fun i =>
      let wantCols := i.columns.map fun n => (t.columns[n]?.map (·.name)).getD ""
      let matched := ours.any fun h =>
        h.columns == wantCols && (!i.unique || h.unique)
      if matched then none
      else
        let kind := if i.unique then "unique index" else "index"
        some s!"{kind} missing: {t.name}.{i.name} ({", ".intercalate wantCols})"

/-- What a connection to a file is set to before its first call, and the answer each must give:
write-ahead logging, so that a reader waits for no writer, and every commit on the disk before
it is answered (`synchronous` 2, `FULL`). -/
def pragmas (memory : Bool) : List (String × Option (Array (Array Value))) :=
  if memory then []
  else [("PRAGMA journal_mode = WAL", some #[#[.text "wal"]]), ("PRAGMA synchronous = FULL", none),
    ("PRAGMA synchronous", some #[#[.int 2]])]

end Lanes.Sqlite.Store
