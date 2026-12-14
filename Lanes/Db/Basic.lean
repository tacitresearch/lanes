/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.String

/-!
# Typed tables, as values

The data of the typed store: a table has typed columns,
of 64-bit integers, bytes, text and booleans, each nullable or not; its primary key is its first
`key` columns; it declares secondary indexes, unique or not. A row is a list of values, and a
database (`Raw`) the rows of each table, sorted by primary key.

The order of values is the one PostgreSQL gives the column types the driver creates
(`Lanes/Services/Postgres/Sql.lean`): integers by value, bytes and text byte by byte (text is created
`COLLATE "C"`), `false` before `true`. Key and index columns are never `NULL` (`Table.valid`),
so that `NULL`'s place in an order and its equality never matter. PostgreSQL's text cannot hold
the character `NUL`, so a text value that does is not admitted.
-/

@[expose] public section

namespace Lanes.Db.Sql

inductive Ty where
  | int
  | bytes
  | text
  | bool
  deriving DecidableEq, Repr, Hashable

inductive Value where
  | null
  | int (i : Int64)
  | bytes (b : ByteArray)
  | text (s : String)
  | bool (b : Bool)
  deriving DecidableEq, Hashable

instance : Inhabited Value := ⟨.null⟩

instance : Repr Value where
  reprPrec
    | .null, _ => "null"
    | .int i, _ => s!"int {i}"
    | .bytes b, _ => s!"bytes {b.data.toList}"
    | .text s, _ => s!"text {s.quote}"
    | .bool b, _ => s!"bool {b}"

abbrev Row := List Value

structure Column where
  name : String
  ty : Ty
  nullable : Bool := false
  deriving DecidableEq, Repr, Hashable

/-- A secondary index, by the positions of its columns in a row. -/
structure Index where
  name : String
  columns : List Nat
  unique : Bool := false
  deriving DecidableEq, Repr, Hashable

structure Table where
  name : String
  columns : List Column
  /-- The primary key is the first `key` columns. -/
  key : Nat
  indexes : List Index := []
  /-- Whether writes to this table should be announced for live queries. -/
  live : Bool := false
  /-- Whether this table is `UNLOGGED` in PostgreSQL (cleared on database crash). -/
  unlogged : Bool := false
  deriving DecidableEq, Repr, Hashable

/-- The tables of a database. -/
abbrev Schema := List Table

namespace Value

def hasTy : Value → Ty → Bool
  | .int _, .int | .bytes _, .bytes | .bool _, .bool => true
  | .text s, .text => !s.toList.contains '\x00'
  | _, _ => false

/-- Bytes a value takes as a PostgreSQL text parameter, counting its four-byte length:
bytes are sent as `\x` and hex, and an integer takes at most 20 bytes. -/
def wireBytes : Value → Nat
  | .null => 4
  | .int _ => 24
  | .bytes b => 6 + 2 * b.size
  | .text s => 4 + s.utf8ByteSize
  | .bool _ => 5

/-- Upper bound on the uncompressed bytes a value takes in a PostgreSQL B-tree index entry,
counting its varlena header and 8-byte alignment padding. -/
private def indexBytes : Value → Nat
  | .null => 0
  | .int _ => 8
  | .bytes b => ((b.size + 4 + 7) / 8) * 8
  | .text s => ((s.utf8ByteSize + 4 + 7) / 8) * 8
  | .bool _ => 8

/-- The order of kinds, for values of different types, which no valid query compares. -/
def rank : Value → Nat
  | .null => 0
  | .int _ => 1
  | .bytes _ => 2
  | .text _ => 3
  | .bool _ => 4

def compare : Value → Value → Ordering
  | .int a, .int b => Ord.compare a.toInt b.toInt
  | .bytes a, .bytes b => Ord.compare a b
  | .text a, .text b => Ord.compare a b
  | .bool a, .bool b => Ord.compare a b
  | a, b => Ord.compare a.rank b.rank

/-- Text is compared as its UTF-8 bytes are, which are the bytes the driver sends. -/
theorem compare_text (a b : String) :
    Value.compare (.text a) (.text b) = Ord.compare a.toUTF8 b.toUTF8 := rfl

/-- Bytes, and so text, are compared as the lists of their bytes are. -/
theorem compare_bytes (a b : ByteArray) :
    Value.compare (.bytes a) (.bytes b) = Ord.compare a.data.toList b.data.toList := by
  simp [Value.compare, ← ByteArray.compare_data_data, Array.compare_eq_compare_toList]

/-- Bytes are never after bytes they begin. -/
theorem compare_bytes_prefix (a b : ByteArray) : Value.compare (.bytes a) (.bytes (a ++ b)) ≠ .gt := by
  rw [compare_bytes, ByteArray.data_append, Array.toList_append]
  induction a.data.toList with
  | nil => cases b.data.toList <;> simp [List.compare_nil_cons]
  | cons x xs ih => simpa [List.compare_cons_cons, Ordering.then_eq_gt] using ih

end Value

/-- Rows, or keys, compared column by column. -/
def compareRows : Row → Row → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => (Value.compare a b).then (compareRows as bs)

def Column.admits (c : Column) : Value → Bool
  | .null => c.nullable
  | v => v.hasTy c.ty

/-- A name PostgreSQL takes as it is: lowercase letters, digits and `_`, not starting with a
digit, at most 63 bytes. -/
def identifier (s : String) : Bool :=
  !s.isEmpty && s.length ≤ 63 && (s.toList.all fun c => c.isLower || c.isDigit || c == '_')
    && s.toList.head?.any (fun c => !c.isDigit)

/-- Column names reserved by PostgreSQL system columns on every table. -/
def reservedColumns : List String := ["xmin", "xmax", "ctid", "cmin", "cmax", "tableoid"]

def Index.project (i : Index) (r : Row) : Row := i.columns.map fun n => r.getD n .null

namespace Table

/-- The most uncompressed bytes a primary key or index entry may take in a PostgreSQL B-tree
page (1/3 of an 8 KiB page, `BTMaxItemSize`). -/
def indexBytes_max : Nat := 2704

/-- The most wire bytes a row and its key and unique-index parameters may take in one PostgreSQL
`Bind` message, below `Conn.Config.message_max` (1 MiB). -/
def rowBytes_max : Nat := 1000000

/-- Upper bound on the uncompressed bytes of a B-tree index tuple holding `vals`. -/
private def indexBytes (vals : Row) : Nat :=
  8 + (vals.map Value.indexBytes).sum

variable (t : Table)

def keyOf (r : Row) : Row := r.take t.key

/-- Upper bound on the parameter wire bytes of writing `r` to `t` (the row, its key, and each
unique index's guard parameters). -/
def rowBytes (r : Row) : Nat :=
  let base := (r.map Value.wireBytes).sum
  let key := ((t.keyOf r).map Value.wireBytes).sum
  let uniques := (t.indexes.filter (·.unique)).map fun i =>
    key + 2 * ((i.project r).map Value.wireBytes).sum
  base + key + uniques.sum

@[no_expose] def fitsBounds (r : Row) : Bool :=
  t.rowBytes r ≤ rowBytes_max
    && indexBytes (t.keyOf r) ≤ indexBytes_max
    && t.indexes.all fun i => indexBytes (i.project r) ≤ indexBytes_max

def admits (r : Row) : Bool :=
  r.length == t.columns.length && (t.columns.zip r).all (fun (c, v) => c.admits v)
    && t.fitsBounds r

/-- Whether the column at position `n` is there and never `NULL`. -/
def required (n : Nat) : Bool := t.columns[n]?.any (!·.nullable)

/-- The cells a scan or a key read may name: the key's and every index's columns. -/
def named (n : Nat) : Bool := n < t.key || t.indexes.any (·.columns.contains n)

def valid : Bool :=
  identifier t.name && t.columns.all (fun c => identifier c.name && !reservedColumns.contains c.name)
    && (t.columns.map (·.name)).eraseDups.length == t.columns.length
    && 0 < t.key && t.key ≤ t.columns.length && (List.range t.key).all t.required
    && t.indexes.all (fun i => identifier i.name && t.name.length + 1 + i.name.length ≤ 63
        && !i.columns.isEmpty && i.columns.all (fun n => if i.unique then t.required n else n < t.columns.length))
    && (t.indexes.map (·.name)).eraseDups.length == t.indexes.length

/-- Whether key values have the key columns' types and fit one wire message. -/
def admitsKey (key : Row) : Bool :=
  key.length == t.key && ((t.columns.take t.key).zip key).all (fun (c, v) => c.admits v)
    && (key.map Value.wireBytes).sum ≤ rowBytes_max

end Table

/-- Whether every table in `schema` is valid and table names are distinct. -/
def Schema.valid (schema : Schema) : Bool :=
  schema.all (·.valid)
    && (schema.map (·.name)).eraseDups.length == schema.length

/-- The names of the tables of `schema` marked `live`, in order: what `/_lanes/live` watches
unless `App.Config.liveTables` lists others. -/
def Schema.liveTables (schema : Schema) : List String :=
  (schema.filter (·.live)).map (·.name)

/-- A name is a live table's exactly when a table of that name in `schema` is marked `live`. -/
theorem Schema.mem_liveTables (schema : Schema) (name : String) :
    name ∈ schema.liveTables ↔ ∃ t ∈ schema, t.live = true ∧ t.name = name := by
  simp [liveTables, and_assoc]

@[simp] theorem Schema.liveTables_nil : Schema.liveTables [] = [] := rfl

@[simp] theorem Schema.liveTables_cons (t : Table) (rest : Schema) :
    Schema.liveTables (t :: rest) = if t.live then t.name :: rest.liveTables else rest.liveTables := by
  by_cases h : t.live <;> simp [liveTables, h]

/-- A raw untyped database state: the rows of each table, by its name, sorted by primary key, one per key. -/
structure State where
  tables : List (String × List Row) := []
  deriving DecidableEq, Hashable

namespace State

def empty (schema : Schema) : State := { tables := schema.map (·.name, []) }

def rows (db : State) (name : String) : List Row := (db.tables.lookup name).getD []

def holds (db : State) (name : String) : Bool := db.tables.any (·.1 == name)

/-- The rows of the table `name`, replaced; a database that does not hold it is left as it was. -/
def setRows (db : State) (name : String) (rows : List Row) : State :=
  { tables := db.tables.map fun (n, rs) => if n == name then (n, rows) else (n, rs) }

/-- The database without table `name`. -/
def drop (db : State) (name : String) : State :=
  { tables := db.tables.filter (·.1 != name) }

/-- The database with table `oldName` renamed to `newName`. If `oldName` is not held or equals
`newName`, the database is left as it was. -/
def rename (db : State) (oldName newName : String) : State :=
  if oldName == newName || !db.holds oldName then db
  else
    { tables := (db.tables.filter (·.1 != newName)).map fun (n, rs) =>
        if n == oldName then (newName, rs) else (n, rs) }

/-- The database after a crash: every table declared `unlogged` in `schema` is emptied. -/
def clearUnlogged (db : State) (schema : Schema) : State :=
  { tables := db.tables.map fun (n, rs) =>
      if schema.any (fun t => t.unlogged && t.name == n) then (n, []) else (n, rs) }

theorem holds_clearUnlogged (db : State) (schema : Schema) (name : String) :
    (db.clearUnlogged schema).holds name = db.holds name := by
  unfold clearUnlogged holds
  rw [List.any_map]
  congr 1
  funext p
  rcases p with ⟨n, rs⟩
  dsimp only [Function.comp_apply]
  split <;> rfl

theorem rows_clearUnlogged (db : State) (schema : Schema) (name : String) :
    (db.clearUnlogged schema).rows name =
      if schema.any (fun t => t.unlogged && t.name == name) then [] else db.rows name := by
  unfold clearUnlogged rows
  induction db.tables with
  | nil => split <;> rfl
  | cons p rest ih =>
    rcases p with ⟨n, rs⟩
    by_cases hnm : name = n
    · subst hnm
      have hb : (name == name) = true := beq_self_eq_true name
      cases hu : schema.any (fun t => t.unlogged && t.name == name) with
      | false => simp only [List.map_cons, hu, Bool.false_eq_true, ↓reduceIte, List.lookup_cons, hb]
      | true => simp only [List.map_cons, hu, ↓reduceIte, List.lookup_cons, hb]; rfl
    · have hb : (name == n) = false := beq_eq_false_iff_ne.mpr hnm
      cases hu : schema.any (fun t => t.unlogged && t.name == n) with
      | false =>
        simp only [List.map_cons, hu, Bool.false_eq_true, ↓reduceIte, List.lookup_cons, hb]
        exact ih
      | true =>
        simp only [List.map_cons, hu, ↓reduceIte, List.lookup_cons, hb]
        exact ih

end State

end Lanes.Db.Sql
