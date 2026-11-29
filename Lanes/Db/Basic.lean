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
database (`Db`) the rows of each table, sorted by primary key.

The order of values is the one PostgreSQL gives the column types the driver creates
(`Lanes/Services/Postgres/Sql.lean`): integers by value, bytes and text byte by byte (text is created
`COLLATE "C"`), `false` before `true`. Key and index columns are never `NULL` (`Table.valid`),
so that `NULL`'s place in an order and its equality never matter. PostgreSQL's text cannot hold
the character `NUL`, so a text value that does is not admitted.

Sizes are bounded where a value enters (rule 2.6). The values of a row written, of a key read
and of a scan's conditions hold at most `rowBytes_max` bytes, so that the statement fits one
message of the driver. The key and each index's values of a row written hold at most
`entryBytes_max` bytes as PostgreSQL lays them out in a B-tree entry (`entryBytes`), which it
refuses over a third of a page. A longer key may be read: no row has it.
-/

@[expose] public section

namespace Lanes.Db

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
  deriving DecidableEq, Repr, Hashable

/-- The tables of a database. -/
abbrev Schema := List Table

namespace Value

def hasTy : Value → Ty → Bool
  | .int _, .int | .bytes _, .bytes | .bool _, .bool => true
  | .text s, .text => !s.toList.contains '\x00'
  | _, _ => false

/-- The bytes PostgreSQL stores of the value, without header or padding. -/
def byteSize : Value → Nat
  | .null => 0
  | .int _ => 8
  | .bytes b => b.size
  | .text s => s.utf8ByteSize
  | .bool _ => 1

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

def rowBytes (r : Row) : Nat := (r.map Value.byteSize).sum

/-- The most bytes the values of one row hold. Twice as many, bytes being sent as hex, are a
quarter of the driver's default `message_max`. -/
def rowBytes_max : Nat := 262144

-- PostgreSQL pads an integer to a multiple of 8, and a text's 4-byte header to a multiple of 4.
/-- At least the bytes the values take in a B-tree entry of PostgreSQL: 7 more than each holds. -/
def entryBytes (vals : Row) : Nat := (vals.map (·.byteSize + 7)).sum

-- PostgreSQL refuses a B-tree entry over 2,704 bytes on pages of 8 KiB, 8 of them its header.
def entryBytes_max : Nat := 2696

def Column.admits (c : Column) : Value → Bool
  | .null => c.nullable
  | v => v.hasTy c.ty

/-- A name PostgreSQL takes as it is: lowercase letters, digits and `_`, not starting with a
digit, at most 63 bytes. -/
def identifier (s : String) : Bool :=
  !s.isEmpty && s.length ≤ 63 && (s.toList.all fun c => c.isLower || c.isDigit || c == '_')
    && s.toList.head?.any (fun c => !c.isDigit)

namespace Table

variable (t : Table)

def keyOf (r : Row) : Row := r.take t.key

/-- Whether the row, its key and its values of each index are within the bounds. -/
def fits (r : Row) : Bool :=
  rowBytes r ≤ rowBytes_max && entryBytes (t.keyOf r) ≤ entryBytes_max
    && t.indexes.all fun i => entryBytes (i.columns.map fun n => r.getD n .null) ≤ entryBytes_max

def admits (r : Row) : Bool :=
  r.length == t.columns.length && ((t.columns.zip r).all fun (c, v) => c.admits v) && t.fits r

/-- Whether the column at position `n` is there and never `NULL`. -/
def required (n : Nat) : Bool := t.columns[n]?.any (!·.nullable)

def valid : Bool :=
  identifier t.name && t.columns.all (identifier ·.name)
    && (t.columns.map (·.name)).eraseDups.length == t.columns.length
    && 0 < t.key && t.key ≤ t.columns.length && (List.range t.key).all t.required
    && t.indexes.all (fun i => identifier i.name && !i.columns.isEmpty && i.columns.all t.required)
    && (t.indexes.map (·.name)).eraseDups.length == t.indexes.length

/-- Whether key values have the key columns' types and fit a message. -/
def admitsKey (key : Row) : Bool :=
  key.length == t.key && ((t.columns.take t.key).zip key).all (fun (c, v) => c.admits v)
    && rowBytes key ≤ rowBytes_max

end Table

def Index.project (i : Index) (r : Row) : Row := i.columns.map fun n => r.getD n .null

/-- A database: the rows of each table, by its name, sorted by primary key, one per key. -/
structure Db where
  tables : List (String × List Row) := []
  deriving DecidableEq, Hashable

namespace Db

def empty (schema : Schema) : Db := { tables := schema.map (·.name, []) }

def rows (db : Db) (name : String) : List Row := (db.tables.lookup name).getD []

def setRows (db : Db) (name : String) (rows : List Row) : Db :=
  if db.tables.any (·.1 == name) then
    { tables := db.tables.map fun (n, rs) => if n == name then (n, rows) else (n, rs) }
  else { tables := db.tables ++ [(name, rows)] }

end Db

end Lanes.Db
