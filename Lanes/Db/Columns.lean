/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Time
public import Lanes.Db.Query

/-!
# A Lean type as columns

What `lanes_data … table …` (`Lanes/Data/Declare.lean`) derives a `TableCodec` with. A field's type
is stored in one column (`ColumnValue`): `Int64`, `ByteArray`, `String` and `Bool`, subtypes and
isomorphic types thereof (such as finite enums), never `NULL`, or `Option` of one, nullable, with
`none` as `NULL`. A structure is its fields' columns, one after another (`RowCodec`), and each
piece carries both laws, so a derived table has both by construction: a value reads back from its
row (`TableCodec.ofRow_toRow`), and a row that reads back is the row of what it read
(`TableCodec.toRow_of_ofRow`).

`TableCodec` pairs a table's row codec, primary-key codec, and row-decode injectivity for `DbM`
`TableRef` lenses, and `Column` wraps each column with its Lean getter, setter, and SQL index.

`Int` and `Nat` have no column: a column holds 64 bits, and a value that does not fit would not
read back.

Use it through `lanes_data … table …`, which derives a table's codec and its `Column` handles
(`<t>.col.<field>`) for filters, orders and updates. Instead of: a row encoded and decoded by hand,
or a column named by a string or an index.
-/

@[expose] public section

namespace Lanes.Db

/-- A Lean type `V` stored in a table with primary key `K`, carrying its row and key codecs
and round-trip laws. -/
structure TableCodec (K V : Type) where
  table : Sql.Table
  toRow : V → Sql.Row
  ofRow : Sql.Row → Option V
  ofRow_toRow : ∀ a, ofRow (toRow a) = some a
  toRow_of_ofRow : ∀ {r v}, ofRow r = some v → r = toRow v
  encodeKey : K → Sql.Row
  decodeKey : Sql.Row → Option K
  keyOf : V → K
  decodeKey_encodeKey : ∀ k, decodeKey (encodeKey k) = some k
  encodeKey_decodeKey : ∀ {r k}, decodeKey r = some k → encodeKey k = r
  encodeKey_keyOf : ∀ a, encodeKey (keyOf a) = table.keyOf (toRow a)

namespace TableCodec

/-- The primary-key type `K` of a `TableCodec K V`. -/
abbrev KeyType {K V : Type} (_ : TableCodec K V) : Type := K

/-- The row type `V` of a `TableCodec K V`. -/
abbrev RowType {K V : Type} (_ : TableCodec K V) : Type := V

end TableCodec

/-- A type stored in one column that is never `NULL`.
Core v0.1 maps onto `Sql.Ty` (`int`, `bytes`, `text`, `bool`); v0.2 types (e.g. `timestamptz`,
`uuid`, `jsonb`, `numeric`) extend `Sql.Ty`/`Sql.Value` additively without changing existing constructors. -/
class Scalar (α : Type) where
  ty : Sql.Ty
  toValue : α → Sql.Value
  ofValue : Sql.Value → Option α
  ofValue_toValue : ∀ a, ofValue (toValue a) = some a
  toValue_ofValue : ∀ {v a}, ofValue v = some a → toValue a = v
  ofValue_null : ofValue .null = none

namespace Scalar

variable {α : Type} [Scalar α]

theorem toValue_ne_null (a : α) : toValue a ≠ .null := fun h => by
  have := ofValue_toValue a
  rw [h, ofValue_null] at this
  cases this

instance : Scalar Int64 where
  ty := .int
  toValue := .int
  ofValue | .int i => some i | _ => none
  ofValue_toValue _ := rfl
  toValue_ofValue {v _} h := by cases v <;> simp_all
  ofValue_null := rfl

instance : Scalar ByteArray where
  ty := .bytes
  toValue := .bytes
  ofValue | .bytes b => some b | _ => none
  ofValue_toValue _ := rfl
  toValue_ofValue {v _} h := by cases v <;> simp_all
  ofValue_null := rfl

instance : Scalar String where
  ty := .text
  toValue := .text
  ofValue | .text s => some s | _ => none
  ofValue_toValue _ := rfl
  toValue_ofValue {v _} h := by cases v <;> simp_all
  ofValue_null := rfl

instance : Scalar Bool where
  ty := .bool
  toValue := .bool
  ofValue | .bool b => some b | _ => none
  ofValue_toValue _ := rfl
  toValue_ofValue {v _} h := by cases v <;> simp_all
  ofValue_null := rfl

/-- A type stored through a partial bijection into an existing `Scalar`. -/
@[instance_reducible] def ofIso {α β : Type} [Scalar α] (to : β → α) (of : α → Option β)
    (of_to : ∀ b, of (to b) = some b) (to_of : ∀ {a b}, of a = some b → to b = a) : Scalar β where
  ty := Scalar.ty α
  toValue b := Scalar.toValue (to b)
  ofValue v := (Scalar.ofValue v).bind of
  ofValue_toValue b := by simp [Scalar.ofValue_toValue, of_to]
  toValue_ofValue {v b} h := by
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, hb⟩ := h
    rw [to_of hb]
    exact Scalar.toValue_ofValue ha
  ofValue_null := by simp [Scalar.ofValue_null]

/-- Any decidable subtype of a `Scalar` is stored in the same column and re-checked on read. -/
instance {α : Type} [Scalar α] {p : α → Prop} [DecidablePred p] : Scalar { a : α // p a } :=
  ofIso Subtype.val (fun a => if h : p a then some ⟨a, h⟩ else none)
    (fun ⟨a, ha⟩ => by simp [ha])
    (fun {a b} h => by
      split at h
      · cases h; rfl
      · cases h)

/-- A finite index `Fin n` with `n ≤ 2^63` stored as a non-negative `Int64`. -/
@[instance_reducible] def ofFin (n : Nat) (hn : n ≤ 2 ^ 63 := by decide) : Scalar (Fin n) :=
  ofIso (α := Int64)
    (fun i => Int64.ofIntLE i.val
      (by have hmin : Int64.minValue.toInt = -(2 ^ 63) := rfl; omega)
      (by have hmax : Int64.maxValue.toInt = 2 ^ 63 - 1 := rfl; have := i.isLt; omega))
    (fun i =>
      if h : 0 ≤ i.toInt ∧ i.toInt < n then
        some ⟨i.toInt.toNat, by omega⟩
      else none)
    (fun i => by
      simp [Int64.toInt_ofIntLE, i.isLt])
    (fun {a b} h => by
      split at h
      · next hlt =>
        cases h
        apply Int64.toInt_inj.mp
        simp only [Int64.toInt_ofIntLE]
        omega
      · cases h)

instance : Scalar Instant :=
  ofIso Instant.ms (fun i => some ⟨i⟩) (fun _ => rfl) (fun h => by cases h; rfl)

instance : Scalar Duration :=
  ofIso Duration.ms (fun i => some ⟨i⟩) (fun _ => rfl) (fun h => by cases h; rfl)

@[simp, grind =] theorem toValue_int64 (i : Int64) : toValue i = .int i := rfl
@[simp, grind =] theorem toValue_bytes (b : ByteArray) : toValue b = .bytes b := rfl
@[simp, grind =] theorem toValue_string (s : String) : toValue s = .text s := rfl
@[simp, grind =] theorem toValue_bool (b : Bool) : toValue b = .bool b := rfl
@[simp, grind =] theorem toValue_subtype {α : Type} [Scalar α] {p : α → Prop} [DecidablePred p]
    (a : { x : α // p x }) : toValue a = toValue a.val := rfl
@[simp, grind =] theorem toValue_instant (t : Instant) : toValue t = .int t.ms := rfl
@[simp, grind =] theorem toValue_duration (d : Duration) : toValue d = .int d.ms := rfl

end Scalar

/-- A `Scalar` stored as a SQL `BIGINT` (`Sql.Value.int`), exposing its underlying `Int64` so
order comparisons (`Column.lt`, `le`, `gt`, `ge`) and integer-window size bounds work uniformly on
`Int64` and refined `Int64` types (subtypes, `ofIso` wrappers, `Fin`). -/
class Int64Scalar (α : Type) [Scalar α] where
  toInt64 : α → Int64
  toValue_eq : ∀ a, Scalar.toValue a = .int (toInt64 a)

namespace Int64Scalar

theorem toInt64_inj {α : Type} [Scalar α] [Int64Scalar α] {a b : α}
    (h : toInt64 a = toInt64 b) : a = b := by
  have h1 := Scalar.ofValue_toValue a
  have h2 := Scalar.ofValue_toValue b
  rw [toValue_eq, h, ← toValue_eq] at h1
  exact Option.some.inj (h1.symm.trans h2)

instance : Int64Scalar Int64 where
  toInt64 := id
  toValue_eq _ := rfl

instance : Int64Scalar Instant where
  toInt64 := Instant.ms
  toValue_eq _ := rfl

instance : Int64Scalar Duration where
  toInt64 := Duration.ms
  toValue_eq _ := rfl

instance {α : Type} [Scalar α] [Int64Scalar α] {p : α → Prop} [DecidablePred p] :
    Int64Scalar { a : α // p a } where
  toInt64 a := Int64Scalar.toInt64 a.val
  toValue_eq a := Int64Scalar.toValue_eq a.val

/-- Lift `Int64Scalar` across a wrapper `β` whose `Scalar` encodes through `to : β → α` (e.g.
`Scalar.ofIso`). -/
@[instance_reducible] def ofIso {α β : Type} [Scalar α] [Int64Scalar α] [Scalar β]
    (to : β → α) (hto : ∀ b, Scalar.toValue b = Scalar.toValue (to b) := by intro _; rfl) :
    Int64Scalar β where
  toInt64 b := Int64Scalar.toInt64 (to b)
  toValue_eq b := (hto b).trans (Int64Scalar.toValue_eq (to b))

@[simp, grind =] theorem toInt64_int64 (i : Int64) : toInt64 i = i := rfl
@[simp, grind =] theorem toInt64_subtype {α : Type} [Scalar α] [Int64Scalar α]
    {p : α → Prop} [DecidablePred p] (a : { x : α // p x }) :
    toInt64 a = toInt64 a.val := rfl
@[simp, grind =] theorem toInt64_instant (t : Instant) : toInt64 t = t.ms := rfl
@[simp, grind =] theorem toInt64_duration (d : Duration) : toInt64 d = d.ms := rfl

end Int64Scalar

/-- A type stored in one column: a `Scalar`, or `Option` of one, which is nullable. -/
class ColumnValue (α : Type) where
  ty : Sql.Ty
  nullable : Bool
  toValue : α → Sql.Value
  ofValue : Sql.Value → Option α
  ofValue_toValue : ∀ a, ofValue (toValue a) = some a
  toValue_ofValue : ∀ {v a}, ofValue v = some a → toValue a = v

namespace ColumnValue

variable {α : Type} [Scalar α]

instance : ColumnValue α where
  ty := Scalar.ty α
  nullable := false
  toValue := Scalar.toValue
  ofValue := Scalar.ofValue
  ofValue_toValue := Scalar.ofValue_toValue
  toValue_ofValue := Scalar.toValue_ofValue

instance : ColumnValue (Option α) where
  ty := Scalar.ty α
  nullable := true
  toValue
    | none => .null
    | some a => Scalar.toValue a
  ofValue
    | .null => some none
    | v => (Scalar.ofValue v).map some
  ofValue_toValue
    | none => rfl
    | some a => by
      have := Scalar.toValue_ne_null a
      split
      · contradiction
      · simp [Scalar.ofValue_toValue]
  toValue_ofValue {v a} h := by
    cases v with
    | null => simp at h; subst h; rfl
    | _ =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨b, hb, rfl⟩ := h
      exact Scalar.toValue_ofValue hb

/-- A type with one value that is no value and the others each a `β`, stored as `Option β` is:
`NULL` for the one (`to a = none`), the `β` otherwise. `to` and `of` are inverse, so the column
reads back what was stored; `Column.isNullBy` selects the one in SQL. -/
@[instance_reducible] def ofOption {α β : Type} [Scalar β] (to : α → Option β) (of : Option β → α)
    (of_to : ∀ a, of (to a) = a) (to_of : ∀ o, to (of o) = o) : ColumnValue α where
  ty := Scalar.ty β
  nullable := true
  toValue a := ColumnValue.toValue (to a)
  ofValue v := (ColumnValue.ofValue v).map of
  ofValue_toValue a := by simp [ColumnValue.ofValue_toValue, of_to]
  toValue_ofValue {v a} h := by
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨o, ho, rfl⟩ := h
    rw [to_of]
    exact ColumnValue.toValue_ofValue ho

@[simp, grind =] theorem toValue_scalar (a : α) : ColumnValue.toValue a = Scalar.toValue a := rfl
@[simp, grind =] theorem toValue_none : ColumnValue.toValue (none : Option α) = .null := rfl
@[simp, grind =] theorem toValue_some (a : α) : ColumnValue.toValue (some a) = Scalar.toValue a := rfl

end ColumnValue

/-- A typed column handle for `t`, generated by `lanes_data` as `table.col.<field>`. Carries
index, SQL column name, field getter/setter, value encoder, and definitional row round-trip laws
so `WhereClause`, `OrderBy`, `SetClause`, and `KeysetCursor` compile directly to `Sql.Op`. -/
structure Column {K V : Type} (t : TableCodec K V) (β : Type) where
  index : Nat
  valid : index < t.table.columns.length
  read : Sql.Value → Option β
  name : String
  get : V → β
  set : V → β → V
  encode : β → Sql.Value
  get_encode : ∀ a, (t.toRow a).getD index .null = encode (get a)
  set_encode : ∀ a b, (t.toRow a).set index (encode b) = t.toRow (set a b)

namespace Column

/-- Build a `Column` from a column index, SQL name, getter/setter, and row round-trip proofs. -/
def of {K V β : Type} [ColumnValue β] (t : TableCodec K V) (index : Nat)
    (name : String) (get : V → β) (set : V → β → V)
    (get_encode : ∀ a, (t.toRow a).getD index .null = ColumnValue.toValue (get a))
    (set_encode : ∀ a b, (t.toRow a).set index (ColumnValue.toValue b) = t.toRow (set a b))
    (valid : index < t.table.columns.length := by decide) : Column t β where
  index
  valid
  read := ColumnValue.ofValue
  name
  get
  set
  encode := ColumnValue.toValue
  get_encode
  set_encode

end Column

/-- Columns of a table, and a type written as their values, in order: a row, or its start. -/
structure RowCodec (α : Type) where
  columns : List Sql.Column
  write : α → Sql.Row
  read : Sql.Row → Option (α × Sql.Row)
  read_write : ∀ a rest, read (write a ++ rest) = some (a, rest)
  write_read : ∀ {r a rest}, read r = some (a, rest) → write a ++ rest = r

namespace RowCodec

variable {α β : Type}

def column (name : String) {β : Type} [ColumnValue β] : RowCodec β where
  columns := [{ name, ty := ColumnValue.ty β, nullable := ColumnValue.nullable β }]
  write b := [ColumnValue.toValue b]
  read
    | v :: rest => (ColumnValue.ofValue v).map (·, rest)
    | [] => none
  read_write b rest := by simp [ColumnValue.ofValue_toValue]
  write_read {r b rest} h := by
    cases r with
    | nil => cases h
    | cons v r =>
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨b', hb, rfl, rfl⟩ := h
      simp [ColumnValue.toValue_ofValue hb]

def unit : RowCodec Unit where
  columns := []
  write _ := []
  read r := some ((), r)
  read_write _ _ := rfl
  write_read h := by cases h; rfl

def pair (a : RowCodec α) (b : RowCodec β) : RowCodec (α × β) where
  columns := a.columns ++ b.columns
  write x := a.write x.1 ++ b.write x.2
  read r := do
    let (x, rest) ← a.read r
    let (y, rest) ← b.read rest
    return ((x, y), rest)
  read_write x rest := by simp [List.append_assoc, a.read_write, b.read_write]
  write_read {r x rest} h := by
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨⟨x₁, r₁⟩, h₁, ⟨y, r₂⟩, h₂, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [List.append_assoc, b.write_read h₂, a.write_read h₁]

/-- A type written as another that holds the same values. -/
def map (c : RowCodec β) (to : α → β) (back : β → α) (h : ∀ a, back (to a) = a)
    (h' : ∀ b, to (back b) = b) : RowCodec α where
  columns := c.columns
  write a := c.write (to a)
  read r := (c.read r).map fun (b, rest) => (back b, rest)
  read_write a rest := by simp [c.read_write, h]
  write_read {r a rest} hr := by
    simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at hr
    obtain ⟨b, rest', hb, rfl, rfl⟩ := hr
    rw [h']
    exact c.write_read hb

/-- Build a unified `TableCodec` from the row's columns, primary key's columns, and key extractor. -/
def tableCodec {K V : Type} (c : RowCodec V) (name : String) (key : Nat)
    (indexes : List Sql.Index) (unlogged : Bool)
    (kc : RowCodec K) (keyOf : V → K)
    (hkey : ∀ a, kc.write (keyOf a) = (c.write a).take key)
    (live : Bool := false) :
    TableCodec K V where
  table := { name, columns := c.columns, key, indexes, live, unlogged }
  toRow := c.write
  ofRow r :=
    match c.read r with
    | some (a, []) => some a
    | _ => none
  ofRow_toRow a := by
    have := c.read_write a []
    simp only [List.append_nil] at this
    simp [this]
  toRow_of_ofRow {r v} h := by
    split at h
    · rename_i a' hr
      cases h
      simpa using (c.write_read hr).symm
    · cases h
  encodeKey := kc.write
  decodeKey r :=
    match kc.read r with
    | some (k, []) => some k
    | _ => none
  keyOf
  decodeKey_encodeKey k := by
    have := kc.read_write k []
    simp only [List.append_nil] at this
    simp [this]
  encodeKey_decodeKey {r k} hr := by
    split at hr
    · rename_i k' hread
      cases hr
      simpa using kc.write_read hread
    · cases hr
  encodeKey_keyOf := hkey

/-! What a derived table writes, for `simp`. -/

@[simp] theorem column_write (name : String) [ColumnValue β] (b : β) :
    (column name).write b = [ColumnValue.toValue b] := rfl
@[simp] theorem unit_write (u : Unit) : unit.write u = [] := rfl
@[simp] theorem pair_write (a : RowCodec α) (b : RowCodec β) (x : α × β) :
    (a.pair b).write x = a.write x.1 ++ b.write x.2 := rfl
@[simp] theorem map_write (c : RowCodec β) (to : α → β) (back : β → α) (h h') (a : α) :
    (c.map to back h h').write a = c.write (to a) := rfl
@[simp] theorem tableCodec_toRow {K V : Type} (c : RowCodec V) (name : String) (key : Nat)
    (indexes : List Sql.Index) (unlogged : Bool) (kc : RowCodec K) (keyOf : V → K) (hkey)
    (live : Bool := false) :
    (c.tableCodec name key indexes unlogged kc keyOf hkey live).toRow = c.write := rfl
@[simp] theorem tableCodec_table {K V : Type} (c : RowCodec V) (name : String) (key : Nat)
    (indexes : List Sql.Index) (unlogged : Bool) (kc : RowCodec K) (keyOf : V → K) (hkey)
    (live : Bool := false) :
    (c.tableCodec name key indexes unlogged kc keyOf hkey live).table =
      { name, columns := c.columns, key, indexes, live, unlogged } := rfl

end RowCodec

end Lanes.Db
