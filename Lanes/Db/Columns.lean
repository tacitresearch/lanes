/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.ReadOnly

/-!
# A Lean type as columns

What `lanes_data … table …` (`Lanes/Data/Declare.lean`) derives a `TableOf` with. A field's type
is stored in one column (`ColumnOf`): `Int64`, `ByteArray`, `String` and `Bool`, subtypes and
isomorphic types thereof (such as finite enums), never `NULL`, or `Option` of one, nullable, with
`none` as `NULL`. A structure is its fields' columns, one after another (`Columns`), and each
piece carries both laws, so a derived table has both by construction: a value reads back from its
row (`TableOf.ofRow_toRow`), and a row that reads back is the row of what it read
(`Columns.toRow_of_ofRow`), which a proof about what a scan found uses.

`KeyOf` and `IndexOf` wrap a table's primary key and secondary indexes with their Lean types so
`get`, `getForUpdate`, `delete`, `lookup`, `count`, and `IN` scans are type-checked at compile time.

`Int` and `Nat` have no column: a column holds 64 bits, and a value that does not fit would not
read back.
-/

@[expose] public section

namespace Lanes.Db

/-- A type stored in one column that is never `NULL`.
Core v0.1 maps onto `Ty` (`int`, `bytes`, `text`, `bool`); v0.2 types (e.g. `timestamptz`,
`uuid`, `jsonb`, `numeric`) extend `Ty`/`Value` additively without changing existing constructors. -/
class Scalar (α : Type) where
  ty : Ty
  toValue : α → Value
  ofValue : Value → Option α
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

@[simp, grind =] theorem toValue_int64 (i : Int64) : toValue i = .int i := rfl
@[simp, grind =] theorem toValue_bytes (b : ByteArray) : toValue b = .bytes b := rfl
@[simp, grind =] theorem toValue_string (s : String) : toValue s = .text s := rfl
@[simp, grind =] theorem toValue_bool (b : Bool) : toValue b = .bool b := rfl
@[simp, grind =] theorem toValue_subtype {α : Type} [Scalar α] {p : α → Prop} [DecidablePred p]
    (a : { x : α // p x }) : toValue a = toValue a.val := rfl

end Scalar

/-- A type stored in one column: a `Scalar`, or `Option` of one, which is nullable. -/
class ColumnOf (α : Type) where
  ty : Ty
  nullable : Bool
  toValue : α → Value
  ofValue : Value → Option α
  ofValue_toValue : ∀ a, ofValue (toValue a) = some a
  toValue_ofValue : ∀ {v a}, ofValue v = some a → toValue a = v

namespace ColumnOf

variable {α : Type} [Scalar α]

instance : ColumnOf α where
  ty := Scalar.ty α
  nullable := false
  toValue := Scalar.toValue
  ofValue := Scalar.ofValue
  ofValue_toValue := Scalar.ofValue_toValue
  toValue_ofValue := Scalar.toValue_ofValue

instance : ColumnOf (Option α) where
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

@[simp, grind =] theorem toValue_scalar (a : α) : ColumnOf.toValue a = Scalar.toValue a := rfl
@[simp, grind =] theorem toValue_none : ColumnOf.toValue (none : Option α) = .null := rfl
@[simp, grind =] theorem toValue_some (a : α) : ColumnOf.toValue (some a) = Scalar.toValue a := rfl

end ColumnOf

/-- A typed column handle for `t`, generated by `lanes_data` as `table.col.<field>`. Carries
index, SQL column name, field getter/setter, value encoder, and definitional row round-trip laws
so `WhereClause`, `OrderBy`, `SetClause`, and `KeysetCursor` compile directly to `SqlOp`. -/
structure ColOf {α : Type} (t : TableOf α) (β : Type) where
  index : Nat
  valid : index < t.table.columns.length
  read : Value → Option β
  name : String
  get : α → β
  set : α → β → α
  encode : β → Value
  get_encode : ∀ a, (t.toRow a).getD index .null = encode (get a)
  set_encode : ∀ a b, (t.toRow a).set index (encode b) = t.toRow (set a b)

namespace ColOf

/-- Build a `ColOf` from a column index, SQL name, getter/setter, and row round-trip proofs. -/
def of {α β : Type} [ColumnOf β] (t : TableOf α) (index : Nat)
    (name : String) (get : α → β) (set : α → β → α)
    (get_encode : ∀ a, (t.toRow a).getD index .null = ColumnOf.toValue (get a))
    (set_encode : ∀ a b, (t.toRow a).set index (ColumnOf.toValue b) = t.toRow (set a b))
    (valid : index < t.table.columns.length := by decide) : ColOf t β where
  index
  valid
  read := ColumnOf.ofValue
  name
  get
  set
  encode := ColumnOf.toValue
  get_encode
  set_encode

end ColOf

/-- Project a single typed column from a scan in a transaction. -/
def TableOf.scanCol {α β : Type} (t : TableOf α) (col : ColOf t β) (s : Scan) :
    Txn (List β) := do
  (← t.scanCols s [col.index]).mapM fun
    | [v] =>
      match col.read v with
      | some b => .pure b
      | none => .abort s!"column {col.index} of {t.table.name} does not decode"
    | _ => .abort s!"column {col.index} of {t.table.name} returned wrong width"

/-- Project a single typed column from a scan in a read-only query. -/
def QueryOf.scanCol {α β : Type} (t : QueryOf α) (col : ColOf t.of β) (s : Scan) :
    Query (List β) := do
  (← t.scanCols s [col.index]).mapM fun
    | [v] =>
      match col.read v with
      | some b => .pure b
      | none => .abort s!"column {col.index} of {t.of.table.name} does not decode"
    | _ => .abort s!"column {col.index} of {t.of.table.name} returned wrong width"

/-- Columns of a table, and a type written as their values, in order: a row, or its start. -/
structure Columns (α : Type) where
  columns : List Column
  write : α → Row
  read : Row → Option (α × Row)
  read_write : ∀ a rest, read (write a ++ rest) = some (a, rest)
  write_read : ∀ {r a rest}, read r = some (a, rest) → write a ++ rest = r

namespace Columns

variable {α β : Type}

def column (name : String) {β : Type} [ColumnOf β] : Columns β where
  columns := [{ name, ty := ColumnOf.ty β, nullable := ColumnOf.nullable β }]
  write b := [ColumnOf.toValue b]
  read
    | v :: rest => (ColumnOf.ofValue v).map (·, rest)
    | [] => none
  read_write b rest := by simp [ColumnOf.ofValue_toValue]
  write_read {r b rest} h := by
    cases r with
    | nil => cases h
    | cons v r =>
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨b', hb, rfl, rfl⟩ := h
      simp [ColumnOf.toValue_ofValue hb]

def unit : Columns Unit where
  columns := []
  write _ := []
  read r := some ((), r)
  read_write _ _ := rfl
  write_read h := by cases h; rfl

def pair (a : Columns α) (b : Columns β) : Columns (α × β) where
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
def map (c : Columns β) (to : α → β) (back : β → α) (h : ∀ a, back (to a) = a)
    (h' : ∀ b, to (back b) = b) : Columns α where
  columns := c.columns
  write a := c.write (to a)
  read r := (c.read r).map fun (b, rest) => (back b, rest)
  read_write a rest := by simp [c.read_write, h]
  write_read {r a rest} hr := by
    simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at hr
    obtain ⟨b, rest', hb, rfl, rfl⟩ := hr
    rw [h']
    exact c.write_read hb

/-- The table: these columns, the first `key` of them its primary key. -/
def table (c : Columns α) (name : String) (key : Nat) (indexes : List Index := []) : TableOf α where
  table := { name, columns := c.columns, key, indexes }
  toRow := c.write
  ofRow r :=
    match c.read r with
    | some (a, []) => some a
    | _ => none
  ofRow_toRow a := by
    have := c.read_write a []
    simp only [List.append_nil] at this
    simp [this]

/-! What a derived table writes, for `simp`. -/

@[simp] theorem column_write (name : String) [ColumnOf β] (b : β) :
    (column name).write b = [ColumnOf.toValue b] := rfl
@[simp] theorem unit_write (u : Unit) : unit.write u = [] := rfl
@[simp] theorem pair_write (a : Columns α) (b : Columns β) (x : α × β) :
    (a.pair b).write x = a.write x.1 ++ b.write x.2 := rfl
@[simp] theorem map_write (c : Columns β) (to : α → β) (back : β → α) (h h') (a : α) :
    (c.map to back h h').write a = c.write (to a) := rfl
@[simp] theorem table_toRow (c : Columns α) (name : String) (key : Nat) (indexes : List Index) :
    (c.table name key indexes).toRow = c.write := rfl
@[simp] theorem table_table (c : Columns α) (name : String) (key : Nat) (indexes : List Index) :
    (c.table name key indexes).table = { name, columns := c.columns, key, indexes } := rfl

/-- A row that reads back is the row of what it read. -/
theorem toRow_of_ofRow (c : Columns α) {name : String} {key : Nat} {indexes : List Index}
    {r : Row} {a : α} (h : (c.table name key indexes).ofRow r = some a) :
    r = (c.table name key indexes).toRow a := by
  simp only [table] at h ⊢
  split at h
  · rename_i a' hr
    cases h
    simpa using (c.write_read hr).symm
  · cases h

end Columns

/-! ## Typed primary keys and secondary indexes -/

/-- A typed primary key for `t`, generated by `lanes_data` as `table.key`. -/
structure KeyOf {α : Type} (t : TableOf α) (κ : Type) where
  encode : κ → Row
  decode : Row → Option κ
  keyOf : α → κ
  decode_encode : ∀ k, decode (encode k) = some k
  encode_decode : ∀ {r k}, decode r = some k → encode k = r
  encode_keyOf : ∀ a, encode (keyOf a) = t.table.keyOf (t.toRow a)

namespace KeyOf

variable {α κ : Type} {t : TableOf α} (k : KeyOf t κ)

def get (key : κ) : Txn (Option α) := t.get (k.encode key)

def getForUpdate (key : κ) : Txn (Option α) := t.getForUpdate (k.encode key)

def delete (key : κ) : Txn Bool := t.delete (k.encode key)

def queryGet (key : κ) : Query (Option α) := t.query.get (k.encode key)

/-- The single column values of `keys` encoded by `k`, if `t` has a one-column primary key and
each key encodes to one value. -/
def singleValues (k : KeyOf t κ) (keys : List κ) : Option (List Value) :=
  if t.table.key == 1 then
    keys.mapM fun key => match k.encode key with | [v] => some v | _ => none
  else none

/-- Fetch up to `limit` rows whose single-column primary key is in `keys`, in one `IN` query. -/
def getMany [Scalar κ] (k : KeyOf t κ) (keys : List κ) (limit : Nat := min keys.length Scan.in_max)
    (order : Order := .asc) : Txn (List α) :=
  match k.singleValues keys with
  | some vs => t.scan { table := t.table, mem := some (0, vs), order, limit }
  | none => .abort s!"table {t.table.name} does not have a single-column primary key"

/-- Read-only version of `getMany` for single-column primary keys. -/
def queryGetMany [Scalar κ] (k : KeyOf t κ) (keys : List κ)
    (limit : Nat := min keys.length Scan.in_max) (order : Order := .asc) : Query (List α) :=
  match k.singleValues keys with
  | some vs => t.query.scan { table := t.table, mem := some (0, vs), order, limit }
  | none => .abort s!"table {t.table.name} does not have a single-column primary key"

end KeyOf

/-- Build a `KeyOf` from the key's `Columns` and extractor. -/
def Columns.keyOf {α κ : Type} (t : TableOf α) (c : Columns κ) (keyOf : α → κ)
    (h : ∀ a, c.write (keyOf a) = t.table.keyOf (t.toRow a)) : KeyOf t κ where
  encode := c.write
  decode r :=
    match c.read r with
    | some (k, []) => some k
    | _ => none
  keyOf
  decode_encode k := by
    have := c.read_write k []
    simp only [List.append_nil] at this
    simp [this]
  encode_decode {r k} hr := by
    split at hr
    · rename_i k' hread
      cases hr
      simpa using c.write_read hread
    · cases hr
  encode_keyOf := h

/-- A typed secondary index for `t`, generated by `lanes_data` as `table.<index>Key`.
`κ` is the full index key type and `lead` is the type of its leading column. -/
structure IndexOf {α : Type} (t : TableOf α) (κ : Type) (lead : Type := κ) where
  index : Index
  encode : κ → Row
  decode : Row → Option κ
  encodeLead : lead → Value
  decode_encode : ∀ k, decode (encode k) = some k
  encode_decode : ∀ {r k}, decode r = some k → encode k = r

namespace IndexOf

variable {α κ lead : Type} {t : TableOf α} (idx : IndexOf t κ lead)

def lookup (vals : κ) (limit : Nat) : Txn (List α) :=
  t.lookup idx.index (idx.encode vals) limit

def count (vals : κ) : Txn Nat :=
  t.count { table := t.table, index := some idx.index, eq := idx.encode vals, limit := 0 }

def queryLookup (vals : κ) (limit : Nat) : Query (List α) :=
  t.query.lookup idx.index (idx.encode vals) limit

def queryCount (vals : κ) : Query Nat :=
  t.query.count { table := t.table, index := some idx.index, eq := idx.encode vals, limit := 0 }

/-- Scan rows where the first column of `idx` is in `vals`, ordered by primary key (or `orderIndex`). -/
def scanIn (vals : List lead) (limit : Nat) (order : Order := .asc)
    (orderIndex : Option Index := none) : Txn (List α) :=
  match idx.index.columns.head? with
  | some col =>
    t.scan { table := t.table, index := orderIndex, mem := some (col, vals.map idx.encodeLead),
             order, limit }
  | none => .abort s!"index {idx.index.name} of {t.table.name} has no columns"

/-- Read-only version of `scanIn`. -/
def queryScanIn (vals : List lead) (limit : Nat) (order : Order := .asc)
    (orderIndex : Option Index := none) : Query (List α) :=
  match idx.index.columns.head? with
  | some col =>
    t.query.scan { table := t.table, index := orderIndex, mem := some (col, vals.map idx.encodeLead),
                   order, limit }
  | none => .abort s!"index {idx.index.name} of {t.table.name} has no columns"

end IndexOf

/-- Build an `IndexOf` from the index's `Columns` and leading-column type (scalar or nullable). -/
def Columns.indexOf {α κ : Type} (lead : Type) [ColumnOf lead] (t : TableOf α) (index : Index)
    (c : Columns κ) : IndexOf t κ lead where
  index
  encode := c.write
  decode r :=
    match c.read r with
    | some (k, []) => some k
    | _ => none
  encodeLead := ColumnOf.toValue
  decode_encode k := by
    have := c.read_write k []
    simp only [List.append_nil] at this
    simp [this]
  encode_decode {r k} hr := by
    split at hr
    · rename_i k' hread
      cases hr
      simpa using c.write_read hread
    · cases hr

/-- Physical table & primary-key codec pairing `TableOf V` with its `KeyOf` and row-roundtrip
injectivity (`toRow_of_ofRow`), attached to `TableRef` for SQL lowering and soundness proofs. -/
structure TableCodec (K V : Type) where
  of : TableOf V
  key : KeyOf of K
  toRow_of_ofRow : ∀ {r v}, of.ofRow r = some v → r = of.toRow v

end Lanes.Db
