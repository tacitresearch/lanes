/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.DbMCore
public import Lanes.Db.TableRefSql

/-!
# A table's rows, read and written: `TableRef` steps

The steps a `QueryM` or `TxnM` (`Lanes.Db.DbMCore`) takes on one table, through the `TableRef`
that `lanes_data schema` generates for it (`<S>.<f>Ref`, `docs/SCHEMA.md`):

- by key: `get`, `getMany`, `contains`; `insert` (a new key), `upsert`, `replace`
  (a row under the key), `patch` (some columns, as a `SetClause` from `Column.setCol`), `modify`
  (any function of the row), `delete`, and their `_` forms that drop the answer and `Returning`
  forms that give the row;
- by a filter (`WhereClause`, from `Column.eq`, `Column.lt` and the rest): `scanWhere` with an
  `OrderBy` and a limit, `scanKeyset` for the page after a typed cursor in a `KeysetOrder`, `countWhere`,
  `existsWhere`, `sumWhere`, `minWhere`, `maxWhere`, `avgWhere`, `updateWhere`, `deleteWhere`.

Use them instead of SQL text or a scan filtered in Lean: each compiles to SQL whose answer is
proved to be what the step means on typed rows, and `modify` reads and writes the row in the
transaction, with no read-then-write race.

`TableRef` operations as `DbM` steps. Each carries the proof that its SQL agrees with its
`TableMap` semantics (`ReadOp.sound`, `WriteOp.sound`), so a transaction built from them needs
no proof of its own to run as SQL (`DbM.runViaSql_eq_run` in `Lanes/Db/DbMSound.lean`).
-/

@[expose] public section

namespace Lanes.Db

namespace TableRef

variable {Db K V : Type} [DbState Db]

def get {eff : Effect} {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) :
    DbM eff Db E (Option V) :=
  .readPure ⟨t.getOp k, .of_table t (t.get_sql_sound k)⟩ (fun x => x)

def contains {eff : Effect} {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) :
    DbM eff Db E Bool :=
  .readPure ⟨t.containsOp k, .of_table t (t.contains_sql_sound k)⟩ (fun x => x)

def getMany {eff : Effect} {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (ks : List K) :
    DbM eff Db E (List V) :=
  .readPure ⟨t.getManyOp ks, .of_table t (t.getMany_sql_sound ks)⟩ (fun x => x)

/-- Fetch rows for `ks` in chunks of at most `Sql.Scan.in_max` (512) keys per SQL `= ANY($1)`
query, preserving `ks` order and returning the exact same rows as `getMany`. Use this when a batch
(for example from `TableRef.keysFromChanges` during a high-throughput burst) may exceed
`Sql.Scan.in_max`. -/
def getManyChunked {eff : Effect} {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V)
    (ks : List K) : DbM eff Db E (List V) :=
  match ks with
  | [] => pure []
  | k :: rest => do
    let head ← t.getMany ((k :: rest).take Sql.Scan.in_max)
    let tail ← t.getManyChunked ((k :: rest).drop Sql.Scan.in_max)
    pure (head ++ tail)
termination_by ks.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  have hin : 0 < Sql.Scan.in_max := by decide
  omega

def countWhere {eff : Effect} {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec) :
    DbM eff Db E Nat :=
  .readPure ⟨t.countWhereOp w, .of_table t (t.countWhere_sql_sound w)⟩ (fun x => x)

def existsWhere {eff : Effect} {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec) :
    DbM eff Db E Bool :=
  .readPure ⟨t.existsWhereOp w, .of_table t (t.existsWhere_sql_sound w)⟩ (fun x => x)

def scanWhere {eff : Effect} {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec)
    (order : OrderBy t.codec := .pk) (limit : Nat := Sql.Scan.limit_max) :
    DbM eff Db E (List V) :=
  .readPure ⟨t.scanWhereOp w order limit, .of_table t (t.scanWhere_sql_sound w order limit)⟩ (fun x => x)

def scanKeyset {eff : Effect} {E C : Type} (t : TableRef Db K V) (w : WhereClause t.codec)
    (order : KeysetOrder t.codec C) (page : KeysetPage C := .first)
    (limit : Nat := Sql.Scan.limit_max) : DbM eff Db E (List V) :=
  .readPure ⟨t.scanKeysetOp w order page limit,
    .of_table t (t.scanKeyset_sql_sound w order page limit)⟩ (fun x => x)

def countFilter {eff : Effect} {E : Type} (t : TableRef Db K V) (f : QueryFilter t) :
    DbM eff Db E Nat :=
  .readPure ⟨t.countFilterOp f, .of_stores (t.countFilter_sql_sound f)⟩ (fun x => x)

def existsFilter {eff : Effect} {E : Type} (t : TableRef Db K V) (f : QueryFilter t) :
    DbM eff Db E Bool :=
  .readPure ⟨t.existsFilterOp f, .of_stores (t.existsFilter_sql_sound f)⟩ (fun x => x)

def scanFilter {eff : Effect} {E : Type} (t : TableRef Db K V) (f : QueryFilter t)
    (order : OrderBy t.codec := .pk) (limit : Nat := Sql.Scan.limit_max) :
    DbM eff Db E (List V) :=
  .readPure ⟨t.scanFilterOp f order limit, .of_stores (t.scanFilter_sql_sound f order limit)⟩ (fun x => x)

def scanKeysetFilter {eff : Effect} {E C : Type} (t : TableRef Db K V) (f : QueryFilter t)
    (order : KeysetOrder t.codec C) (page : KeysetPage C := .first)
    (limit : Nat := Sql.Scan.limit_max) : DbM eff Db E (List V) :=
  .readPure ⟨t.scanKeysetFilterOp f order page limit,
    .of_stores (t.scanKeysetFilter_sql_sound f order page limit)⟩ (fun x => x)

def sumWhere {eff : Effect} {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec)
    (col : Column t.codec Int64)
    (henc : col.encode = ColumnValue.toValue := by rfl) : DbM eff Db E Int64 :=
  .readPure ⟨t.sumWhereOp w col, .of_table_fails t fun hv => t.sumWhere_sql_sound w col hv henc⟩ (fun x => x)

def minWhere {eff : Effect} {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec)
    (col : Column t.codec Int64)
    (henc : col.encode = ColumnValue.toValue := by rfl) : DbM eff Db E (Option Int64) :=
  .readPure ⟨t.minWhereOp w col, .of_table t fun hv => t.minWhere_sql_sound w col hv henc⟩ (fun x => x)

def maxWhere {eff : Effect} {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec)
    (col : Column t.codec Int64)
    (henc : col.encode = ColumnValue.toValue := by rfl) : DbM eff Db E (Option Int64) :=
  .readPure ⟨t.maxWhereOp w col, .of_table t fun hv => t.maxWhere_sql_sound w col hv henc⟩ (fun x => x)

def avgWhere {eff : Effect} {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec)
    (col : Column t.codec Int64)
    (henc : col.encode = ColumnValue.toValue := by rfl) : DbM eff Db E (Option (Int64 × Nat)) :=
  .readPure ⟨t.avgWhereOp w col, .of_table_fails t fun hv => t.avgWhere_sql_sound w col hv henc⟩ (fun x => x)

/-- `SELECT col, COUNT(*) FROM t WHERE w GROUP BY col ORDER BY order LIMIT limit`. -/
def countBy {eff : Effect} {E β : Type} [ColumnValue β] [BEq β] [LawfulBEq β]
    (t : TableRef Db K V) (col : Column t.codec β)
    (w : WhereClause t.codec := .true_)
    (order : Sql.GroupOrder := .keyAsc)
    (limit : Nat := Sql.Scan.limit_max)
    (henc : col.encode = ColumnValue.toValue := by rfl) : DbM eff Db E (List (β × Nat)) :=
  .readPure ⟨t.countByOp col w order limit, .of_table t fun hv => t.countBy_sql_sound col w order limit hv henc⟩ (fun x => x)

def insert {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V) : TxnM Db E Bool :=
  .writePure rfl ⟨t.insertOp v, .of_table t (t.insert_sql_sound v)⟩ (fun x => x)

/-- Insert `v` and discard the `Bool` result. -/
def insert_ {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V) : TxnM Db E Unit :=
  .writePure rfl ⟨t.insertOp v, .of_table t (t.insert_sql_sound v)⟩ fun _ => ()

/-- Draw a fresh `Int64` identifier (`DbM.freshId`) and insert `mkRow id` into `t`, returning
`some id` if the row was inserted and `none` (leaving `t` unchanged) if the primary key is already
present or a declared `UNIQUE` secondary index clashes.

When `t` has no `UNIQUE` secondary indexes, every stored key of `t` lies in `issued`
(`TableRef.KeysIn` / `TableRef.KeysBelow`), `keyId (t.codec.keyOf (mkRow id)) = id`, and the drawn
`id` is outside `issued`, the insert never collides and always returns `some id`
(`TableRef.insertFresh_never_collides`, `TableRef.insertFresh_never_collides_sql`,
`TableRef.wpTotalFresh_insertFresh_of_free`). -/
def insertFresh {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (mkRow : Int64 → V) :
    TxnM Db E (Option Int64) :=
  .freshIdK rfl fun id =>
    .writePure rfl ⟨t.insertOp (mkRow id), .of_table t (t.insert_sql_sound (mkRow id))⟩ fun ok =>
      if ok then some id else none

/-- Insert or replace row by PK; returns `false` (no-op) if a declared `UNIQUE` secondary index
would collide with another key. -/
def upsert {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V) : TxnM Db E Bool :=
  .writePure rfl ⟨t.upsertOp v, .of_table t (t.upsert_sql_sound v)⟩ (fun x => x)

/-- Insert or replace row by PK and discard the `Bool` result. -/
def upsert_ {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V) : TxnM Db E Unit :=
  .writePure rfl ⟨t.upsertOp v, .of_table t (t.upsert_sql_sound v)⟩ fun _ => ()

/-- Whole-row `UPDATE t SET … WHERE pk = $1`. -/
def replace {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V) : TxnM Db E Bool :=
  .writePure rfl ⟨t.replaceOp v, .of_table t (t.replace_sql_sound v)⟩ (fun x => x)

/-- Whole-row `UPDATE t SET … WHERE pk = $1` and discard the `Bool` result. -/
def replace_ {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V) : TxnM Db E Unit :=
  .writePure rfl ⟨t.replaceOp v, .of_table t (t.replace_sql_sound v)⟩ fun _ => ()

/-- Whole-row `UPDATE t SET … WHERE pk = $1 RETURNING *`. -/
def replaceReturning {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (v : V) :
    TxnM Db E (Option V) :=
  .writePure rfl ⟨t.replaceReturningOp v, .of_table t (t.replaceReturning_sql_sound v)⟩ (fun x => x)

/-- Partial-column `UPDATE t SET <sets> WHERE pk = $1`. -/
def patch {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (sets : SetClause t.codec) : TxnM Db E Bool :=
  .writePure rfl ⟨t.patchOp k sets, .of_table t (t.patch_sql_sound k sets)⟩ (fun x => x)

/-- Partial-column `UPDATE t SET <sets> WHERE pk = $1 RETURNING *`. -/
def patchReturning {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K)
    (sets : SetClause t.codec) : TxnM Db E (Option V) :=
  .writePure rfl ⟨t.patchReturningOp k sets, .of_table t (t.patchReturning_sql_sound k sets)⟩ (fun x => x)

/-- Derived SQL-executable read-modify-write for an arbitrary Lean function `f : V → V`: executes
as `SELECT … WHERE pk = $1` followed by whole-row `UPDATE … WHERE pk = $1` (zero opaque closures
in SQL). Returns `false` without writing if `f` changes the row's primary key. -/
def modify {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (f : V → V) :
    TxnM Db E Bool := do
  match ← t.get k with
  | none => pure false
  | some v =>
    let v' := f v
    if t.codec.keyOf v' == k then t.replace v' else pure false

/-- Derived SQL-executable read-modify-write returning the updated row (`get` + `replaceReturning`).
Returns `none` without writing if `f` changes the row's primary key. -/
def modifyReturning {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) (f : V → V) :
    TxnM Db E (Option V) := do
  match ← t.get k with
  | none => pure none
  | some v =>
    let v' := f v
    if t.codec.keyOf v' == k then t.replaceReturning v' else pure none

/-- Bulk `UPDATE t SET <sets> WHERE <w> RETURNING *` (returned rows sorted deterministically by PK). -/
def updateWhere {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec)
    (sets : SetClause t.codec) : TxnM Db E (List V) :=
  .writePure rfl ⟨t.updateWhereOp w sets, .of_table t (t.updateWhere_sql_sound w sets)⟩ (fun x => x)

/-- Bulk `UPDATE t SET <sets> WHERE <w>` returning the number of updated rows. -/
def updateWhereCount {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec)
    (sets : SetClause t.codec) : TxnM Db E Nat :=
  .writePure rfl ⟨t.updateWhereCountOp w sets, .of_table t (t.updateWhereCount_sql_sound w sets)⟩ (fun x => x)

def delete {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) : TxnM Db E Bool :=
  .writePure rfl ⟨t.deleteOp k, .of_table t (t.delete_sql_sound k)⟩ (fun x => x)

/-- Delete row by PK and discard the `Bool` result. -/
def delete_ {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) : TxnM Db E Unit :=
  .writePure rfl ⟨t.deleteOp k, .of_table t (t.delete_sql_sound k)⟩ fun _ => ()

def deleteReturning {E : Type} [BEq K] [LawfulBEq K] (t : TableRef Db K V) (k : K) : TxnM Db E (Option V) :=
  .writePure rfl ⟨t.deleteReturningOp k, .of_table t (t.deleteReturning_sql_sound k)⟩ (fun x => x)

/-- Bulk `DELETE FROM t WHERE <w> RETURNING *` (returned rows sorted deterministically by PK). -/
def deleteWhere {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec) :
    TxnM Db E (List V) :=
  .writePure rfl ⟨t.deleteWhereOp w, .of_table t (t.deleteWhere_sql_sound w)⟩ (fun x => x)

/-- Bulk `DELETE FROM t WHERE <w>` returning the number of deleted rows. -/
def deleteWhereCount {E : Type} (t : TableRef Db K V) (w : WhereClause t.codec) :
    TxnM Db E Nat :=
  .writePure rfl ⟨t.deleteWhereCountOp w, .of_table t (t.deleteWhereCount_sql_sound w)⟩ (fun x => x)

end TableRef

/-- A table of a schema holding no rows represents the empty map. -/
theorem TableCodec.Represents.empty {K V : Type} (c : TableCodec K V) (schema : Sql.Schema)
    (h : schema.any (·.name == c.table.name) = true) :
    c.Represents ∅ (Sql.State.empty schema) where
  holds := by simpa [Sql.State.holds, Sql.State.empty, List.any_map] using h
  keysMatch := fun _ hkv => by cases hkv
  rowsPerm := by
    have hrows : (Sql.State.empty schema).rows c.table.name = [] := by
      simp only [Sql.State.rows, Sql.State.empty]
      induction schema with
      | nil => rfl
      | cons t rest ih =>
        simp only [List.map_cons, List.lookup_cons, List.any_cons, Bool.or_eq_true] at h ⊢
        cases hn : c.table.name == t.name with
        | true => rfl
        | false =>
          simp only
          by_cases hrest : rest.any (·.name == c.table.name) = true
          · exact ih hrest
          · have hnone : (rest.map fun t => (t.name, ([] : List Sql.Row))).lookup c.table.name = none := by
              rw [List.lookup_eq_none_iff]
              intro p hp
              obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hp
              simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at hrest
              have := hrest t' ht'
              simpa using fun h => (beq_eq_false_iff_ne.mp this) h.symm
            rw [hnone]; rfl
    rw [hrows]
    exact List.Perm.refl _

end Lanes.Db
