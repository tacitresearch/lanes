/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Basic
public import Lanes.Db.TableMap

/-!
# The v0.1 SQL IR (`SqlCond`, `SqlWhere`, `RichScan`, `SqlOp`), and pure reference evaluation

Each `SqlOp` has a pure reference evaluator (`SqlOp.exec`) over `Raw`, compiled to PostgreSQL SQL
(`Lanes/Services/Postgres/Sql.lean`) and SQLite SQL (`Lanes/Services/Sqlite/Sql.lean`), and
compared against PostgreSQL in `LanesTests/Oracle/Service/Db.lean`.
-/

@[expose] public section

namespace Lanes.Db.Sql

inductive Order where
  | asc
  | desc
  deriving DecidableEq, Repr, Hashable

namespace Table

variable (t : Table)

def hasKey (key : Row) (r : Row) : Bool := t.keyOf r == key

/-- Whether a row of another key has the values of `row` in a unique index. -/
def clashes (rows : List Row) (row : Row) : Bool :=
  t.indexes.any fun i => i.unique &&
    rows.any fun r => t.keyOf r != t.keyOf row && i.project r == i.project row

@[simp] theorem clashes_eq_false_of_no_unique (t : Table) (h : t.indexes.filter (·.unique) = [])
    (rows : List Row) (row : Row) : t.clashes rows row = false := by
  unfold clashes
  cases ha : t.indexes.any _ with
  | false => rfl
  | true =>
    obtain ⟨i, hi, hiu⟩ := List.any_eq_true.mp ha
    simp only [Bool.and_eq_true] at hiu
    have hmem : i ∈ t.indexes.filter (·.unique) := List.mem_filter.mpr ⟨hi, hiu.1⟩
    rw [h] at hmem
    cases hmem

/-- Insert by key into rows sorted by key. -/
def insertSorted (row : Row) : List Row → List Row
  | [] => [row]
  | r :: rest =>
    if compareRows (t.keyOf row) (t.keyOf r) == .lt then row :: r :: rest
    else r :: insertSorted row rest

def without (key : Row) (rows : List Row) : List Row := rows.filter (!t.hasKey key ·)

end Table

/-! ## SQL IR (`Cond`, `Where`, `KeysetBound`, `Scan`, `Op`) -/

/-- The most rows one scan returns. -/
def Scan.limit_max : Nat := 10000

/-- The most values one `IN` / `= ANY` filter holds. -/
def Scan.in_max : Nat := 512

/-- Column condition for SQL compilation (`IS NULL`, `IS NOT NULL`, `!=`, `LIKE`,
`ILIKE`, `= ANY($1::type[])`, and ordered comparisons). -/
inductive Cond where
  | eq (v : Value)
  | ne (v : Value)
  | gt (v : Value)
  | ge (v : Value)
  | lt (v : Value)
  | le (v : Value)
  | isNull
  | isNotNull
  | like (pat : String)
  | ilike (pat : String)
  | anyOf (vs : List Value)
  deriving DecidableEq, Repr, Hashable

def Cond.values : Cond → List Value
  | .eq v | .ne v | .gt v | .ge v | .lt v | .le v => [v]
  | .isNull | .isNotNull => []
  | .like p | .ilike p => [.text p]
  | .anyOf vs => vs

def Cond.holds (c : Cond) (x : Value) : Bool :=
  match c with
  | .isNull => x == .null
  | .isNotNull => x != .null
  | .eq v => x != .null && x.compare v == .eq
  | .ne v => x != .null && x.compare v != .eq
  | .gt v => x != .null && x.compare v == .gt
  | .ge v => x != .null && x.compare v != .lt
  | .lt v => x != .null && x.compare v == .lt
  | .le v => x != .null && x.compare v != .gt
  | .like pat => match x with | .text s => sqlLike s pat | _ => false
  | .ilike pat => match x with | .text s => sqlILike s pat | _ => false
  | .anyOf vs => x != .null && vs.any fun v => x.compare v == .eq

/-- Composable SQL `WHERE` boolean expression over column indices, lowering directly to SQL
`AND` / `OR` / `NOT` / atomic column conditions (`Cond`). -/
inductive Where where
  | true_
  | atom (col : Nat) (cond : Cond)
  | and (a b : Where)
  | or (a b : Where)
  | not (w : Where)
  deriving DecidableEq, Repr, Hashable

namespace Where

def holds : Where → Row → Bool
  | .true_, _ => true
  | .atom col cond, r => cond.holds (r.getD col .null)
  | .and a b, r => a.holds r && b.holds r
  | .or a b, r => a.holds r || b.holds r
  | .not w, r => !(w.holds r)

def values : Where → List Value
  | .true_ => []
  | .atom _ c => c.values
  | .and a b | .or a b => a.values ++ b.values
  | .not w => w.values

def condValid (t : Table) (n : Nat) (c : Cond) : Bool :=
  n < t.columns.length &&
  match c with
  | .isNull | .isNotNull => true
  | .like p | .ilike p =>
    !p.toList.contains '\x00' && t.columns[n]?.any (·.ty == .text)
  | .anyOf vs =>
    vs.length ≤ Scan.in_max && vs.all fun v => v != .null && t.columns[n]?.any (·.admits v)
  | _ => c.values.all fun v => v != .null && t.columns[n]?.any (·.admits v)

def valid (t : Table) : Where → Bool
  | .true_ => true
  | .atom n c => condValid t n c
  | .and a b | .or a b => valid t a && valid t b
  | .not w => valid t w

def ofConds : List (Nat × Cond) → Where
  | [] => .true_
  | [(n, c)] => .atom n c
  | (n, c) :: rest => .and (.atom n c) (ofConds rest)

end Where

/-- An uncorrelated subquery projecting one column from a table under a `Where` filter. -/
structure Subquery where
  table : Table
  col : Nat
  where_ : Where := .true_
  deriving DecidableEq, Repr, Hashable

/-- Composable outer-row filter supporting `Where` predicates and typed uncorrelated
semi-join subqueries (`col IN (SELECT sub.col FROM sub.table WHERE sub.where_)`). -/
inductive Filter where
  | base (w : Where)
  | inSubquery (col : Nat) (sub : Subquery)
  | and (a b : Filter)
  | or (a b : Filter)
  | not (f : Filter)
  deriving DecidableEq, Repr, Hashable

namespace Filter

/-- The most semi-join subqueries one `Filter` may contain. -/
def subquery_max : Nat := 8

def subqueryCount : Filter → Nat
  | .base _ => 0
  | .inSubquery _ _ => 1
  | .and a b | .or a b => a.subqueryCount + b.subqueryCount
  | .not f => f.subqueryCount

def values : Filter → List Value
  | .base w => w.values
  | .inSubquery _ sub => sub.where_.values
  | .and a b | .or a b => a.values ++ b.values
  | .not f => f.values

def subTables : Filter → List Table
  | .base _ => []
  | .inSubquery _ sub => [sub.table]
  | .and a b | .or a b => a.subTables ++ b.subTables
  | .not f => f.subTables

def holds (db : State) : Filter → Row → Bool
  | .base w, r => w.holds r
  | .inSubquery col sub, r =>
    let x := r.getD col .null
    x != .null && (db.rows sub.table.name).any fun sr =>
      sub.where_.holds sr && x.compare (sr.getD sub.col .null) == .eq
  | .and a b, r => a.holds db r && b.holds db r
  | .or a b, r => a.holds db r || b.holds db r
  | .not f, r => !(f.holds db r)

def validNode (outer : Table) : Filter → Bool
  | .base w => w.valid outer
  | .inSubquery col sub =>
    col < outer.columns.length
      && sub.table.valid
      && sub.col < sub.table.columns.length
      && (outer.columns[col]?.map (·.ty) == sub.table.columns[sub.col]?.map (·.ty))
      && sub.where_.valid sub.table
  | .and a b | .or a b => validNode outer a && validNode outer b
  | .not f => validNode outer f

def valid (outer : Table) (f : Filter) : Bool :=
  f.subqueryCount ≤ Filter.subquery_max && f.validNode outer

end Filter

/-- Tuple keyset cursor bound: `(c1, c2, …) > ($1, $2, …)` (or `<`, `>=`, `<=`). -/
structure KeysetBound where
  columns : List Nat
  values : Row
  order : Order := .asc
  inclusive : Bool := false
  deriving DecidableEq, Repr, Hashable

def KeysetBound.holds (kb : KeysetBound) (r : Row) : Bool :=
  let lhs := kb.columns.map (r.getD · .null)
  let ord := compareRows lhs kb.values
  match kb.order, kb.inclusive with
  | .asc, false => ord == .gt
  | .asc, true => ord != .lt
  | .desc, false => ord == .lt
  | .desc, true => ord != .gt

/-- One `ORDER BY` column with its direction, independent of `IN` / `= ANY` filters. -/
structure OrderSpec where
  column : Nat
  order : Order := .asc
  deriving DecidableEq, Repr, Hashable

/-- Scan descriptor with `Where`, tuple keyset pagination,
and explicit `orderBy` decoupled from `= ANY`. -/
structure Scan where
  table : Table
  where_ : Where := .true_
  keyset : Option KeysetBound := none
  orderBy : List OrderSpec := []
  limit : Nat := Scan.limit_max
  deriving DecidableEq, Repr, Hashable

namespace Scan

def «matches» (s : Scan) (r : Row) : Bool :=
  s.where_.holds r && s.keyset.all (·.holds r)

def matchesFilter (s : Scan) (filter : Filter) (db : State) (r : Row) : Bool :=
  s.matches r && filter.holds db r

def compareBy (specs : List OrderSpec) (t : Table) (a b : Row) : Ordering :=
  let rec go : List OrderSpec → Ordering
    | [] => compareRows (t.keyOf a) (t.keyOf b)
    | sp :: rest =>
      let c := Value.compare (a.getD sp.column .null) (b.getD sp.column .null)
      let dir := match sp.order with
        | .asc => c
        | .desc => match c with | .lt => .gt | .gt => .lt | .eq => .eq
      dir.then (go rest)
  go specs

def before (s : Scan) (a b : Row) : Bool :=
  compareBy s.orderBy s.table a b != .gt

def run (s : Scan) (rows : List Row) : List Row :=
  ((rows.filter s.matches).mergeSort s.before).take s.limit

def runFilter (s : Scan) (filter : Filter) (db : State) (rows : List Row) : List Row :=
  ((rows.filter (s.matchesFilter filter db)).mergeSort s.before).take s.limit

def valid (s : Scan) : Bool :=
  s.table.valid && s.limit ≤ Scan.limit_max
    && s.orderBy.all (fun sp => sp.column < s.table.columns.length)
    && s.keyset.all (fun kb =>
      !kb.columns.isEmpty && kb.columns.length == kb.values.length
        && (kb.columns.zip kb.values).all fun (n, v) =>
          v != .null && s.table.columns[n]?.any (fun c => !c.nullable && c.admits v))
    && s.where_.valid s.table
    && (s.where_.values.map Value.wireBytes).sum
        + (s.keyset.map fun kb => (kb.values.map Value.wireBytes).sum).getD 0 ≤ Table.rowBytes_max

def validWithFilter (s : Scan) (filter : Filter) : Bool :=
  s.valid && filter.valid s.table
    && (s.where_.values.map Value.wireBytes).sum
        + (s.keyset.map fun kb => (kb.values.map Value.wireBytes).sum).getD 0
        + (filter.values.map Value.wireBytes).sum ≤ Table.rowBytes_max

end Scan

/-- Aggregate function for `Op.aggregate`. -/
inductive AggFn where
  | sum
  | min
  | max
  | avg
  deriving DecidableEq, Repr, Hashable

/-- Result of `Op.aggregate`. -/
inductive AggResult where
  | sum (v : Int64)
  | opt (v : Option Int64)
  | avg (v : Option (Int64 × Nat))
  deriving DecidableEq, Repr, Hashable

/-- Deterministic ordering for `Op.countBy` (`GROUP BY` count) results.
`countDesc` and `countAsc` tie-break by the group key ascending with `NULL`s first,
matching `Value.compare` (where `.null` has rank 0). -/
inductive GroupOrder where
  | keyAsc
  | keyDesc
  | countDesc
  | countAsc
  deriving DecidableEq, Repr, Hashable

namespace GroupOrder

def compare (o : GroupOrder) (a b : Value × Nat) : Ordering :=
  match o with
  | .keyAsc => a.1.compare b.1
  | .keyDesc => b.1.compare a.1
  | .countDesc => (Ord.compare b.2 a.2).then (a.1.compare b.1)
  | .countAsc => (Ord.compare a.2 b.2).then (a.1.compare b.1)

def before (o : GroupOrder) (a b : Value × Nat) : Bool :=
  o.compare a b != .gt

def beforeOn {β : Type} (o : GroupOrder) (enc : β → Value) (a b : β × Nat) : Bool :=
  o.before (enc a.1, a.2) (enc b.1, b.2)

end GroupOrder

/-- Untyped wire-level SQL response returned by PostgreSQL, SQLite, or the pure `Op.exec`
evaluator, decoded by `ReadOp.decode` / `WriteOp.decode`. -/
inductive Result where
  | row (r : Option Row)
  | rows (rs : List Row)
  | count (n : Nat)
  | bool (b : Bool)
  | agg (r : AggResult)
  | groupCounts (gs : List (Value × Nat))
  deriving DecidableEq, Repr

/-- SQL operation AST for direct compilation in PostgreSQL and SQLite,
supporting `RETURNING`, `EXISTS`, aggregates, `GROUP BY` counts, PK partial `patch`,
and bulk `UPDATE`/`DELETE`. -/
inductive Op where
  | get (table : Table) (key : Row)
  | scan (s : Scan)
  | count (s : Scan)
  | exists_ (s : Scan)
  | scanFilter (s : Scan) (filter : Filter)
  | countFilter (s : Scan) (filter : Filter)
  | existsFilter (s : Scan) (filter : Filter)
  | aggregate (s : Scan) (fn : AggFn) (col : Nat)
  | countBy (s : Scan) (col : Nat) (order : GroupOrder := .keyAsc)
  | insert (table : Table) (row : Row)
  | upsert (table : Table) (row : Row)
  | update (table : Table) (row : Row) (returning : Bool := false)
  | patch (table : Table) (key : Row) (sets : List (Nat × Value)) (returning : Bool := false)
  | updateWhere (table : Table) (sets : List (Nat × Value))
      (returning : Bool := false) (where_ : Where := .true_)
  | delete (table : Table) (key : Row) (returning : Bool := false)
  | deleteWhere (table : Table) (returning : Bool := false)
      (where_ : Where := .true_)
  deriving DecidableEq, Repr, Hashable

def Op.Ret : Op → Type
  | .get .. => Option Row
  | .scan _ | .scanFilter _ _ => List Row
  | .count _ | .countFilter _ _ => Nat
  | .exists_ _ | .existsFilter _ _ => Bool
  | .aggregate .. => AggResult
  | .countBy .. => List (Value × Nat)
  | .insert .. | .upsert .. => Bool
  | .update _ _ true | .patch _ _ _ true | .delete _ _ true => Option Row
  | .update _ _ false | .patch _ _ _ false | .delete _ _ false => Bool
  | .updateWhere _ _ true _ | .deleteWhere _ true _ => List Row
  | .updateWhere _ _ false _ | .deleteWhere _ false _ => Nat

def Op.table : Op → Table
  | .get t _ | .insert t _ | .upsert t _ | .update t _ _
  | .patch t _ _ _ | .updateWhere t _ _ _ | .delete t _ _ | .deleteWhere t _ _ => t
  | .scan s | .count s | .exists_ s | .scanFilter s _ | .countFilter s _ | .existsFilter s _
  | .aggregate s _ _ | .countBy s _ _ => s.table

def Op.extraTables : Op → List Table
  | .scanFilter _ f | .countFilter _ f | .existsFilter _ f => f.subTables
  | _ => []

def Op.writes : Op → Bool
  | .get .. | .scan _ | .count _ | .exists_ _
  | .scanFilter _ _ | .countFilter _ _ | .existsFilter _ _ | .aggregate .. | .countBy .. => false
  | _ => true

def applySets (r : Row) (sets : List (Nat × Value)) : Row :=
  sets.foldl (fun acc (n, v) => acc.set n v) r

def Op.valid : Op → Bool
  | .get t k | .delete t k _ => t.valid && t.admitsKey k
  | .scan s | .count s | .exists_ s => s.valid
  | .scanFilter s f | .countFilter s f | .existsFilter s f => s.validWithFilter f
  | .aggregate s _ col => s.valid && s.table.columns[col]?.any (·.ty == .int)
  | .countBy s col _ => s.valid && s.keyset.isNone && col < s.table.columns.length
  | .insert t r | .upsert t r | .update t r _ => t.valid && t.admits r
  | .patch t k sets _ =>
    t.valid && t.admitsKey k && !sets.isEmpty
      && sets.all (fun (n, v) => t.key ≤ n && t.columns[n]?.any (·.admits v))
  | .updateWhere t sets _ where_ =>
    let sc : Scan := { table := t, where_ }
    sc.valid && !sets.isEmpty
      && sets.all (fun (n, v) => t.key ≤ n && t.columns[n]?.any (·.admits v))
  | .deleteWhere t _ where_ => ({ table := t, where_ } : Scan).valid

def aggInts (s : Scan) (col : Nat) (rows : List Row) : List Int64 :=
  (rows.filter s.matches).filterMap fun r =>
    match r.getD col .null with | .int i => some i | _ => none

/-- A `SUM` (or the sum under an `AVG`) whose exact value leaves `Int64`, which PostgreSQL refuses
with `22003` and SQLite's driver refuses on decoding (`Sqlite.Sql.exactSum`). -/
def Op.overflows : Op → List Row → Bool
  | .aggregate s .sum col, rows | .aggregate s .avg col, rows =>
    !fitsInt64 ((aggInts s col rows).foldl (fun acc x => acc + x.toInt) 0)
  | _, _ => false

def Op.onState : (o : Op) → State → o.Ret × List Row
  | .get t k, db => let rows := db.rows t.name; (rows.find? (t.hasKey k), rows)
  | .scan s, db => let rows := db.rows s.table.name; (s.run rows, rows)
  | .count s, db => let rows := db.rows s.table.name; ((rows.filter s.matches).length, rows)
  | .exists_ s, db => let rows := db.rows s.table.name; (rows.any s.matches, rows)
  | .scanFilter s f, db => let rows := db.rows s.table.name; (s.runFilter f db rows, rows)
  | .countFilter s f, db => let rows := db.rows s.table.name; ((rows.filter (s.matchesFilter f db)).length, rows)
  | .existsFilter s f, db => let rows := db.rows s.table.name; (rows.any (s.matchesFilter f db), rows)
  | .aggregate s fn col, db =>
    let rows := db.rows s.table.name
    let vals := aggInts s col rows
    let res : AggResult := match fn with
      | .sum => .sum (vals.foldl (· + ·) 0)
      | .min => .opt (vals.foldl (fun acc x =>
          match acc with | none => some x | some c => some (if x < c then x else c)) none)
      | .max => .opt (vals.foldl (fun acc x =>
          match acc with | none => some x | some c => some (if c < x then x else c)) none)
      | .avg => .avg (if vals.isEmpty then none else some (vals.foldl (· + ·) 0, vals.length))
    (res, rows)
  | .countBy s col order, db =>
    let rows := db.rows s.table.name
    let keys := (rows.filter s.matches).map (·.getD col .null)
    (((TableMap.groupCountsOf Value.compare keys).mergeSort order.before).take s.limit, rows)
  | .insert t r, db =>
    let rows := db.rows t.name
    if rows.any (t.hasKey (t.keyOf r)) || t.clashes rows r then (false, rows)
    else (true, t.insertSorted r rows)
  | .upsert t r, db =>
    let rows := db.rows t.name
    if t.clashes rows r then (false, rows)
    else (true, t.insertSorted r (t.without (t.keyOf r) rows))
  | .update t r false, db =>
    let rows := db.rows t.name
    if !rows.any (t.hasKey (t.keyOf r)) || t.clashes rows r then (false, rows)
    else (true, rows.map fun x => if t.hasKey (t.keyOf r) x then r else x)
  | .update t r true, db =>
    let rows := db.rows t.name
    if !rows.any (t.hasKey (t.keyOf r)) || t.clashes rows r then (none, rows)
    else (some r, rows.map fun x => if t.hasKey (t.keyOf r) x then r else x)
  | .patch t k sets ret, db =>
    let rows := db.rows t.name
    match rows.find? (t.hasKey k) with
    | none => match ret with | true => (none, rows) | false => (false, rows)
    | some old =>
      let r' := applySets old sets
      if t.clashes rows r' then
        match ret with | true => (none, rows) | false => (false, rows)
      else
        let rows' := rows.map fun x => if t.hasKey k x then r' else x
        match ret with | true => (some r', rows') | false => (true, rows')
  | .updateWhere t sets ret where_, db =>
    let rows := db.rows t.name
    let sc : Scan := { table := t, where_ }
    let nextRows := rows.map fun r => if sc.matches r then applySets r sets else r
    let updated := (rows.filter sc.matches).map (applySets · sets)
    let ok := !(updated.any fun r => t.clashes nextRows r)
    let finalRows := if ok then nextRows else rows
    let finalUpdated := if ok then updated else []
    match ret with
    | true => (finalUpdated, finalRows)
    | false => (finalUpdated.length, finalRows)
  | .delete t k false, db => let rows := db.rows t.name; (rows.any (t.hasKey k), t.without k rows)
  | .delete t k true, db => let rows := db.rows t.name; (rows.find? (t.hasKey k), t.without k rows)
  | .deleteWhere t ret where_, db =>
    let rows := db.rows t.name
    let sc : Scan := { table := t, where_ }
    let removed := rows.filter sc.matches
    let kept := rows.filter (!sc.matches ·)
    match ret with
    | true => (removed, kept)
    | false => (removed.length, kept)

def Op.apply (o : Op) (db : State) : Except String (o.Ret × State) :=
  if o.valid && db.holds o.table.name && o.extraTables.all (fun t => db.holds t.name) then
    if o.overflows (db.rows o.table.name) then .error s!"integer overflow in an aggregate of {o.table.name}"
    else
      let (ret, rows) := o.onState db
      .ok (ret, if o.writes then db.setRows o.table.name rows else db)
  else .error s!"a SQL operation on {o.table.name} that the schema does not admit"

def Op.toResult : (o : Op) → o.Ret → Result
  | .get .., r => .row r
  | .scan _, rs | .scanFilter _ _, rs => .rows rs
  | .count _, n | .countFilter _ _, n => .count n
  | .exists_ _, b | .existsFilter _ _, b => .bool b
  | .aggregate .., a => .agg a
  | .countBy .., gs => .groupCounts gs
  | .insert .., b | .upsert .., b => .bool b
  | .update _ _ true, r | .patch _ _ _ true, r | .delete _ _ true, r => .row r
  | .update _ _ false, b | .patch _ _ _ false, b | .delete _ _ false, b => .bool b
  | .updateWhere _ _ true _, rs | .deleteWhere _ true _, rs => .rows rs
  | .updateWhere _ _ false _, n | .deleteWhere _ false _, n => .count n

/-- Pure SQL reference evaluator returning uniform `Result` for `DbM.runViaSql` and
SQL-lowering soundness proofs. -/
def Op.exec (db : State) (o : Op) : Except String (Result × State) :=
  (o.apply db).map fun (r, db') => (o.toResult r, db')

end Lanes.Db.Sql
