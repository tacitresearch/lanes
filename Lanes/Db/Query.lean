/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Basic
public import Lanes.Db.TableMap

/-!
# The v0.1 SQL IR (`SqlCond`, `SqlWhere`, `RichScan`, `SqlOp`), and pure reference evaluation

Each `SqlOp` has a pure reference evaluator (`SqlOp.exec`) over `Db`, compiled to PostgreSQL SQL
(`Lanes/Services/Postgres/Sql.lean`) and SQLite SQL (`Lanes/Services/Sqlite/Sql.lean`), and
compared against PostgreSQL in `LanesTests/Oracle/Service/Db.lean`.
-/

@[expose] public section

namespace Lanes.Db

inductive Order where
  | asc
  | desc
  deriving DecidableEq, Repr, Hashable

namespace Scan

/-- The most rows one scan returns. -/
def limit_max : Nat := 10000

/-- The most values one `IN` / `= ANY` filter holds. -/
def in_max : Nat := 512

end Scan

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

/-! ## Rich v0.1 SQL IR (`SqlCond`, `KeysetBound`, `RichScan`, `SqlOp`) -/

/-- Rich column condition for v0.1 SQL compilation (`IS NULL`, `IS NOT NULL`, `!=`, `LIKE`,
`ILIKE`, `= ANY($1::type[])`, and ordered comparisons). -/
inductive SqlCond where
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

def SqlCond.values : SqlCond → List Value
  | .eq v | .ne v | .gt v | .ge v | .lt v | .le v => [v]
  | .isNull | .isNotNull => []
  | .like p | .ilike p => [.text p]
  | .anyOf vs => vs

def SqlCond.holds (c : SqlCond) (x : Value) : Bool :=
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
`AND` / `OR` / `NOT` / atomic column conditions (`SqlCond`). -/
inductive SqlWhere where
  | true_
  | atom (col : Nat) (cond : SqlCond)
  | and (a b : SqlWhere)
  | or (a b : SqlWhere)
  | not (w : SqlWhere)
  deriving DecidableEq, Repr, Hashable

namespace SqlWhere

def holds : SqlWhere → Row → Bool
  | .true_, _ => true
  | .atom col cond, r => cond.holds (r.getD col .null)
  | .and a b, r => a.holds r && b.holds r
  | .or a b, r => a.holds r || b.holds r
  | .not w, r => !(w.holds r)

def values : SqlWhere → List Value
  | .true_ => []
  | .atom _ c => c.values
  | .and a b | .or a b => a.values ++ b.values
  | .not w => w.values

def condValid (t : Table) (n : Nat) (c : SqlCond) : Bool :=
  n < t.columns.length &&
  match c with
  | .isNull | .isNotNull => true
  | .like p | .ilike p =>
    !p.toList.contains '\x00' && t.columns[n]?.any (·.ty == .text)
  | .anyOf vs =>
    vs.length ≤ Scan.in_max && vs.all fun v => v != .null && t.columns[n]?.any (·.admits v)
  | _ => c.values.all fun v => v != .null && t.columns[n]?.any (·.admits v)

def valid (t : Table) : SqlWhere → Bool
  | .true_ => true
  | .atom n c => condValid t n c
  | .and a b | .or a b => valid t a && valid t b
  | .not w => valid t w

def ofConds : List (Nat × SqlCond) → SqlWhere
  | [] => .true_
  | [(n, c)] => .atom n c
  | (n, c) :: rest => .and (.atom n c) (ofConds rest)

end SqlWhere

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

/-- Rich v0.1 scan descriptor with arbitrary `SqlCond`s / `SqlWhere`, tuple keyset pagination,
and explicit `orderBy` decoupled from `= ANY`. -/
structure RichScan where
  table : Table
  conds : List (Nat × SqlCond) := []
  where_ : SqlWhere := .true_
  keyset : Option KeysetBound := none
  orderBy : List OrderSpec := []
  limit : Nat := Scan.limit_max
  deriving DecidableEq, Repr, Hashable

namespace RichScan

def «matches» (s : RichScan) (r : Row) : Bool :=
  s.conds.all (fun (n, c) => c.holds (r.getD n .null))
    && s.where_.holds r
    && s.keyset.all (·.holds r)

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

def before (s : RichScan) (a b : Row) : Bool :=
  compareBy s.orderBy s.table a b != .gt

def run (s : RichScan) (rows : List Row) : List Row :=
  ((rows.filter s.matches).mergeSort s.before).take s.limit

def valid (s : RichScan) : Bool :=
  s.table.valid && s.limit ≤ Scan.limit_max
    && s.orderBy.all (fun sp => sp.column < s.table.columns.length)
    && s.keyset.all (fun kb =>
      !kb.columns.isEmpty && kb.columns.length == kb.values.length
        && (kb.columns.zip kb.values).all fun (n, v) =>
          v != .null && s.table.columns[n]?.any (fun c => !c.nullable && c.admits v))
    && s.conds.all (fun (n, c) => SqlWhere.condValid s.table n c)
    && s.where_.valid s.table
    && ((s.conds.flatMap fun (_, c) => c.values).map Value.wireBytes).sum
        + (s.where_.values.map Value.wireBytes).sum
        + (s.keyset.map fun kb => (kb.values.map Value.wireBytes).sum).getD 0 ≤ Table.rowBytes_max

end RichScan

/-- Aggregate function for `SqlOp.aggregate`. -/
inductive AggFn where
  | sum
  | min
  | max
  | avg
  deriving DecidableEq, Repr, Hashable

/-- Result of `SqlOp.aggregate`. -/
inductive AggResult where
  | sum (v : Int64)
  | opt (v : Option Int64)
  | avg (v : Option (Int64 × Nat))
  deriving DecidableEq, Repr, Hashable

/-- Untyped wire-level SQL response returned by PostgreSQL, SQLite, or the pure `SqlOp.exec`
evaluator, decoded by `ReadOp.decode` / `WriteOp.decode`. -/
inductive SqlResult where
  | row (r : Option Row)
  | rows (rs : List Row)
  | count (n : Nat)
  | bool (b : Bool)
  | agg (r : AggResult)
  | unit
  deriving DecidableEq, Repr

/-- Rich v0.1 SQL operation AST for direct compilation in PostgreSQL (`P3-A`) and SQLite (`P3-C`),
supporting `RETURNING`, `EXISTS`, aggregates, PK partial `patch`,
and bulk `UPDATE`/`DELETE`. -/
inductive SqlOp where
  | get (table : Table) (key : Row)
  | scan (s : RichScan)
  | count (s : RichScan)
  | exists_ (s : RichScan)
  | aggregate (s : RichScan) (fn : AggFn) (col : Nat)
  | insert (table : Table) (row : Row)
  | upsert (table : Table) (row : Row)
  | update (table : Table) (row : Row) (returning : Bool := false)
  | patch (table : Table) (key : Row) (sets : List (Nat × Value)) (returning : Bool := false)
  | updateWhere (table : Table) (conds : List (Nat × SqlCond)) (sets : List (Nat × Value))
      (returning : Bool := false) (extraWhere : SqlWhere := .true_)
  | delete (table : Table) (key : Row) (returning : Bool := false)
  | deleteWhere (table : Table) (conds : List (Nat × SqlCond)) (returning : Bool := false)
      (extraWhere : SqlWhere := .true_)
  /-- Read-only raw SQL escape hatch (used exclusively by `RawQuery` inside `READ ONLY`
  transactions). `tables` names every table the query reads for live-query invalidation footprints. -/
  | rawRead (tables : List String) (sql : String) (params : List Value)
  deriving DecidableEq, Repr, Hashable

def SqlOp.Ret : SqlOp → Type
  | .get .. => Option Row
  | .scan _ => List Row
  | .count _ => Nat
  | .exists_ _ => Bool
  | .aggregate .. => AggResult
  | .insert .. | .upsert .. => Bool
  | .update _ _ true | .patch _ _ _ true | .delete _ _ true => Option Row
  | .update _ _ false | .patch _ _ _ false | .delete _ _ false => Bool
  | .updateWhere _ _ _ true _ | .deleteWhere _ _ true _ => List Row
  | .updateWhere _ _ _ false _ | .deleteWhere _ _ false _ => Nat
  | .rawRead .. => List Row

def SqlOp.table : SqlOp → Table
  | .get t _ | .insert t _ | .upsert t _ | .update t _ _
  | .patch t _ _ _ | .updateWhere t _ _ _ _ | .delete t _ _ | .deleteWhere t _ _ _ => t
  | .scan s | .count s | .exists_ s | .aggregate s _ _ => s.table
  | .rawRead .. => { name := "", key := 0, columns := [] }

/-- Target table of a `SqlOp`, or `none` for `rawRead` (which may span multiple tables). -/
def SqlOp.table? : SqlOp → Option Table
  | .rawRead .. => none
  | o => some o.table

def SqlOp.writes : SqlOp → Bool
  | .get .. | .scan _ | .count _ | .exists_ _ | .aggregate .. | .rawRead .. => false
  | _ => true

def applySets (r : Row) (sets : List (Nat × Value)) : Row :=
  sets.foldl (fun acc (n, v) => acc.set n v) r

def SqlOp.valid : SqlOp → Bool
  | .get t k | .delete t k _ => t.valid && t.admitsKey k
  | .scan s | .count s | .exists_ s => s.valid
  | .aggregate s _ col => s.valid && s.table.columns[col]?.any (·.ty == .int)
  | .insert t r | .upsert t r | .update t r _ => t.valid && t.admits r
  | .patch t k sets _ =>
    t.valid && t.admitsKey k && !sets.isEmpty
      && sets.all (fun (n, v) => t.key ≤ n && t.columns[n]?.any (·.admits v))
  | .updateWhere t conds sets _ extraWhere =>
    let sc : RichScan := { table := t, conds, where_ := extraWhere }
    sc.valid && !sets.isEmpty
      && sets.all (fun (n, v) => t.key ≤ n && t.columns[n]?.any (·.admits v))
  | .deleteWhere t conds _ extraWhere => ({ table := t, conds, where_ := extraWhere } : RichScan).valid
  | .rawRead tables sql params =>
    !sql.isEmpty && !sql.toList.contains '\x00'
      && tables.all identifier
      && params.all (fun v => match v with | .text s => !s.toList.contains '\x00' | _ => true)
      && (params.map Value.wireBytes).sum ≤ Table.rowBytes_max

def aggInts (s : RichScan) (col : Nat) (rows : List Row) : List Int64 :=
  (rows.filter s.matches).filterMap fun r =>
    match r.getD col .null with | .int i => some i | _ => none

/-- A `SUM` (or the sum under an `AVG`) whose exact value leaves `Int64`, which PostgreSQL refuses
with `22003` and SQLite's driver refuses on decoding (`Sqlite.Sql.exactSum`). -/
def SqlOp.overflows : SqlOp → List Row → Bool
  | .aggregate s .sum col, rows | .aggregate s .avg col, rows =>
    !fitsInt64 ((aggInts s col rows).foldl (fun acc x => acc + x.toInt) 0)
  | _, _ => false

def SqlOp.onRows : (o : SqlOp) → List Row → o.Ret × List Row
  | .get t k, rows => (rows.find? (t.hasKey k), rows)
  | .scan s, rows => (s.run rows, rows)
  | .count s, rows => ((rows.filter s.matches).length, rows)
  | .exists_ s, rows => (rows.any s.matches, rows)
  | .aggregate s fn col, rows =>
    let vals := aggInts s col rows
    let res : AggResult := match fn with
      | .sum => .sum (vals.foldl (· + ·) 0)
      | .min => .opt (vals.foldl (fun acc x =>
          match acc with | none => some x | some c => some (if x < c then x else c)) none)
      | .max => .opt (vals.foldl (fun acc x =>
          match acc with | none => some x | some c => some (if c < x then x else c)) none)
      | .avg => .avg (if vals.isEmpty then none else some (vals.foldl (· + ·) 0, vals.length))
    (res, rows)
  | .insert t r, rows =>
    if rows.any (t.hasKey (t.keyOf r)) || t.clashes rows r then (false, rows)
    else (true, t.insertSorted r rows)
  | .upsert t r, rows =>
    if t.clashes rows r then (false, rows)
    else (true, t.insertSorted r (t.without (t.keyOf r) rows))
  | .update t r false, rows =>
    if !rows.any (t.hasKey (t.keyOf r)) || t.clashes rows r then (false, rows)
    else (true, rows.map fun x => if t.hasKey (t.keyOf r) x then r else x)
  | .update t r true, rows =>
    if !rows.any (t.hasKey (t.keyOf r)) || t.clashes rows r then (none, rows)
    else (some r, rows.map fun x => if t.hasKey (t.keyOf r) x then r else x)
  | .patch t k sets ret, rows =>
    match rows.find? (t.hasKey k) with
    | none => match ret with | true => (none, rows) | false => (false, rows)
    | some old =>
      let r' := applySets old sets
      if t.clashes rows r' then
        match ret with | true => (none, rows) | false => (false, rows)
      else
        let rows' := rows.map fun x => if t.hasKey k x then r' else x
        match ret with | true => (some r', rows') | false => (true, rows')
  | .updateWhere t conds sets ret extraWhere, rows =>
    let sc : RichScan := { table := t, conds, where_ := extraWhere }
    let nextRows := rows.map fun r => if sc.matches r then applySets r sets else r
    let updated := (rows.filter sc.matches).map (applySets · sets)
    let ok := !(updated.any fun r => t.clashes nextRows r)
    let finalRows := if ok then nextRows else rows
    let finalUpdated := if ok then updated else []
    match ret with
    | true => (finalUpdated, finalRows)
    | false => (finalUpdated.length, finalRows)
  | .delete t k false, rows => (rows.any (t.hasKey k), t.without k rows)
  | .delete t k true, rows => (rows.find? (t.hasKey k), t.without k rows)
  | .deleteWhere t conds ret extraWhere, rows =>
    let sc : RichScan := { table := t, conds, where_ := extraWhere }
    let removed := rows.filter sc.matches
    let kept := rows.filter (!sc.matches ·)
    match ret with
    | true => (removed, kept)
    | false => (removed.length, kept)
  | .rawRead .., rows => ([], rows)

def SqlOp.apply (o : SqlOp) (db : Db) : Except String (o.Ret × Db) :=
  match o with
  | .rawRead .. => .error "rawRead requires a SQL backend"
  | o =>
    if o.valid && db.holds o.table.name then
      if o.overflows (db.rows o.table.name) then .error s!"integer overflow in an aggregate of {o.table.name}"
      else
        let (ret, rows) := o.onRows (db.rows o.table.name)
        .ok (ret, if o.writes then db.setRows o.table.name rows else db)
    else .error s!"a SQL operation on {o.table.name} that the schema does not admit"

def SqlOp.toResult : (o : SqlOp) → o.Ret → SqlResult
  | .get .., r => .row r
  | .scan _, rs => .rows rs
  | .count _, n => .count n
  | .exists_ _, b => .bool b
  | .aggregate .., a => .agg a
  | .insert .., b | .upsert .., b => .bool b
  | .update _ _ true, r | .patch _ _ _ true, r | .delete _ _ true, r => .row r
  | .update _ _ false, b | .patch _ _ _ false, b | .delete _ _ false, b => .bool b
  | .updateWhere _ _ _ true _, rs | .deleteWhere _ _ true _, rs => .rows rs
  | .updateWhere _ _ _ false _, n | .deleteWhere _ _ false _, n => .count n
  | .rawRead .., rs => .rows rs

/-- Pure SQL reference evaluator returning uniform `SqlResult` for `DbM.runViaSql` and
SQL-lowering soundness proofs. -/
def SqlOp.exec (db : Db) (o : SqlOp) : Except String (SqlResult × Db) :=
  (o.apply db).map fun (r, db') => (o.toResult r, db')

end Lanes.Db
