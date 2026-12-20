/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Testing.Find
public import Lanes.Testing.Brief
public import Lanes.Db.Columns
public import Lanes.Db.DbM
public import Std.Data.HashSet

/-! Shared row-group helpers for migration checks (`FindMigration`) and typed `TableMap`/`DbM` counterexample search (`Find.Db`). -/

@[expose] public section

namespace Lanes.Find

open Lanes.Db
open Lanes.Db.Sql

/-- A row that may be in a table, and whether it is, once that is decided. -/
structure Cell where
  row : Row
  kept : Option Bool := none

/-- The rows a table may hold, sorted by primary key. -/
structure Group where
  table : Table
  cells : List Cell

namespace Group

/-- The rows decided to be in the table. -/
def rows (g : Group) : List Row := g.cells.filterMap fun c => if c.kept = some true then some c.row else none

def sorted (t : Table) (rows : List Row) : Group where
  table := t
  cells := ((rows.filter t.admits).eraseDups.mergeSort
    fun a b => compareRows (t.keyOf a) (t.keyOf b) != .gt).map ({ row := · })

def values (p : Pools) (c : Column) : List Value :=
  (if c.nullable then [.null] else []) ++ match c.ty with
    | .int => (Sample.sample p).map .int
    | .bytes => (Sample.sample p).map .bytes
    | .text => (Sample.sample p).map .text
    | .bool => [.bool false, .bool true]

/-- Rows made of the pools' values for each column's type, or of the values `only` gives for a
column by name, and of the values `named` for a column by its position. -/
def ofTable (p : Pools) (t : Table) (only : List (String × List Value) := [])
    (named : List (Nat × Value) := []) : Group :=
  .sorted t (t.columns.zipIdx.foldr (init := [[]]) fun (c, i) rest =>
    ((only.lookup c.name).getD (values p c) ++ (named.filter (·.1 == i)).map (·.2)).eraseDups.flatMap
      fun v => rest.map (v :: ·))

/-- Whether each column of the row that `only` gives values holds one of them, or one `named`
for it: what `ofTable` makes of these is a row it allows. -/
def allows (t : Table) (only : List (String × List Value)) (named : List (Nat × Value)) (r : Row) : Bool :=
  (t.columns.zipIdx.zip r).all fun ((c, i), v) => match only.lookup c.name with
    | some vs => vs.contains v || named.contains (i, v)
    | none => true

/-- The first row of each primary key. -/
def firstByKey (t : Table) (rows : List Row) : List Row :=
  (rows.foldl (init := (({} : Std.HashSet Row), ([] : List Row))) fun (seen, kept) r =>
    if seen.contains (t.keyOf r) then (seen, kept) else (seen.insert (t.keyOf r), r :: kept)).2.reverse

/-- Without the rows that do not read back. -/
def db {K α : Type} (g : Group) (t : TableCodec K α) : Group :=
  { g with cells := g.cells.filter fun c => (t.ofRow c.row).isSome }

/-- The rows of these values. -/
def ofValues {K α : Type} (t : TableCodec K α) (as : List α) : Group := .sorted t.table (as.map t.toRow)

/-- Whether two rows may not be in the table together: they have one primary key, or one value
of a unique index. -/
def clash (t : Table) (a b : Row) : Bool :=
  t.keyOf a == t.keyOf b || t.indexes.any fun i => i.unique && i.project a == i.project b

end Group

/-! ## Formatting raw rows for migration counterexamples -/

def showValue : Value → String
  | .null => "null"
  | .int i => toString i
  | .bytes b => toString b.data.toList
  | .text s => s.quote
  | .bool b => toString b

def showRow (t : Table) (r : Row) : String :=
  "{ " ++ ", ".intercalate ((t.columns.zip r).map fun (c, v) => s!"{c.name}: {showValue v}") ++ " }"

def showKey (t : Table) (k : Row) : String := ", ".intercalate (k.map showValue) ++ s!" of {t.name}"

/-- The rows of a database. A row of `other` that is not in it is not printed, and one not in
`other` is marked. -/
def showDb (tables : List Group) (db : Lanes.Db.Sql.State) (other : Lanes.Db.Sql.State := db) : List String :=
  tables.flatMap fun g => (db.rows g.table.name).map fun r =>
    (if (other.rows g.table.name).contains r then "" else "* ") ++ s!"{g.table.name} {showRow g.table r}"

/-! ## Typed `TableMap` / `DbM` counterexample search -/

namespace Db

/-- Convert a finite list of candidate ids into a total id stream for `DbM.run`. -/
def idStream (ids : List Int64) : Nat → Int64 :=
  fun i => ids.getD i (Int64.ofNat i)

/-- A concrete typed database satisfying `cs` on which a `DbM .write` handler commits a post-state
violating `cs`. -/
structure Counterexample {S E A : Type} {Q : Type u} [Lanes.Db.DbState S] (h : Moment → Q → DbM .write S E A)
    (cs : List (Lanes.Db.Invariant S)) where
  before : S
  moment : Moment
  ids : List Int64
  request : Q
  answer : A
  after : S
  nextId : Nat
  holds : All cs before
  runs : (h moment request).run moment (idStream ids) 0 before = .ok (answer, after, nextId)
  breaks : ¬ All cs after

/-- Generate every key-unique `TableMap K V` with at most `rows_max` entries chosen from
`candidates`. -/
def tableMaps {K V : Type} [DecidableEq K] (candidates : List (K × V)) (rows_max : Nat) :
    List (TableMap K V) :=
  go candidates TableMap.empty rows_max
where
  go : List (K × V) → TableMap K V → Nat → List (TableMap K V)
    | [], acc, _ => [acc]
    | (k, v) :: rest, acc, rem =>
      go rest acc rem ++ match rem with
        | 0 => []
        | rem' + 1 =>
          if acc.contains k then []
          else go rest (acc.upsert k v) rem'

/-- Enumerate candidate tables using each row's declared primary key. Use `tableMaps`
directly when testing inconsistent keys. Candidate order and the row bound are unchanged. -/
def rows {S K V : Type} [DbState S] [DecidableEq K] (ref : TableRef S K V)
    (candidates : List V) (rows_max : Nat) : List (TableMap K V) :=
  tableMaps (candidates.map fun v => (ref.codec.keyOf v, v)) rows_max

namespace Product

/-- Ordered Cartesian products of bounded lists. Opt in with `open scoped Find.Db.Product`
only around the enumeration. The last table varies fastest. -/
scoped instance : Monad List where
  pure x := [x]
  bind xs f := xs.flatMap f

theorem bind_eq {α β : Type} (xs : List α) (f : α → List β) :
    (xs >>= f) = xs.flatMap f := rfl

end Product

/-- Sample `Moment` values covering both `now_ms` and `seed`. -/
def sampleMoments (now_ms : List Nat := [0, 1]) (seeds : List UInt64 := [0, 1]) : List Moment :=
  let n := max now_ms.length seeds.length
  (List.range n).map fun i =>
    { now_ms := now_ms[i]?.getD (now_ms.headD 0), seed := seeds[i]?.getD (seeds.headD 0) }

/-- A counterexample search for a typed `DbM .write` handler over concrete `TableMap`-based state `S`.
A request can package an indexed command with its result type. The witness retains
that very request and the equation for its run, even when the handler discards the answer. -/
structure Problem (S : Type) (Q : Type u) (A : Type) [Lanes.Db.DbState S] (E : Type := String) where
  handler : Moment → Q → DbM .write S E A
  invariants : List (Lanes.Db.Invariant S)
  dbs : List S
  requests : List Q
  moments : List Moment := sampleMoments
  idStreams : List (List Int64) := [[0, 1, 2], [1, 2, 3]]
  kinds : List String
  kind : Q → String
  isQuery : Q → Bool := fun _ => false
  work_max : Nat := 200000
  showState : S → List String := fun _ => []

namespace Problem

variable {S A E : Type} {Q : Type u} [Lanes.Db.DbState S] (p : Problem S Q A E)

abbrev Found := Tally (Counterexample p.handler p.invariants)

def leaf [BEq S] (q : Q) (m : Moment) (ids : List Int64) (db : S) (t : p.Found) : p.Found :=
  if t.over then t
  else
    let t := t.spend p.work_max
    if t.over then t
    else
      let t := { t with states := t.states + 1 }
      if holds : All p.invariants db then
        let t := { t with satisfied := t.satisfied + 1 }
        match runs : (p.handler m q).run m (idStream ids) 0 db with
        | .ok (answer, after, nextId) =>
          let t := t.count (p.kind q) true (db != after)
          if breaks : All p.invariants after then t
          else { t with found := some ⟨db, m, ids, q, answer, after, nextId, holds, runs, breaks⟩ }
        | .error _ => t.count (p.kind q) false false
      else t

def counts : List Count :=
  p.kinds.map fun kind => { kind, reads := (p.requests.filter (p.kind · == kind)).all p.isQuery }

def search [BEq S] : p.Found :=
  p.dbs.foldl (init := { kinds := p.counts }) fun t db =>
    if t.over || !(decide (All p.invariants db)) then t
    else
      p.requests.foldl (init := t) fun t q =>
        p.moments.foldl (init := t) fun t m =>
          p.idStreams.foldl (init := t) fun t ids =>
            p.leaf q m ids db t

def shown [Repr Q] (e : Counterexample p.handler p.invariants) : Shown where
  before := p.showState e.before
  step := s!"{brief e.request}, at {e.moment.now_ms} ms, seed {e.moment.seed}, ids {e.ids}"
  ops := []
  after := p.showState e.after
  broken := broken p.invariants e.after

def run [BEq S] [Repr Q] : Report :=
  p.search.report p.shown
    [("work", toString p.work_max), ("dbs", toString p.dbs.length),
      ("requests", toString p.requests.length), ("moments", toString p.moments.length)]

def toSearch [BEq S] [Repr Q] (name : String) : Search where
  name
  bounds := { rows_max := none, work_max := p.work_max }
  run b := Problem.run { p with work_max := b.work_max }

end Problem

end Db

end Lanes.Find
