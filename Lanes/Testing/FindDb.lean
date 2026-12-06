/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Testing.Find
public import Lanes.Data.Brief
public import Lanes.Db.Columns
public import Lanes.Db.DbM
public import Std.Data.HashSet

/-! The databases that satisfy an invariant, searched for a transaction of a handler that breaks it. -/

@[expose] public section

namespace Lanes.Find

open Db

/-- A database the clauses hold of, and a transaction of the handler that commits one they do
not hold of. -/
structure Counterexample {Q A : Type} (h : Handler Q A) (cs : List (Clause Db)) where
  before : Db
  ctx : Handler.Ctx h.ids
  request : Q
  answer : A
  after : Db
  holds : All cs before
  runs : (h.txnAt ctx request).run before = .ok (answer, after)
  breaks : ¬ All cs after

/-- A row that may be in the database, and whether it is, once that is decided. -/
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
def typed {α : Type} (g : Group) (t : TableOf α) : Group :=
  { g with cells := g.cells.filter fun c => (t.ofRow c.row).isSome }

/-- The rows of these values. -/
def ofValues {α : Type} (t : TableOf α) (as : List α) : Group := .sorted t.table (as.map t.toRow)

/-- Whether two rows may not be in the table together: they have one primary key, or one value
of a unique index. -/
def clash (t : Table) (a b : Row) : Bool :=
  t.keyOf a == t.keyOf b || t.indexes.any fun i => i.unique && i.project a == i.project b

/-- Each row not decided is kept when `keep` takes it. -/
def complete (keep : String → Row → Bool) (g : Group) : Group :=
  { g with cells := g.cells.map fun c => { c with kept := some (c.kept.getD (keep g.table.name c.row)) } }

end Group

/-- A database some of whose rows are decided. -/
abbrev Node := List Group

namespace Node

/-- The rows not decided are left out. -/
def db (n : Node) : Db := { tables := n.map fun g => (g.table.name, g.rows) }

/-- How many rows are decided to be in the database. -/
def size (n : Node) : Nat := (n.map (·.rows.length)).sum

def openCells (n : Node) : Nat := (n.map fun g => g.cells.countP (·.kept.isNone)).sum

def complete (keep : String → Row → Bool) (n : Node) : Node := n.map (·.complete keep)

end Node

theorem rows_sublist (keep : String → Row → Bool) (g : Group) :
    g.rows.Sublist (g.complete keep).rows := by
  obtain ⟨t, cells⟩ := g
  simp only [Group.rows, Group.complete]
  induction cells with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨r, k⟩ := c
    cases k with
    | none =>
      simp only [List.map_cons, List.filterMap_cons]
      cases keep t.name r <;> simp_all [List.Sublist.cons]
    | some b => cases b <;> simp_all

theorem db_rows_sublist (keep : String → Row → Bool) (n : Node) (table : String) :
    (n.db.rows table).Sublist ((n.complete keep).db.rows table) := by
  simp only [Db.rows, Node.db, Node.complete]
  induction n with
  | nil => exact .slnil
  | cons g gs ih =>
    simp only [List.map_cons, List.lookup]
    have hname : (g.complete keep).table.name = g.table.name := rfl
    rw [hname]
    cases (table == g.table.name)
    · simpa [List.map_map] using ih
    · exact rows_sublist keep g

/-- A sound partial-node filter for `clauses`: whenever `holds n.db = false`, no completion of `n`
can satisfy `All clauses`, so `explore` can prune the entire subtree immediately. -/
structure Prune (clauses : List (Clause Db)) where
  holds : Db → Bool
  sound : ∀ (n : Node) (keep : String → Row → Bool),
    All clauses (n.complete keep).db → holds n.db = true

namespace Prune

/-- Build a `Prune` from any monotonic clause in `clauses`. -/
def ofMonotone {clauses : List (Clause Db)} (c : Clause Db) (hc : c ∈ clauses)
    (hmono : ∀ (n : Node) (keep : String → Row → Bool),
      c.holds (n.complete keep).db → c.holds n.db) : Prune clauses where
  holds db := decide (c.holds db)
  sound n keep hall := decide_eq_true (hmono n keep (hall c hc))

/-- Build a `Prune` for any universal per-row invariant clause on one table (`(db.rows table).all prop`):
if a decided row already violates `prop`, adding more undecided rows can never repair it. -/
def ofTableEvery {clauses : List (Clause Db)} (table : String) (prop : Row → Bool)
    (c : Clause Db) (hc : c ∈ clauses)
    (heq : ∀ db, c.holds db ↔ (db.rows table).all prop = true) : Prune clauses where
  holds db := (db.rows table).all prop
  sound n keep hall := by
    have hfull : ((n.complete keep).db.rows table).all prop = true :=
      (heq (n.complete keep).db).mp (hall c hc)
    rw [List.all_eq_true] at hfull ⊢
    intro r hr
    exact hfull r ((db_rows_sublist keep n table).subset hr)

end Prune

/-- Whether the answer of a read may depend on a row of a table. -/
def sees (o : Op) (table : String) (r : Row) : Bool :=
  o.table.name == table && match o with
    | .get t k | .getForUpdate t k => t.hasKey k r
    | .scan s | .count s | .scanCols s _ => s.matches r
    | .insert .. | .update .. | .upsert .. | .delete .. => true

/-- The cells, with the first undecided one that `p` takes decided each way. -/
def splitCells (p : Row → Bool) : List Cell → Option (Row × List Cell × List Cell)
  | [] => none
  | c :: cs =>
    if c.kept.isNone && p c.row then
      some (c.row, { c with kept := some true } :: cs, { c with kept := some false } :: cs)
    else (splitCells p cs).map fun (r, yes, no) => (r, c :: yes, c :: no)

/-- The database with that cell's row, if it fits with the rows decided (`keyed`), and
without. -/
def split (keyed : Bool) (p : String → Row → Bool) : Node → Option (Option Node × Node)
  | [] => none
  | g :: gs =>
    match splitCells (p g.table.name) g.cells with
    | some (r, yes, no) =>
      let fits := !keyed || g.rows.all fun r' => r' == r || !Group.clash g.table r' r
      some (if fits then some ({ g with cells := yes } :: gs) else none, { g with cells := no } :: gs)
    | none => (split keyed p gs).map fun (yes, no) => (yes.map (g :: ·), g :: no)

/-- What a transaction does first that matters. -/
inductive Look where
  /-- It reads, and an undecided row may be what it finds. -/
  | ask (o : Op)
  | writes
  /-- It ends without writing. -/
  | ends

def look {α : Type} (n : Node) : Txn α → Db → Look
  | .pure _, _ | .abort _, _ => .ends
  | .op o k, db =>
    if o.writes then .writes
    else if n.any fun g => g.cells.any fun c => c.kept.isNone && sees o g.table.name c.row then .ask o
    else match o.apply db with
      | .ok (r, _) => look n (k r) db
      | .error _ => .ends

/-- Which rows to decide. -/
inductive Goal where
  | op (o : Op)
  | all

def Goal.wants : Goal → String → Row → Bool
  | .op o => sees o
  | .all => fun _ _ => true

/-- A search for a counterexample to the clauses, among the databases made of the rows of
`tables`. -/
structure Problem (Q A : Type) where
  handler : Handler Q A
  clauses : List (Clause Db)
  tables : List Group
  requests : List Q
  contexts : List (Handler.Ctx handler.ids)
  kinds : List String
  kind : Q → String
  /-- The requests that only read: a kind all of which do need not change the database. -/
  isQuery : Q → Bool := fun _ => false
  /-- The most rows in a database, over all its tables. -/
  rows_max : Nat := 3
  work_max : Nat := 200000
  /-- Only databases whose primary keys and unique indexes are: no other is in PostgreSQL, but
  `Preserves` speaks of those too. -/
  keyed : Bool := true
  /-- Optional sound partial-node filters that prune dead subtrees before deciding remaining cells. -/
  prunes : List (Prune clauses) := []
  /-- What made the rows and the requests, for the report. -/
  pools : Pools := {}

namespace Problem

variable {Q A : Type} (p : Problem Q A)

abbrev Found := Tally (Counterexample p.handler p.clauses)

/-- The transaction, run on one database. -/
def leaf (q : Q) (c : Handler.Ctx p.handler.ids) (db : Db) (t : p.Found) : p.Found :=
  let t := { t with states := t.states + 1 }
  if holds : All p.clauses db then
    let t := { t with satisfied := t.satisfied + 1 }
    match runs : (p.handler.txnAt c q).run db with
    | .ok (answer, after) =>
      let t := t.count (p.kind q) true (db != after)
      if breaks : All p.clauses after then t
      else { t with found := some ⟨db, c, q, answer, after, holds, runs, breaks⟩ }
    | .error _ => t.count (p.kind q) false false
  else t

/-- The databases of `size` rows that `n` may still become. Where a `Prune` rejects `n.db`, no
completion satisfies `p.clauses`; where the transaction ends without a write on what is decided, it
ends so on each of them, and none is tried. -/
def explore (q : Q) (c : Handler.Ctx p.handler.ids) (size : Nat) :
    Nat → Goal → Node → p.Found → p.Found
  | 0, _, _, t => { t with stopped := true }
  | fuel + 1, goal, n, t =>
    if t.over then t
    else if !(p.prunes.all fun pr => pr.holds n.db) then t
    else
      let t := t.spend p.work_max
      if t.over then t
      else if n.size == size then p.leaf q c n.db t
      else match split p.keyed goal.wants n with
        | some (yes, no) =>
          explore q c size fuel goal no
            (match yes with
              | some yes => explore q c size fuel goal yes t
              | none => t)
        | none => match goal with
          | .all => t
          | .op _ => match look n (p.handler.txnAt c q) n.db with
            | .ask o => explore q c size fuel (.op o) n t
            | .writes => explore q c size fuel .all n t
            | .ends => t

/-- An operation that sees no row: the search begins by looking at the transaction. -/
def begin : Goal := .op (.get { name := "", columns := [], key := 0 } [.null])

/-- Each cell is decided once, and at most one look comes between two. -/
def fuel : Nat := 2 * Node.openCells p.tables + 4

def counts : List Count :=
  p.kinds.map fun kind => { kind, reads := (p.requests.filter (p.kind · == kind)).all p.isQuery }

def search : p.Found :=
  (List.range (p.rows_max + 1)).foldl (init := { kinds := p.counts }) fun t size =>
    p.requests.foldl (init := t) fun t q =>
      p.contexts.foldl (init := t) fun t c => p.explore q c size p.fuel begin p.tables t

end Problem

/-! ## What is printed -/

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
def showDb (tables : List Group) (db : Db) (other : Db := db) : List String :=
  tables.flatMap fun g => (db.rows g.table.name).map fun r =>
    (if (other.rows g.table.name).contains r then "" else "* ") ++ s!"{g.table.name} {showRow g.table r}"

def showAnswer : (o : Op) → o.Ret → String
  | .get t _, r | .getForUpdate t _, r => match r with
    | some r => showRow t r
    | none => "none"
  | .scan s, rows => toString (rows.map (showRow s.table))
  | .count _, n => toString (show Nat from n)
  | .scanCols _ _, rows => toString (rows.map fun r => toString (r.map showValue))
  | .insert .., b | .update .., b | .upsert .., b | .delete .., b => showValue (.bool b)

def showCond (s : Scan) : Nat × Cond → String
  | (n, c) =>
    let col := (s.table.columns[n]?.map (·.name)).getD ""
    match c with
    | .eq v => s!"{col} = {showValue v}"
    | .gt v => s!"{col} > {showValue v}"
    | .ge v => s!"{col} ≥ {showValue v}"
    | .lt v => s!"{col} < {showValue v}"
    | .le v => s!"{col} ≤ {showValue v}"
    | .mem vs => s!"{col} in [{", ".intercalate (vs.map showValue)}]"

def showOp : Op → String
  | .get t k => s!"get {showKey t k}"
  | .getForUpdate t k => s!"getForUpdate {showKey t k}"
  | .scan s =>
    let conds := s.conds.map (showCond s)
    s!"scan {s.table.name} where {" and ".intercalate conds}, at most {s.limit}"
  | .count s =>
    let conds := s.conds.map (showCond s)
    s!"count {s.table.name} where {" and ".intercalate conds}"
  | .scanCols s cols =>
    let conds := s.conds.map (showCond s)
    s!"scanCols {s.table.name} {cols} where {" and ".intercalate conds}, at most {s.limit}"
  | .insert t r => s!"insert {t.name} {showRow t r}"
  | .update t r => s!"update {t.name} {showRow t r}"
  | .upsert t r => s!"upsert {t.name} {showRow t r}"
  | .delete t k => s!"delete {showKey t k}"

/-- The operations a transaction asks, with what each answers. -/
def trace {α : Type} : Txn α → Db → List String
  | .pure _, _ | .abort _, _ => []
  | .op o k, db => match o.apply db with
    | .ok (r, db') => s!"{showOp o} → {showAnswer o r}" :: trace (k r) db'
    | .error e => [s!"{showOp o} → {e}"]

def Counterexample.shown {Q A : Type} [Repr Q] {h : Handler Q A} {cs : List (Clause Db)}
    (tables : List Group) (e : Counterexample h cs) : Shown where
  before := showDb tables e.before
  step := s!"{brief e.request}, at {e.ctx.now_ms} ms, seed {e.ctx.seed}, order {e.ctx.order}, ids {e.ctx.block.toList}"
  ops := trace (h.txnAt e.ctx e.request) e.before
  after := showDb tables e.after e.before
  broken := broken cs e.after

namespace Problem

variable {Q A : Type} [Repr Q] (p : Problem Q A)

def run : Report :=
  p.search.report (·.shown p.tables)
    [("rows", toString p.rows_max), ("work", toString p.work_max), ("keyed", toString p.keyed),
      ("requests", toString p.requests.length), ("contexts", toString p.contexts.length),
      ("candidate rows", ", ".intercalate (p.tables.map fun g => s!"{g.table.name} {g.cells.length}")),
      ("ints", toString p.pools.ints), ("texts", toString (p.pools.texts.map String.quote)),
      ("list length", toString p.pools.length_max)]

/-- The search under `name`, at the problem's bounds unless `find` gives others. -/
def toSearch (name : String) : Search where
  name
  bounds := { rows_max := some p.rows_max, work_max := p.work_max }
  run b := Problem.run { p with rows_max := b.rows_max.getD p.rows_max, work_max := b.work_max }

end Problem

/-- Contexts sampling `now_ms`, `seeds`, and `orders` in lockstep (padded with each list's head
when lengths differ so default `[0, 1]` lists add zero Cartesian blowup) paired with every block of
the pools' ids. -/
def allContexts (p : Pools) (now_ms : List Nat) (ids : Nat)
    (seeds : List UInt64 := [0, 1]) (orders : List Nat := [0, 1]) : List (Handler.Ctx ids) :=
  let n := max now_ms.length (max seeds.length orders.length)
  let base := (List.range n).map fun i =>
    (now_ms[i]?.getD (now_ms.headD 0), seeds[i]?.getD (seeds.headD 0), orders[i]?.getD (orders.headD 0))
  base.flatMap fun (now_ms, seed, order) =>
    (blocks ids).map fun block => { now_ms, seed, block, order }
where
  blocks : (n : Nat) → List (Vector Int64 n)
    | 0 => [#v[]]
    | n + 1 => (Sample.sample p : List Int64).flatMap fun i => (blocks n).map (·.push i)

/-- The values an operation names, with their table and column; of a row written, only its key's
when `keys`. -/
def namedBy (keys : Bool) (o : Op) : List (String × Nat × Value) :=
  match o with
  | .get t k | .getForUpdate t k | .delete t k => k.zipIdx.map fun (v, i) => (t.name, i, v)
  | .scan s | .count s | .scanCols s _ =>
    s.conds.flatMap fun (i, c) => c.values.map fun v => (s.table.name, i, v)
  | .insert t r | .update t r | .upsert t r =>
    ((r.zipIdx.filter fun (_, i) => !keys || i < t.key)).map fun (v, i) => (t.name, i, v)

/-- The values a transaction names on a database: a key that is a constant of the program, or
made of a request's parts, is in no pool. -/
def named {α : Type} (keys : Bool) : Txn α → Db → List (String × Nat × Value)
  | .pure _, _ | .abort _, _ => []
  | .op o k, db => match o.apply db with
    | .ok (r, db') => namedBy keys o ++ named keys (k r) db'
    | .error _ => []

/-- The rows a transaction writes on a database, with their table. -/
def written {α : Type} : Txn α → Db → List (String × Row)
  | .pure _, _ | .abort _, _ => []
  | .op o k, db => match o.apply db with
    | .ok (r, db') =>
      (match o with
        | .insert t row | .update t row | .upsert t row => [(t.name, row)]
        | _ => []) ++ written (k r) db'
    | .error _ => []

/-- The databases of one row of `tables`, and the empty one. -/
def oneRow (schema : Schema) (tables : List Group) : List Db :=
  Db.empty schema :: tables.flatMap fun g =>
    g.cells.map fun c => (Db.empty schema).setRows g.table.name [c.row]

/-- The search for a handler: the requests are sampled by their type, and the rows by the types
of the tables' columns, with the values the requests name on the empty database. Then, `harvest`
times, on each database of one candidate row, the keys the requests name and the rows they write
are made candidates too: a key read from a row, or made of one, and a row whose columns are
computed (an encoded payload), which no pool holds. Of the rows written, one a key is kept, and
only one `only` allows. `only` gives a table's columns other values,
and `tables` a table other rows. -/
def Problem.of {Q A : Type} [Sample Q] (h : Handler Q A) (clauses : List (Clause Db)) (schema : Schema)
    (only : List (String × List (String × List Value)) := []) (tables : List Group := [])
    (pools : Pools := {}) (now_ms : List Nat := [0, 1]) (isQuery : Q → Bool := fun _ => false)
    (harvest : Nat := 1) (seeds : List UInt64 := [0, 1]) (orders : List Nat := [0, 1])
    (prunes : List (Prune clauses) := []) : Problem Q A :=
  let requests : List Q := Sample.sample pools
  let contexts := allContexts pools now_ms h.ids seeds orders
  let runs (dbs : List Db) := dbs.flatMap fun db =>
    requests.flatMap fun q => contexts.map fun c => (h.txnAt c q, db)
  let groups (named : List (String × Nat × Value)) (rows : List (String × Row)) := schema.map fun t =>
    (tables.find? (·.table.name == t.name)).getD <|
      let only := (only.lookup t.name).getD []
      let named := (named.filter (·.1 == t.name)).map (·.2)
      let g := Group.ofTable pools t only named
      let written := ((rows.filter (·.1 == t.name)).map (·.2)).filter (Group.allows t only named)
      .sorted t (g.cells.map (·.row) ++ Group.firstByKey t written)
  let rec grow : Nat → List (String × Nat × Value) → List (String × Row) →
      List (String × Nat × Value) × List (String × Row)
    | 0, named, rows => (named, rows)
    | n + 1, named, rows =>
      let rs := runs (oneRow schema (groups named rows))
      let named' := dedup (named ++ rs.flatMap fun (t, db) => Find.named true t db)
      let rows' := dedup (rows ++ rs.flatMap fun (t, db) => written t db)
      if named'.length == named.length && rows'.length == rows.length then (named, rows)
      else grow n named' rows'
  let (named, rows) := grow harvest
    (dedup ((runs [Db.empty schema]).flatMap fun (t, db) => Find.named false t db)) []
  { handler := h
    clauses
    tables := groups named rows
    requests
    contexts
    kinds := Sample.kinds Q
    kind := Sample.kind
    isQuery
    prunes
    pools }

/-! ## Typed `TableMap` / `DbM` counterexample search -/

namespace Typed

/-- Convert a finite list of candidate ids into a total id stream for `DbM.run`. -/
def idStream (ids : List Int64) : Nat → Int64 :=
  fun i => ids.getD i (Int64.ofNat i)

/-- A concrete typed database satisfying `cs` on which a `DbM .write` handler commits a post-state
violating `cs`. -/
structure Counterexample {S E Q A : Type} (h : Moment → Q → DbM .write S E A)
    (cs : List (Clause S)) where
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

/-- Generate every key-unique `TableMap K V` with at most `maxRows` entries chosen from
`candidates`. -/
def tableMaps {K V : Type} [DecidableEq K] (candidates : List (K × V)) (maxRows : Nat) :
    List (TableMap K V) :=
  go candidates TableMap.empty maxRows
where
  go : List (K × V) → TableMap K V → Nat → List (TableMap K V)
    | [], acc, _ => [acc]
    | (k, v) :: rest, acc, rem =>
      go rest acc rem ++ match rem with
        | 0 => []
        | rem' + 1 =>
          if acc.contains k then []
          else go rest (acc.upsert k v) rem'

/-- Sample `Moment` values covering both `now_ms` and `seed`. -/
def sampleMoments (now_ms : List Nat := [0, 1]) (seeds : List UInt64 := [0, 1]) : List Moment :=
  let n := max now_ms.length seeds.length
  (List.range n).map fun i =>
    { now_ms := now_ms[i]?.getD (now_ms.headD 0), seed := seeds[i]?.getD (seeds.headD 0) }

/-- A counterexample search for a typed `DbM .write` handler over concrete `TableMap`-based state `S`. -/
structure Problem (S Q A : Type) (E : Type := String) where
  handler : Moment → Q → DbM .write S E A
  clauses : List (Clause S)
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

variable {S Q A E : Type} (p : Problem S Q A E)

abbrev Found := Tally (Counterexample p.handler p.clauses)

def leaf [BEq S] (q : Q) (m : Moment) (ids : List Int64) (db : S) (t : p.Found) : p.Found :=
  if t.over then t
  else
    let t := t.spend p.work_max
    if t.over then t
    else
      let t := { t with states := t.states + 1 }
      if holds : All p.clauses db then
        let t := { t with satisfied := t.satisfied + 1 }
        match runs : (p.handler m q).run m (idStream ids) 0 db with
        | .ok (answer, after, nextId) =>
          let t := t.count (p.kind q) true (db != after)
          if breaks : All p.clauses after then t
          else { t with found := some ⟨db, m, ids, q, answer, after, nextId, holds, runs, breaks⟩ }
        | .error _ => t.count (p.kind q) false false
      else t

def counts : List Count :=
  p.kinds.map fun kind => { kind, reads := (p.requests.filter (p.kind · == kind)).all p.isQuery }

def search [BEq S] : p.Found :=
  p.dbs.foldl (init := { kinds := p.counts }) fun t db =>
    if t.over || !(decide (All p.clauses db)) then t
    else
      p.requests.foldl (init := t) fun t q =>
        p.moments.foldl (init := t) fun t m =>
          p.idStreams.foldl (init := t) fun t ids =>
            p.leaf q m ids db t

def shown [Repr Q] (e : Counterexample p.handler p.clauses) : Shown where
  before := p.showState e.before
  step := s!"{brief e.request}, at {e.moment.now_ms} ms, seed {e.moment.seed}, ids {e.ids}"
  ops := []
  after := p.showState e.after
  broken := broken p.clauses e.after

def run [BEq S] [Repr Q] : Report :=
  p.search.report p.shown
    [("work", toString p.work_max), ("dbs", toString p.dbs.length),
      ("requests", toString p.requests.length), ("moments", toString p.moments.length)]

def toSearch [BEq S] [Repr Q] (name : String) : Search where
  name
  bounds := { rows_max := none, work_max := p.work_max }
  run b := Problem.run { p with work_max := b.work_max }

end Problem

end Typed

end Lanes.Find
