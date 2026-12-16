/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Retry
public import Lanes.Db.Migration
public import Lanes.Db.Footprint
public import Lanes.Db.DbM
public import Lanes.Db.Version

/-! The store in memory: pure schema holding, migrations, non-monotonic id slot helpers, and a `DbM` run with the changes it made and the spans it read. -/

@[expose] public section

namespace Lanes.Db.Memory

open Lanes.Db.Sql

/-- The ids between the first of one call and the first of another. -/
def block : Nat := 256

/-- A process begins below this: its ids are then below 2^53, and exact as JSON numbers. -/
def begin_max : Nat := 2 ^ 44

/-- Which block the call numbered `n` has. Calls take the blocks of each eight in reverse, so
that their ids are in no order of time and are not dense, as those of several instances are. -/
private def slot (n : Nat) : Nat := n / 8 * 8 + (7 - n % 8)

@[no_expose] def first (n : Nat) : Nat := 1 + slot n * block

/-- The number of the first call answered `unavailable`: from it on, a call's ids would pass
2^63 and wrap, as `(next_max + 8) * block = 2^63`. -/
def next_max : Nat := 2 ^ 55 - 8

structure State where
  db : Sql.State
  /-- The number of the next call. A process's calls are numbered from where it begins, so that
  no other process gives their ids. -/
  next : Nat

/-! ## The tables held by the store -/

/-- Why the store refuses a table `t`: it holds a table of that name with other columns or
another key, as PostgreSQL compares them (`Postgres.Sql.tablesDiff`). -/
def refusal (held : Schema) (t : Table) : Option String :=
  match held.find? (·.name == t.name) with
  | none => none
  | some u =>
    if u.columns == t.columns && u.columns.take u.key == t.columns.take t.key then none
    else some s!"table {t.name} not as declared: the store holds it with other columns or another key"

/-- What the store holds: the tables declared, and the state its calls step. -/
structure Held where
  tables : Schema := []
  state : State

namespace Held

/-- Take a schema's tables: those of a name the store does not hold are made, holding nothing;
the others must be as the store holds them. The problems, and what the store holds after: as it
was if there is a problem. -/
def declare (schema : Schema) (h : Held) : List String × Held :=
  let problems := schema.filterMap (refusal h.tables)
  let fresh := schema.filter fun t => !h.tables.any (·.name == t.name)
  if problems.isEmpty then
    ([], { tables := h.tables ++ fresh
           state := { h.state with db := { tables := h.state.db.tables
             ++ ((fresh.map (·.name)).eraseDups.map (·, [])) } } })
  else (problems, h)

/-- Each migration's operations, in the order of their names, updating both schema and rows. -/
def migrate (ms : List Migration) (h : Held) : Held :=
  (ms.mergeSort fun a b => decide (a.name ≤ b.name)).foldl (init := h) fun h m =>
    { tables := m.schema h.tables, state := { h.state with db := m.apply h.state.db } }

end Held

/-- Execute a `DbM` purely through `op.sql` + `op.decode` in one pass, capturing exact live
`Change`s and read `Span`s along with the number of `freshId`s consumed. -/
def runDbMTracked {eff : Effect} {S E α : Type} [DbState S] (trackChanges : Bool)
    (moment : Moment) (ids : Nat → Int64) :
    DbM eff S E α → Nat → Sql.State → Except (SqlError E) (α × Sql.State × Nat × List Change × List Span)
  | .pure a, i, db => .ok (a, db, i, [], [])
  | .abort e, _, _ => .error (.aborted e)
  | .moment k, i, db => runDbMTracked trackChanges moment ids (k moment) i db
  | .freshIdK _ k, i, db => runDbMTracked trackChanges moment ids (k (ids i)) (i + 1) db
  | .read op k, i, db =>
    match op.sql.exec db with
    | .error e => .error (.sql e)
    | .ok (res, _) =>
      match op.decode res with
      | .error e => .error (.sql e)
      | .ok v =>
        let sp := op.sql.spans
        (runDbMTracked trackChanges moment ids (k v) i db).map fun (a, db', i', cs, sps) =>
          (a, db', i', cs, sp ++ sps)
  | .readPure op f, i, db =>
    match op.sql.exec db with
    | .error e => .error (.sql e)
    | .ok (res, _) =>
      match op.decode res with
      | .error e => .error (.sql e)
      | .ok v => .ok (f v, db, i, [], op.sql.spans)
  | .write _ op k, i, db =>
    match op.sql.exec db with
    | .error e => .error (.sql e)
    | .ok (res, db') =>
      match op.decode res with
      | .error e => .error (.sql e)
      | .ok v =>
        let old (t : Table) (key : Row) := (t.only (db.rows t.name) key).map (Change.ofRow t)
        let cs0 := if trackChanges then op.sql.changes old res (op.sql.returned db) else []
        (runDbMTracked trackChanges moment ids (k v) i db').map fun (a, db'', i', cs, sps) =>
          (a, db'', i', cs0 ++ cs, sps)
  | .writePure _ op f, i, db =>
    match op.sql.exec db with
    | .error e => .error (.sql e)
    | .ok (res, db') =>
      match op.decode res with
      | .error e => .error (.sql e)
      | .ok v =>
        let old (t : Table) (key : Row) := (t.only (db.rows t.name) key).map (Change.ofRow t)
        let cs0 := if trackChanges then op.sql.changes old res (op.sql.returned db) else []
        .ok (f v, db', i, cs0, [])
  | .bothK l r k, i, db =>
    match runDbMTracked trackChanges moment ids l i db with
    | .error e => .error e
    | .ok (a, db₁, i₁, cs₁, sp₁) =>
      match runDbMTracked trackChanges moment ids r i₁ db₁ with
      | .error e => .error e
      | .ok (b, db₂, i₂, cs₂, sp₂) =>
        (runDbMTracked trackChanges moment ids (k (a, b)) i₂ db₂).map fun (c, db₃, i₃, cs₃, sp₃) =>
          (c, db₃, i₃, cs₁ ++ cs₂ ++ cs₃, sp₁ ++ sp₂ ++ sp₃)
  | .bothPure l r f, i, db =>
    match runDbMTracked trackChanges moment ids l i db with
    | .error e => .error e
    | .ok (a, db₁, i₁, cs₁, sp₁) =>
      match runDbMTracked trackChanges moment ids r i₁ db₁ with
      | .error e => .error e
      | .ok (b, db₂, i₂, cs₂, sp₂) =>
        .ok (f (a, b), db₂, i₂, cs₁ ++ cs₂, sp₁ ++ sp₂)

/-- How an attempt on the store in memory ended: it is never tried again. -/
def ended {E α : Type} : Except (SqlError E) α → Attempt E α
  | .ok a => .committed a
  | .error (.aborted e) => .aborted e
  | .error (.sql why) => .refused why

/-- The id a call numbered `next` gives at `idx`: of its block, then of the blocks after. -/
def idAt (next idx : Nat) : Int64 := Int64.ofNat (first (next + idx / block) + idx % block)

/-- **The in-memory sequence never repeats an id**: any two allocations `(n₁, i₁)` and `(n₂, i₂)`
below `next_max` that yield the same `Int64` came from the same block and offset within that block.
In particular, distinct draws within a call or across calls whose blocks do not overlap never
collide. -/
theorem idAt_inj {n₁ i₁ n₂ i₂ : Nat}
    (h₁ : n₁ + i₁ / block < next_max) (h₂ : n₂ + i₂ / block < next_max)
    (heq : idAt n₁ i₁ = idAt n₂ i₂) :
    n₁ + i₁ / block = n₂ + i₂ / block ∧ i₁ % block = i₂ % block := by
  have hlt₁ : first (n₁ + i₁ / block) + i₁ % block < 2 ^ 63 := by
    simp only [first, slot, block, next_max] at h₁ ⊢
    omega
  have hlt₂ : first (n₂ + i₂ / block) + i₂ % block < 2 ^ 63 := by
    simp only [first, slot, block, next_max] at h₂ ⊢
    omega
  have hint : (idAt n₁ i₁).toInt = (idAt n₂ i₂).toInt := congrArg Int64.toInt heq
  simp only [idAt, Int64.toInt_ofNat_of_lt hlt₁, Int64.toInt_ofNat_of_lt hlt₂] at hint
  have hnat : first (n₁ + i₁ / block) + i₁ % block = first (n₂ + i₂ / block) + i₂ % block :=
    Int.ofNat.inj hint
  simp only [first, slot, block] at hnat ⊢
  omega

/-- A transaction's one attempt on what the store holds: how it ended, the changes it made, and
what the store holds after, the call's blocks of ids taken. -/
def Held.txn {S E α : Type} [DbState S] (trackChanges : Bool) (moment : Moment) (t : TxnM S E α)
    (h : Held) : Attempt E α × List Change × Held :=
  match runDbMTracked trackChanges moment (idAt h.state.next) t 0 h.state.db with
  | .error e => (ended (.error e), [], h)
  | .ok (a, db', idsUsed, cs, _) =>
    let blocksUsed := (idsUsed + block - 1) / block
    if h.state.next + blocksUsed ≤ next_max then
      (.committed a, cs, { h with state := { db := db', next := h.state.next + blocksUsed } })
    else (.dropped, [], h)

/-- A live query's one attempt on `db` after `commits` commits: its answer, the count as its
version, and the spans it read. -/
def watched {S E α : Type} [DbState S] (q : QueryM S E α) (moment : Moment) (db : Sql.State) (commits : Nat) :
    Attempt E (α × Version × List Span) :=
  ended ((runDbMTracked false moment (fun _ => 0) q 0 db).map
    fun (a, _, _, _, spans) => (a, Version.ofCount commits, spans))

/-- What a commit of `cs` announces: all of it, or its changes to `liveTables` when some are named. -/
def announced (liveTables : List String) (cs : List Change) : List Change :=
  if liveTables.isEmpty then cs else cs.filter fun ch => liveTables.contains ch.table

end Lanes.Db.Memory
