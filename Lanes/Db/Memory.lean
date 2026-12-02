/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Model
public import Lanes.Db.ReadOnly
public import Lanes.Db.Migration
public import Lanes.Db.Footprint

/-! The store in memory: every call is one step of one state. Theorems: `Lanes/Db/MemorySound.lean`. -/

@[expose] public section

namespace Lanes.Db.Memory

/-- The ids between the first of one call and the first of another. -/
def block : Nat := 256

/-- A process begins below this: its ids are then below 2^53, and exact as JSON numbers. -/
def begin_max : Nat := 2 ^ 44

/-- Which block the call numbered `n` has. Calls take the blocks of each eight in reverse, so
that their ids are in no order of time and are not dense, as those of several instances are. -/
def slot (n : Nat) : Nat := n / 8 * 8 + (7 - n % 8)

def first (n : Nat) : Nat := 1 + slot n * block

/-- The number of the first call answered `unavailable`: from it on, a call's ids would pass
2^63 and wrap, as `(next_max + 8) * block = 2^63`. -/
def next_max : Nat := 2 ^ 55 - 8

structure State where
  db : Db
  /-- The number of the next call. A process's calls are numbered from where it begins, so that
  no other process gives their ids. -/
  next : Nat

def context (moment : Moment) (n ids : Nat) (ordered : Bool := true) : Handler.Ctx ids :=
  { Ids.context moment (first n) ids with order := if ordered then n + 1 else 0 }

variable {Q A : Type}

/-- A call, at once: a query on the database, or the call's transaction. A handler is stepped
only with a proof that a block holds its ids; a call numbered from `next_max` on is answered
`unavailable` and given no ids. -/
def step (h : Handler Q A) (_fits : h.ids ≤ block) (queries : Queries h) (moment : Moment) (q : Q)
    (s : State) (ordered : Q → Bool := fun _ => true) : Result A × State :=
  if s.next < next_max then
    match queries q with
    | some r =>
      match r.val.run s.db with
      | .ok a => (.committed a, { s with next := s.next + 1 })
      | .error why => (.failed (.aborted why), { s with next := s.next + 1 })
    | none =>
      let (result, db) := h.call (context moment s.next h.ids (ordered q)) q s.db
      (result, { db, next := s.next + 1 })
  else (.failed .unavailable, { s with next := s.next + 1 })

/-- What the call `step` makes at `s` may have changed, when it commits a write: nothing for a
query, or a call that did not commit. -/
def changes (h : Handler Q A) (queries : Queries h) (moment : Moment) (q : Q) (s : State)
    (r : Result A) (ordered : Q → Bool := fun _ => true) : List Change :=
  match r with
  | .committed _ =>
    match queries q with
    | some _ => []
    | none =>
      match (h.txnAt (context moment s.next h.ids (ordered q)) q).runChanges s.db with
      | .ok (_, _, cs) => cs
      | .error _ => []
  | .failed _ | .unknown => []

/-! ## The tables of the programs started -/

/-- Why the store refuses a program's table `t`: it holds a table of that name with other
columns or another key, as PostgreSQL compares them (`Postgres.Sql.tablesDiff`). -/
def refusal (held : Schema) (t : Table) : Option String :=
  match held.find? (·.name == t.name) with
  | none => none
  | some u =>
    if u.columns == t.columns && u.columns.take u.key == t.columns.take t.key then none
    else some s!"table {t.name} not as declared: the store holds it with other columns or another key"

/-- What the store holds: the tables the programs started declare, and the state its calls step. -/
structure Held where
  tables : Schema := []
  state : State

namespace Held

/-- Take a program's tables: those of a name the store does not hold are made, holding nothing;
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

/-- Each migration's function, in the order of their names, with its tables taken in place of
those of their names (`Migration.schema`). -/
def migrate (ms : List Migration) (h : Held) : Held :=
  (ms.mergeSort fun a b => decide (a.name ≤ b.name)).foldl (init := h) fun h m =>
    { tables := m.schema h.tables, state := { h.state with db := m.apply h.state.db } }

/-- A call, as `step` makes it. -/
def call (handler : Handler Q A) (fits : handler.ids ≤ block) (queries : Queries handler)
    (moment : Moment) (q : Q) (h : Held) (ordered : Q → Bool := fun _ => true) : Result A × Held :=
  match step handler fits queries moment q h.state ordered with
  | (r, state) => (r, { h with state })

end Held

end Lanes.Db.Memory
