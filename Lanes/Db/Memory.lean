/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Call
public import Lanes.Db.Migration
public import Lanes.Db.Footprint

/-! The store in memory: pure schema holding, migrations, and non-monotonic id slot helpers. -/

@[expose] public section

namespace Lanes.Db.Memory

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
  db : Db
  /-- The number of the next call. A process's calls are numbered from where it begins, so that
  no other process gives their ids. -/
  next : Nat

/-! ## The tables held by the store -/

/-- Why the store refuses a table `t`: it holds a table of that name with other columns or
another key, as PostgreSQL compares them (`Postgres.Sql.tablesDiff`). -/
private def refusal (held : Schema) (t : Table) : Option String :=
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
@[no_expose] def declare (schema : Schema) (h : Held) : List String × Held :=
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

end Lanes.Db.Memory
