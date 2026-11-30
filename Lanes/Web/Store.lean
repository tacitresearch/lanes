/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Counts
public import Lanes.Db.Store
public import Lanes.Lib.Metrics
public import Lanes.Web.IO.Cores

/-! The interface of a store to a server, and a store's counts as metrics. -/

@[expose] public section

namespace Lanes.Http

/-- How a store runs a program's calls on the loops of a server. -/
structure Loops {Q A : Type} (p : Db.Program Q A) where
  /-- The most cores it serves, if it has a most. -/
  cores_max : Option Nat := none
  backend : Cores.Backend Q A

/-- A store a server can be given. A call on a task and a call on a loop are calls of one store:
together they are one record of its contract, each core a caller. -/
class WebStore (S : Type) extends Db.Store S where
  /-- Of a program started: how its calls run on loops, or why they run only on tasks. -/
  loops : {Q A : Type} → S → {p : Db.Program Q A} → Db.Calls p → Except String (Loops p)
  /-- The counts of the calls of every program started, by kind of request. -/
  metrics : S → BaseIO (List Metrics.Family)

end Lanes.Http

namespace Lanes.Db.Tallies

variable {kinds_max : Nat}

/-- The counts as metrics, each sample labelled with its kind. -/
def families (t : Tallies kinds_max) : List Metrics.Family :=
  let byKind := fun (count : Tally → Nat) =>
    Metrics.Series.counter (t.all.map fun (kind, c) => ([("kind", kind)], count c))
  [ { name := "lanes_store_calls_total", help := "Calls of the store begun, by kind of request."
      series := byKind (·.calls) },
    { name := "lanes_store_attempts_total"
      help := "Attempts of those calls ended, each a transaction of its own."
      series := byKind (·.attempts) },
    { name := "lanes_store_conflicts_total"
      help := "Attempts rolled back by a serialization failure, a deadlock or a unique violation."
      series := byKind (·.conflicts) },
    { name := "lanes_store_calls_ended_total"
      help := "Calls ended, by outcome: committed; conflict or unavailable, failed at attempts_max; \
        aborted by its transaction; error, a statement refused; unknown, the COMMIT lost."
      series := .counter (t.all.flatMap fun (kind, c) =>
        c.outcomes.map fun (outcome, n) => ([("kind", kind), ("outcome", outcome)], n)) } ]

end Lanes.Db.Tallies
