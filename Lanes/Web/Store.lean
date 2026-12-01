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

/-- The result of a store's call run off a core's thread (`Cores.offloaded`), from what its work
wrote and what became of the work: a call never started failed for want of the store, and one
that threw, ran past its deadline or was stopped may have committed. -/
def Offloaded.result {A : Type} (ran : Option (Db.Result A)) : Offload.Told Unit → Db.Result A
  | .done () => ran.getD .unknown
  | .failed => .unknown
  | .expired => .unknown
  | .stopped => .unknown
  | .refused => .failed .unavailable

/-- A call run off the core commits only when its work ran to its end and committed. -/
theorem Offloaded.result_committed {A : Type} {ran : Option (Db.Result A)}
    {told : Offload.Told Unit} {a : A} (h : Offloaded.result ran told = .committed a) :
    told = .done () ∧ ran = some (.committed a) := by
  cases told <;> cases ran <;> simp_all [Offloaded.result]

/-- A call run off the core fails for want of the store only when it was never started, or its
work ran to its end so failing: never while it may still run. -/
theorem Offloaded.result_unavailable {A : Type} {ran : Option (Db.Result A)}
    {told : Offload.Told Unit} (h : Offloaded.result ran told = .failed .unavailable) :
    told = .refused ∨ (told = .done () ∧ ran = some (.failed .unavailable)) := by
  cases told <;> cases ran <;> simp_all [Offloaded.result]

/-- A store a server can be given. A call by its driver on a loop and a call on an offload thread
are calls of one store: together they are one record of its contract, each core a caller. -/
class WebStore (S : Type) extends Db.Store S where
  /-- How the calls of a program `start` gave run on loops, or why they run on offload threads (`Http.Cores.offloaded`). -/
  loops : {Q A : Type} → S → (p : Db.Program Q A) → Except String (Loops p)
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
