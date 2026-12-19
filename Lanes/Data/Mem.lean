/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Process memory

State an application keeps in the memory of one instance, as the truth between flushes rather
than as a copy of the store: a state `M` that only `step` changes, one operation of `Op` at a
time. The function is the whole of the contract: `Check.Service.model`, `Http.Loopback` and the
serving instance run this same `step`, the last inside one atomic update of a reference.

What it promises, and what it does not:

- Each operation takes effect at once, alone, and answers; it is never refused, late or
  `unknown`, since nothing but this process is asked.
- Every instance holds its own copy, which starts at `init` when the instance starts and is lost
  when it stops: a restart forgets every operation it took. A database crash leaves it as it was.
- Instances do not share it: two instances that take the same operations in another order, or
  different operations, hold different states.

An application's memory is a value, made at startup from its configuration: `App.Config.memory`,
and the same value given to `Http.Loopback` and `Check.Service.ofApp`, so all three run the same
memory. An application that keeps none gives nothing: each takes `Mem.none` by default.

An application with several stores names them: an inductive of operations with one constructor
per store, a structure of states with one field per store, and a `step` that steps the store an
operation names and leaves the others as they were. A handler then takes `HandlerM.mem (.cache op)`.

An invariant of the memory holds of every state an instance holds when it holds of `init` and
each operation keeps it (`Mem.Preserves`, `Mem.Preserves.invariant`); a restart cannot break it.
A route written with no memory lifts into an application that keeps one (`RouteM.mapMem`), and
takes no step of it.
-/

@[expose] public section

namespace Lanes

/-- A memory of state `M`, changed by the operations of `Op`: `step` answers an operation and
gives the state after it. -/
structure Mem (Op : Type → Type) (M : Type) where
  init : M
  step : {β : Type} → M → Op β → β × M

namespace Mem

/-- No operations. -/
abbrev None : Type → Type := fun _ => Empty

/-- No operation of `None` exists: the map from its operations into any memory's, which lifts a
route that keeps no memory into an application that keeps one (`RouteM.mapMem Mem.None.elim`). -/
def None.elim {L : Type → Type} {β : Type} (op : None β) : L β := nomatch (op : Empty)

/-- No memory: what an application that keeps none holds. -/
def none : Mem None Unit where
  init := ()
  step _ op := nomatch op

variable {Op : Type → Type} {M : Type}

/-- A memory as one instance holds it: its contract, and the state it holds now. What
`Http.Loopback` and a server keep, so that neither names the type of the state. -/
structure Held (Op : Type → Type) : Type 1 where
  M : Type
  mem : Mem Op M
  now : M

/-- The memory `m` as an instance holds it when it starts. -/
def held (m : Mem Op M) : Held Op := ⟨M, m, m.init⟩

namespace Held

/-- Take `op`: its answer, and the memory after it. -/
def step {β : Type} (h : Held Op) (op : Op β) : β × Held Op :=
  ((h.mem.step h.now op).1, { h with now := (h.mem.step h.now op).2 })

/-- The memory as the instance holds it after a restart: back at its start. -/
def restart (h : Held Op) : Held Op := { h with now := h.mem.init }

end Held

end Mem

end Lanes
