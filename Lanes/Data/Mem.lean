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

An application's memory is a value, made at startup from its configuration, that carries the proof
of what it keeps within: a `Mem.Kept`, made by `Mem.keep m h` from a memory `m` and a proof `h`
that its steps keep an invariant (`Mem.Preserves`). A server (`App.Definition.memory`, `Site.serve`)
takes only that, and starts it at `init`, so a memory an application serves has its proof,
checked by Lean where it is given. `Http.Loopback`'s constructors take one too, while its
`memory` field holds any state a test sets; `Check.Service.ofApp` takes the same memory, `m`. An application that keeps
none gives nothing: each takes no memory (`Mem.Kept.none`, `Mem.none`) by default.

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

/-- `I` holds of the memory at its start and after each operation from a state where it held. -/
structure Preserves (m : Mem Op M) (I : M → Prop) : Prop where
  init : I m.init
  step : ∀ {β : Type} (s : M) (op : Op β), I s → I (m.step s op).2

/-- The memory `m` taking the operations of `Op'`, each as the operation `g` maps it to: what a
route whose operations `g` maps into an application's (`RouteM.mapMem g`) finds the memory to be. -/
def comap {Op' : Type → Type} (g : ∀ {β : Type}, Op' β → Op β) (m : Mem Op M) : Mem Op' M where
  init := m.init
  step s op := m.step s (g op)

/-- A memory with an invariant its steps keep, and the proof that they do: what an application
gives its server and `Http.Loopback`, so that every memory it serves comes with what it keeps
within. Its state's type is hidden, as `Held`'s is. -/
structure Kept (Op : Type → Type) : Type 1 where
  M : Type
  mem : Mem Op M
  inv : M → Prop
  preserves : mem.Preserves inv

/-- The memory `m`, which keeps `I` within by `h`. -/
def keep (m : Mem Op M) {I : M → Prop} (h : m.Preserves I) : Kept Op := ⟨M, m, I, h⟩

/-- No memory, which keeps every state it has (there is one) within. -/
def Kept.none : Kept None := keep Mem.none (I := fun _ => True) ⟨trivial, fun _ op => nomatch op⟩

/-- A memory as one instance holds it: its contract, and the state it holds now. What
`Http.Loopback` and a server keep, so that neither names the type of the state. -/
structure Held (Op : Type → Type) : Type 1 where
  M : Type
  mem : Mem Op M
  now : M

/-- The memory `m` as an instance holds it when it starts. -/
def held (m : Mem Op M) : Held Op := ⟨M, m, m.init⟩

/-- A kept memory as an instance holds it when it starts. -/
def Kept.held (k : Kept Op) : Held Op := Mem.held k.mem

namespace Held

/-- Take `op`: its answer, and the memory after it. -/
def step {β : Type} (h : Held Op) (op : Op β) : β × Held Op :=
  ((h.mem.step h.now op).1, { h with now := (h.mem.step h.now op).2 })

/-- The memory as the instance holds it after a restart: back at its start. -/
def restart (h : Held Op) : Held Op := { h with now := h.mem.init }

/-- The memory as a route whose operations `g` maps into its own sees it (`Mem.comap`). -/
def comap {Op' : Type → Type} (g : ∀ {β : Type}, Op' β → Op β) (h : Held Op) : Held Op' :=
  ⟨h.M, h.mem.comap g, h.now⟩

end Held

end Mem

end Lanes
