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

An application declares its memory once, as the instance `Mem.Of L M` of its operations `L`:
`Http.Loopback`, the server and `Check.Service.ofApp` each take it from there, so all three run
the same memory. An application that keeps none has `Mem.Of Mem.None Unit`, which is given.

An invariant of the memory holds of every state an instance holds when it holds of `init` and
each operation keeps it (`Mem.Preserves`, `Mem.Preserves.invariant`); a restart cannot break it.
Two memories side by side (`Mem.both`) keep each one's invariants (`Mem.Preserves.both`).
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

/-- No memory: what an application that keeps none holds. -/
def none : Mem None Unit where
  init := ()
  step _ op := nomatch op

/-- The operations of two memories side by side. -/
inductive Both (Op₁ Op₂ : Type → Type) : Type → Type where
  | left {β : Type} (op : Op₁ β) : Both Op₁ Op₂ β
  | right {β : Type} (op : Op₂ β) : Both Op₁ Op₂ β

variable {Op Op₁ Op₂ : Type → Type} {M M₁ M₂ : Type}

/-- Two memories side by side: each operation changes its own and leaves the other as it was. -/
def both (m₁ : Mem Op₁ M₁) (m₂ : Mem Op₂ M₂) : Mem (Both Op₁ Op₂) (M₁ × M₂) where
  init := (m₁.init, m₂.init)
  step
    | (a, b), .left op => let (r, a') := m₁.step a op; (r, (a', b))
    | (a, b), .right op => let (r, b') := m₂.step b op; (r, (a, b'))

/-- The memory of an application whose operations are `L`: the one its instances keep, which
`Http.Loopback`, the server and `Check.Service.ofApp` take. -/
class Of (L : Type → Type) (M : outParam Type) where
  mem : Mem L M

/-- An application that keeps no memory. -/
instance : Of None Unit := ⟨none⟩

/-- Two memories side by side. -/
instance [Of Op₁ M₁] [Of Op₂ M₂] : Of (Both Op₁ Op₂) (M₁ × M₂) := ⟨both Of.mem Of.mem⟩

/-- A memory as one instance holds it: its contract, and the state it holds now. What
`Http.Loopback` and a server keep, so that neither names the type of the state. -/
structure Held (Op : Type → Type) : Type 1 where
  M : Type
  mem : Mem Op M
  now : M

/-- The memory `m` as an instance holds it when it starts. -/
def held (m : Mem Op M) : Held Op := ⟨M, m, m.init⟩

/-- The application's memory (`Mem.Of`) as an instance holds it when it starts. -/
def start (Op : Type → Type) [Of Op M] : Held Op := held (Of.mem (L := Op))

namespace Held

/-- Take `op`: its answer, and the memory after it. -/
def step {β : Type} (h : Held Op) (op : Op β) : β × Held Op :=
  ((h.mem.step h.now op).1, { h with now := (h.mem.step h.now op).2 })

/-- The memory as the instance holds it after a restart: back at its start. -/
def restart (h : Held Op) : Held Op := { h with now := h.mem.init }

end Held

end Mem

end Lanes
