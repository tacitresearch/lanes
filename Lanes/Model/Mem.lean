/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Model.Spec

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

An invariant of the memory holds of every state an instance holds when it holds of `init` and
each operation keeps it (`Mem.Preserves`, `Mem.Preserves.invariant`); a restart cannot break it.
Two memories side by side (`Mem.both`) keep each one's invariants (`Mem.Preserves.both`).
-/

@[expose] public section

namespace Lanes.Model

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

@[simp] theorem both_init (m₁ : Mem Op₁ M₁) (m₂ : Mem Op₂ M₂) :
    (both m₁ m₂).init = (m₁.init, m₂.init) := rfl

@[simp] theorem both_left {β : Type} (m₁ : Mem Op₁ M₁) (m₂ : Mem Op₂ M₂) (s : M₁ × M₂)
    (op : Op₁ β) :
    (both m₁ m₂).step s (.left op) = ((m₁.step s.1 op).1, ((m₁.step s.1 op).2, s.2)) := rfl

@[simp] theorem both_right {β : Type} (m₁ : Mem Op₁ M₁) (m₂ : Mem Op₂ M₂) (s : M₁ × M₂)
    (op : Op₂ β) :
    (both m₁ m₂).step s (.right op) = ((m₂.step s.2 op).1, (s.1, (m₂.step s.2 op).2)) := rfl

/-- One memory alone, as a transition system: it starts at `init`, and each step is one
operation. -/
def spec (m : Mem Op M) : Spec M (Σ β : Type, Op β) where
  init s := s = m.init
  Tr s l s' := s' = (m.step s l.2).2

/-- `I` holds of the memory at its start and after each operation from a state where it held. -/
structure Preserves (m : Mem Op M) (I : M → Prop) : Prop where
  init : I m.init
  step : ∀ {β : Type} (s : M) (op : Op β), I s → I (m.step s op).2

/-- Every state the memory reaches by its operations satisfies an invariant it preserves. -/
theorem Preserves.invariant {m : Mem Op M} {I : M → Prop} (h : m.Preserves I) :
    m.spec.Invariant I :=
  Spec.Invariant.of_inductive (fun _ hs => hs ▸ h.init)
    (fun s l _ hI htr => htr ▸ h.step s l.2 hI)

/-- An invariant of the left memory holds beside any right one. -/
theorem Preserves.left {m₁ : Mem Op₁ M₁} {I : M₁ → Prop} (h : m₁.Preserves I) (m₂ : Mem Op₂ M₂) :
    (both m₁ m₂).Preserves (fun s => I s.1) where
  init := h.init
  step
    | _, .left op, hI => h.step _ op hI
    | _, .right _, hI => hI

/-- An invariant of the right memory holds beside any left one. -/
theorem Preserves.right {m₂ : Mem Op₂ M₂} {I : M₂ → Prop} (m₁ : Mem Op₁ M₁) (h : m₂.Preserves I) :
    (both m₁ m₂).Preserves (fun s => I s.2) where
  init := h.init
  step
    | _, .left _, hI => hI
    | _, .right op, hI => h.step _ op hI

/-- The invariants of two memories hold together side by side. -/
theorem Preserves.both {m₁ : Mem Op₁ M₁} {m₂ : Mem Op₂ M₂} {I₁ : M₁ → Prop} {I₂ : M₂ → Prop}
    (h₁ : m₁.Preserves I₁) (h₂ : m₂.Preserves I₂) :
    (Mem.both m₁ m₂).Preserves (fun s => I₁ s.1 ∧ I₂ s.2) where
  init := ⟨h₁.init, h₂.init⟩
  step
    | _, .left op, ⟨a, b⟩ => ⟨h₁.step _ op a, b⟩
    | _, .right op, ⟨a, b⟩ => ⟨a, h₂.step _ op b⟩

theorem preserves_none (I : Unit → Prop) (h : I ()) : none.Preserves I where
  init := h
  step _ op := nomatch op

end Mem

end Lanes.Model
