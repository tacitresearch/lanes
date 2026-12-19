/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Mem
public import Lanes.Model.Spec

/-!
# Process memory as a transition system

A memory (`Mem`) alone as a `Spec`, the invariants it keeps (`Mem.Preserves`), and how they hold
of every state it reaches (`Mem.Preserves.invariant`).
`Check.Service.memInvariant` lifts them to every instance of a service.
-/

@[expose] public section

namespace Lanes

namespace Mem

variable {Op : Type → Type} {M : Type}

/-- One memory alone, as a transition system: it starts at `init`, and each step is one
operation. -/
def spec (m : Mem Op M) : Model.Spec M (Σ β : Type, Op β) where
  init s := s = m.init
  Tr s l s' := s' = (m.step s l.2).2

/-- `I` holds of the memory at its start and after each operation from a state where it held. -/
structure Preserves (m : Mem Op M) (I : M → Prop) : Prop where
  init : I m.init
  step : ∀ {β : Type} (s : M) (op : Op β), I s → I (m.step s op).2

/-- Every state the memory reaches by its operations satisfies an invariant it preserves. -/
theorem Preserves.invariant {m : Mem Op M} {I : M → Prop} (h : m.Preserves I) :
    m.spec.Invariant I :=
  Model.Spec.Invariant.of_inductive (fun _ hs => hs ▸ h.init)
    (fun s l _ hI htr => htr ▸ h.step s l.2 hI)

theorem preserves_none (I : Unit → Prop) (h : I ()) : none.Preserves I where
  init := h
  step _ op := nomatch op

namespace Held

@[simp] theorem held_now (m : Mem Op M) : (held m).now = m.init := rfl
@[simp] theorem step_now {β : Type} (h : Held Op) (op : Op β) :
    (h.step op).2.now = (h.mem.step h.now op).2 := rfl
@[simp] theorem restart_now (h : Held Op) : h.restart.now = h.mem.init := rfl
/-- A memory held as `m` at `s` answers `op` as `m` does there. -/
@[simp] theorem step_mk {β : Type} (m : Mem Op M) (s : M) (op : Op β) :
    (⟨M, m, s⟩ : Held Op).step op = ((m.step s op).1, ⟨M, m, (m.step s op).2⟩) := rfl

end Held

end Mem

end Lanes
