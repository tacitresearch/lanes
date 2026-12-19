/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Mem
public import Lanes.Model.Spec

/-!
# Process memory as a transition system

A memory (`Mem`) alone as a `Spec`, and how an invariant it keeps (`Mem.Preserves`) holds of every
state it reaches (`Mem.Preserves.invariant`): of a `Mem.Kept`, its own invariant
(`Mem.Kept.invariant`).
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

/-- Every state the memory reaches by its operations satisfies an invariant it preserves. -/
theorem Preserves.invariant {m : Mem Op M} {I : M → Prop} (h : m.Preserves I) :
    m.spec.Invariant I :=
  Model.Spec.Invariant.of_inductive (fun _ hs => hs ▸ h.init)
    (fun s l _ hI htr => htr ▸ h.step s l.2 hI)

theorem preserves_none (I : Unit → Prop) (h : I ()) : none.Preserves I where
  init := h
  step _ op := nomatch op

/-- Every memory keeps the invariant that says nothing: what a memory with none to state is kept
by (`Mem.keep m (Mem.preserves_true m)`). -/
theorem preserves_true (m : Mem Op M) : m.Preserves fun _ => True := ⟨trivial, fun _ _ _ => trivial⟩

/-- **A kept memory holds its invariant in every state it reaches**, whatever it is: the proof it
carries (`Mem.Kept.preserves`) is the one `Mem.keep` was given. -/
theorem Kept.invariant (k : Kept Op) : k.mem.spec.Invariant k.inv := k.preserves.invariant

@[simp] theorem comap_init {Op' : Type → Type} (g : ∀ {β : Type}, Op' β → Op β) (m : Mem Op M) :
    (m.comap g).init = m.init := rfl
@[simp] theorem comap_step {Op' : Type → Type} (g : ∀ {β : Type}, Op' β → Op β) (m : Mem Op M)
    {β : Type} (s : M) (op : Op' β) : (m.comap g).step s op = m.step s (g op) := rfl

/-- **What a memory keeps within, it keeps when its operations are mapped into from another
family**: each step of `m.comap g` is a step of `m`. -/
theorem Preserves.comap {Op' : Type → Type} (g : ∀ {β : Type}, Op' β → Op β) {m : Mem Op M}
    {I : M → Prop} (h : m.Preserves I) : (m.comap g).Preserves I :=
  ⟨h.init, fun s op hs => h.step s (g op) hs⟩

@[simp] theorem keep_mem (m : Mem Op M) {I : M → Prop} (h : m.Preserves I) : (keep m h).mem = m := rfl
@[simp] theorem keep_inv (m : Mem Op M) {I : M → Prop} (h : m.Preserves I) : (keep m h).inv = I := rfl
@[simp] theorem Kept.held_now (k : Kept Op) : k.held.now = k.mem.init := rfl

namespace Held

@[simp] theorem held_now (m : Mem Op M) : (held m).now = m.init := rfl
@[simp] theorem step_now {β : Type} (h : Held Op) (op : Op β) :
    (h.step op).2.now = (h.mem.step h.now op).2 := rfl
@[simp] theorem restart_now (h : Held Op) : h.restart.now = h.mem.init := rfl
/-- A memory held as `m` at `s` answers `op` as `m` does there. -/
@[simp] theorem step_mk {β : Type} (m : Mem Op M) (s : M) (op : Op β) :
    (⟨M, m, s⟩ : Held Op).step op = ((m.step s op).1, ⟨M, m, (m.step s op).2⟩) := rfl

section Comap
variable {Op' : Type → Type} (g : ∀ {β : Type}, Op' β → Op β) (h : Held Op)

@[simp] theorem comap_now : (h.comap g).now = h.now := rfl
@[simp] theorem comap_mem : (h.comap g).mem = h.mem.comap g := rfl

/-- A step of the memory seen through `g` is the step of the memory on the operation `g` maps to:
the same answer, and the memory after it seen through `g`. -/
@[simp] theorem comap_step {β : Type} (op : Op' β) :
    (h.comap g).step op = ((h.step (g op)).1, (h.step (g op)).2.comap g) := rfl

@[simp] theorem comap_restart : (h.comap g).restart = h.restart.comap g := rfl
@[simp] theorem comap_held (m : Mem Op M) : (held m).comap g = held (m.comap g) := rfl

end Comap

end Held

end Mem

end Lanes
