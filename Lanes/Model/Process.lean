/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Model.Spec
public import Lanes.Check.Search

/-! Pure processes, parallel composition, and 5-event faulty execution semantics. -/

@[expose] public section

namespace Lanes.Model

/-- A pure crash-only transition process: handles inputs `In`, emits outputs `Out`, and recovers
from surviving state on restart. -/
structure Process (S In Out : Type) where
  init : S
  step : S → In → S × List Out
  recover : S → S × List Out := fun _ => (init, [])

namespace Process

variable {S S₁ S₂ In Out I₁ I₂ O₁ O₂ : Type}

/-- States reachable by a process on its own across any inputs and restarts. -/
inductive Reachable (p : Process S In Out) : S → Prop where
  | init : p.Reachable p.init
  | step {s : S} (x : In) : p.Reachable s → p.Reachable (p.step s x).1
  | recover {s : S} : p.Reachable s → p.Reachable (p.recover s).1

/-- `P` holds in every state `p` can reach on its own. -/
def Invariant (p : Process S In Out) (P : S → Prop) : Prop :=
  ∀ s, p.Reachable s → P s

theorem invariant_of_inductive {p : Process S In Out} {P : S → Prop}
    (init : P p.init)
    (step : ∀ s x, P s → P (p.step s x).1)
    (recover : ∀ s, P s → P (p.recover s).1) : p.Invariant P := by
  intro s hs
  induction hs with
  | init => exact init
  | step x _ ih => exact step _ x ih
  | recover _ ih => exact recover _ ih

/-- Parallel composition of two independent processes on disjoint inputs and outputs. -/
def par (p₁ : Process S₁ I₁ O₁) (p₂ : Process S₂ I₂ O₂) :
    Process (S₁ × S₂) (I₁ ⊕ I₂) (O₁ ⊕ O₂) where
  init := (p₁.init, p₂.init)
  step s
    | .inl x =>
      let (s₁', outs) := p₁.step s.1 x
      ((s₁', s.2), outs.map .inl)
    | .inr y =>
      let (s₂', outs) := p₂.step s.2 y
      ((s.1, s₂'), outs.map .inr)
  recover s :=
    let (s₁', outs₁) := p₁.recover s.1
    let (s₂', outs₂) := p₂.recover s.2
    ((s₁', s₂'), outs₁.map .inl ++ outs₂.map .inr)

theorem par_reachable_fst {p₁ : Process S₁ I₁ O₁} {p₂ : Process S₂ I₂ O₂} {s : S₁ × S₂}
    (h : (p₁.par p₂).Reachable s) : p₁.Reachable s.1 := by
  induction h with
  | init => exact .init
  | step x _ ih => cases x <;> simpa [par] using (by first | exact .step _ ih | exact ih)
  | recover _ ih => simpa [par] using .recover ih

theorem par_reachable_snd {p₁ : Process S₁ I₁ O₁} {p₂ : Process S₂ I₂ O₂} {s : S₁ × S₂}
    (h : (p₁.par p₂).Reachable s) : p₂.Reachable s.2 := by
  induction h with
  | init => exact .init
  | step x _ ih => cases x <;> simpa [par] using (by first | exact .step _ ih | exact ih)
  | recover _ ih => simpa [par] using .recover ih

theorem par_invariant_fst {p₁ : Process S₁ I₁ O₁} {p₂ : Process S₂ I₂ O₂} {P : S₁ → Prop}
    (h : p₁.Invariant P) : (p₁.par p₂).Invariant (fun s => P s.1) :=
  fun _ hs => h _ (par_reachable_fst hs)

theorem par_invariant_snd {p₁ : Process S₁ I₁ O₁} {p₂ : Process S₂ I₂ O₂} {Q : S₂ → Prop}
    (h : p₂.Invariant Q) : (p₁.par p₂).Invariant (fun s => Q s.2) :=
  fun _ hs => h _ (par_reachable_snd hs)

/-- The five events of faulty process execution. -/
inductive Event (In Out : Type) where
  | input (x : In)
  | deliver (x : In)
  | output (y : Out)
  | crash
  | restart
  deriving DecidableEq, Repr, Hashable

/-- Runtime state of a process with bounded or unbounded inbox/outbox and liveness flag. -/
structure World (S In Out : Type) where
  state : S
  up : Bool := true
  inbox : List In := []
  outbox : List Out := []
  deriving DecidableEq, Repr, Hashable

instance (priority := low) sumHashable {α β : Type} [Hashable α] [Hashable β] : Hashable (α ⊕ β) where
  hash
    | .inl a => mixHash 0 (hash a)
    | .inr b => mixHash 1 (hash b)

/-- Initial world of `p`. -/
def World.init (p : Process S In Out) : World S In Out :=
  { state := p.init }

/-- Fault and delivery configuration for `Process.spec` and `Process.model`. -/
structure FaultConfig where
  mayCrash : Bool := true
  mayReorder : Bool := false
  loseInboxOnCrash : Bool := true
  loseOutboxOnCrash : Bool := true
  maxInbox : Option Nat := none
  deriving DecidableEq, Repr, Hashable

/-- Single-step execution of `p` under `cfg`; `none` means `ev` is disabled in `w`. -/
def stepWorld [DecidableEq In] [DecidableEq Out]
    (p : Process S In Out) (cfg : FaultConfig) (w : World S In Out) :
    Event In Out → Option (World S In Out)
  | .input x =>
    if cfg.maxInbox.all (w.inbox.length < ·) then
      some { w with inbox := w.inbox ++ [x] }
    else none
  | .deliver x =>
    if !w.up then none
    else
      let rest? : Option (List In) :=
        if cfg.mayReorder then
          if x ∈ w.inbox then some (w.inbox.erase x) else none
        else
          match w.inbox with
          | y :: rest => if y == x then some rest else none
          | [] => none
      rest?.map fun rest =>
        let (s', outs) := p.step w.state x
        { w with state := s', inbox := rest, outbox := w.outbox ++ outs }
  | .output y =>
    match w.outbox with
    | z :: rest => if z == y then some { w with outbox := rest } else none
    | [] => none
  | .crash =>
    if cfg.mayCrash && w.up then
      some {
        state := w.state
        up := false
        inbox := if cfg.loseInboxOnCrash then [] else w.inbox
        outbox := if cfg.loseOutboxOnCrash then [] else w.outbox
      }
    else none
  | .restart =>
    if !w.up then
      let (s', outs) := p.recover w.state
      some { w with state := s', up := true, outbox := w.outbox ++ outs }
    else none

/-- Transition system of `p` under `cfg`. -/
def spec [DecidableEq In] [DecidableEq Out] (p : Process S In Out) (cfg : FaultConfig := {}) :
    Spec (World S In Out) (Event In Out) where
  init w := w = World.init p
  Tr w ev w' := p.stepWorld cfg w ev = some w'

/-- Any invariant of `p` on its own lifts to every reachable `World` under any fault config. -/
theorem lift_invariant [DecidableEq In] [DecidableEq Out]
    {p : Process S In Out} {cfg : FaultConfig} {P : S → Prop}
    (h : p.Invariant P) : (p.spec cfg).Invariant (fun w => P w.state) := by
  have hreach : (p.spec cfg).Invariant (fun w => p.Reachable w.state) := by
    apply Spec.Invariant.of_inductive
    · intro w hw; subst hw; exact .init
    · intro w ev w' hw htr
      cases ev with
      | input x =>
        simp only [spec, stepWorld] at htr
        split at htr
        · simp only [Option.some.injEq] at htr; subst htr; exact hw
        · simp at htr
      | deliver x =>
        simp only [spec, stepWorld] at htr
        split at htr
        · simp at htr
        · obtain ⟨rest, _, rfl⟩ := Option.map_eq_some_iff.mp htr
          exact .step x hw
      | output y =>
        simp only [spec, stepWorld] at htr
        cases hout : w.outbox with
        | nil => simp [hout] at htr
        | cons z rest =>
          simp only [hout] at htr
          split at htr
          · simp only [Option.some.injEq] at htr; subst htr; exact hw
          · simp at htr
      | crash =>
        simp only [spec, stepWorld] at htr
        split at htr
        · simp only [Option.some.injEq] at htr; subst htr; exact hw
        · simp at htr
      | restart =>
        simp only [spec, stepWorld] at htr
        split at htr
        · simp only [Option.some.injEq] at htr; subst htr; exact .recover hw
        · simp at htr
  exact hreach.mono fun _ hw => h _ hw

/-! ### Parallel world projections -/

/-- Project a composed world to its left component. -/
def World.projFst (w : World (S₁ × S₂) (I₁ ⊕ I₂) (O₁ ⊕ O₂)) : World S₁ I₁ O₁ where
  state := w.state.1
  up := w.up
  inbox := w.inbox.filterMap Sum.getLeft?
  outbox := w.outbox.filterMap Sum.getLeft?

/-- Project a composed world to its right component. -/
def World.projSnd (w : World (S₁ × S₂) (I₁ ⊕ I₂) (O₁ ⊕ O₂)) : World S₂ I₂ O₂ where
  state := w.state.2
  up := w.up
  inbox := w.inbox.filterMap Sum.getRight?
  outbox := w.outbox.filterMap Sum.getRight?

private theorem filterMap_getLeft_cons_inr (b : β) (tl : List (α ⊕ β)) :
    (Sum.inr b :: tl).filterMap Sum.getLeft? = tl.filterMap Sum.getLeft? := rfl

private theorem filterMap_getRight_cons_inl (a : α) (tl : List (α ⊕ β)) :
    (Sum.inl a :: tl).filterMap Sum.getRight? = tl.filterMap Sum.getRight? := rfl

private theorem filterMap_getLeft_comp_inl (xs : List α) :
    xs.filterMap (Sum.getLeft? (β := β) ∘ Sum.inl) = xs := by
  induction xs <;> simp [*]

private theorem filterMap_getLeft_comp_inr (xs : List β) :
    xs.filterMap (Sum.getLeft? (α := α) ∘ Sum.inr) = [] := by
  induction xs <;> simp [*]

private theorem filterMap_getRight_comp_inl (xs : List α) :
    xs.filterMap (Sum.getRight? (β := β) ∘ Sum.inl) = [] := by
  induction xs <;> simp [*]

private theorem filterMap_getRight_comp_inr (xs : List β) :
    xs.filterMap (Sum.getRight? (α := α) ∘ Sum.inr) = xs := by
  induction xs <;> simp [*]

private theorem filterMap_getLeft_erase_inl {inst₁ : BEq α} [LawfulBEq α]
    {inst₂ : BEq (α ⊕ β)} [LawfulBEq (α ⊕ β)] (xs : List (α ⊕ β)) (x : α) :
    (xs.erase (.inl x)).filterMap Sum.getLeft? = (xs.filterMap Sum.getLeft?).erase x := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | inl a =>
      by_cases h : a = x
      · subst h; simp
      · simp [h, ih]
    | inr b => simp [filterMap_getLeft_cons_inr, ih]

private theorem filterMap_getLeft_erase_inr {inst : BEq (α ⊕ β)} [LawfulBEq (α ⊕ β)]
    (xs : List (α ⊕ β)) (y : β) :
    (xs.erase (.inr y)).filterMap Sum.getLeft? = xs.filterMap Sum.getLeft? := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | inl a => simp [ih]
    | inr b =>
      by_cases h : b = y
      · subst h; simp [filterMap_getLeft_cons_inr]
      · simp [filterMap_getLeft_cons_inr, h, ih]

private theorem filterMap_getRight_erase_inr {inst₁ : BEq β} [LawfulBEq β]
    {inst₂ : BEq (α ⊕ β)} [LawfulBEq (α ⊕ β)] (xs : List (α ⊕ β)) (y : β) :
    (xs.erase (.inr y)).filterMap Sum.getRight? = (xs.filterMap Sum.getRight?).erase y := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | inl a => simp [filterMap_getRight_cons_inl, ih]
    | inr b =>
      by_cases h : b = y
      · subst h; simp
      · simp [h, ih]

private theorem filterMap_getRight_erase_inl {inst : BEq (α ⊕ β)} [LawfulBEq (α ⊕ β)]
    (xs : List (α ⊕ β)) (x : α) :
    (xs.erase (.inl x)).filterMap Sum.getRight? = xs.filterMap Sum.getRight? := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | inl a =>
      by_cases h : a = x
      · subst h; simp [filterMap_getRight_cons_inl]
      · simp [filterMap_getRight_cons_inl, h, ih]
    | inr b => simp [ih]

private theorem maxInbox_filterMap {α β : Type} {m : Option Nat} {xs : List α} {f : α → Option β}
    (h : m.all (xs.length < ·) = true) : m.all ((xs.filterMap f).length < ·) = true := by
  cases m with
  | none => rfl
  | some n =>
    simp only [Option.all_some, decide_eq_true_eq] at h ⊢
    exact Nat.lt_of_le_of_lt (List.length_filterMap_le f xs) h

/-- Parallel composition refines its left process via `World.projFst`. -/
theorem par_refines_fst [DecidableEq I₁] [DecidableEq I₂] [DecidableEq O₁] [DecidableEq O₂]
    (p₁ : Process S₁ I₁ O₁) (p₂ : Process S₂ I₂ O₂) (cfg : FaultConfig := {}) :
    Refines ((p₁.par p₂).spec cfg) (p₁.spec cfg) (fun w w₁ => w₁ = w.projFst) where
  init w hw := by subst hw; exact ⟨World.init p₁, rfl, rfl⟩
  step w _ ev w' hR htr := by
    subst hR
    cases ev with
    | input x =>
      simp only [spec, stepWorld] at htr
      split at htr
      · next hlen =>
        simp only [Option.some.injEq] at htr; subst htr
        cases x with
        | inl a =>
          refine ⟨[.input a], _, .single ?_, rfl⟩
          simp [spec, stepWorld, World.projFst, maxInbox_filterMap hlen]
        | inr b =>
          exact ⟨[], _, .refl, by simp [World.projFst, filterMap_getLeft_cons_inr]⟩
      · simp at htr
    | deliver x =>
      simp only [spec, stepWorld] at htr
      split at htr
      · simp at htr
      · next hup =>
        obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp htr
        cases x with
        | inl a =>
          refine ⟨[.deliver a], _, .single ?_, rfl⟩
          simp only [spec, stepWorld, World.projFst, hup, par]
          split at hrest
          · next hre =>
            simp only [hre, ↓reduceIte]
            split at hrest
            · next hmem =>
              simp only [Option.some.injEq] at hrest; subst hrest
              have hmem' : a ∈ w.inbox.filterMap Sum.getLeft? :=
                List.mem_filterMap.mpr ⟨.inl a, hmem, rfl⟩
              simp [hmem', filterMap_getLeft_comp_inl]
              exact (filterMap_getLeft_erase_inl (inst₂ := instBEqOfDecidableEq) w.inbox a).symm
            · simp at hrest
          · next hre =>
            simp only [hre, Bool.false_eq_true, ↓reduceIte]
            cases hin : w.inbox with
            | nil => simp [hin] at hrest
            | cons hd tl =>
              simp only [hin] at hrest
              split at hrest
              · next heq =>
                simp only [beq_iff_eq] at heq; subst heq
                simp only [Option.some.injEq] at hrest; subst hrest
                simp [filterMap_getLeft_comp_inl]
              · simp at hrest
        | inr b =>
          refine ⟨[], _, .refl, ?_⟩
          have hbox : rest.filterMap Sum.getLeft? = w.inbox.filterMap Sum.getLeft? := by
            split at hrest
            · split at hrest
              · simp only [Option.some.injEq] at hrest; subst hrest
                exact filterMap_getLeft_erase_inr (inst := instBEqOfDecidableEq) w.inbox b
              · simp at hrest
            · cases hin : w.inbox with
              | nil => simp [hin] at hrest
              | cons hd tl =>
                simp only [hin] at hrest
                split at hrest
                · next heq =>
                  simp only [beq_iff_eq] at heq; subst heq
                  simp only [Option.some.injEq] at hrest; subst hrest
                  rfl
                · simp at hrest
          simp [World.projFst, par, hbox, filterMap_getLeft_comp_inr]
    | output y =>
      simp only [spec, stepWorld] at htr
      cases hout : w.outbox with
      | nil => simp [hout] at htr
      | cons hd tl =>
        simp only [hout] at htr
        split at htr
        · next heq =>
          simp only [beq_iff_eq] at heq; subst heq
          simp only [Option.some.injEq] at htr; subst htr
          cases hd with
          | inl a =>
            refine ⟨[.output a], _, .single ?_, rfl⟩
            simp [spec, stepWorld, World.projFst, hout]
          | inr b =>
            exact ⟨[], _, .refl, by simp [World.projFst, filterMap_getLeft_cons_inr, hout]⟩
        · simp at htr
    | crash =>
      simp only [spec, stepWorld] at htr
      split at htr
      · next hcond =>
        simp only [Option.some.injEq] at htr; subst htr
        refine ⟨[.crash], _, .single ?_, rfl⟩
        simp only [spec, stepWorld, World.projFst, hcond, ↓reduceIte]
        cases cfg.loseInboxOnCrash <;> cases cfg.loseOutboxOnCrash <;> simp
      · simp at htr
    | restart =>
      simp only [spec, stepWorld] at htr
      split at htr
      · next hdown =>
        simp only [Option.some.injEq] at htr; subst htr
        have hup : w.up = false := by simpa using hdown
        refine ⟨[.restart], _, .single ?_, rfl⟩
        simp [spec, stepWorld, World.projFst, par, hup,
          filterMap_getLeft_comp_inl, filterMap_getLeft_comp_inr]
      · simp at htr

/-- Parallel composition refines its right process via `World.projSnd`. -/
theorem par_refines_snd [DecidableEq I₁] [DecidableEq I₂] [DecidableEq O₁] [DecidableEq O₂]
    (p₁ : Process S₁ I₁ O₁) (p₂ : Process S₂ I₂ O₂) (cfg : FaultConfig := {}) :
    Refines ((p₁.par p₂).spec cfg) (p₂.spec cfg) (fun w w₂ => w₂ = w.projSnd) where
  init w hw := by subst hw; exact ⟨World.init p₂, rfl, rfl⟩
  step w _ ev w' hR htr := by
    subst hR
    cases ev with
    | input x =>
      simp only [spec, stepWorld] at htr
      split at htr
      · next hlen =>
        simp only [Option.some.injEq] at htr; subst htr
        cases x with
        | inl a => exact ⟨[], _, .refl, by simp [World.projSnd, filterMap_getRight_cons_inl]⟩
        | inr b =>
          refine ⟨[.input b], _, .single ?_, rfl⟩
          simp [spec, stepWorld, World.projSnd, maxInbox_filterMap hlen]
      · simp at htr
    | deliver x =>
      simp only [spec, stepWorld] at htr
      split at htr
      · simp at htr
      · next hup =>
        obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp htr
        cases x with
        | inl a =>
          refine ⟨[], _, .refl, ?_⟩
          have hbox : rest.filterMap Sum.getRight? = w.inbox.filterMap Sum.getRight? := by
            split at hrest
            · split at hrest
              · simp only [Option.some.injEq] at hrest; subst hrest
                exact filterMap_getRight_erase_inl (inst := instBEqOfDecidableEq) w.inbox a
              · simp at hrest
            · cases hin : w.inbox with
              | nil => simp [hin] at hrest
              | cons hd tl =>
                simp only [hin] at hrest
                split at hrest
                · next heq =>
                  simp only [beq_iff_eq] at heq; subst heq
                  simp only [Option.some.injEq] at hrest; subst hrest
                  rfl
                · simp at hrest
          simp [World.projSnd, par, hbox, filterMap_getRight_comp_inl]
        | inr b =>
          refine ⟨[.deliver b], _, .single ?_, rfl⟩
          simp only [spec, stepWorld, World.projSnd, hup, par]
          split at hrest
          · next hre =>
            simp only [hre, ↓reduceIte]
            split at hrest
            · next hmem =>
              simp only [Option.some.injEq] at hrest; subst hrest
              have hmem' : b ∈ w.inbox.filterMap Sum.getRight? :=
                List.mem_filterMap.mpr ⟨.inr b, hmem, rfl⟩
              simp [hmem', filterMap_getRight_comp_inr]
              exact (filterMap_getRight_erase_inr (inst₂ := instBEqOfDecidableEq) w.inbox b).symm
            · simp at hrest
          · next hre =>
            simp only [hre, Bool.false_eq_true, ↓reduceIte]
            cases hin : w.inbox with
            | nil => simp [hin] at hrest
            | cons hd tl =>
              simp only [hin] at hrest
              split at hrest
              · next heq =>
                simp only [beq_iff_eq] at heq; subst heq
                simp only [Option.some.injEq] at hrest; subst hrest
                simp [filterMap_getRight_comp_inr]
              · simp at hrest
    | output y =>
      simp only [spec, stepWorld] at htr
      cases hout : w.outbox with
      | nil => simp [hout] at htr
      | cons hd tl =>
        simp only [hout] at htr
        split at htr
        · next heq =>
          simp only [beq_iff_eq] at heq; subst heq
          simp only [Option.some.injEq] at htr; subst htr
          cases hd with
          | inl a => exact ⟨[], _, .refl, by simp [World.projSnd, filterMap_getRight_cons_inl, hout]⟩
          | inr b =>
            refine ⟨[.output b], _, .single ?_, rfl⟩
            simp [spec, stepWorld, World.projSnd, hout]
        · simp at htr
    | crash =>
      simp only [spec, stepWorld] at htr
      split at htr
      · next hcond =>
        simp only [Option.some.injEq] at htr; subst htr
        refine ⟨[.crash], _, .single ?_, rfl⟩
        simp only [spec, stepWorld, World.projSnd, hcond, ↓reduceIte]
        cases cfg.loseInboxOnCrash <;> cases cfg.loseOutboxOnCrash <;> simp
      · simp at htr
    | restart =>
      simp only [spec, stepWorld] at htr
      split at htr
      · next hdown =>
        simp only [Option.some.injEq] at htr; subst htr
        have hup : w.up = false := by simpa using hdown
        refine ⟨[.restart], _, .single ?_, rfl⟩
        simp [spec, stepWorld, World.projSnd, par, hup,
          filterMap_getRight_comp_inl, filterMap_getRight_comp_inr]
      · simp at htr

/-! ### Executable model for `Check.search` and DST -/

/-- Enabled events from `w`, given the inputs the environment may offer in `w`. -/
def enabledEvents [DecidableEq In] (cfg : FaultConfig) (inputs : World S In Out → List In)
    (w : World S In Out) : List (Event In Out) :=
  let ins := if cfg.maxInbox.all (w.inbox.length < ·) then (inputs w).map .input else []
  let delivs :=
    if !w.up then []
    else if cfg.mayReorder then w.inbox.eraseDups.map .deliver
    else match w.inbox with | x :: _ => [.deliver x] | [] => []
  let outs := match w.outbox with | y :: _ => [.output y] | [] => []
  let crashes := if cfg.mayCrash && w.up then [.crash] else []
  let restarts := if !w.up then [.restart] else []
  ins ++ delivs ++ outs ++ crashes ++ restarts

/-- Executable `Check.Model` for exploring `p` under `cfg` and input generator `inputs`. -/
def model [DecidableEq In] [DecidableEq Out]
    (p : Process S In Out) (cfg : FaultConfig) (inputs : World S In Out → List In) :
    Lanes.Check.Model (World S In Out) (Event In Out) where
  init := [World.init p]
  next w := (enabledEvents cfg inputs w).filterMap fun ev =>
    (p.stepWorld cfg w ev).map (ev, ·)

theorem model_tr_of_next [DecidableEq In] [DecidableEq Out]
    {p : Process S In Out} {cfg : FaultConfig} {inputs : World S In Out → List In}
    {w w' : World S In Out} {ev : Event In Out}
    (h : (ev, w') ∈ (p.model cfg inputs).next w) : (p.spec cfg).Tr w ev w' := by
  simp only [model, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨ev', _, w'', hstep, rfl, rfl⟩ := h
  exact hstep

end Process

end Lanes.Model
