/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Model.Spec

/-! Pure processes and their 5-event faulty execution semantics. -/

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

end Process

end Lanes.Model
