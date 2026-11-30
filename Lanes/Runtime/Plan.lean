/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Runtime.Mailbox
public import Lanes.Runtime.Sched

/-!
Where actors live when they run on cores (issue #415), and what crosses between cores: the
decisions that `Lanes/Runtime/Cores.lean` specifies and the cores perform.
-/

@[expose] public section

namespace Lanes.Cores

open Lanes.Sched (Item)

variable {σ : Signature}

/-- Which core each actor lives on, and the bounds of a core's inbox (rule 2.6). -/
structure Plan (σ : Signature) where
  home : σ.Id → Nat
  /-- Inputs from other cores that wait in one core's inbox, at most: one more is refused. -/
  inbox_max : Nat := 1024
  /-- Messages from other cores that wait in one core's inbox, at most: one more restarts the
  process. -/
  mail_max : Nat := 65536

def Plan.bounds (p : Plan σ) : Mailbox.Bounds :=
  { inputs_max := p.inbox_max, mail_max := p.mail_max }

/-- What waits in a core's inbox: an input that came to another core, or a message an actor of
another core sent. -/
inductive Post (σ : Signature) where
  | input (x : σ.In)
  | mail (e : Envelope σ)

def Post.kind : Post σ → Mailbox.Kind
  | .input _ => .input
  | .mail _ => .mail

/-- The event a post is when its core drains it: an input arrives then. -/
def Post.event? : Post σ → Option (Event σ)
  | .input x => some (.input x)
  | .mail _ => none

instance {i : σ.Id} [DecidableEq σ.Id] [∀ i, DecidableEq (σ.Msg i)] : DecidableEq (Item σ i) :=
  fun a b =>
    match a, b with
    | .msg s m, .msg s' m' =>
      if h : s = s' ∧ m = m' then isTrue (by obtain ⟨rfl, rfl⟩ := h; rfl)
      else isFalse (by intro e; cases e; exact h ⟨rfl, rfl⟩)
    | .timer m d, .timer m' d' =>
      if h : m = m' ∧ d = d' then isTrue (by obtain ⟨rfl, rfl⟩ := h; rfl)
      else isFalse (by intro e; cases e; exact h ⟨rfl, rfl⟩)
    | .msg .., .timer .. => isFalse (by intro e; cases e)
    | .timer .., .msg .. => isFalse (by intro e; cases e)

/-- The messages of a step of `i` to actors of its own core, and those to other cores, each in
the order sent. -/
def Plan.split (p : Plan σ) (i : σ.Id) (sends : List (Envelope σ)) :
    List (Envelope σ) × List (Envelope σ) :=
  (sends.filter fun e => p.home e.dst = p.home i, sends.filter fun e => p.home e.dst ≠ p.home i)

/-- Whether a step of `i` with these effects sends to an actor of another core. -/
def Plan.crosses (p : Plan σ) (i : σ.Id) (effects : List (Effect σ i)) : Bool :=
  effects.any fun
    | .send to _ => p.home to != p.home i
    | .emit _ | .after .. | .cancel _ | .stop => false

theorem Plan.crosses_iff (p : Plan σ) (i : σ.Id) (effects : List (Effect σ i)) :
    p.crosses i effects = true ↔ ∃ to msg, Effect.send to msg ∈ effects ∧ p.home to ≠ p.home i := by
  simp only [Plan.crosses, List.any_eq_true]
  constructor
  · rintro ⟨e, he, h⟩
    cases e with
    | send to msg => exact ⟨to, msg, he, by simpa using h⟩
    | emit | after | cancel | stop => simp at h
  · rintro ⟨to, msg, he, h⟩
    exact ⟨_, he, by simpa using h⟩

end Lanes.Cores
