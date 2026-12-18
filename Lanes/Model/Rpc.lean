/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Rpc

/-! A remote service as a pure `Rpc.Server`: the calls it receives, the answers and events it may give, and its runs, in each of which a call is answered at most once (`Server.answered_le_called`). -/

@[expose] public section

namespace Lanes.Model.Rpc

/-- Pure model of a remote service: tracks state across calls, answers, and unsolicited events. -/
structure Server (S Q A E : Type) where
  init : S
  receive : S → Call Q → S
  answer : S → (call : Nat) → A → Option S
  event : S → E → Option S := fun _ _ => none

/-- Adapt a server to raw adapter replies `R` decoded via `read`. -/
def Server.read {S Q A E R : Type} (server : Server S Q A E) (read : R → Reply A) :
    Server S Q R E where
  init := server.init
  receive := server.receive
  answer s call r :=
    match read r with
    | .answer a => server.answer s call a
    | .unknown => some s
  event := server.event

@[simp] theorem Server.read_init {S Q A E R : Type} (server : Server S Q A E) (read : R → Reply A) :
    (server.read read).init = server.init := rfl

@[simp] theorem Server.read_receive {S Q A E R : Type} (server : Server S Q A E)
    (read : R → Reply A) (s : S) (call : Call Q) :
    (server.read read).receive s call = server.receive s call := rfl

@[simp] theorem Server.read_answer {S Q A E R : Type} (server : Server S Q A E)
    (read : R → Reply A) (s : S) (call : Nat) (r : R) :
    (server.read read).answer s call r =
      match read r with
      | .answer a => server.answer s call a
      | .unknown => some s := rfl

/-- Permissive stateless remote service model: accepts every call and allows any answer `a : A`
(as well as `.unknown` timeouts/losses in `Server.step`) with no unsolicited events. -/
def Server.any (Q A : Type) : Server Unit Q A Empty where
  init := ()
  receive _ _ := ()
  answer _ _ _ := some ()
  event _ e := nomatch e

/-- A fake of `server` for a test: each call is received as the model receives it, then answered
`choose` of the model's state and the call when the model allows that answer there. With no
choice, or one the model forbids, the call goes unanswered (`unknown`) and stays open in the
model, as a call whose answer is lost does. So the fake gives no answer the model forbids
(`Server.fake_answer`), and each of its steps is one of the model's: the answer step after the
model receives the call, or the receive alone, the call left open (`Server.fake_unknown`).
It starts at `start`, by default the model's start: a test that lets another party call first
(a browser's upload) starts it after that call is received. -/
def Server.fake {S Q A E : Type} (server : Server S Q A E) (choose : S → Call Q → Option A)
    (start : S := server.init) : Lanes.Rpc.Fake Q A S where
  init := start
  step
    | d, .call c =>
      match choose (server.receive d c) c with
      | some a =>
        match server.answer (server.receive d c) c.id a with
        | some d' => (.answer a, d')
        | none => (.unknown, server.receive d c)
      | none => (.unknown, server.receive d c)

section Fake
variable {S Q A E : Type} {server : Server S Q A E} {choose : S → Call Q → Option A} {start : S}

@[simp] theorem Server.fake_init : (server.fake choose start).init = start := rfl

/-- Every answer a fake gives is one its model allows: from the model's state after it receives
the call, the model's answer step reaches the fake's state after. -/
theorem Server.fake_answer {d d' : S} {c : Call Q} {a : A}
    (h : (server.fake choose start).reply d c = (.answer a, d')) :
    server.answer (server.receive d c) c.id a = some d' := by
  simp only [Lanes.Rpc.Fake.reply, Server.fake] at h
  split at h
  · split at h <;> simp_all
  · simp at h

/-- A call a fake leaves unanswered is received by the model and stays open there. -/
theorem Server.fake_unknown {d d' : S} {c : Call Q}
    (h : (server.fake choose start).reply d c = (.unknown, d')) : d' = server.receive d c := by
  simp only [Lanes.Rpc.Fake.reply, Server.fake] at h
  split at h
  · split at h <;> simp_all
  · simp_all

/-- The fake gives the answer chosen when the model allows it. -/
theorem Server.fake_chosen {d d' : S} {c : Call Q} {a : A}
    (hc : choose (server.receive d c) c = some a)
    (ha : server.answer (server.receive d c) c.id a = some d') :
    (server.fake choose start).reply d c = (.answer a, d') := by
  simp [Lanes.Rpc.Fake.reply, Server.fake, hc, ha]

end Fake

/-- Pending call ids together with the server's internal state. -/
structure State (S : Type) where
  pending : List Nat
  server : S
  deriving DecidableEq, Repr, Hashable

/-- One step of a run: a call sent, a reply to an open call (`unknown` included), or an event. -/
inductive Step (Q A E : Type) where
  | call (c : Call Q)
  | reply (call : Nat) (reply : Reply A)
  | event (e : E)
  deriving DecidableEq, Repr, Hashable

namespace Server

variable {S Q A E : Type}

def start (server : Server S Q A E) : State S := ⟨[], server.init⟩

/-- The state after one step, or `none` when the server may not take it: a reply to a call that
is not open, an answer it may not give, or an event it may not report. -/
def step (server : Server S Q A E) (d : State S) : Step Q A E → Option (State S)
  | .call c => some ⟨c.id :: d.pending, server.receive d.server c⟩
  | .reply call reply =>
    if call ∈ d.pending then
      match reply with
      | .answer a => (server.answer d.server call a).map (⟨d.pending.erase call, ·⟩)
      | .unknown => some ⟨d.pending.erase call, d.server⟩
    else none
  | .event e => (server.event d.server e).map (⟨d.pending, ·⟩)

/-- The state after a run of steps, or `none` if the server may not take one of them. -/
def run (server : Server S Q A E) (steps : List (Step Q A E)) : Option (State S) :=
  steps.foldlM server.step server.start

def allows (server : Server S Q A E) (steps : List (Step Q A E)) : Bool :=
  (server.run steps).isSome

theorem run_induction (server : Server S Q A E) {P : List (Step Q A E) → State S → Prop}
    (init : P [] server.start)
    (step : ∀ steps d st d', P steps d → server.step d st = some d' → P (steps ++ [st]) d')
    {steps : List (Step Q A E)} {d : State S} (h : server.run steps = some d) : P steps d := by
  suffices h' : ∀ (rest pre : List (Step Q A E)) (d₀ : State S), P pre d₀ →
      rest.foldlM server.step d₀ = some d → P (pre ++ rest) d from h' steps [] _ init h
  intro rest
  induction rest with
  | nil =>
    intro pre d₀ hP hfold
    simp only [List.foldlM_nil, pure, Option.some.injEq] at hfold
    simpa [← hfold] using hP
  | cons st rest ih =>
    intro pre d₀ hP hfold
    simp only [List.foldlM_cons, bind, Option.bind] at hfold
    cases hstep : server.step d₀ st with
    | none => simp [hstep] at hfold
    | some d₁ =>
      simp only [hstep] at hfold
      simpa using ih (pre ++ [st]) d₁ (step pre d₀ st d₁ hP hstep) hfold

/-- What the server's start has, and every call `good` admits, every answer and every event
keep, holds after every run whose calls `good` admits. -/
theorem invariant (server : Server S Q A E) (good : Call Q → Prop) (P : S → Prop)
    (init : P server.init)
    (receive : ∀ s call, P s → good call → P (server.receive s call))
    (answer : ∀ s call a s', P s → server.answer s call a = some s' → P s')
    (event : ∀ s e s', P s → server.event s e = some s' → P s')
    {steps : List (Step Q A E)} (hgood : ∀ c, Step.call c ∈ steps → good c)
    {d : State S} (h : server.run steps = some d) : P d.server := by
  have := server.run_induction (P := fun steps d => (∀ c, Step.call c ∈ steps → good c) → P d.server)
    (fun _ => init) (fun steps d st d' ih hstep hgood => by
      have hd := ih fun c hc => hgood c (List.mem_append_left _ hc)
      cases st with
      | call c =>
        simp only [step, Option.some.injEq] at hstep
        exact hstep ▸ receive _ _ hd (hgood c (by simp))
      | reply call reply =>
        simp only [step] at hstep
        split at hstep
        · cases reply with
          | answer a =>
            obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hstep
            exact answer _ _ _ _ hd hs
          | unknown => obtain rfl := Option.some.inj hstep; exact hd
        · simp at hstep
      | event e =>
        simp only [step] at hstep
        obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hstep
        exact event _ _ _ hd hs) h
  exact this hgood

end Server

/-- How often `steps` calls with id `call`. -/
def called {Q A E : Type} (call : Nat) (steps : List (Step Q A E)) : Nat :=
  steps.countP fun
    | .call c => c.id == call
    | _ => false

/-- How often `steps` answers `call`, `unknown` included. -/
def answered {Q A E : Type} (call : Nat) (steps : List (Step Q A E)) : Nat :=
  steps.countP fun
    | .reply c _ => c == call
    | _ => false

/-- A call is answered at most once each time it is made, in every run the server takes. -/
theorem Server.answered_le_called {S Q A E : Type} (server : Server S Q A E)
    {steps : List (Step Q A E)} {d : State S} (h : server.run steps = some d) (call : Nat) :
    answered call steps ≤ called call steps := by
  suffices hc : answered call steps + d.pending.count call = called call steps by omega
  refine server.run_induction
    (P := fun steps d => answered call steps + d.pending.count call = called call steps)
    (by simp [answered, called, Server.start]) ?_ h
  intro steps d st d' ih hstep
  cases st with
  | call c =>
    simp only [Server.step, Option.some.injEq] at hstep
    subst hstep
    simp only [answered, called, List.countP_append, List.countP_cons, List.countP_nil,
      List.count_cons] at ih ⊢
    by_cases hid : c.id = call <;> simp [hid] <;> omega
  | reply c reply =>
    simp only [Server.step] at hstep
    split at hstep
    · next hopen =>
      have hd' : d'.pending = d.pending.erase c := by
        cases reply with
        | answer a =>
          obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.mp hstep
          rfl
        | unknown =>
          obtain rfl := Option.some.inj hstep
          rfl
      simp only [answered, called, List.countP_append, List.countP_cons, List.countP_nil] at ih ⊢
      rw [hd', List.count_erase]
      by_cases hc : c = call
      · subst hc
        have := List.count_pos_iff.mpr hopen
        simp; omega
      · simp [hc]; omega
    · simp at hstep
  | event e =>
    simp only [Server.step] at hstep
    obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.mp hstep
    simpa [answered, called, List.countP_append] using ih

end Lanes.Model.Rpc

namespace Lanes.Rpc

export Lanes.Model.Rpc (Server State Step called answered)

end Lanes.Rpc
