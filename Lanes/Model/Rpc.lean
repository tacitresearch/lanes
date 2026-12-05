/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Model.Outside

/-! Unified Signature-free RPC call/reply/server lifting to `Outside` and `Rpc.Port` trace interface. -/

@[expose] public section

namespace Lanes.Model.Rpc

/-- An outbound RPC call with caller-chosen id, deadline, and request payload. -/
structure Call (Q : Type) where
  id : Nat
  deadline_ms : Nat
  request : Q
  deriving DecidableEq, Repr, Hashable

/-- An RPC reply: either an answer or `unknown` (e.g. timeout: effect may or may not have occurred). -/
inductive Reply (A : Type) where
  | answer (a : A)
  | unknown
  deriving DecidableEq, Repr, Hashable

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

/-- Pending call ids together with the server's internal state. -/
structure State (S : Type) where
  pending : List Nat
  server : S
  deriving DecidableEq, Repr, Hashable

/-- Lift an RPC `Server` directly to a `Signature`-free `Outside` over RPC calls, replies, and events. -/
def Server.toOutside {S Q A E : Type} (server : Server S Q A E) :
    Outside ((Nat × Reply A) ⊕ E) (Call Q) (State S) where
  init := ⟨[], server.init⟩
  allow d
    | .inl (call, reply) =>
      if call ∈ d.pending then
        match reply with
        | .answer a => (server.answer d.server call a).map (⟨d.pending.erase call, ·⟩)
        | .unknown => some ⟨d.pending.erase call, d.server⟩
      else none
    | .inr e =>
      (server.event d.server e).map (⟨d.pending, ·⟩)
  observe d call :=
    ⟨call.id :: d.pending, server.receive d.server call⟩

/-- Count of calls with id `call` in an RPC trace. -/
def called {Q A E : Type} (call : Nat) (tr : List (Call Q ⊕ ((Nat × Reply A) ⊕ E))) : Nat :=
  tr.countP fun
    | .inl c => c.id == call
    | .inr _ => false

/-- Count of answers (including `unknown`) to `call` in an RPC trace. -/
def answered {Q A E : Type} (call : Nat) (tr : List (Call Q ⊕ ((Nat × Reply A) ⊕ E))) : Nat :=
  tr.countP fun
    | .inr (.inl (c, _)) => c == call
    | .inl _ | .inr (.inr _) => false

/-- Every call in a trace accepted by `server.toOutside` is answered at most once per invocation. -/
theorem Server.answered_le_called {S Q A E : Type} (server : Server S Q A E)
    {tr : List (Call Q ⊕ ((Nat × Reply A) ⊕ E))} {d : State S}
    (h : server.toOutside.after tr = some d) (call : Nat) :
    answered call tr ≤ called call tr := by
  suffices hc : answered call tr + d.pending.count call = called call tr by omega
  refine server.toOutside.after_induction
    (P := fun tr d => answered call tr + d.pending.count call = called call tr)
    (by simp [answered, called, Server.toOutside]) ?_ h
  intro tr d item d' ih hsee
  cases item with
  | inl c =>
    simp only [Outside.see, Server.toOutside, Option.some.injEq] at hsee
    subst hsee
    simp only [answered, called, List.countP_append, List.countP_cons, List.countP_nil,
      List.count_cons] at ih ⊢
    by_cases hid : c.id = call <;> simp [hid] <;> omega
  | inr ev =>
    cases ev with
    | inl pair =>
      rcases pair with ⟨c, reply⟩
      simp only [Outside.see, Server.toOutside] at hsee
      split at hsee
      · next hopen =>
        have hd' : d'.pending = d.pending.erase c := by
          cases reply with
          | answer a =>
            obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.mp hsee
            rfl
          | unknown =>
            obtain rfl := Option.some.inj hsee
            rfl
        simp only [answered, called, List.countP_append, List.countP_cons, List.countP_nil] at ih ⊢
        rw [hd', List.count_erase]
        by_cases hc : c = call
        · subst hc
          have := List.count_pos_iff.mpr hopen
          simp; omega
        · simp [hc]; omega
      · simp at hsee
    | inr e =>
      simp only [Outside.see, Server.toOutside] at hsee
      obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.mp hsee
      simpa [answered, called, List.countP_append] using ih

/-- Server state invariant over traces accepted by `server.toOutside`. -/
theorem Server.invariant {S Q A E : Type} (server : Server S Q A E)
    (good : Call Q → Prop) (P : S → Prop)
    (init : P server.init)
    (receive : ∀ s call, P s → good call → P (server.receive s call))
    (answer : ∀ s call a s', P s → server.answer s call a = some s' → P s')
    (event : ∀ s e s', P s → server.event s e = some s' → P s')
    {tr : List (Call Q ⊕ ((Nat × Reply A) ⊕ E))}
    (hgood : ∀ c, Sum.inl c ∈ tr → good c)
    {d : State S} (h : server.toOutside.after tr = some d) : P d.server := by
  refine server.toOutside.after_invariant good (fun d => P d.server) init ?_ ?_ hgood h
  · intro d ev d' hd hallow
    cases ev with
    | inl pair =>
      rcases pair with ⟨c, reply⟩
      simp only [Server.toOutside] at hallow
      split at hallow
      · cases reply with
        | answer a =>
          obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hallow
          exact answer _ _ _ _ hd hs
        | unknown =>
          obtain rfl := Option.some.inj hallow
          exact hd
      · simp at hallow
    | inr e =>
      simp only [Server.toOutside] at hallow
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hallow
      exact event _ _ _ hd hs
  · intro d c hd hc
    exact receive _ _ hd hc

/-! ### Signature-free `Rpc.Port` trace interface -/

/-- Projects a process's own `In`/`Out` types onto an RPC server's calls, replies, and events. -/
structure Port (In Out Q A E : Type) where
  called : Out → Option (Call Q)
  replied : In → Option (Nat × Reply A)
  notified : In → Option E := fun _ => none

namespace Port

variable {S In Out Q A E R : Type}

/-- Decode an input as either a call reply or an unsolicited event. -/
def inEvent (port : Port In Out Q A E) (x : In) : Option ((Nat × Reply A) ⊕ E) :=
  match port.replied x with
  | some r => some (.inl r)
  | none => (port.notified x).map .inr

/-- Adapt a port's replies via `read`. -/
def read (port : Port In Out Q R E) (f : R → Reply A) : Port In Out Q A E where
  called := port.called
  replied x := (port.replied x).map fun
    | (call, .answer r) => (call, f r)
    | (call, .unknown) => (call, .unknown)
  notified := port.notified

/-- Turn a `Server` into an `Outside In Out (State S)` through `port`. -/
def outside (port : Port In Out Q A E) (server : Server S Q A E) : Outside In Out (State S) where
  init := server.toOutside.init
  allow d x :=
    match port.inEvent x with
    | some ev => server.toOutside.allow d ev
    | none => none
  observe d out :=
    match port.called out with
    | some call => server.toOutside.observe d call
    | none => d

/-- Project a process trace `List (Out ⊕ In)` into the RPC trace seen by `port`. -/
def trace (port : Port In Out Q A E) (tr : List (Out ⊕ In)) :
    List (Call Q ⊕ ((Nat × Reply A) ⊕ E)) :=
  tr.filterMap fun
    | .inl out => (port.called out).map .inl
    | .inr x => (port.inEvent x).map .inr

/-- Decoding replies at the server is equivalent to decoding them at the port. -/
theorem outside_read (port : Port In Out Q R E) (server : Server S Q A E) (f : R → Reply A) :
    port.outside (server.read f) = (port.read f).outside server := by
  simp only [outside, Server.read, Port.read, Server.toOutside, Outside.mk.injEq, true_and,
    and_true]
  funext d x
  simp only [inEvent]
  cases h : port.replied x with
  | none =>
    simp only [Option.map_none]
    cases port.notified x <;> rfl
  | some pair =>
    rcases pair with ⟨call, reply⟩
    cases reply with
    | unknown => simp
    | answer r =>
      simp only [Option.map_some]
      cases hf : f r <;> simp

private theorem trace_append (port : Port In Out Q A E) (a b : List (Out ⊕ In)) :
    port.trace (a ++ b) = port.trace a ++ port.trace b := by
  simp [trace, List.filterMap_append]

/-- Every trace accepted through `port.outside server` projects to a trace accepted by
`server.toOutside` in the exact same state. -/
theorem after_outside (port : Port In Out Q A E) (server : Server S Q A E)
    {tr : List (Out ⊕ In)} {d : State S}
    (h : (port.outside server).after tr = some d) :
    server.toOutside.after (port.trace tr) = some d := by
  refine (port.outside server).after_induction
    (P := fun tr d => server.toOutside.after (port.trace tr) = some d) rfl ?_ h
  intro tr d item d' ih hsee
  cases item with
  | inl out =>
    simp only [Outside.see, outside, Option.some.injEq] at hsee
    subst hsee
    rw [trace_append]
    cases hc : port.called out with
    | none =>
      have hnil : port.trace [.inl out] = [] := by simp [trace, hc]
      simpa [hnil] using ih
    | some call =>
      have hsingle : port.trace [.inl out] = [.inl call] := by simp [trace, hc]
      rw [hsingle, Outside.after_snoc, ih]
      rfl
  | inr x =>
    simp only [Outside.see, outside] at hsee
    rw [trace_append]
    cases hin : port.inEvent x with
    | none => simp [hin] at hsee
    | some ev =>
      simp only [hin] at hsee
      have hsingle : port.trace [.inr x] = [.inr ev] := by simp [trace, hin]
      rw [hsingle, Outside.after_snoc, ih]
      exact hsee

theorem answered_le_called (port : Port In Out Q A E) (server : Server S Q A E)
    {tr : List (Out ⊕ In)} {d : State S}
    (h : (port.outside server).after tr = some d) (call : Nat) :
    Rpc.answered call (port.trace tr) ≤ Rpc.called call (port.trace tr) :=
  server.answered_le_called (port.after_outside server h) call

end Port

end Lanes.Model.Rpc
