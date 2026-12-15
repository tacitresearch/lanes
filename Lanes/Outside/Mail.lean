/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Outside.Idempotent
public import Lanes.Outside.Events

/-!
# An email provider (`Outside.Mail`)

A mail delivery service behind idempotency keys (`Outside.Idempotent.server`):
- The application submits a message `M` under an idempotency key `K` (`Keyed K M`).
- The provider may answer `.accepted` (2xx), `.retryable` (429/5xx), or `.rejected` (4xx),
  or its reply may be lost (`Rpc.Reply.unknown`).
- Once received (unless permanently rejected before delivery), the provider may deliver the
  message asynchronously (`Event.deliver slot msg`): after arbitrary delay, zero times (lost /
  bounced), or repeatedly (up to `maxDeliveries` under `serverWithRepeats`).

Proved:
- `Sound` (`sound_init`, `sound_receive`, `sound_answer`, `sound_event`, `sound_run`): every
  delivered message was sent by the application.
- `at_most_once_queued`: when the application sends under distinct idempotency keys and the
  provider honors idempotency, each key queues at most one message regardless of retries,
  timeouts, or lost answers.
- `deliveries_le`: under `serverWithRepeats maxDeliveries`, each `(slot, msg)` delivery event
  occurs at most `maxDeliveries` times.
-/

@[expose] public section

namespace Lanes.Outside.Mail

open Lanes.Outside

/-- What a mail provider answers to a send request. -/
inductive Answer where
  /-- Accepted for delivery (2xx). -/
  | accepted
  /-- Transient failure (429/5xx); the caller may retry under the same idempotency key. -/
  | retryable
  /-- Permanent rejection (4xx); the message will not be delivered. -/
  | rejected
  deriving DecidableEq, Repr, Hashable

/-- Asynchronous delivery of slot `slot`'s message to its recipient. -/
inductive Event (M : Type) where
  | deliver (slot : Nat) (msg : M)
  deriving DecidableEq, Repr, Hashable

/-- Inner provider state before idempotency-key deduplication: messages eligible for
asynchronous delivery (`queued`) and messages delivered so far (`delivered`). -/
structure InnerState (M : Type) where
  queued : List (Nat × M)
  delivered : List (Nat × M)
  deriving DecidableEq, Repr, Hashable

variable {K M : Type} [DecidableEq K] [DecidableEq M]

/-- Inner mail provider (one slot per unique idempotency key).
A received call enters `queued` immediately so that even a call whose reply is lost
(`Rpc.Reply.unknown`) may still be delivered. Permanent rejection removes it from `queued`.
Delivery (`Event.deliver`) may happen after arbitrary delay, zero times (lost), or multiple
times (repeated SMTP delivery). -/
def inner (M : Type) [DecidableEq M] :
    Rpc.Server (InnerState M) M Answer (Event M) where
  init := ⟨[], []⟩
  receive d call :=
    { d with queued := (call.id, call.request) :: d.queued }
  answer d call
    | .accepted => some d
    | .retryable => some d
    | .rejected => some { d with queued := d.queued.filter (·.1 != call) }
  event d
    | .deliver slot msg =>
      if (slot, msg) ∈ d.queued then
        some { d with delivered := (slot, msg) :: d.delivered }
      else none

/-- State of the idempotent mail provider. -/
abbrev State (K M : Type) := Idempotent.State K M Answer (InnerState M)

/-- The mail provider behind idempotency keys (`Idempotent.server`).
A repeat under an existing key reuses its slot without creating a second queued message;
a `.retryable` answer may refuse a concurrent repeat without effect. -/
def server (K M : Type) [DecidableEq K] [DecidableEq M] :
    Rpc.Server (State K M) (Idempotent.Keyed K M) Answer (Event M) :=
  Idempotent.server (inner M) (fun a => a == .retryable)

/-- The mail provider with repeated deliveries bounded by `maxDeliveries` (modeling delayed,
repeated, and lost deliveries for finite model checking). -/
def serverWithRepeats (maxDeliveries : Nat) (K M : Type) [DecidableEq K] [DecidableEq M] :
    Rpc.Server (Events.State (State K M) (Event M)) (Idempotent.Keyed K M) Answer (Event M) :=
  Events.bounded maxDeliveries (server K M)

/-- Every queued and every delivered `(slot, msg)` corresponds to a slot created by a send
request from the application with that exact message `msg`. -/
def Sound (d : State K M) : Prop :=
  (∀ slot msg, (slot, msg) ∈ d.inner.queued →
    ∃ s, d.slots[slot]? = some s ∧ s.request = msg) ∧
  (∀ slot msg, (slot, msg) ∈ d.inner.delivered →
    ∃ s, d.slots[slot]? = some s ∧ s.request = msg)

theorem sound_init : Sound (K := K) (M := M) (server K M).init := by
  simp [Sound, server, Idempotent.server, inner]

theorem sound_receive {d : State K M} {call : Rpc.Call (Idempotent.Keyed K M)}
    (h : Sound d) : Sound ((server K M).receive d call) := by
  simp only [server, Idempotent.server]
  split
  · exact h
  · refine ⟨?_, ?_⟩
    · intro slot msg hmem
      simp only [inner, List.mem_cons, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | hmem
      · refine ⟨⟨call.request.key, call.request.request, none, true⟩, ?_, rfl⟩
        simp
      · obtain ⟨s, hs, hreq⟩ := h.1 slot msg hmem
        have hlt : slot < d.slots.length := (List.getElem?_eq_some_iff.mp hs).1
        refine ⟨s, ?_, hreq⟩
        rw [List.getElem?_append_left hlt]
        exact hs
    · intro slot msg hmem
      obtain ⟨s, hs, hreq⟩ := h.2 slot msg hmem
      have hlt : slot < d.slots.length := (List.getElem?_eq_some_iff.mp hs).1
      refine ⟨s, ?_, hreq⟩
      rw [List.getElem?_append_left hlt]
      exact hs

omit [DecidableEq K] [DecidableEq M] in
private theorem getElem?_set_preserves_request {slots : List (Idempotent.Slot K M Answer)}
    {n slot : Nat} {s₀ s : Idempotent.Slot K M Answer} {a : Answer}
    (hn : slots[n]? = some s₀) (hs : slots[slot]? = some s) :
    ∃ s', (slots.set n { s₀ with result := some a })[slot]? = some s' ∧ s'.request = s.request := by
  by_cases heq : slot = n
  · subst heq
    have hlt : slot < slots.length := (List.getElem?_eq_some_iff.mp hn).1
    have hss : s₀ = s := Option.some.inj (hn.symm.trans hs)
    subst hss
    refine ⟨{ s₀ with result := some a }, ?_, rfl⟩
    simp [hlt]
  · refine ⟨s, ?_, rfl⟩
    rw [List.getElem?_set_ne (Ne.symm heq)]
    exact hs

theorem sound_answer {d d' : State K M} {call : Nat} {a : Answer}
    (h : Sound d) (ha : (server K M).answer d call a = some d') : Sound d' := by
  simp only [server, Idempotent.server] at ha
  split at ha
  · simp at ha
  · split at ha
    · obtain rfl := Option.some.inj ha; exact h
    · split at ha
      · simp at ha
      · next r _ _ _ =>
        split at ha
        · simp at ha
        · next slotObj hslot =>
          split at ha
          · split at ha
            · obtain rfl := Option.some.inj ha; exact h
            · simp at ha
          · obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.mp ha
            have hq : ∀ sl m, (sl, m) ∈ s'.queued → (sl, m) ∈ d.inner.queued := by
              cases a <;> simp only [inner, Option.some.injEq] at hs' <;> subst hs'
              · intro _ _ hm; exact hm
              · intro _ _ hm; exact hm
              · intro _ _ hm; exact (List.mem_filter.mp hm).1
            have hd : ∀ sl m, (sl, m) ∈ s'.delivered → (sl, m) ∈ d.inner.delivered := by
              cases a <;> simp only [inner, Option.some.injEq] at hs' <;> subst hs' <;>
                intro _ _ hm <;> exact hm
            refine ⟨?_, ?_⟩
            · intro sl m hm
              obtain ⟨s, hs, hreq⟩ := h.1 sl m (hq sl m hm)
              obtain ⟨s'', hs'', hreq'⟩ := getElem?_set_preserves_request hslot hs
              exact ⟨s'', hs'', hreq'.trans hreq⟩
            · intro sl m hm
              obtain ⟨s, hs, hreq⟩ := h.2 sl m (hd sl m hm)
              obtain ⟨s'', hs'', hreq'⟩ := getElem?_set_preserves_request hslot hs
              exact ⟨s'', hs'', hreq'.trans hreq⟩

theorem sound_event {d d' : State K M} {e : Event M}
    (h : Sound d) (he : (server K M).event d e = some d') : Sound d' := by
  simp only [server, Idempotent.server] at he
  obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.mp he
  cases e with
  | deliver slot msg =>
    simp only [inner] at hs'
    split at hs'
    · next hmem =>
      obtain rfl := Option.some.inj hs'
      refine ⟨h.1, ?_⟩
      intro sl m hm
      simp only [List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | hm
      · exact h.1 sl m hmem
      · exact h.2 sl m hm
    · simp at hs'

/-- Every message delivered in any run of `Outside.Mail.server` was sent by the application. -/
theorem sound_run {steps : List (Rpc.Step (Idempotent.Keyed K M) Answer (Event M))}
    {d : Rpc.State (State K M)}
    (h : (server K M).run steps = some d) : Sound d.server := by
  refine (server K M).run_induction (P := fun _ s => Sound s.server) sound_init ?_ h
  intro _ s st s' ih hstep
  cases st with
  | call c =>
    simp only [Model.Rpc.Server.step, Option.some.injEq] at hstep
    subst hstep
    exact sound_receive ih
  | reply call reply =>
    simp only [Model.Rpc.Server.step] at hstep
    split at hstep
    · cases reply with
      | answer a =>
        obtain ⟨srv, hsrv, rfl⟩ := Option.map_eq_some_iff.mp hstep
        exact sound_answer ih hsrv
      | unknown =>
        obtain rfl := Option.some.inj hstep
        exact ih
    · simp at hstep
  | event e =>
    simp only [Model.Rpc.Server.step] at hstep
    obtain ⟨srv, hsrv, rfl⟩ := Option.map_eq_some_iff.mp hstep
    exact sound_event ih hsrv

/-- Corollary: every delivered message appears in the requests sent by the application. -/
theorem delivered_was_sent {steps : List (Rpc.Step (Idempotent.Keyed K M) Answer (Event M))}
    {d : Rpc.State (State K M)}
    (h : (server K M).run steps = some d) {slot : Nat} {msg : M}
    (hd : (slot, msg) ∈ d.server.inner.delivered) :
    msg ∈ d.server.slots.map (·.request) := by
  obtain ⟨s, hs, hreq⟩ := (sound_run h).2 slot msg hd
  exact List.mem_map.mpr ⟨s, List.mem_of_getElem? hs, hreq⟩

/-- `server K M` is slotted: every step preserves `Idempotent.Holds`. -/
theorem slotted : Idempotent.Slotted (server K M) :=
  Idempotent.slotted (inner M) (fun a => a == .retryable)

omit [DecidableEq K] [DecidableEq M] in
/-- When the provider honors idempotency (`Idempotent.Holds`), at most one slot is queued
for any message predicate `p` whose requests are all sent under key `k`, regardless of
retries, timeouts, or lost answers. -/
theorem at_most_once_queued {good : Option K × M → Prop} {d : State K M}
    (h : Idempotent.Holds good d) (p : M → Bool) (k : K)
    (hk : ∀ r, good r → p r.2 = true → r.1 = some k) :
    (d.slots.filter (p ·.request)).length ≤ 1 :=
  Idempotent.Holds.at_most_once h p k hk

/-- Under `serverWithRepeats maxDeliveries`, each delivery event occurs at most
`maxDeliveries` times. -/
theorem deliveries_le (maxDeliveries : Nat)
    {steps : List (Rpc.Step (Idempotent.Keyed K M) Answer (Event M))}
    {d : Rpc.State (Events.State (State K M) (Event M))}
    (h : (serverWithRepeats maxDeliveries K M).run steps = some d) (e : Event M) :
    Events.deliveries e steps ≤ maxDeliveries :=
  Events.deliveries_le maxDeliveries (server K M) h e

end Lanes.Outside.Mail
