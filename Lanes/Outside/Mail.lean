/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Outside.Idempotent
public import Lanes.Outside.Events

/-!
# An email provider (`Outside.Mail`)

A mail delivery service behind idempotency keys (`Idempotent.serverWithPolicy`):
- The application submits a message `M` under an optional idempotency key `K`.
- Transient `.retryable` answers (429/5xx) are **nonterminal** (`policy.retryable`): the slot stays
  `.pending`, so subsequent retries under the same key can succeed with `.accepted` (or fail with
  `.rejected`).
- Terminal answers `.accepted` (2xx) and `.rejected` (4xx) finalize the slot:
  - `.accepted` queues `(slot, msg)` for asynchronous delivery (0, 1, or more times; delayed,
    repeated, or lost) and replays `.accepted` on future retries.
  - `.rejected` never queues or delivers the message and replays `.rejected` on future retries.
- An asynchronous delivery event (`Event.deliver slot msg`) is permitted for `.accepted` slots,
  or for `.pending` slots (modeling a silent acceptance whose HTTP reply was lost as `unknown`),
  which atomically commits the slot to `.accepted` so it can never later answer `.rejected`.

Proved:
- `sound_run` (`Sound`): distinct idempotency keys (via `Idempotent.Holds`), `Nodup` queued slots,
  every queued and delivered message belongs to an `.accepted` slot sent by the application.
- `delivered_was_sent`: every delivered message was sent by the application.
- `rejected_disjoint_delivered`: a permanently rejected slot is never delivered (and never queued).
- `at_most_once_queued`: directly over `d.queued` — when every request matching `p` is sent
  under key `k`, at most one matching message is queued for delivery regardless of retries,
  timeouts, or lost replies.
- `deliveries_le`: under `serverWithRepeats maxDeliveries`, each delivery event occurs at most
  `maxDeliveries` times.
-/

@[expose] public section

namespace Lanes.Outside.Mail

open Lanes.Outside

/-- What a mail provider answers to a send request. -/
inductive Answer where
  /-- Accepted for delivery (2xx). -/
  | accepted
  /-- Transient failure (429/5xx); nonterminal — the caller may retry under the same key. -/
  | retryable
  /-- Permanent rejection (4xx); terminal — the message will not be delivered. -/
  | rejected
  deriving DecidableEq, Repr, Hashable

/-- Asynchronous delivery of slot `slot`'s message to its recipient. -/
inductive Event (M : Type) where
  | deliver (slot : Nat) (msg : M)
  deriving DecidableEq, Repr, Hashable

/-- Lifecycle status of an idempotency slot in the mail provider. -/
inductive SlotStatus where
  /-- Received, not yet decided (still in flight, or only answered `.retryable` so far). -/
  | pending
  /-- Accepted for delivery; eligible for asynchronous `Event.deliver`. -/
  | accepted
  /-- Permanently rejected; never queued and never delivered. -/
  | rejected
  deriving DecidableEq, Repr, Hashable

/-- Inner mail delivery state (idempotency keys and call routing are handled by `Idempotent`). -/
structure InnerState (M : Type) where
  slots : List (M × SlotStatus)
  queued : List (Nat × M)
  delivered : List (Nat × M)
  deriving DecidableEq, Repr, Hashable

/-- Provider state: `Idempotent.State` wrapping `InnerState`. -/
abbrev State (K M : Type) : Type :=
  Idempotent.State K M Answer (InnerState M)

variable {K M : Type} [DecidableEq K] [DecidableEq M]

/-- Messages queued for asynchronous delivery. -/
def State.queued (d : State K M) : List (Nat × M) := d.inner.queued

/-- Messages delivered to recipients. -/
def State.delivered (d : State K M) : List (Nat × M) := d.inner.delivered

/-- Lifecycle status of slot `slot`, if it exists. -/
def State.slotStatus (d : State K M) (slot : Nat) : Option SlotStatus :=
  (d.inner.slots[slot]?).map Prod.snd

/-- Answer classification policy for a mail provider: `.retryable` is nonterminal; mismatched
repeats may only be refused with `.rejected` or `.retryable`. -/
def policy : Idempotent.Policy Answer where
  repeatRefusal := fun _ => false
  mismatchRefusal := fun
    | .rejected | .retryable => true
    | .accepted => false
  retryable := (· == .retryable)

/-- The mail provider without idempotency keys: each call id is its slot index. -/
def innerServer (M : Type) [DecidableEq M] :
    Rpc.Server (InnerState M) M Answer (Event M) where
  init := ⟨[], [], []⟩
  receive d call :=
    if call.id == d.slots.length then
      { d with slots := d.slots ++ [(call.request, .pending)] }
    else
      d
  answer d slot a :=
    match d.slots[slot]? with
    | none => none
    | some (msg, st) =>
      match st, a with
      | .pending, .retryable => some d
      | .pending, .accepted =>
        some { d with
          slots := d.slots.set slot (msg, .accepted)
          queued := (slot, msg) :: d.queued }
      | .pending, .rejected =>
        some { d with slots := d.slots.set slot (msg, .rejected) }
      | .accepted, .accepted => some d
      | .rejected, .rejected => some d
      | _, _ => none
  event d
    | .deliver slot msg =>
      match d.slots[slot]? with
      | none => none
      | some (smsg, st) =>
        if smsg = msg then
          match st with
          | .accepted =>
            some { d with delivered := (slot, msg) :: d.delivered }
          | .pending =>
            some { d with
              slots := d.slots.set slot (smsg, .accepted)
              queued := (slot, msg) :: d.queued
              delivered := (slot, msg) :: d.delivered }
          | .rejected => none
        else none

/-- The idempotent mail provider `Rpc.Server`, built on `Idempotent.serverWithPolicy`. -/
def server (K M : Type) [DecidableEq K] [DecidableEq M] :
    Rpc.Server (State K M) (Idempotent.Keyed K M) Answer (Event M) :=
  Idempotent.serverWithPolicy (innerServer M) policy

/-- The mail provider with repeated deliveries bounded by `maxDeliveries` (modeling delayed,
repeated, and lost deliveries for finite model checking). -/
def serverWithRepeats (maxDeliveries : Nat) (K M : Type) [DecidableEq K] [DecidableEq M] :
    Rpc.Server (Events.State (State K M) (Event M)) (Idempotent.Keyed K M) Answer (Event M) :=
  Events.bounded maxDeliveries (server K M)

/-- Soundness invariant of the inner mail delivery state:
1. Slot indices in `d.queued` are distinct (`Nodup`).
2. Every `(slot, msg) ∈ d.queued` points to an `.accepted` slot in `d.slots` with message `msg`.
3. Every `(slot, msg) ∈ d.delivered` points to an `.accepted` slot in `d.slots` with message `msg`. -/
def InnerSound (d : InnerState M) : Prop :=
  (d.queued.map (·.1)).Nodup ∧
  (∀ slot msg, (slot, msg) ∈ d.queued → d.slots[slot]? = some (msg, .accepted)) ∧
  (∀ slot msg, (slot, msg) ∈ d.delivered → d.slots[slot]? = some (msg, .accepted))

/-- Soundness invariant of `Outside.Mail.State`:
1. `Idempotent.Holds`: idempotency keys across `d.slots` are distinct (`Nodup`) and retained.
2. `InnerSound d.inner`: queued slots are `Nodup` and every queued/delivered entry matches an
   `.accepted` inner slot.
3. Inner slot messages align with `d.slots` requests. -/
def Sound (d : State K M) : Prop :=
  Idempotent.Holds (fun _ => True) d ∧
  InnerSound d.inner ∧
  d.inner.slots.map Prod.fst = d.slots.map (·.request)

theorem sound_init : Sound (K := K) (M := M) (server K M).init := by
  simp [Sound, Idempotent.Holds, Idempotent.requests, InnerSound, server, Idempotent.serverWithPolicy,
    innerServer]

omit [DecidableEq M] in
private theorem map_fst_set {slots : List (M × SlotStatus)} {n : Nat} {msg : M} {st st' : SlotStatus}
    (hn : slots[n]? = some (msg, st)) :
    (slots.set n (msg, st')).map Prod.fst = slots.map Prod.fst := by
  have hlt : n < slots.length := (List.getElem?_eq_some_iff.mp hn).1
  have hget : slots[n] = (msg, st) := (List.getElem?_eq_some_iff.mp hn).2
  rw [List.map_set]
  have hfst : (slots.map Prod.fst)[n]'(by simpa using hlt) = msg := by simp [hget]
  rw [← hfst, List.set_getElem_self]

omit [DecidableEq M] in
private theorem slot_not_in_queued_of_pending {d : InnerState M} (h : InnerSound d) {n : Nat}
    {msg : M} (hn : d.slots[n]? = some (msg, .pending)) :
    n ∉ d.queued.map (·.1) := by
  intro hmem
  obtain ⟨⟨sl, m⟩, hq, hsl⟩ := List.mem_map.mp hmem
  simp only at hsl; subst hsl
  have hacc := h.2.1 sl m hq
  rw [hn] at hacc
  cases hacc

omit [DecidableEq M] in
private theorem slot_ne_of_delivered_pending {d : InnerState M} (h : InnerSound d) {n sl : Nat}
    {msg m : M} (hn : d.slots[n]? = some (msg, .pending)) (hd : (sl, m) ∈ d.delivered) :
    sl ≠ n := by
  intro heq; subst heq
  have hacc := h.2.2 sl m hd
  rw [hn] at hacc
  cases hacc

private theorem inner_sound_receive {d : InnerState M} {call : Rpc.Call M} (h : InnerSound d) :
    InnerSound ((innerServer M).receive d call) := by
  simp only [innerServer]
  split
  · refine ⟨h.1, ?_, ?_⟩
    · intro slot msg hq
      have hs := h.2.1 slot msg hq
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hs).1]
      exact hs
    · intro slot msg hd
      have hs := h.2.2 slot msg hd
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hs).1]
      exact hs
  · exact h

omit [DecidableEq M] in
private theorem inner_sound_set_pending {d : InnerState M} (h : InnerSound d) {slot : Nat}
    {msg : M} {st : SlotStatus} (hs : d.slots[slot]? = some (msg, .pending)) :
    (∀ sl m, (sl, m) ∈ d.queued → (d.slots.set slot (msg, st))[sl]? = some (m, .accepted)) ∧
    (∀ sl m, (sl, m) ∈ d.delivered → (d.slots.set slot (msg, st))[sl]? = some (m, .accepted)) := by
  have hnotmem := slot_not_in_queued_of_pending h hs
  refine ⟨fun sl m hq => ?_, fun sl m hd => ?_⟩
  · have hne : sl ≠ slot := fun heq => hnotmem (heq ▸ List.mem_map.mpr ⟨(sl, m), hq, rfl⟩)
    rw [List.getElem?_set_ne (Ne.symm hne)]
    exact h.2.1 sl m hq
  · rw [List.getElem?_set_ne (Ne.symm (slot_ne_of_delivered_pending h hs hd))]
    exact h.2.2 sl m hd

private theorem inner_sound_answer {d d' : InnerState M} {slot : Nat} {a : Answer}
    (h : InnerSound d) (ha : (innerServer M).answer d slot a = some d') :
    InnerSound d' ∧ d'.slots.map Prod.fst = d.slots.map Prod.fst := by
  simp only [innerServer] at ha
  split at ha
  · simp at ha
  · next msg st hslot =>
    cases st <;> cases a <;> simp at ha
    · subst ha
      have hlt : slot < d.slots.length := (List.getElem?_eq_some_iff.mp hslot).1
      obtain ⟨hq', hd'⟩ := inner_sound_set_pending (st := .accepted) h hslot
      refine ⟨⟨List.nodup_cons.mpr ⟨slot_not_in_queued_of_pending h hslot, h.1⟩, ?_, hd'⟩,
        map_fst_set hslot⟩
      intro sl m hq
      rcases List.mem_cons.mp hq with h0 | hq
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0; simp [hlt]
      · exact hq' sl m hq
    · subst ha; exact ⟨h, rfl⟩
    · subst ha
      obtain ⟨hq', hd'⟩ := inner_sound_set_pending (st := .rejected) h hslot
      exact ⟨⟨h.1, hq', hd'⟩, map_fst_set hslot⟩
    · subst ha; exact ⟨h, rfl⟩
    · subst ha; exact ⟨h, rfl⟩

private theorem inner_sound_event {d d' : InnerState M} {e : Event M}
    (h : InnerSound d) (he : (innerServer M).event d e = some d') :
    InnerSound d' ∧ d'.slots.map Prod.fst = d.slots.map Prod.fst := by
  cases e with
  | deliver slot msg =>
    simp only [innerServer] at he
    split at he
    · simp at he
    · next smsg st hs =>
      split at he
      · next hreq =>
        subst hreq
        cases st <;> simp at he
        · subst he
          have hlt : slot < d.slots.length := (List.getElem?_eq_some_iff.mp hs).1
          obtain ⟨hq', hd'⟩ := inner_sound_set_pending (st := .accepted) h hs
          refine ⟨⟨List.nodup_cons.mpr ⟨slot_not_in_queued_of_pending h hs, h.1⟩, ?_, ?_⟩,
            map_fst_set hs⟩
          · intro sl m hq
            rcases List.mem_cons.mp hq with h0 | hq
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0; simp [hlt]
            · exact hq' sl m hq
          · intro sl m hd
            rcases List.mem_cons.mp hd with h0 | hd
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0; simp [hlt]
            · exact hd' sl m hd
        · subst he
          refine ⟨⟨h.1, h.2.1, fun sl m hd => ?_⟩, rfl⟩
          rcases List.mem_cons.mp hd with h0 | hd
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0; exact hs
          · exact h.2.2 sl m hd
      · simp at he

theorem sound_receive {d : State K M} {call : Rpc.Call (Idempotent.Keyed K M)}
    (h : Sound d) : Sound ((server K M).receive d call) := by
  refine ⟨Idempotent.holds_receive_with (innerServer M) policy h.1 trivial, ?_, ?_⟩
  · simp only [server, Idempotent.serverWithPolicy]; split
    · exact h.2.1
    · exact inner_sound_receive h.2.1
  · simp only [server, Idempotent.serverWithPolicy]; split
    · exact h.2.2
    · have hlen : d.slots.length = d.inner.slots.length := by
        simpa using (congrArg List.length h.2.2).symm
      simp [innerServer, hlen, h.2.2]

theorem sound_answer {d d' : State K M} {call : Nat} {a : Answer}
    (h : Sound d) (ha : (server K M).answer d call a = some d') : Sound d' := by
  refine ⟨Idempotent.holds_answer_with (innerServer M) policy h.1 ha, ?_⟩
  rcases Idempotent.answer_cases ha with ⟨rfl, -⟩ | ⟨r, slot, s, -, -, hslot, -, hs, rfl⟩
  · exact h.2
  · obtain ⟨his, hmap⟩ := inner_sound_answer h.2.1 hs
    split
    · exact ⟨his, hmap.trans h.2.2⟩
    · have hreq := congrArg (List.map Prod.snd) (Idempotent.requests_set (a := a) hslot s)
      simp only [Idempotent.requests, List.map_map, Function.comp_def] at hreq
      exact ⟨his, hmap.trans (h.2.2.trans hreq.symm)⟩

theorem sound_event {d d' : State K M} {e : Event M}
    (h : Sound d) (he : (server K M).event d e = some d') : Sound d' := by
  simp only [server, Idempotent.serverWithPolicy] at he
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨his, hmap⟩ := inner_sound_event h.2.1 hs
  exact ⟨h.1, his, hmap.trans h.2.2⟩

/-- Every reachable state of `Outside.Mail.server` satisfies `Sound`. -/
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

/-- Corollary: every delivered message was sent by the application. -/
theorem delivered_was_sent {steps : List (Rpc.Step (Idempotent.Keyed K M) Answer (Event M))}
    {d : Rpc.State (State K M)}
    (h : (server K M).run steps = some d) {slot : Nat} {msg : M}
    (hd : (slot, msg) ∈ d.server.delivered) :
    msg ∈ d.server.slots.map (·.request) := by
  have hsound := sound_run h
  have hs := hsound.2.1.2.2 slot msg hd
  rw [← hsound.2.2]
  exact List.mem_map.mpr ⟨(msg, .accepted), List.mem_of_getElem? hs, rfl⟩

/-- Permanent rejection and delivery are mutually exclusive: a `.rejected` slot is never
in `d.server.delivered` (and never in `d.server.queued`). -/
theorem rejected_disjoint_delivered {steps : List (Rpc.Step (Idempotent.Keyed K M) Answer (Event M))}
    {d : Rpc.State (State K M)}
    (h : (server K M).run steps = some d) {slot : Nat}
    (hrej : d.server.slotStatus slot = some .rejected) (msg : M) :
    (slot, msg) ∉ d.server.delivered ∧ (slot, msg) ∉ d.server.queued := by
  have hsound := sound_run h
  simp only [State.slotStatus, State.delivered, State.queued] at hrej ⊢
  refine ⟨fun hd => ?_, fun hq => ?_⟩
  · rw [hsound.2.1.2.2 slot msg hd] at hrej; cases hrej
  · rw [hsound.2.1.2.1 slot msg hq] at hrej; cases hrej

/-- Directly over `d.server.queued`: when every request matching `p` is sent under
idempotency key `k`, at most one matching message is ever queued for delivery in any
reachable state of `Outside.Mail.server`, regardless of retries, timeouts, or lost replies. -/
theorem at_most_once_queued {steps : List (Rpc.Step (Idempotent.Keyed K M) Answer (Event M))}
    {d : Rpc.State (State K M)}
    (h : (server K M).run steps = some d) (p : M → Bool) (k : K)
    (hk : ∀ s ∈ d.server.slots, p s.request = true → s.key = some k) :
    (d.server.queued.filter (fun q => p q.2)).length ≤ 1 := by
  have hsound := sound_run h
  let picked := d.server.queued.filter (fun q => p q.2)
  change picked.length ≤ 1
  have hnodup_idx : (picked.map (·.1)).Nodup :=
    hsound.2.1.1.sublist (List.filter_sublist.map Prod.fst)
  cases hpick : picked with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b tail =>
      exfalso
      have ha_mem : a ∈ picked := by rw [hpick]; exact List.mem_cons_self ..
      have hb_mem : b ∈ picked := by rw [hpick]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      have ha_q : a ∈ d.server.queued := (List.mem_filter.mp ha_mem).1
      have ha_p : p a.2 = true := (List.mem_filter.mp ha_mem).2
      have hb_q : b ∈ d.server.queued := (List.mem_filter.mp hb_mem).1
      have hb_p : p b.2 = true := (List.mem_filter.mp hb_mem).2
      have getSlot : ∀ (q : Nat × M), q ∈ d.server.queued → p q.2 = true →
          ∃ s, d.server.slots[q.1]? = some s ∧ s.key = some k := by
        intro q hq hp
        have hi := hsound.2.1.2.1 q.1 q.2 hq
        have hmap : (d.server.slots.map (·.request))[q.1]? = some q.2 := by
          rw [← hsound.2.2, List.getElem?_map, hi]; rfl
        rw [List.getElem?_map] at hmap
        obtain ⟨s, hs, hreq⟩ := Option.map_eq_some_iff.mp hmap
        exact ⟨s, hs, hk s (List.mem_of_getElem? hs) (hreq.symm ▸ hp)⟩
      obtain ⟨s₁, hs₁, hk₁⟩ := getSlot a ha_q ha_p
      obtain ⟨s₂, hs₂, hk₂⟩ := getSlot b hb_q hb_p
      have heq : a.1 = b.1 := hsound.1.eq_idx_of_key hs₁ hs₂ hk₁ hk₂
      rw [hpick] at hnodup_idx
      simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnodup_idx
      exact hnodup_idx.1 (.inl heq)

/-- Under `serverWithRepeats maxDeliveries`, each delivery event occurs at most
`maxDeliveries` times. -/
theorem deliveries_le (maxDeliveries : Nat)
    {steps : List (Rpc.Step (Idempotent.Keyed K M) Answer (Event M))}
    {d : Rpc.State (Events.State (State K M) (Event M))}
    (h : (serverWithRepeats maxDeliveries K M).run steps = some d) (e : Event M) :
    Events.deliveries e steps ≤ maxDeliveries :=
  Events.deliveries_le maxDeliveries (server K M) h e

end Lanes.Outside.Mail
