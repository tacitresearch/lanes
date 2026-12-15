/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Outside.Idempotent
public import Lanes.Outside.Events

/-!
# An email provider (`Outside.Mail`)

A mail delivery service behind idempotency keys (`Idempotent.Keyed K M`):
- The application submits a message `M` under an optional idempotency key `K`.
- Transient `.retryable` answers (429/5xx) are **nonterminal**: the slot stays `.pending`, so
  subsequent retries under the same key can succeed with `.accepted` (or fail with `.rejected`).
- Terminal answers `.accepted` (2xx) and `.rejected` (4xx) finalize the slot:
  - `.accepted` queues `(slot, msg)` for asynchronous delivery (0, 1, or more times; delayed,
    repeated, or lost) and replays `.accepted` on future retries.
  - `.rejected` never queues or delivers the message and replays `.rejected` on future retries.
- An asynchronous delivery event (`Event.deliver slot msg`) is permitted for `.accepted` slots,
  or for `.pending` slots (modeling a silent acceptance whose HTTP reply was lost as `unknown`),
  which atomically commits the slot to `.accepted` so it can never later answer `.rejected`.

Proved:
- `sound_run` (`Sound`): distinct idempotency keys, `Nodup` queued slots, every queued and
  delivered message belongs to an `.accepted` slot sent by the application.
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

/-- An effect slot created by the first call under an idempotency key (or by a keyless call). -/
structure Slot (K M : Type) where
  key : Option K
  request : M
  status : SlotStatus
  deriving DecidableEq, Repr, Hashable

/-- Routing record mapping an RPC call id to its idempotency slot. -/
structure Route where
  call : Nat
  slot : Nat
  same : Bool
  deriving DecidableEq, Repr, Hashable

/-- Provider state: idempotency slots, call routes, messages queued for delivery, and
messages delivered to recipients. -/
structure State (K M : Type) where
  slots : List (Slot K M)
  routes : List Route
  queued : List (Nat × M)
  delivered : List (Nat × M)
  deriving DecidableEq, Repr, Hashable

variable {K M : Type} [DecidableEq K] [DecidableEq M]

/-- The existing slot holding idempotency key `key`, if any. -/
def holder (d : State K M) (key : Option K) : Option Nat :=
  key.bind fun k => d.slots.findIdx? fun slot => slot.key == some k

/-- The idempotent mail provider `Rpc.Server`.
- Retries under an existing key route to the existing slot without creating a second slot.
- `.retryable` is nonterminal (keeps `.pending` slots `.pending` so retries can later succeed).
- `.accepted` finalizes a `.pending` slot to `.accepted` and adds `(slot, msg)` to `queued`.
- `.rejected` finalizes a `.pending` slot to `.rejected` and never adds it to `queued`.
- `Event.deliver slot msg` requires `d.slots[slot]? = some s` with `s.request = msg`:
  - if `s.status = .accepted`, records `(slot, msg)` in `delivered`;
  - if `s.status = .pending` (silent acceptance whose reply was lost), commits the slot to
    `.accepted`, adds `(slot, msg)` to `queued`, and records `(slot, msg)` in `delivered`;
  - if `s.status = .rejected`, is disallowed (`none`). -/
def server (K M : Type) [DecidableEq K] [DecidableEq M] :
    Rpc.Server (State K M) (Idempotent.Keyed K M) Answer (Event M) where
  init := ⟨[], [], [], []⟩
  receive d call :=
    match holder d call.request.key with
    | some n =>
      { d with routes := ⟨call.id, n,
          decide ((d.slots[n]?).map (·.request) = some call.request.request)⟩ :: d.routes }
    | none =>
      { d with
        slots := d.slots ++ [⟨call.request.key, call.request.request, .pending⟩]
        routes := ⟨call.id, d.slots.length, true⟩ :: d.routes }
  answer d call a :=
    match d.routes.find? (·.call == call) with
    | none => none
    | some r =>
      if !r.same then
        match a with
        | .rejected | .retryable => some d
        | .accepted => none
      else
        match d.slots[r.slot]? with
        | none => none
        | some slot =>
          match slot.status, a with
          | .pending, .retryable => some d
          | .pending, .accepted =>
            some { d with
              slots := d.slots.set r.slot { slot with status := .accepted }
              queued := (r.slot, slot.request) :: d.queued }
          | .pending, .rejected =>
            some { d with slots := d.slots.set r.slot { slot with status := .rejected } }
          | .accepted, .accepted => some d
          | .accepted, .retryable => some d
          | .accepted, .rejected => none
          | .rejected, .rejected => some d
          | .rejected, .retryable => some d
          | .rejected, .accepted => none
  event d
    | .deliver slot msg =>
      match d.slots[slot]? with
      | none => none
      | some s =>
        if s.request = msg then
          match s.status with
          | .accepted =>
            some { d with delivered := (slot, msg) :: d.delivered }
          | .pending =>
            some { d with
              slots := d.slots.set slot { s with status := .accepted }
              queued := (slot, msg) :: d.queued
              delivered := (slot, msg) :: d.delivered }
          | .rejected => none
        else none

/-- The mail provider with repeated deliveries bounded by `maxDeliveries` (modeling delayed,
repeated, and lost deliveries for finite model checking). -/
def serverWithRepeats (maxDeliveries : Nat) (K M : Type) [DecidableEq K] [DecidableEq M] :
    Rpc.Server (Events.State (State K M) (Event M)) (Idempotent.Keyed K M) Answer (Event M) :=
  Events.bounded maxDeliveries (server K M)

/-- Soundness invariant of `Outside.Mail.State`:
1. Idempotency keys across `d.slots` are distinct (`Nodup`).
2. Slot indices in `d.queued` are distinct (`Nodup`).
3. Every `(slot, msg) ∈ d.queued` points to an `.accepted` slot in `d.slots` with `request = msg`.
4. Every `(slot, msg) ∈ d.delivered` points to an `.accepted` slot in `d.slots` with `request = msg`. -/
def Sound (d : State K M) : Prop :=
  (d.slots.filterMap (·.key)).Nodup ∧
  (d.queued.map (·.1)).Nodup ∧
  (∀ slot msg, (slot, msg) ∈ d.queued →
    ∃ s, d.slots[slot]? = some s ∧ s.request = msg ∧ s.status = .accepted) ∧
  (∀ slot msg, (slot, msg) ∈ d.delivered →
    ∃ s, d.slots[slot]? = some s ∧ s.request = msg ∧ s.status = .accepted)

theorem sound_init : Sound (K := K) (M := M) (server K M).init := by
  simp [Sound, server]

omit [DecidableEq K] [DecidableEq M] in
private theorem filterMap_key_set {slots : List (Slot K M)} {n : Nat} {s : Slot K M}
    {st : SlotStatus} (hn : slots[n]? = some s) :
    (slots.set n { s with status := st }).filterMap (·.key) = slots.filterMap (·.key) := by
  induction slots generalizing n with
  | nil => simp at hn
  | cons hd tl ih =>
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
      subst hn
      simp [List.set, List.filterMap_cons]
    | succ n =>
      simp only [List.getElem?_cons_succ] at hn
      simp only [List.set, List.filterMap_cons]
      cases hd.key <;> simp [ih hn]

omit [DecidableEq K] [DecidableEq M] in
private theorem slot_not_in_queued_of_pending {d : State K M} (h : Sound d) {n : Nat}
    {s : Slot K M} (hn : d.slots[n]? = some s) (hp : s.status = .pending) :
    n ∉ d.queued.map (·.1) := by
  intro hmem
  obtain ⟨⟨sl, msg⟩, hq, hsl⟩ := List.mem_map.mp hmem
  simp only at hsl
  subst hsl
  obtain ⟨s', hs', _, hacc⟩ := h.2.2.1 sl msg hq
  have heq : s = s' := Option.some.inj (hn.symm.trans hs')
  subst heq
  rw [hp] at hacc
  cases hacc

omit [DecidableEq K] [DecidableEq M] in
private theorem slot_ne_of_delivered_pending {d : State K M} (h : Sound d) {n sl : Nat}
    {s : Slot K M} {msg : M} (hn : d.slots[n]? = some s) (hp : s.status = .pending)
    (hd : (sl, msg) ∈ d.delivered) : sl ≠ n := by
  intro heq; subst heq
  obtain ⟨s', hs', _, hacc⟩ := h.2.2.2 sl msg hd
  have hss : s = s' := Option.some.inj (hn.symm.trans hs')
  subst hss
  rw [hp] at hacc
  cases hacc

theorem sound_receive {d : State K M} {call : Rpc.Call (Idempotent.Keyed K M)}
    (h : Sound d) : Sound ((server K M).receive d call) := by
  simp only [server]
  split
  · exact h
  · next hholder =>
    refine ⟨?_, h.2.1, ?_, ?_⟩
    · simp only [List.filterMap_append]
      refine List.nodup_append.mpr ⟨h.1, ?_, ?_⟩
      · cases call.request.key <;> simp
      · intro k hk k' hk'
        cases hkey : call.request.key with
        | none => simp [hkey] at hk'
        | some k₀ =>
          simp only [hkey, List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at hk'
          subst hk'
          simp only [holder, hkey, Option.bind_some, List.findIdx?_eq_none_iff] at hholder
          intro hkk
          subst hkk
          obtain ⟨slot, hslot, hsk⟩ := List.mem_filterMap.mp hk
          have := hholder slot hslot
          simp_all
    · intro slot msg hq
      obtain ⟨s, hs, hreq, hacc⟩ := h.2.2.1 slot msg hq
      have hlt : slot < d.slots.length := (List.getElem?_eq_some_iff.mp hs).1
      refine ⟨s, ?_, hreq, hacc⟩
      rw [List.getElem?_append_left hlt]
      exact hs
    · intro slot msg hd
      obtain ⟨s, hs, hreq, hacc⟩ := h.2.2.2 slot msg hd
      have hlt : slot < d.slots.length := (List.getElem?_eq_some_iff.mp hs).1
      refine ⟨s, ?_, hreq, hacc⟩
      rw [List.getElem?_append_left hlt]
      exact hs

theorem sound_answer {d d' : State K M} {call : Nat} {a : Answer}
    (h : Sound d) (ha : (server K M).answer d call a = some d') : Sound d' := by
  simp only [server] at ha
  split at ha
  · simp at ha
  · next r _ =>
    split at ha
    · cases a <;> simp at ha <;> (subst ha; exact h)
    · split at ha
      · simp at ha
      · next slot hslot =>
        cases hst : slot.status <;> cases a <;> simp [hst] at ha
        · subst ha
          have hnotmem := slot_not_in_queued_of_pending h hslot hst
          have hlt : r.slot < d.slots.length := (List.getElem?_eq_some_iff.mp hslot).1
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [filterMap_key_set hslot]; exact h.1
          · exact List.nodup_cons.mpr ⟨hnotmem, h.2.1⟩
          · intro sl msg hq
            simp only [List.mem_cons, Prod.mk.injEq] at hq
            rcases hq with ⟨rfl, rfl⟩ | hq
            · exact ⟨{ slot with status := .accepted }, by simp [hlt], rfl, rfl⟩
            · obtain ⟨s, hs, hreq, hacc⟩ := h.2.2.1 sl msg hq
              have hne : sl ≠ r.slot := by
                intro heq; subst heq
                exact hnotmem (List.mem_map.mpr ⟨(r.slot, msg), hq, rfl⟩)
              exact ⟨s, by rw [List.getElem?_set_ne (Ne.symm hne)]; exact hs, hreq, hacc⟩
          · intro sl msg hd
            obtain ⟨s, hs, hreq, hacc⟩ := h.2.2.2 sl msg hd
            have hne := slot_ne_of_delivered_pending h hslot hst hd
            exact ⟨s, by rw [List.getElem?_set_ne (Ne.symm hne)]; exact hs, hreq, hacc⟩
        · subst ha; exact h
        · subst ha
          have hnotmem := slot_not_in_queued_of_pending h hslot hst
          refine ⟨?_, h.2.1, ?_, ?_⟩
          · rw [filterMap_key_set hslot]; exact h.1
          · intro sl msg hq
            obtain ⟨s, hs, hreq, hacc⟩ := h.2.2.1 sl msg hq
            have hne : sl ≠ r.slot := by
              intro heq; subst heq
              exact hnotmem (List.mem_map.mpr ⟨(r.slot, msg), hq, rfl⟩)
            exact ⟨s, by rw [List.getElem?_set_ne (Ne.symm hne)]; exact hs, hreq, hacc⟩
          · intro sl msg hd
            obtain ⟨s, hs, hreq, hacc⟩ := h.2.2.2 sl msg hd
            have hne := slot_ne_of_delivered_pending h hslot hst hd
            exact ⟨s, by rw [List.getElem?_set_ne (Ne.symm hne)]; exact hs, hreq, hacc⟩
        · subst ha; exact h
        · subst ha; exact h
        · subst ha; exact h
        · subst ha; exact h

theorem sound_event {d d' : State K M} {e : Event M}
    (h : Sound d) (he : (server K M).event d e = some d') : Sound d' := by
  cases e with
  | deliver slot msg =>
    simp only [server] at he
    split at he
    · simp at he
    · next s hs =>
      split at he
      · next hreq =>
        cases hst : s.status <;> simp [hst] at he
        · subst he
          have hnotmem := slot_not_in_queued_of_pending h hs hst
          have hlt : slot < d.slots.length := (List.getElem?_eq_some_iff.mp hs).1
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [filterMap_key_set hs]; exact h.1
          · exact List.nodup_cons.mpr ⟨hnotmem, h.2.1⟩
          · intro sl m hq
            simp only [List.mem_cons, Prod.mk.injEq] at hq
            rcases hq with ⟨rfl, rfl⟩ | hq
            · exact ⟨{ s with status := .accepted }, by simp [hlt], hreq, rfl⟩
            · obtain ⟨s', hs', hreq', hacc'⟩ := h.2.2.1 sl m hq
              have hne : sl ≠ slot := by
                intro heq; subst heq
                exact hnotmem (List.mem_map.mpr ⟨(sl, m), hq, rfl⟩)
              exact ⟨s', by rw [List.getElem?_set_ne (Ne.symm hne)]; exact hs', hreq', hacc'⟩
          · intro sl m hd
            simp only [List.mem_cons, Prod.mk.injEq] at hd
            rcases hd with ⟨rfl, rfl⟩ | hd
            · exact ⟨{ s with status := .accepted }, by simp [hlt], hreq, rfl⟩
            · obtain ⟨s', hs', hreq', hacc'⟩ := h.2.2.2 sl m hd
              have hne := slot_ne_of_delivered_pending h hs hst hd
              exact ⟨s', by rw [List.getElem?_set_ne (Ne.symm hne)]; exact hs', hreq', hacc'⟩
        · subst he
          refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
          intro sl m hd
          simp only [List.mem_cons, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl⟩ | hd
          · exact ⟨s, hs, hreq, hst⟩
          · exact h.2.2.2 sl m hd
      · simp at he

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
  obtain ⟨s, hs, hreq, _⟩ := (sound_run h).2.2.2 slot msg hd
  exact List.mem_map.mpr ⟨s, List.mem_of_getElem? hs, hreq⟩

/-- Permanent rejection and delivery are mutually exclusive: a `.rejected` slot is never
in `d.server.delivered` (and never in `d.server.queued`). -/
theorem rejected_disjoint_delivered {steps : List (Rpc.Step (Idempotent.Keyed K M) Answer (Event M))}
    {d : Rpc.State (State K M)}
    (h : (server K M).run steps = some d) {slot : Nat} {s : Slot K M}
    (hs : d.server.slots[slot]? = some s) (hrej : s.status = .rejected) (msg : M) :
    (slot, msg) ∉ d.server.delivered ∧ (slot, msg) ∉ d.server.queued := by
  have hsound := sound_run h
  refine ⟨fun hd => ?_, fun hq => ?_⟩
  · obtain ⟨s', hs', _, hacc⟩ := hsound.2.2.2 slot msg hd
    have hss : s = s' := Option.some.inj (hs.symm.trans hs')
    subst hss
    rw [hrej] at hacc
    cases hacc
  · obtain ⟨s', hs', _, hacc⟩ := hsound.2.2.1 slot msg hq
    have hss : s = s' := Option.some.inj (hs.symm.trans hs')
    subst hss
    rw [hrej] at hacc
    cases hacc

omit [DecidableEq K] [DecidableEq M] in
private theorem nodup_filterMap_key_eq_idx {slots : List (Slot K M)}
    (hnodup : (slots.filterMap (·.key)).Nodup) {i j : Nat} {s₁ s₂ : Slot K M} {k : K}
    (hi : slots[i]? = some s₁) (hj : slots[j]? = some s₂)
    (hk₁ : s₁.key = some k) (hk₂ : s₂.key = some k) : i = j := by
  induction slots generalizing i j with
  | nil => simp at hi
  | cons hd tl ih =>
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        simp only [List.getElem?_cons_succ] at hj
        subst hi
        simp only [List.filterMap_cons, hk₁, List.nodup_cons] at hnodup
        exfalso
        exact hnodup.1 (List.mem_filterMap.mpr ⟨s₂, List.mem_of_getElem? hj, hk₂⟩)
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_succ] at hi
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        simp only [List.filterMap_cons, hk₂, List.nodup_cons] at hnodup
        exfalso
        exact hnodup.1 (List.mem_filterMap.mpr ⟨s₁, List.mem_of_getElem? hi, hk₁⟩)
      | succ j =>
        simp only [List.getElem?_cons_succ] at hi hj
        have hnodup' : (tl.filterMap (·.key)).Nodup := by
          simp only [List.filterMap_cons] at hnodup
          cases hdk : hd.key with
          | none => simpa [hdk] using hnodup
          | some _ => exact (List.nodup_cons.mp (by simpa [hdk] using hnodup)).2
        exact congrArg Nat.succ (ih hnodup' hi hj)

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
  have hnodup_idx : (picked.map (·.1)).Nodup := by
    have hsub : List.Sublist picked d.server.queued := List.filter_sublist
    exact hsound.2.1.sublist (hsub.map (·.1))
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
      obtain ⟨s₁, hs₁, hreq₁, _⟩ := hsound.2.2.1 a.1 a.2 ha_q
      obtain ⟨s₂, hs₂, hreq₂, _⟩ := hsound.2.2.1 b.1 b.2 hb_q
      have hk₁ : s₁.key = some k := hk s₁ (List.mem_of_getElem? hs₁) (hreq₁.symm ▸ ha_p)
      have hk₂ : s₂.key = some k := hk s₂ (List.mem_of_getElem? hs₂) (hreq₂.symm ▸ hb_p)
      have heq : a.1 = b.1 := nodup_filterMap_key_eq_idx hsound.1 hs₁ hs₂ hk₁ hk₂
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
