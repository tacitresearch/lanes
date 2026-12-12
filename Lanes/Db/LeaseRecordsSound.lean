/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.LeaseCheck

/-! An outside that records its answers (`Records`), as `Outside.Idempotent.server` does those that are not refusals. -/

@[expose] public section

namespace Lanes.Db.Lease

open Lanes.Db.Jobs
open Lanes.Check hiding Verdict

section Answers

variable {K Q A R D OE : Type}

/-- Call `id` was sent under key `k`: its route is to a slot under `k`. -/
def Routed (d : Outside.Idempotent.State K Q A D) (id : Nat) (k : K) : Prop :=
  ∃ r slot, d.routes.find? (·.call == id) = some r ∧ d.slots[r.slot]? = some slot ∧ slot.key = some k

/-- The effect under key `k` has been answered. -/
def Answered (d : Outside.Idempotent.State K Q A D) (k : K) : Prop :=
  ∃ slot ∈ d.slots, slot.key = some k ∧ slot.result.isSome = true

/-- Every route is of a call sent before call `n`. -/
def Below (d : Outside.Idempotent.State K Q A D) (n : Nat) : Prop := ∀ r ∈ d.routes, r.call < n

/-- A server that records the answers `ok` picks, as `Outside.Idempotent.server` does those that are
not refusals: once a call under a key is answered so, the key's effect is answered, for good. -/
structure Records (srv : Model.Rpc.Server (Outside.Idempotent.State K Q A D) (Outside.Idempotent.Keyed K Q) R OE)
    (ok : R → Bool) : Prop where
  init : srv.init.routes = []
  receive : ∀ {d n deadline_ms k request}, Below d n →
    Below (srv.receive d ⟨n, deadline_ms, ⟨some k, request⟩⟩) (n + 1) ∧
    Routed (srv.receive d ⟨n, deadline_ms, ⟨some k, request⟩⟩) n k ∧
    (∀ id k', Routed d id k' → Routed (srv.receive d ⟨n, deadline_ms, ⟨some k, request⟩⟩) id k') ∧
    ∀ k', Answered d k' → Answered (srv.receive d ⟨n, deadline_ms, ⟨some k, request⟩⟩) k'
  answer : ∀ {d id a d'}, srv.answer d id a = some d' →
    (∀ n, Below d n → Below d' n) ∧ (∀ id' k, Routed d id' k → Routed d' id' k) ∧
    (∀ k, Answered d k → Answered d' k) ∧ ∀ k, Routed d id k → ok a = true → Answered d' k
  event : ∀ {d e d'}, srv.event d e = some d' →
    (∀ n, Below d n → Below d' n) ∧ (∀ id k, Routed d id k → Routed d' id k) ∧
    ∀ k, Answered d k → Answered d' k

theorem Routed.below {d : Outside.Idempotent.State K Q A D} {id n : Nat} {k : K} (h : Routed d id k)
    (hbelow : Below d n) : id < n := by
  obtain ⟨r, -, hfind, -⟩ := h
  have := hbelow r (List.mem_of_find?_eq_some hfind)
  have hcall := List.find?_some hfind
  simp only [beq_iff_eq] at hcall
  omega

/-- The slot a call is routed to is under the key the call was sent under. -/
theorem Routed.key {d : Outside.Idempotent.State K Q A D} {id : Nat} {k : K} {r : Outside.Idempotent.CallSlot}
    {slot : Outside.Idempotent.Slot K Q A} (hroute : d.routes.find? (·.call == id) = some r)
    (hslot : d.slots[r.slot]? = some slot) (h : Routed d id k) : slot.key = some k := by
  obtain ⟨r', slot', hroute', hslot', hkey'⟩ := h
  rw [hroute, Option.some.injEq] at hroute'
  subst hroute'
  rw [hslot, Option.some.injEq] at hslot'
  exact hslot' ▸ hkey'

/-- A route added for call `n` leaves the routes of earlier calls, over slots that grew. -/
theorem Routed.cons {d d' : Outside.Idempotent.State K Q A D} {id n : Nat} {k : K} {route : Outside.Idempotent.CallSlot}
    (h : Routed d id k) (hbelow : Below d n) (hcall : route.call = n)
    (hroutes : d'.routes = route :: d.routes)
    (hslots : ∀ (i : Nat) slot, d.slots[i]? = some slot → d'.slots[i]? = some slot) : Routed d' id k := by
  have hlt := h.below hbelow
  obtain ⟨r, slot, hfind, hslot, hkey⟩ := h
  refine ⟨r, slot, ?_, hslots _ _ hslot, hkey⟩
  rw [hroutes, List.find?_cons_of_neg (by simp [hcall]; omega)]
  exact hfind

variable [DecidableEq K] [DecidableEq Q] [DecidableEq A]

theorem records_receive (inner : Model.Rpc.Server D Q A OE) (refusal : A → Bool)
    {d : Outside.Idempotent.State K Q A D} {n deadline_ms : Nat} {k : K} {request : Q} (hbelow : Below d n) :
    Below ((Outside.Idempotent.server inner refusal).receive d ⟨n, deadline_ms, ⟨some k, request⟩⟩) (n + 1) ∧
    Routed ((Outside.Idempotent.server inner refusal).receive d ⟨n, deadline_ms, ⟨some k, request⟩⟩) n k ∧
    (∀ id k', Routed d id k' →
      Routed ((Outside.Idempotent.server inner refusal).receive d ⟨n, deadline_ms, ⟨some k, request⟩⟩) id k') ∧
    ∀ k', Answered d k' →
      Answered ((Outside.Idempotent.server inner refusal).receive d ⟨n, deadline_ms, ⟨some k, request⟩⟩) k' := by
  have hnext : ∀ (route : Outside.Idempotent.CallSlot) (routes : List Outside.Idempotent.CallSlot), route.call = n →
      ∀ r ∈ route :: d.routes, r.call < n + 1 := by
    intro route _ hcall r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · omega
    · have := hbelow r hr; omega
  simp only [Outside.Idempotent.server]
  split
  · next slotAt hholder =>
    simp only [Outside.Idempotent.holder, Option.bind_some] at hholder
    obtain ⟨hlt, hkey, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hholder
    refine ⟨hnext _ d.routes rfl, ⟨_, d.slots[slotAt], List.find?_cons_of_pos (by simp), ?_, ?_⟩,
      fun id k' h => Routed.cons h hbelow rfl rfl fun _ _ hs => hs, fun _ h => h⟩
    · exact List.getElem?_eq_getElem hlt
    · simpa using (Bool.and_eq_true _ _ |>.mp hkey).1
  · refine ⟨hnext _ d.routes rfl,
      ⟨_, ⟨some k, request, none, true⟩, List.find?_cons_of_pos (by simp), by simp, rfl⟩,
      fun id k' h => Routed.cons h hbelow rfl rfl fun i slot hs => ?_, fun k' ⟨slot, hmem, h⟩ =>
        ⟨slot, List.mem_append_left _ hmem, h⟩⟩
    exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hs).1).trans hs

omit [DecidableEq K] [DecidableEq Q] [DecidableEq A] in
/-- A slot's first answer, recorded: the routes lead where they led, and what was answered is. -/
theorem records_set {d d' : Outside.Idempotent.State K Q A D} {i : Nat} {slot : Outside.Idempotent.Slot K Q A} {a : A}
    (hslot : d.slots[i]? = some slot) (hnone : slot.result = none) (hroutes : d'.routes = d.routes)
    (hslots : d'.slots = d.slots.set i { slot with result := some a }) :
    (∀ id k, Routed d id k → Routed d' id k) ∧ (∀ k, Answered d k → Answered d' k) ∧
      ∀ k, slot.key = some k → Answered d' k := by
  have hlt : i < d.slots.length := (List.getElem?_eq_some_iff.mp hslot).1
  refine ⟨?_, ?_, fun k hkey => ⟨{ slot with result := some a },
    hslots ▸ List.mem_of_getElem? (List.getElem?_set_self hlt), hkey, rfl⟩⟩
  · rintro id k ⟨r, slot', hroute, hslot', hkey'⟩
    rw [← hroutes] at hroute
    by_cases hsame : i = r.slot
    · refine ⟨r, { slot with result := some a }, hroute, ?_, ?_⟩
      · rw [hslots, ← hsame]; exact List.getElem?_set_self hlt
      · rw [← hsame, hslot, Option.some.injEq] at hslot'
        exact hslot' ▸ hkey'
    · refine ⟨r, slot', hroute, ?_, hkey'⟩
      rw [hslots, List.getElem?_set_ne hsame]; exact hslot'
  · rintro k ⟨slot', hmem, hkey', hresult⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hmem
    have hne : i ≠ j := by
      rintro rfl
      rw [hslot, Option.some.injEq] at hj
      subst hj
      simp [hnone] at hresult
    exact ⟨slot', hslots ▸ List.mem_of_getElem? (i := j) (by
      rw [List.getElem?_set_ne hne]; exact hj), hkey', hresult⟩

theorem records_answer (inner : Model.Rpc.Server D Q A OE) (refusal : A → Bool) (ok : A → Bool)
    (hok : ∀ a, refusal a = true → ok a = false) {d d' : Outside.Idempotent.State K Q A D} {id : Nat} {a : A}
    (hanswer : (Outside.Idempotent.server inner refusal).answer d id a = some d') :
    (∀ n, Below d n → Below d' n) ∧ (∀ id' k, Routed d id' k → Routed d' id' k) ∧
    (∀ k, Answered d k → Answered d' k) ∧ ∀ k, Routed d id k → ok a = true → Answered d' k := by
  simp only [Outside.Idempotent.server] at hanswer
  split at hanswer
  · simp at hanswer
  · next r hroute =>
    split at hanswer
    · next hrefused =>
      obtain rfl := Option.some.inj hanswer
      refine ⟨fun _ h => h, fun _ _ h => h, fun _ h => h, fun _ _ hpicked => ?_⟩
      simp only [Bool.and_eq_true] at hrefused
      rw [hok a hrefused.2] at hpicked
      cases hpicked
    · split at hanswer
      · simp at hanswer
      · split at hanswer
        · simp at hanswer
        · next slot hslot =>
          have hmine : ∀ k, Routed d id k → slot.key = some k := fun _ => Routed.key hroute hslot
          split at hanswer
          · next first hfirst =>
            split at hanswer
            · obtain rfl := Option.some.inj hanswer
              exact ⟨fun _ h => h, fun _ _ h => h, fun _ h => h, fun k hrouted _ =>
                ⟨slot, List.mem_of_getElem? hslot, hmine k hrouted, by simp [hfirst]⟩⟩
            · simp at hanswer
          · next hnone =>
            obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.mp hanswer
            obtain ⟨hrouted, hanswered, hnew⟩ := records_set
              (d' := { d with slots := d.slots.set r.slot { slot with result := some a }, inner := s })
              hslot hnone rfl rfl
            exact ⟨fun _ h => h, hrouted, hanswered, fun k hk _ => hnew k (hmine k hk)⟩

/-- **`Outside.Idempotent.server` records the answers that are not refusals.** -/
theorem records (inner : Model.Rpc.Server D Q A OE) (refusal : A → Bool) (ok : A → Bool)
    (hok : ∀ a, refusal a = true → ok a = false) :
    Records (K := K) (Outside.Idempotent.server inner refusal) ok where
  init := rfl
  receive hbelow := records_receive inner refusal hbelow
  answer hanswer := records_answer inner refusal ok hok hanswer
  event hevent := by
    obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.mp hevent
    exact ⟨fun _ h => h, fun _ _ h => h, fun _ h => h⟩

omit [DecidableEq K] [DecidableEq Q] [DecidableEq A] in
/-- A server read through an adapter records the replies that read as answers it records. -/
theorem Records.read {T : Type}
    {srv : Model.Rpc.Server (Outside.Idempotent.State K Q A D) (Outside.Idempotent.Keyed K Q) A OE} {ok : A → Bool}
    (h : Records srv ok) (read : T → Rpc.Reply A) (picked : T → Bool)
    (hpicked : ∀ t, picked t = true → ∃ a, read t = .answer a ∧ ok a = true) :
    Records (srv.read read) picked where
  init := h.init
  receive := h.receive
  answer := by
    intro d id t d' hanswer
    simp only [Lanes.Model.Rpc.Server.read] at hanswer
    split at hanswer
    · next a hread =>
      obtain ⟨hbelow, hrouted, hanswered, hnew⟩ := h.answer hanswer
      refine ⟨hbelow, hrouted, hanswered, fun k hk ht => hnew k hk ?_⟩
      obtain ⟨a', hread', hok⟩ := hpicked t ht
      rw [hread, Rpc.Reply.answer.injEq] at hread'
      exact hread' ▸ hok
    · next hread =>
      obtain rfl := Option.some.inj hanswer
      refine ⟨fun _ hb => hb, fun _ _ hr => hr, fun _ ha => ha, fun _ _ ht => ?_⟩
      obtain ⟨a', hread', -⟩ := hpicked t ht
      rw [hread] at hread'
      cases hread'
  event := h.event

end Answers

end Lanes.Db.Lease
