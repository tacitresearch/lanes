/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Outside.Rpc

/-!
# Publish and subscribe, at most once

A broker as Redis's pub/sub gives one, or PostgreSQL's `NOTIFY`: a publish is a call, answered
or not, and a subscriber is told each message on its channels as an event. The broker stores
nothing, so a message reaches a subscriber at most once, and only one the subscriber was
subscribed for when the broker took it. When the subscriber's connection opens again after it
closed, it says so (`opening`) before it subscribes: a message whose publish was answered before
then was taken before the new subscription, and is never told after it. A publish not yet
answered may still be taken, and told. Once subscribed it says `gap`, its readers' hint to read
again, which changes nothing here. A message may always be lost.

Order holds on a channel between publishes that follow each other: once a message is told, none
on its channel whose publish was answered before it was sent is told after it. Messages are told
apart by their channel and payload; of two alike, the earlier still deliverable is taken.

Proved: a message is told only if a publish sent it (`PubSub.delivered_sent`); an opening leaves
no message deliverable whose publish was answered before it (`PubSub.opening_answered`), and
only a new publish, with a place of its own in the order of sending, makes a message deliverable
again (`PubSub.deliverable_shrinks`, `PubSub.receive_deliverable`). A publish answered with no
subscriber was told to none.
-/

@[expose] public section

namespace Lanes.PubSub

structure Message (C M : Type) where
  channel : C
  payload : M
  deriving DecidableEq, Repr, Hashable

inductive Event (C M : Type) where
  | delivered (m : Message C M)
  /-- The subscriber's connection opened, before it subscribed. -/
  | opening
  /-- The subscriber is subscribed. -/
  | gap
  deriving DecidableEq, Repr, Hashable

structure Sent (C M : Type) where
  /-- Its place in the order of sending, from 0: what tells it apart, whatever call ids repeat. -/
  seq : Nat
  call : Nat
  message : Message C M
  answered : Bool := false
  /-- The sends answered when it was sent: it follows them. -/
  after : List Nat
  deriving DecidableEq, Repr, Hashable

structure State (C M : Type) where
  /-- Newest first. -/
  sent : List (Sent C M) := []
  /-- The sends whose message may still be told. -/
  deliverable : List Nat := []
  delivered : List (Message C M) := []
  deriving DecidableEq, Repr, Hashable

variable {C M : Type} [DecidableEq C] [DecidableEq M]

def State.answeredSends (d : State C M) : List Nat :=
  (d.sent.filter (·.answered)).map (·.seq)

/-- The earliest message still deliverable that is `m`. -/
def State.find (d : State C M) (m : Message C M) : Option (Sent C M) :=
  d.sent.reverse.find? fun s => s.message = m && s.seq ∈ d.deliverable

/-- Told `s`: neither it nor any earlier one it follows on its channel may be told again. -/
def State.tell (d : State C M) (s : Sent C M) : State C M :=
  let behind := (d.sent.filter fun t => t.message.channel = s.message.channel ∧ t.seq ∈ s.after).map
    (·.seq)
  { d with deliverable := d.deliverable.filter fun c => c ≠ s.seq ∧ c ∉ behind
           delivered := s.message :: d.delivered }

def server : Rpc.Server (State C M) (Message C M) Nat (Event C M) where
  init := {}
  receive d call :=
    { d with sent := ⟨d.sent.length, call.id, call.request, false, d.answeredSends⟩ :: d.sent
             deliverable := d.sent.length :: d.deliverable }
  answer d call subscribers :=
    if d.sent.any (·.call = call) then
      some { d with
        sent := d.sent.map fun s => if s.call = call then { s with answered := true } else s
        deliverable := if subscribers = 0 then
            d.deliverable.filter fun c => !(d.sent.any fun s => s.seq = c ∧ s.call = call)
          else d.deliverable }
    else none
  event d e :=
    match e with
    | .delivered m => (d.find m).map d.tell
    | .opening => some { d with deliverable := d.deliverable.filter fun c =>
        !(d.sent.any fun s => s.seq = c ∧ s.answered) }
    | .gap => some d

theorem find_mem {d : State C M} {m : Message C M} {s : Sent C M} (h : d.find m = some s) :
    s ∈ d.sent ∧ s.message = m := by
  simp only [State.find] at h
  have hmem := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨List.mem_reverse.mp hmem, hp.1⟩

/-- A message is told only if a publish sent it, in every run the model allows. -/
theorem delivered_sent {σ : Signature} (port : Rpc.Port σ (Message C M) Nat (Event C M))
    {events : List (Lanes.Event σ)} {d : Rpc.State (State C M)}
    (h : (Rpc.outside port server).after events = some d) :
    ∀ m ∈ d.server.delivered, ∃ s ∈ d.server.sent, s.message = m := by
  refine Rpc.server_invariant port _ (fun _ => True)
    (fun d => ∀ m ∈ d.delivered, ∃ s ∈ d.sent, s.message = m)
    (by simp [server]) ?_ ?_ ?_ (fun _ _ _ _ => trivial) h
  · intro s call hs _ m hm
    obtain ⟨t, ht, htm⟩ := hs m hm
    exact ⟨t, by simp [server, ht], htm⟩
  · intro s call a s' hs hanswer m hm
    simp only [server] at hanswer
    split at hanswer
    · obtain rfl := Option.some.inj hanswer
      obtain ⟨t, ht, htm⟩ := hs m hm
      refine ⟨if t.call = call then { t with answered := true } else t, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨t, ht, rfl⟩
      · split <;> exact htm
    · simp at hanswer
  · intro s e s' hs hevent m hm
    cases e with
    | delivered m' =>
      simp only [server] at hevent
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hevent
      simp only [State.tell, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact ⟨t, (find_mem ht).1, rfl⟩
      · exact hs m hm
    | opening =>
      simp only [server] at hevent
      obtain rfl := Option.some.inj hevent
      exact hs m hm
    | gap =>
      simp only [server] at hevent
      obtain rfl := Option.some.inj hevent
      exact hs m hm

/-- After an opening, no message whose publish was answered before it is deliverable. -/
theorem opening_answered {d d' : State C M} (h : server.event d .opening = some d') {s : Sent C M}
    (hs : s ∈ d.sent) (ha : s.answered = true) : s.seq ∉ d'.deliverable := by
  simp only [server, Option.some.injEq] at h
  subst h
  intro hmem
  have := (List.mem_filter.mp hmem).2
  simp at this
  simp [this s hs rfl] at ha

/-- An answer and an event make no message deliverable that was not. -/
theorem deliverable_shrinks {d d' : State C M}
    (h : (∃ call n, server.answer d call n = some d') ∨ ∃ e, server.event d e = some d') :
    ∀ c ∈ d'.deliverable, c ∈ d.deliverable := by
  intro c hc
  rcases h with ⟨call, n, h⟩ | ⟨e, h⟩
  · simp only [server] at h
    split at h
    · obtain rfl := Option.some.inj h
      split at hc
      · exact (List.mem_filter.mp hc).1
      · exact hc
    · simp at h
  · cases e with
    | delivered m =>
      simp only [server] at h
      obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.mp h
      exact (List.mem_filter.mp hc).1
    | opening =>
      simp only [server, Option.some.injEq] at h
      subst h
      exact (List.mem_filter.mp hc).1
    | gap =>
      simp only [server, Option.some.injEq] at h
      subst h
      exact hc

/-- A publish makes deliverable only its own message, a send no earlier one shares. -/
theorem receive_deliverable (d : State C M) (call : Rpc.Call (Message C M)) :
    (server.receive d call).deliverable = d.sent.length :: d.deliverable := rfl

end Lanes.PubSub
