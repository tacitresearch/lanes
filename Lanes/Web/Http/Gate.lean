/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Basic
public import Lanes.Runtime.LoopPlace
public import Std.Data.TreeSet.Basic

/-!
The HTTP admission gate: tracks pending request ids up to `pending_max`, answers immediately on
back-pressure (`503`) or decode errors, arms and disarms per-request deadlines, and answers `504`
when a deadline passes. `Gate.Pending` is the `O(log n)` ordered-set implementation used on the
per-core server loops; `Lanes/Web/Http/GateSound.lean` proves it matches the list reference.
-/

@[expose] public section

namespace Lanes.Http

open Lanes.Runtime (ReqId)

/-- The gate's bounds: how long a request waits before it is answered `504`, and how many may
wait at once. -/
structure GateConfig where
  requestTimeout_ms : Nat := 30000
  /-- Requests waiting at once. Beyond it a request gets `503`. -/
  pending_max : Nat := 1024

/-- The answer when `GateConfig.pending_max` requests are already waiting, when the server is
overloaded, and to requests in flight when it stops. -/
def busy : Response := .text "the system is busy\n" 503

/-- The answer to a request not answered within `GateConfig.requestTimeout_ms`. A later answer to
it is dropped. -/
def timedOut : Response := .text "the system did not answer in time\n" 504

/-- What the gate does, as data: answer a request, pass a decoded value on, arm or disarm a
request's deadline. -/
inductive Gate.Act (α : Type) where
  | respond (id : ReqId) (response : Response)
  | forward (x : α)
  | arm (id : ReqId)
  | disarm (id : ReqId)
  deriving DecidableEq

/-- The gate's decision on the arrival of `id`, given what decoding made of the request. -/
def Gate.admit {α : Type} (config : GateConfig) (pending : List ReqId)
    (id : ReqId) (decoded : Except Response α) : List ReqId × List (Gate.Act α) :=
  if id ∈ pending then (pending, [])
  else if pending.length ≥ config.pending_max then (pending, [.respond id busy])
  else
    match decoded with
    | .error response => (pending, [.respond id response])
    | .ok x => (id :: pending, [.forward x, .arm id])

/-- The gate's decision on an answer to `answer.1`. -/
def Gate.receive {α : Type} (pending : List ReqId)
    (answer : ReqId × Response) : List ReqId × List (Gate.Act α) :=
  if answer.1 ∈ pending then
    (pending.erase answer.1, [.disarm answer.1, .respond answer.1 answer.2])
  else (pending, [])

/-- The gate's decision when `id`'s deadline passes. -/
def Gate.expire {α : Type} (pending : List ReqId) (id : ReqId) :
    List ReqId × List (Gate.Act α) :=
  if id ∈ pending then (pending.erase id, [.respond id timedOut]) else (pending, [])

/-- The gate's decision when its core stops: it waits on nothing more, and every deadline is
disarmed. Who waited is answered by the core (`Waiting.drain`). -/
def Gate.stop {α : Type} (pending : List ReqId) : List ReqId × List (Gate.Act α) :=
  ([], pending.map Gate.Act.disarm)

/-- `Gate.admit` keeps the waiting list within `pending_max` and free of repeats. -/
theorem Gate.admit_bounded {α : Type} (config : GateConfig)
    {pending : List ReqId} (id : ReqId) (decoded : Except Response α)
    (h : pending.length ≤ config.pending_max ∧ pending.Nodup) :
    (Gate.admit config pending id decoded).1.length ≤ config.pending_max
      ∧ (Gate.admit config pending id decoded).1.Nodup := by
  obtain ⟨hlen, hnodup⟩ := h
  simp only [Gate.admit]
  split
  · exact ⟨hlen, hnodup⟩
  · next hnew =>
    split
    · exact ⟨hlen, hnodup⟩
    · next hroom =>
      cases decoded with
      | error _ => exact ⟨hlen, hnodup⟩
      | ok _ => exact ⟨by simp only [List.length_cons]; omega, List.nodup_cons.mpr ⟨hnew, hnodup⟩⟩

/-- `Gate.receive` keeps the waiting list within `pending_max` and free of repeats. -/
theorem Gate.receive_bounded {α : Type} (config : GateConfig)
    {pending : List ReqId} (answer : ReqId × Response)
    (h : pending.length ≤ config.pending_max ∧ pending.Nodup) :
    (Gate.receive (α := α) pending answer).1.length ≤ config.pending_max
      ∧ (Gate.receive (α := α) pending answer).1.Nodup := by
  obtain ⟨hlen, hnodup⟩ := h
  simp only [Gate.receive]
  split
  · exact ⟨Nat.le_trans (List.length_erase_le ..) hlen, hnodup.erase _⟩
  · exact ⟨hlen, hnodup⟩

/-- `Gate.expire` keeps the waiting list within `pending_max` and free of repeats. -/
theorem Gate.expire_bounded {α : Type} (config : GateConfig)
    {pending : List ReqId} (id : ReqId)
    (h : pending.length ≤ config.pending_max ∧ pending.Nodup) :
    (Gate.expire (α := α) pending id).1.length ≤ config.pending_max
      ∧ (Gate.expire (α := α) pending id).1.Nodup := by
  obtain ⟨hlen, hnodup⟩ := h
  simp only [Gate.expire]
  split
  · exact ⟨Nat.le_trans (List.length_erase_le ..) hlen, hnodup.erase _⟩
  · exact ⟨hlen, hnodup⟩

/-- An arrival is answered in the step that handles it, or is waiting after it. -/
theorem Gate.admit_arrive {α : Type} (config : GateConfig)
    (pending : List ReqId) (id : ReqId) (decoded : Except Response α) :
    id ∈ (Gate.admit config pending id decoded).1 ∨
      ∃ response, Gate.Act.respond id response ∈ (Gate.admit config pending id decoded).2 := by
  simp only [Gate.admit]
  split
  · exact .inl ‹_›
  · split
    · exact .inr ⟨_, List.mem_singleton_self _⟩
    · cases decoded with
      | error _ => exact .inr ⟨_, List.mem_singleton_self _⟩
      | ok _ => exact .inl List.mem_cons_self

/-- An answer to an id the gate is not waiting on leaves it as it was and does nothing. -/
theorem Gate.receive_absent {α : Type} (pending : List ReqId)
    {id : ReqId} (h : id ∉ pending) (response : Response) :
    Gate.receive (α := α) pending (id, response) = (pending, []) := by
  simp [Gate.receive, h]

/-- A request the gate does not forward leaves the waiting list as it was. -/
theorem Gate.admit_refused {α : Type} (config : GateConfig) (pending : List ReqId) (id : ReqId)
    (decoded : Except Response α)
    (h : ∀ x, Gate.Act.forward x ∉ (Gate.admit config pending id decoded).2) :
    (Gate.admit config pending id decoded).1 = pending := by
  cases decoded with
  | error r => simp only [Gate.admit]; split <;> (try split) <;> rfl
  | ok x =>
    simp only [Gate.admit] at h ⊢
    split
    · rfl
    · split
      · rfl
      · exact absurd (by simp_all) (h x)

/-! ## The waiting list as an ordered set -/

abbrev Gate.Pending := Std.TreeSet ReqId

def Gate.Pending.admit {α : Type} (config : GateConfig)
    (pending : Gate.Pending) (id : ReqId) (decoded : Except Response α) :
    Gate.Pending × List (Gate.Act α) :=
  if id ∈ pending then (pending, [])
  else if pending.size ≥ config.pending_max then (pending, [.respond id busy])
  else
    match decoded with
    | .error response => (pending, [.respond id response])
    | .ok x => (pending.insert id, [.forward x, .arm id])

def Gate.Pending.receive {α : Type} (pending : Gate.Pending)
    (answer : ReqId × Response) : Gate.Pending × List (Gate.Act α) :=
  if answer.1 ∈ pending then
    (pending.erase answer.1, [.disarm answer.1, .respond answer.1 answer.2])
  else (pending, [])

def Gate.Pending.expire {α : Type} (pending : Gate.Pending)
    (id : ReqId) : Gate.Pending × List (Gate.Act α) :=
  if id ∈ pending then (pending.erase id, [.respond id timedOut]) else (pending, [])

def Gate.Pending.stop {α : Type} (pending : Gate.Pending) :
    Gate.Pending × List (Gate.Act α) :=
  ({}, pending.toList.map Gate.Act.disarm)

end Lanes.Http
