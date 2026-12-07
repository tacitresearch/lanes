/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Basic
public import Std.Data.TreeSet.Basic

/-!
The HTTP admission gate: tracks pending request ids up to `maxPending`, answers immediately on
back-pressure (`503`) or decode errors, arms and disarms per-request deadlines, and answers `504`
when a deadline passes. `Gate.Pending` is the `O(log n)` ordered-set implementation used on the
per-core server loops; `Lanes/Web/Http/GateSound.lean` proves it matches the list reference.
-/

@[expose] public section

namespace Lanes.Http

/-- The server's number for a request. -/
abbrev ReqId := Nat

/-- The gate's bounds: how long a request waits before it is answered `504`, and how many may
wait at once. -/
structure GateConfig where
  requestTimeout_ms : Nat := 30000
  /-- Requests waiting at once. Beyond it a request gets `503`. -/
  maxPending : Nat := 1024

/-- The answer when `GateConfig.maxPending` requests are already waiting, when the server is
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

/-- The four things a gate does, parameterized by the effect type `E`. -/
structure Gate.Effects (α E : Type) where
  respond : ReqId → Response → E
  forward : α → E
  arm : ReqId → E
  disarm : ReqId → E

def Gate.acts {α : Type} : Gate.Effects α (Gate.Act α) := ⟨.respond, .forward, .arm, .disarm⟩

/-- The gate's decision on the arrival of `id`, given what decoding made of the request. -/
def Gate.admit {α E : Type} (config : GateConfig) (does : Gate.Effects α E) (pending : List ReqId)
    (id : ReqId) (decoded : Except Response α) : List ReqId × List E :=
  if id ∈ pending then (pending, [])
  else if pending.length ≥ config.maxPending then (pending, [does.respond id busy])
  else
    match decoded with
    | .error response => (pending, [does.respond id response])
    | .ok x => (id :: pending, [does.forward x, does.arm id])

/-- The gate's decision on an answer to `answer.1`. -/
def Gate.receive {α E : Type} (does : Gate.Effects α E) (pending : List ReqId)
    (answer : ReqId × Response) : List ReqId × List E :=
  if answer.1 ∈ pending then
    (pending.erase answer.1, [does.disarm answer.1, does.respond answer.1 answer.2])
  else (pending, [])

/-- The gate's decision when `id`'s deadline passes. -/
def Gate.expire {α E : Type} (does : Gate.Effects α E) (pending : List ReqId) (id : ReqId) :
    List ReqId × List E :=
  if id ∈ pending then (pending.erase id, [does.respond id timedOut]) else (pending, [])

/-- The gate's decision when its core stops: it waits on nothing more, and every deadline is
disarmed. Who waited is answered by the core (`Waiting.drain`). -/
def Gate.stop {α E : Type} (does : Gate.Effects α E) (pending : List ReqId) : List ReqId × List E :=
  ([], pending.map does.disarm)

/-- `Gate.admit` keeps the waiting list within `maxPending` and free of repeats. -/
theorem Gate.admit_bounded {α E : Type} (config : GateConfig) (does : Gate.Effects α E)
    {pending : List ReqId} (id : ReqId) (decoded : Except Response α)
    (h : pending.length ≤ config.maxPending ∧ pending.Nodup) :
    (Gate.admit config does pending id decoded).1.length ≤ config.maxPending
      ∧ (Gate.admit config does pending id decoded).1.Nodup := by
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

/-- `Gate.receive` keeps the waiting list within `maxPending` and free of repeats. -/
theorem Gate.receive_bounded {α E : Type} (config : GateConfig) (does : Gate.Effects α E)
    {pending : List ReqId} (answer : ReqId × Response)
    (h : pending.length ≤ config.maxPending ∧ pending.Nodup) :
    (Gate.receive does pending answer).1.length ≤ config.maxPending
      ∧ (Gate.receive does pending answer).1.Nodup := by
  obtain ⟨hlen, hnodup⟩ := h
  simp only [Gate.receive]
  split
  · exact ⟨Nat.le_trans (List.length_erase_le ..) hlen, hnodup.erase _⟩
  · exact ⟨hlen, hnodup⟩

/-- `Gate.expire` keeps the waiting list within `maxPending` and free of repeats. -/
theorem Gate.expire_bounded {α E : Type} (config : GateConfig) (does : Gate.Effects α E)
    {pending : List ReqId} (id : ReqId)
    (h : pending.length ≤ config.maxPending ∧ pending.Nodup) :
    (Gate.expire does pending id).1.length ≤ config.maxPending
      ∧ (Gate.expire does pending id).1.Nodup := by
  obtain ⟨hlen, hnodup⟩ := h
  simp only [Gate.expire]
  split
  · exact ⟨Nat.le_trans (List.length_erase_le ..) hlen, hnodup.erase _⟩
  · exact ⟨hlen, hnodup⟩

/-- An arrival is answered in the step that handles it, or is waiting after it. -/
theorem Gate.admit_arrive {α E : Type} (config : GateConfig) (does : Gate.Effects α E)
    (pending : List ReqId) (id : ReqId) (decoded : Except Response α) :
    id ∈ (Gate.admit config does pending id decoded).1 ∨
      ∃ response, does.respond id response ∈ (Gate.admit config does pending id decoded).2 := by
  simp only [Gate.admit]
  split
  · exact .inl ‹_›
  · split
    · exact .inr ⟨_, List.mem_singleton_self _⟩
    · cases decoded with
      | error _ => exact .inr ⟨_, List.mem_singleton_self _⟩
      | ok _ => exact .inl List.mem_cons_self

/-- An answer to an id the gate is not waiting on leaves it as it was and does nothing. -/
theorem Gate.receive_absent {α E : Type} (does : Gate.Effects α E) (pending : List ReqId)
    {id : ReqId} (h : id ∉ pending) (response : Response) :
    Gate.receive does pending (id, response) = (pending, []) := by
  simp [Gate.receive, h]

/-- A request the gate does not forward leaves the waiting list as it was. -/
theorem Gate.admit_refused {α : Type} (config : GateConfig) (pending : List ReqId) (id : ReqId)
    (decoded : Except Response α)
    (h : ∀ x, Gate.Act.forward x ∉ (Gate.admit config Gate.acts pending id decoded).2) :
    (Gate.admit config Gate.acts pending id decoded).1 = pending := by
  cases decoded with
  | error r => simp only [Gate.admit]; split <;> (try split) <;> rfl
  | ok x =>
    simp only [Gate.admit] at h ⊢
    split
    · rfl
    · split
      · rfl
      · exact absurd (by simp_all [Gate.acts]) (h x)

/-! ## The waiting list as an ordered set -/

abbrev Gate.Pending := Std.TreeSet ReqId

def Gate.Pending.admit {α E : Type} (config : GateConfig) (does : Gate.Effects α E)
    (pending : Gate.Pending) (id : ReqId) (decoded : Except Response α) :
    Gate.Pending × List E :=
  if id ∈ pending then (pending, [])
  else if pending.size ≥ config.maxPending then (pending, [does.respond id busy])
  else
    match decoded with
    | .error response => (pending, [does.respond id response])
    | .ok x => (pending.insert id, [does.forward x, does.arm id])

def Gate.Pending.receive {α E : Type} (does : Gate.Effects α E) (pending : Gate.Pending)
    (answer : ReqId × Response) : Gate.Pending × List E :=
  if answer.1 ∈ pending then
    (pending.erase answer.1, [does.disarm answer.1, does.respond answer.1 answer.2])
  else (pending, [])

def Gate.Pending.expire {α E : Type} (does : Gate.Effects α E) (pending : Gate.Pending)
    (id : ReqId) : Gate.Pending × List E :=
  if id ∈ pending then (pending.erase id, [does.respond id timedOut]) else (pending, [])

def Gate.Pending.stop {α E : Type} (does : Gate.Effects α E) (pending : Gate.Pending) :
    Gate.Pending × List E :=
  ({}, pending.toList.map does.disarm)

end Lanes.Http
