/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Outside.Basic
public import Lanes.Model.Rpc

/-!
# A call to a service, whose timeout says nothing

Signature-free RPC calls, replies, servers, and ports re-exported from `Lanes.Model.Rpc`,
plus helper lemmas over `List (Out ⊕ In)` traces.
-/

@[expose] public section

namespace Lanes.Rpc

export Lanes.Model.Rpc (Call Reply Server State Port)

variable {In Out S Q A E R : Type}

/-- Lift a `Server` through `port` to a `Signature`-free `Outside`. -/
abbrev outside (port : Port In Out Q A E) (server : Server S Q A E) :
    Outside In Out (State S) :=
  port.outside server

/-- Reading an adapter's answers at the server is reading them at the port. -/
theorem outside_read (port : Port In Out Q R E) (server : Server S Q A E) (read : R → Reply A) :
    outside port (server.read read) = outside (port.read read) server :=
  Model.Rpc.Port.outside_read port server read

/-- The event an input reports, as `outside` reads it: an answer to a call is not one. -/
def Port.reported (port : Port In Out Q A E) (x : In) : Option E :=
  match port.replied x with
  | some _ => none
  | none => port.notified x

theorem allow_reported {port : Port In Out Q A E} {server : Server S Q A E} {d d' : State S}
    {x : In} {e : E} (h : Port.reported port x = some e)
    (hallow : (outside port server).allow d x = some d') :
    ∃ s, server.event d.server e = some s ∧ d' = ⟨d.pending, s⟩ := by
  simp only [Port.reported] at h
  simp only [outside, Model.Rpc.Port.outside, Model.Rpc.Port.inEvent, Model.Rpc.Server.toOutside] at hallow
  cases hrep : port.replied x with
  | some _ => simp [hrep] at h
  | none =>
    simp only [hrep] at h hallow
    simp only [h, Option.map_some] at hallow
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hallow
    exact ⟨s, hs, rfl⟩

theorem allow_not_reported {port : Port In Out Q A E} {server : Server S Q A E} {d d' : State S}
    {x : In} (h : Port.reported port x = none)
    (hallow : (outside port server).allow d x = some d') :
    d'.server = d.server ∨ ∃ call a, port.replied x = some (call, .answer a) ∧
      server.answer d.server call a = some d'.server := by
  simp only [outside, Model.Rpc.Port.outside, Model.Rpc.Port.inEvent, Model.Rpc.Server.toOutside] at hallow
  cases hrep : port.replied x with
  | some pair =>
    rcases pair with ⟨call, reply⟩
    simp only [hrep] at hallow
    split at hallow
    · cases reply with
      | answer a =>
        obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hallow
        exact .inr ⟨call, a, rfl, hs⟩
      | unknown =>
        obtain rfl := Option.some.inj hallow
        exact .inl rfl
    · simp at hallow
  | none =>
    simp only [Port.reported, hrep] at h
    simp [hrep, h] at hallow

theorem allow_answer {port : Port In Out Q A E} {server : Server S Q A E} {d d' : State S}
    {x : In} {call : Nat} {a : A} (h : port.replied x = some (call, .answer a))
    (hallow : (outside port server).allow d x = some d') :
    server.answer d.server call a = some d'.server := by
  simp only [outside, Model.Rpc.Port.outside, Model.Rpc.Port.inEvent, Model.Rpc.Server.toOutside, h] at hallow
  split at hallow
  · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hallow
    exact hs
  · simp at hallow

/-- What the server's start has, and every request `good` admits, every answer and every event
keep, holds after every trace whose calls `good` admits. -/
theorem server_invariant (port : Port In Out Q A E) (server : Server S Q A E)
    (good : Call Q → Prop) (P : S → Prop) (init : P server.init)
    (receive : ∀ s call, P s → good call → P (server.receive s call))
    (answer : ∀ s call a s', P s → server.answer s call a = some s' → P s')
    (event : ∀ s e s', P s → server.event s e = some s' → P s')
    {tr : List (Out ⊕ In)}
    (hgood : ∀ out, Sum.inl out ∈ tr → ∀ call, port.called out = some call → good call)
    {d : State S} (h : (outside port server).after tr = some d) : P d.server := by
  refine server.invariant good P init receive answer event ?_ (port.after_outside server h)
  intro c hc
  simp only [Model.Rpc.Port.trace, List.mem_filterMap] at hc
  obtain ⟨item, hmem, hitem⟩ := hc
  cases item with
  | inl out =>
    obtain ⟨c', hc', heq⟩ := Option.map_eq_some_iff.mp hitem
    cases heq
    exact hgood out hmem c hc'
  | inr x =>
    obtain ⟨_, _, heq⟩ := Option.map_eq_some_iff.mp hitem
    cases heq

/-- How often `tr` calls with id `call` through `port`. -/
def called (port : Port In Out Q A E) (call : Nat) (tr : List (Out ⊕ In)) : Nat :=
  Model.Rpc.called call (port.trace tr)

/-- How often `tr` answers `call` through `port`, `unknown` included. -/
def answered (port : Port In Out Q A E) (call : Nat) (tr : List (Out ⊕ In)) : Nat :=
  Model.Rpc.answered call (port.trace tr)

/-- A call is answered at most once each time it is made, in every trace the model allows. -/
theorem answered_le_called (port : Port In Out Q A E) (server : Server S Q A E)
    {tr : List (Out ⊕ In)} {d : State S} (h : (outside port server).after tr = some d)
    (call : Nat) : answered port call tr ≤ called port call tr :=
  port.answered_le_called server h call

end Lanes.Rpc
