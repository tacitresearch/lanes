/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Rpc

/-! A remote service as a pure `Rpc.Server`: the calls it receives, the answers and events it may give, and its runs. -/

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

end Server

end Lanes.Model.Rpc

namespace Lanes.Rpc

export Lanes.Model.Rpc (Server State Step)

end Lanes.Rpc
