/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Anthropic.Client

/-!
# A model of the Messages API

A call to the service (`Lanes.Rpc`), with what the model reads of each answer (`Read`). The
service may give any answer to any call it was sent, at any time: a reply, a limit or a refusal,
a stream that ended early or failed, or nothing at all, which the adapter reads as `unknown`. The
one thing it promises of a reply is that it is no longer than the request's `max_tokens`.

The model keeps a ghost ledger of the calls that may have been billed: every call it was sent,
until an answer the service does not bill (`Answer.unbilled`) says otherwise. A lost answer
leaves its call in the ledger: it may have been processed and billed. The service keeps no key
of a request, so a repeat is a call of its own, billed again; the ledger only grows with calls
made (`billed_asked`).
-/

@[expose] public section

namespace Lanes.Anthropic

/-- What the model reads of an answer. -/
inductive Read where
  /-- A whole reply, of this many output tokens. -/
  | whole (output_tokens : Nat)
  /-- A stream that failed or was cut, or a body that does not read: it may have been billed. -/
  | uncertain
  /-- A refusal, a limit or a failure, which the service does not bill. -/
  | unbilled
  deriving DecidableEq, Repr, Hashable

def Answer.read : Answer → Read
  | .streamed (.stopped r) => .whole r.usage.output_tokens
  | .streamed (.failed ..) => .uncertain
  | .streamed (.cut _) => .uncertain
  | .limited .. => .unbilled
  | .spent => .unbilled
  | .refused .. => .unbilled
  | .failing _ => .unbilled
  | .unreadable .. => .uncertain

theorem Answer.read_unbilled (a : Answer) : a.read = .unbilled ↔ a.unbilled = true := by
  cases a with
  | streamed o => cases o <;> simp [read, unbilled]
  | _ => simp [read, unbilled]

structure Ledger where
  /-- Each call sent, with its request's `max_tokens`. -/
  asked : List (Nat × Nat) := []
  /-- The calls that may have been billed. -/
  billed : List Nat := []
  deriving DecidableEq, Repr, Hashable

def server : Rpc.Server Ledger Request Read Empty where
  init := {}
  receive s c := { asked := (c.id, c.request.max_tokens) :: s.asked, billed := c.id :: s.billed }
  answer s call
    | .whole n => if (s.asked.lookup call).any (n ≤ ·) then some s else none
    | .uncertain => some s
    | .unbilled => some { s with billed := s.billed.erase call }

/-- Every call that may have been billed was sent. -/
def BilledAsked (s : Ledger) : Prop := ∀ c ∈ s.billed, c ∈ s.asked.map (·.1)

theorem billed_asked {σ : Signature} {E : Type} (port : Rpc.Port σ Request Read E)
    {events : List (Lanes.Event σ)} {d : Rpc.State Ledger}
    (h : (Rpc.outside port { server with event := fun _ _ => none }).after events = some d) :
    BilledAsked d.server := by
  refine Rpc.server_invariant port { server with event := fun _ _ => none } (fun _ => True) BilledAsked
    (by simp [BilledAsked, server]) ?_ ?_ (by simp) (by simp) h
  · intro s c hs _ x hx
    simp only [server, List.mem_cons, List.map_cons] at hx ⊢
    rcases hx with rfl | hx
    · exact .inl rfl
    · exact .inr (hs x hx)
  · intro s call a s' hs hans
    cases a with
    | whole n =>
      simp only [server] at hans
      split at hans
      · cases hans; exact hs
      · cases hans
    | uncertain => simp only [server, Option.some.injEq] at hans; subst hans; exact hs
    | unbilled =>
      simp only [server, Option.some.injEq] at hans
      subst hans
      intro x hx
      exact hs x (List.mem_of_mem_erase hx)

end Lanes.Anthropic
