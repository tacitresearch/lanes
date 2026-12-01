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
a failure, a stream that ended early or failed, or nothing at all, which the adapter reads as
`unknown`. The one thing it promises of a reply is that it is no longer than the request's
`max_tokens`.

`Read` says what an answer means for the bill. A whole reply was billed. A stream that failed or
was cut, a failure (`408`, `409`, `5xx`) and `unknown` may have been: the service may have done
the work and lost the answer. A limit, a spent limit and a refusal are assumed not billed
(`TRUSTED.md`, "Models of external services"). The service keeps no key of a request, so a
repeat is a call of its own.
-/

@[expose] public section

namespace Lanes.Anthropic

inductive Read where
  /-- A whole reply, of this many output tokens. -/
  | whole (output_tokens : Nat)
  /-- A stream that failed or was cut, a failure, or a body that does not read. -/
  | uncertain
  /-- A limit, a spent limit or a refusal: the request was refused before any work. -/
  | unbilled
  deriving DecidableEq, Repr, Hashable

def Answer.read : Answer → Read
  | .streamed (.stopped r) => .whole r.usage.output_tokens
  | .streamed (.failed ..) => .uncertain
  | .streamed (.cut _) => .uncertain
  | .limited .. => .unbilled
  | .spent => .unbilled
  | .refused .. => .unbilled
  | .failing .. => .uncertain
  | .unreadable .. => .uncertain

/-- An answer tried again is a limit, read as unbilled, or a failure, read as uncertain: never a
whole reply. -/
theorem Answer.read_retryable {a : Answer} (h : a.retryable = true) :
    a.read = .unbilled ∨ a.read = .uncertain := by
  cases a with
  | streamed o => simp [retryable] at h
  | limited => exact .inl rfl
  | failing => exact .inr rfl
  | _ => simp [retryable] at h

/-- Each call sent, with its request's `max_tokens`. -/
abbrev Asked := List (Nat × Nat)

def server : Rpc.Server Asked Request Read Empty where
  init := []
  receive s c := (c.id, c.request.max_tokens) :: s
  answer s call
    | .whole n => if (s.lookup call).any (n ≤ ·) then some s else none
    | .uncertain => some s
    | .unbilled => some s

end Lanes.Anthropic
