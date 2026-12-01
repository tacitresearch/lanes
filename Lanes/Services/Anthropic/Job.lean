/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Anthropic.Client

/-!
# A call to the model as a job of an outbox

What a job of `Lanes/Db/Jobs.lean` makes of what came of its call (`classify`): done with a whole
reply, and only then (`classify_ok`); failed for good when the request was not sent, was refused
or met a spent limit; tried again, after the job's backoff, after a limit or a failure the client
gave up on, a stream that failed or was cut, or no answer at all. Each attempt is a call of its
own, billed again: the API takes no key of a request.

The reply is written back by the application in a transaction of its own, keyed by the job's
run, before the attempt's answer is handed to the worker (`IO/Job.lean`); `reply?` is what is
written, and `afterRecord` what the attempt answers after it.
-/

@[expose] public section

namespace Lanes.Anthropic

open Lanes.Db

/-- What came of a job's call, when something did. -/
inductive Called where
  | unsent (why : Unsent)
  | answered (answer : Answer)
  /-- A whole reply that the application's transaction did not write back in time. -/
  | unrecorded
  deriving DecidableEq, Repr

/-- What came of `send`, if anything did. -/
def called : Except Unsent (Option Answer) → Option Called
  | .error why => some (.unsent why)
  | .ok (some answer) => some (.answered answer)
  | .ok none => none

/-- A whole reply is answered as it is only once written back. -/
def afterRecord (c : Called) (written : Bool) : Called :=
  if written then c else .unrecorded

/-- The reply to write back: a whole one. -/
def reply? : Called → Option Reply
  | .answered (.streamed (.stopped r)) => some r
  | .answered (.streamed (.failed ..)) => none
  | .answered (.streamed (.cut _)) => none
  | .answered (.limited ..) => none
  | .answered .spent => none
  | .answered (.refused ..) => none
  | .answered (.failing ..) => none
  | .answered (.unreadable ..) => none
  | .unsent _ => none
  | .unrecorded => none

def Unsent.why : Unsent → String
  | .maxTokens n => s!"max_tokens {n} past its bound"
  | .requestBytes n => s!"a request of {n} bytes past its bound"
  | .temperature => "a temperature the API's version refuses"

def classify : Called → Jobs.Verdict
  | .answered (.streamed (.stopped _)) => .ok
  | .answered (.streamed (.failed type _)) => .retry s!"the stream failed: {type}"
  | .answered (.streamed (.cut _)) => .retry "the stream was cut short"
  | .answered (.limited status _ _) => .retry s!"{status}"
  | .answered .spent => .fatal "429: the spend limit is reached"
  | .answered (.refused status type) => .fatal s!"{status} {type}"
  | .answered (.failing status _) => .retry s!"{status}"
  | .answered (.unreadable status why) => .retry s!"{status} {why}"
  | .unsent why => .fatal s!"not sent: {why.why}"
  | .unrecorded => .retry "the reply was not written back"

/-- A job is done with a whole reply, the one written back, and only then. -/
theorem classify_ok {s : Called} : classify s = .ok ↔ (reply? s).isSome := by
  cases s with
  | unsent why => simp [classify, reply?]
  | unrecorded => simp [classify, reply?]
  | answered a =>
    cases a with
      | streamed o => cases o <;> simp [classify, reply?]
      | _ => simp [classify, reply?]

/-- A job fails for good only when its request was not sent, was refused, or met a spent limit. -/
theorem classify_fatal {s : Called} {why : String} (h : classify s = .fatal why) :
    (∃ u, s = .unsent u) ∨ s = .answered .spent ∨ ∃ status type, s = .answered (.refused status type) := by
  cases s with
  | unsent u => exact .inl ⟨u, rfl⟩
  | unrecorded => simp [classify] at h
  | answered a =>
    cases a with
    | streamed o => cases o <;> simp [classify] at h
    | spent => exact .inr (.inl rfl)
    | refused status type => exact .inr (.inr ⟨status, type, rfl⟩)
    | _ => simp [classify] at h

/-- A reply not written back is tried again, never done. -/
theorem classify_unrecorded (c : Called) : classify (afterRecord c false) = .retry "the reply was not written back" := rfl

end Lanes.Anthropic
