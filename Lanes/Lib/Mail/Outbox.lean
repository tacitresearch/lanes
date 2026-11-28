/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Mail.Smtp
public import Lanes.Db.Worker
public import Lanes.Outside.Effects.Email

/-!
# Mail through SMTP, from an outbox, as the model of an email API

An email that must be sent once is a job of an outbox (`Lanes/Db/Jobs.lean`), written in the
transaction that causes it, and the worker (`Lanes/Db/Worker.lean`) sends it through
`Smtp.perform`: an attempt per claim, numbered by the job's id and lease (`jobPort`).

SMTP has no idempotency key: nothing at the server tells an attempt made again from a new
message, so what is sent once rests on the table, as for SES (`Lanes/Services/Aws/Ses.lean`).
With `attempts_max := 1` and no period, a job's claim counts its one attempt, and every later
claim fails the job instead of taking it (`Config.claimed`, `Queue.claim_attempts`): each email
is sent at most once, and one whose answer is lost is left failed, sent or not. With more
attempts, `classify` attempts again only what the session knows was not sent (`Smtp.Answer`: a
`4xx`, the connection before the message's end, TLS) and never an `uncertain` one, so a message
is sent twice only after an attempt whose answer was lost altogether: the process stopped, or
the answer found the worker's inbox full, and the lease ran out.

The answers are said in the terms of `Lanes.Email` (`Answer.modelled`): `sent` is a message
accepted, `failed` one rejected, `uncertain` an answer not known. A file of its own, in the web
package (`LanesCli/Layers.lean`), because it ties the client, in the standard library, to the
jobs and the models of the outside.
-/

@[expose] public section

namespace Lanes.Smtp

/-- What the worker makes of an answer: sent is done; what was not sent and may be on another
attempt is attempted again; a refusal for good, and what may have been sent, are not. -/
def classify : Answer → Lanes.Db.Jobs.Verdict
  | .sent _ => .ok
  | .failed f => if f.transient then .retry (reprStr f) else .fatal (reprStr f)
  | .uncertain why => .fatal s!"may have been sent: {why}"

/-- A message as the email model names it: by the call that sent it. -/
abbrev Ref := Nat

def Answer.modelled (call : Nat) : Answer → Rpc.Reply (Email.Answer Ref)
  | .sent _ => .answer (.made call .accepted)
  | .failed _ => .answer (.made call .rejected)
  | .uncertain _ => .unknown

/-- Which outputs of a system are sends and which inputs answer them. -/
structure Port (σ : Signature) where
  called : σ.Out → Option (Rpc.Call Mail.Message)
  reply : (call : Nat) → Rpc.Reply Answer → σ.In
  replied : σ.In → Option (Nat × Rpc.Reply Answer)

/-- The port as `Lanes.Email`'s model sees it: every send without a key, since SMTP has none,
and no webhooks. -/
def modelPort {σ : Signature} (port : Port σ) :
    Rpc.Port σ (Idempotent.Keyed Empty Mail.Message) (Email.Answer Ref)
      (Email.Webhook Ref Mail.Message) where
  called out := (port.called out).map fun c => ⟨c.id, c.deadline_ms, ⟨none, c.request⟩⟩
  replied x := (port.replied x).map fun
    | (call, .answer a) => (call, a.modelled call)
    | (call, .unknown) => (call, .unknown)

/-- What a relay may do, as the email model says. -/
def outside {σ : Signature} (port : Port σ) :
    Outside σ (Rpc.State (Effects.Model Empty Ref Email.Status Mail.Message)) :=
  Email.outside (modelPort port) 0

/-- The worker's attempts as sends: an attempt at a job sends the message `render` makes of its
work, as call `Worker.attemptNumber id lease`. -/
def jobPort {Q A W : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq W]
    (render : W → Mail.Message) : Port (Lanes.Db.Worker.sig Q A W Answer) where
  called
    | .run id lease deadline_ms work =>
      some ⟨Lanes.Db.Worker.attemptNumber id lease, deadline_ms, render work⟩
    | _ => none
  reply call r := .ran (Int64.ofNat (call / 2 ^ 64)) (Int64.ofNat (call % 2 ^ 64)) r
  replied
    | .ran id lease r => some (Lanes.Db.Worker.attemptNumber id lease, r)
    | _ => none

end Lanes.Smtp
