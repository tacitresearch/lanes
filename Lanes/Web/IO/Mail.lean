/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Mail
public import Lanes.Web.IO.App
public import Lanes.Web.IO.Client

/-!
IO adapter for delivering queued `Mail.Message`s via `Mail.Transport` and `Http.Client.exchange`.
-/

public section

namespace Lanes.Mail

open Std Std.Async Lanes Lanes.Db Lanes.Http

/-- Deliver a single `Mail.Message` lease attempt over HTTP using `transport`, carrying the
job run's idempotency key (`Run.sentKey name`) strictly as placed by `transport.call` (no
extra `Idempotency-Key` header is injected), cut off at the attempt's deadline or the
client's timeout, whichever is shorter. -/
def http (config : Http.Client.Config) (name : Jobs.KeyName) (transport : Transport) :
    Lease.Call Message → Nat → Async (Rpc.Reply Http.Response) :=
  fun call deadline_ms => do
    let httpCall := prepareCall name transport call
    let response ← Http.Client.exchange httpCall
      { config with timeout_ms := min config.timeout_ms deadline_ms }
    return Http.Client.Failure.toReply response

/-- Build a `Mail.worker` and bind it to live HTTP delivery via `Mail.http` from a single
`transport`, guaranteeing that request construction and response classification always use
the exact same `Transport`. -/
def boundWorker {S E : Type} [DbState S]
    (queue : Jobs.Queue S Message)
    (config : Http.Client.Config) (name : Jobs.KeyName) (transport : Transport)
    (jobs : Jobs.Config := {})
    (attempt_ms : Nat := 10000)
    (attempt_lt_lease : attempt_ms < jobs.lease_ms := by decide)
    (onEnd : Jobs.Ending Message → TxnM S E Unit := fun _ => pure ())
    (onAnswer : Jobs.Job Message → Http.Response → Jobs.Verdict → TxnM S E Unit :=
      fun _ _ _ => pure ())
    (poll_ms : Nat := 1000) : App.BoundWorker S E :=
  { worker := worker queue transport jobs attempt_ms attempt_lt_lease onEnd onAnswer poll_ms
    call := http config name transport }

end Lanes.Mail
