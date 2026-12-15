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

/-- Bind a pure `Mail.worker` to live HTTP delivery via `Mail.http`. -/
def boundWorker {S E : Type} [DbState S]
    (w : App.Worker S E)
    (config : Http.Client.Config) (name : Jobs.KeyName) (transport : Transport)
    (hW : w.W = Message := by rfl)
    (hA : w.A = Http.Response := by rfl) : App.BoundWorker S E :=
  { worker := w
    call := fun call deadline_ms =>
      hA ▸ http config name transport (hW ▸ call) deadline_ms }

end Lanes.Mail
