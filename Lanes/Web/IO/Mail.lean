/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Mail
public import Lanes.Web.IO.App
public import Lanes.Web.IO.Jobs

/-!
IO adapter for delivering queued `Mail.Message`s via `Mail.Transport` and `Jobs.http`.
-/

public section

namespace Lanes.Mail

open Std Std.Async Lanes Lanes.Db Lanes.Http

/-- Deliver a single `Mail.Message` lease attempt over HTTP using `transport` and `Jobs.http`,
carrying the job run's idempotency key (`Run.sentKey name`). -/
def http (config : Http.Client.Config) (name : Jobs.KeyName) (transport : Transport)
    (header : String := "Idempotency-Key") :
    Lease.Call Message → Nat → Async (Rpc.Reply Http.Response) :=
  fun call deadline_ms =>
    let key := call.run.sentKey name none
    let httpCall := transport.call key call.work
    Jobs.http config name header (fun _ => none) { call with work := httpCall } deadline_ms

/-- Bind a pure `Mail.worker` to live HTTP delivery via `Jobs.http`. -/
def boundWorker {S E : Type} [DbState S]
    (w : App.Worker S E)
    (config : Http.Client.Config) (name : Jobs.KeyName) (transport : Transport)
    (header : String := "Idempotency-Key")
    (hW : w.W = Message := by rfl)
    (hA : w.A = Http.Response := by rfl) : App.BoundWorker S E :=
  { worker := w
    call := fun call deadline_ms =>
      hA ▸ http config name transport header (hW ▸ call) deadline_ms }

end Lanes.Mail
