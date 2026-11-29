/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.IO.Client
public import Lanes.Db.Jobs

/-!
An attempt of a job whose work is a call to another service, through the HTTP client, for the
worker of a jobs table (`Postgres.Typed.Worker.start`): the run's key (`Run.key`) goes in the
header `header`, the same for every attempt of the run, so that the service can tell a repeat
from a new request and take it once.
-/

public section

namespace Lanes.Db.Jobs

open Std Std.Async

/-- Make the call under the run's key, cut off at the attempt's deadline or the client's timeout,
whichever is shorter: the response, or `none` when there is none. `keyPrefix` makes the key
unique beyond the table (the table's name, say). A key the work's call already carries in
`header` is kept (`Call.keyed`): it is made from the work, which every attempt of the job
shares, so every run of a schedule carries it. -/
def http (config : Http.Client.Config) (keyPrefix : String) (header : String := "Idempotency-Key") :
    Run → Nat → Http.Client.Call → Async (Option Http.Response) :=
  fun run deadline_ms call =>
    Http.Client.exchange (call.keyed (run.key keyPrefix) header)
      { config with timeout_ms := min config.timeout_ms deadline_ms }

end Lanes.Db.Jobs
