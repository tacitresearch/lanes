/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.IO.Client
public import Lanes.Db.Jobs

/-!
An attempt of a job whose work is a call to another service, through the HTTP client, for the
worker of a jobs table (`Postgres.Typed.Worker.start`): the run's key (`Run.sentKey`) goes in the
header `header`, the same for every attempt of the run, so that the service can tell a repeat
from a new request and take it once.
-/

public section

namespace Lanes.Db.Jobs

open Std Std.Async

/-- The call with `key` in `header`, in place of any value it has there. -/
def replaceKey (header key : String) (call : Http.Client.Call) : Http.Client.Call :=
  { call with request := { call.request with
    headers := call.request.headers.filter (·.1.toLower != header.toLower) ++ [(header, key)] } }

/-- Make the call under its key (`Run.sentKey`), cut off at the attempt's deadline or the
client's timeout, whichever is shorter: the response, or `none` when there is none. `name`
makes the key unique beyond the table (the table's name, say). `named` gives a key the
application chose, from the work, for a job whose calls it also makes itself. -/
def http (config : Http.Client.Config) (name : KeyName) (header : String := "Idempotency-Key")
    (named : Http.Client.Call → Option KeyName := fun _ => none) :
    Run → Nat → Http.Client.Call → Async (Option Http.Response) :=
  fun run deadline_ms call =>
    Http.Client.exchange (replaceKey header (run.sentKey name (named call)) call)
      { config with timeout_ms := min config.timeout_ms deadline_ms }

end Lanes.Db.Jobs
