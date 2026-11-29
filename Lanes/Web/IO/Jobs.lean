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

/-- The call under the run's key in `header`. A key the work's call already carries there names
the job: its first run carries it as it is, as the application's own calls do, and a later run
carries it with `:` and the run's number. -/
def keyed (name : KeyName) (header : String) (run : Run) (call : Http.Client.Call) : Http.Client.Call :=
  match Http.headerValue? call.request.headers header with
  | none => call.keyed (run.key name) header
  | some carried =>
    if run.number = 0 then call
    else { call with request := { call.request with
      headers := call.request.headers.filter (·.1.toLower != header.toLower)
        ++ [(header, carried ++ ":" ++ Payload.int64.encode run.number)] } }

/-- Make the call under the run's key (`keyed`), cut off at the attempt's deadline or the
client's timeout, whichever is shorter: the response, or `none` when there is none. `name`
makes the key unique beyond the table (the table's name, say). -/
def http (config : Http.Client.Config) (name : KeyName) (header : String := "Idempotency-Key") :
    Run → Nat → Http.Client.Call → Async (Option Http.Response) :=
  fun run deadline_ms call =>
    Http.Client.exchange (keyed name header run call)
      { config with timeout_ms := min config.timeout_ms deadline_ms }

end Lanes.Db.Jobs
