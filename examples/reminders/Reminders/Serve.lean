/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Reminders.Web

/-!
# Serving the reminders

The sign-in where a request arrives, the relay behind the gate, each request's transaction run on
the store `main` chose (`Http.App.store`), and the worker of the table beside it, on the same
store (`Db.Worker.start`). Each attempt is a `POST` of
the reminder's text to the notification service, with `reminder` and the run's key in
`Idempotency-Key`, the same for every attempt (rule 3.4), cut off at the attempt's deadline.
This file only performs (rule 3.9).
-/

namespace Reminders.Serve

open Lanes Lanes.Http Lanes.Db Std.Async

structure Deployment where
  config : Config := {}
  settings : Web.Settings
  signIn : OAuth.SignIn.Config
  server : ServerConfig
  /-- The notification service: where a reminder is posted. -/
  notify : Client.Call
  http : Client.Config := {}
  attempt_ms : Nat := 5000
  poll_ms : Nat := 1000

abbrev Site (d : Deployment) := admittedFronted (Relay.system Asked Answer) (Web.bridge d.settings)

/-- The call that delivers a reminder. -/
def delivery (notify : Client.Call) (text : String) : Client.Call :=
  { notify with request := { notify.request with
    method := .post
    headers := ("content-type", "text/plain; charset=utf-8") :: notify.request.headers
    body := text.toUTF8 } }

def nowMs : IO Nat :=
  return (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.toInt.toNat

/-- A running deployment: the server and the worker. -/
structure Running (d : Deployment) where
  server : Http.Running
  worker : Db.Worker (Q := Asked) (A := Answer) (W := String) (d.config.worker d.attempt_ms)

def Running.stop {d : Deployment} (r : Running d) : Async Unit := do
  r.worker.stop
  r.server.stop

/-- Start the site's program and the worker's on `store` and serve; or throw the problems that
stop it, which the store gives. -/
def start {S : Type} [WebStore S] (store : S) (d : Deployment) : Async (Running d) := do
  let jobs ← match ← Db.Store.start store (jobs d.config) with
    | .ok calls => pure calls
    | .error problems => throw (IO.userError s!"reminders: not started: {problems}")
  let signIn ← OAuth.SignIn.start d.signIn
  let arrive (r : Http.Request) : IO (Except Http.Response Http.Request) := do
    match ← signIn.arrive r with
    | .ok r => return .ok (Web.stamp (← nowMs) r)
    | .error answer => return .error answer
  let started ← match ← Http.start store (program d.config) with
    | .ok started => pure started
    | .error problems => throw (IO.userError s!"reminders: not started: {problems}")
  let server ← serve (.store started (Web.bridge d.settings)) { d.server with arrive := some arrive }
  let worker ← Db.Worker.start (d.config.worker d.attempt_ms) queue jobs rfl
    (fun run deadline_ms text => do
      let r ← (Jobs.http d.http ⟨"reminder", by decide⟩) run deadline_ms (delivery d.notify text)
      return r.map (·.status))
    d.poll_ms
  return { server, worker }

end Reminders.Serve
