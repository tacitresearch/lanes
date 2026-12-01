/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Anthropic.Job
public import Lanes.Services.Anthropic.IO.Client
public import Lanes.Db.Jobs

/-!
An attempt of a job of an outbox (`Db.Worker.start`'s `perform`) that calls the model: the request
`render` makes of the job's work, sent within the attempt's deadline less `record_ms`; then the
reply `reply?` gives, if any, written back by `record`, the application's transaction, within
`record_ms`; then `afterRecord` of what came, for `classify`. So it answers by `deadline_ms`.
Nothing here prints or logs a request, a reply or the key.
-/

public section

namespace Lanes.Anthropic

open Std.Async

def perform {W : Type} (render : W → Request) (record : Db.Jobs.Run → W → Reply → Async Bool)
    (a : Account) (cfg : Config) (record_ms : Nat) (trust : Tls.Trust := .system) :
    Db.Jobs.Run → Nat → W → Async (Option Called) :=
  fun run deadline_ms work => do
    match called (← send a cfg (render work) (deadline_ms - record_ms) trust) with
    | none => return none
    | some c =>
      match reply? c with
      | none => return some c
      | some r => return some (afterRecord c ((← Async.within record_ms (record run work r)).getD false))

end Lanes.Anthropic
