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
`render` makes of the job's work, sent within the attempt's deadline; then the reply `reply?`
gives, if any, written back by `record`, the application's transaction; then what came of the
call, for `classify`. A reply `record` did not commit is no answer: the job is tried again.
Nothing here prints or logs a request, a reply or the key.
-/

public section

namespace Lanes.Anthropic

open Std.Async

def perform {W : Type} (render : W → Request) (record : Db.Jobs.Run → W → Reply → Async Bool)
    (a : Account) (cfg : Config) (trust : Tls.Trust := .system) :
    Db.Jobs.Run → Nat → W → Async (Option Called) :=
  fun run deadline_ms work => do
    let sent : Option Called := match ← send a cfg (render work) deadline_ms trust with
      | .error why => some (.unsent why)
      | .ok (some answer) => some (.answered answer)
      | .ok none => none
    match sent.bind reply? with
    | some r => return if ← record run work r then sent else none
    | none => return sent

end Lanes.Anthropic
