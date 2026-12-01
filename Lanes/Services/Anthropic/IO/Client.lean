/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Anthropic.Client
public import Lanes.Web.IO.Client

/-!
The Anthropic adapter's IO: the call `admitted` takes made through the HTTP client, its response
read by `interpret`, and made again after the wait `again` names, until `again` says no. Nothing
is sent of a request `admitted` refuses. Nothing here prints or logs a request, a response or the
key.
-/

public section

namespace Lanes.Anthropic

open Lanes.Http Std.Async

/-- What came of `r`: why it was not sent; or the last answer, or `none` when there was none: by
`deadline_ms` after the start, from a connection that failed or ended early, or within
`responseBytes_max`. After `none` the request may have been processed and billed. -/
def send (a : Account) (cfg : Config) (r : Request) (deadline_ms : Nat) (trust : Tls.Trust := .system) :
    Async (Except Unsent (Option Answer)) := do
  match admitted cfg a r with
  | .error why => return .error why
  | .ok c =>
    let start ← IO.monoMsNow
    let left : IO Nat := do return deadline_ms - ((← IO.monoMsNow) - start)
    let mut last : Option Answer := none
    for retry in List.range (cfg.retries_max + 1) do
      let config : Client.Config := { timeout_ms := ← left, maxResponseBytes := cfg.responseBytes_max, trust }
      match (← Client.exchange c config).map interpret with
      | none => return .ok none
      | some answer =>
        last := some answer
        match again cfg retry (← IO.rand 0 1000000) (← left) answer with
        | some wait_ms => Std.Async.sleep (.ofNat wait_ms)
        | none => return .ok (some answer)
    return .ok last

end Lanes.Anthropic
