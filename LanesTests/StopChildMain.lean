/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-!
The process `LanesTests/Ops.lean` stops by SIGTERM: `lanesStopChild drain_ms`, a binary of its own
that imports `Lanes` alone, so that it starts at once. `LanesTests/TlsServer.lean` runs it with a
certificate and key, `lanesStopChild drain_ms cert key`, to stop it and reload them by signal.
-/

namespace LanesTests.StopChild

open Lanes Lanes.Http Std Std.Async

abbrev SlowQ : Type → Type := fun _ => Empty

inductive SlowCmd : Type → Type where
  | wait : SlowCmd Unit

def slowRouter : Effect.Router SlowQ SlowCmd :=
  Effect.Router.empty.mount (U := Unit) {
    endpoints := [
      { name := "slow"
        method := .get
        policy := { csrf := false, securityHeaders := false }
        matchPath := fun _ => true
        match? := fun _ => some fun _ _ =>
          .txn .wait fun
            | .ok () => .pure (.response (.text "done\n"))
            | .aborted _ | .failed _ => .pure (.response (.text "failed\n" 503))
            | .unknown _ => .pure (.response (.text "unknown\n" 504)) }] }

/-- A server whose work is done when a line arrives on standard input, and never if it ends
first, stopped by a signal. It says on standard output when it is listening and when work has
started. -/
def run (drain_ms : Nat) (tls : Option TlsConfig := none) : IO Unit := do
  let out ← IO.getStdout
  let say (line : String) : IO Unit := do
    out.putStrLn line
    out.flush
  let backend : Cores.EffectBackend SlowQ SlowCmd String := {
    State := Runtime.LoopPlace
    openCore := pure
    driver := fun place => {
      query := fun _ _ q _ => nomatch q
      txn := fun _ _ c onDone =>
        match c with
        | .wait => do
          discard <| (say "working").toBaseIO
          let got ← IO.mkRef false
          discard <| place.offloadCancellable (do
            let line ← (← IO.getStdin).getLine
            unless line.isEmpty do got.set true) fun _ => do
            if ← got.get then onDone (.ok ())
    }
  }
  Lanes.block do
    let server ← Http.serve (App.serveBackend slowRouter backend)
        { port := 0, ops := { readinessPath := some "/readyz" }, tls }
    server.stopOnSignal drain_ms (listening := say s!"listening {server.port}")

end LanesTests.StopChild

def main : List String → IO UInt32
  | [drain_ms] => do
    LanesTests.StopChild.run drain_ms.toNat!
    return 0
  | [drain_ms, cert, key] => do
    LanesTests.StopChild.run drain_ms.toNat! (some { cert, key })
    return 0
  | _ => do
    IO.eprintln "usage: lanesStopChild drain_ms [cert key]"
    return 2
