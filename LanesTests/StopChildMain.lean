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

def slowRouter : Router Unit Unit Unit :=
  { endpoints := [
      { policy := { csrf := false, securityHeaders := false }
        match? := fun _ => some fun _ _ =>
          .txn () fun
            | .committed () => .text "done\n"
            | .failed _ => .text "failed\n" 503
            | .unknown => .text "unknown\n" 504 }] }

/-- A server whose work is done when a line arrives on standard input, and never if it ends
first, stopped by a signal. It says on standard output when it is listening and when work has
started. -/
def run (drain_ms : Nat) (tls : Option TlsConfig := none) : IO Unit := do
  let out ← IO.getStdout
  let say (line : String) : IO Unit := do
    out.putStrLn line
    out.flush
  let backend : Cores.Backend Unit Unit := fun seat => return {
    call := fun c => do
      discard <| (say "working").toBaseIO
      let got ← IO.mkRef false
      seat.offload (do
        let line ← (← IO.getStdin).getLine
        unless line.isEmpty do got.set true) fun _ => do
        if ← got.get then seat.reply { id := c.id, result := .committed () }
    ready := fun _ _ => pure ()
    tick := pure ()
    wakeAt := pure none
    stop := pure () }
  Lanes.block do
    let server ← Http.serve (.routerBackend slowRouter backend)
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
