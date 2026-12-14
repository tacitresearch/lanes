/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Services.Redis.IO.Client

/-! A `redis-server` of a test's own, on a free port, with nothing saved to disk. -/

namespace LanesTests.Redis

open Lanes Std Std.Async

/-- `redis-server`, and `redis-cli`, which the tests make faults with. -/
def hasRedis : IO Bool := do
  try
    let server ← IO.Process.output { cmd := "redis-server", args := #["--version"] }
    let cli ← IO.Process.output { cmd := "redis-cli", args := #["--version"] }
    return server.exitCode == 0 && cli.exitCode == 0
  catch _ => return false

structure Server where
  child : IO.Process.Child { stdin := .null, stdout := .null, stderr := .null }
  port : UInt16

/-- A port the system gives to a listener, free once it is closed. -/
def freePort : IO UInt16 := do
  let socket ← TCP.Socket.Server.mk
  socket.bind (.v4 ⟨.ofParts 127 0 0 1, 0⟩)
  let port := (← socket.getSockName).port
  discard <| socket.close.toBaseIO
  return port

/-- Start `redis-server` with `args`, and wait until it answers `PING`, at most two seconds. -/
def Server.start (args : Array String := #[]) (tls : Bool := false) : IO Server := do
  let port ← freePort
  let portArgs := if tls then #["--port", "0", "--tls-port", toString port] else #["--port", toString port]
  let child ← IO.Process.spawn
    { cmd := "redis-server", stdin := .null, stdout := .null, stderr := .null
      args := #["--save", "", "--appendonly", "no", "--bind", "127.0.0.1"] ++ portArgs ++ args }
  let rec wait : Nat → IO Unit
    | 0 => throw (.userError "redis-server did not start")
    | n + 1 => do
      let up ← try
          let out ← IO.Process.output { cmd := "redis-cli", args := #["-p", toString port, "PING"] }
          pure (out.stdout.trimAscii.toString == "PONG" || out.stdout.contains "NOAUTH" || tls)
        catch _ => pure false
      unless up do IO.sleep 20; wait n
  wait 100
  if tls then IO.sleep 200
  return { child, port }

def Server.stop (s : Server) : IO Unit := do
  s.child.kill
  discard <| s.child.wait

/-- Run `redis-cli` against the server. -/
def Server.cli (s : Server) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := "redis-cli", args := #["-p", toString s.port] ++ args }
  return out.stdout.trimAscii.toString

end LanesTests.Redis
