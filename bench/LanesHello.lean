/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-! `Lanes.Http.serve` of `App.actors` with one actor that answers each request it is handed:
`benchLanes [port] [cores=N]`, on N loops (`ServerConfig.cores`), one by default. -/

open Lanes Lanes.Http

def hello : Service ReqId ReqId Unit where
  init := ()
  step _ id := ((), [id])

def bridge : Bridge (Server.sig ReqId ReqId) where
  decode id _ := .ok id
  encode id := some (id, .text "hello\n")

/-- The value of `key=N` among the arguments. -/
def option (args : List String) (key : String) : Option Nat :=
  args.findSome? fun a => (a.dropPrefix? (key ++ "=")).bind (·.toString.toNat?)

def main (args : List String) : IO Unit := do
  let positional := args.filter (!·.contains '=')
  let port := (positional.head? >>= String.toNat?).getD 8093
  let config : Http.ServerConfig :=
    { port := port.toUInt16, cores := (option args "cores").getD 1 }
  let .ok server ← (Http.serve (.actors (Server.system hello) bridge) config).block
    | throw (IO.userError "benchLanes: not started")
  IO.println s!"listening on {server.port.getD 0}"
  (← IO.getStdout).flush
  Lanes.block server.wait
