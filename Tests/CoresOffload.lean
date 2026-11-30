/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.CoresLive

/-!
`Http.serveCores` with `arrive`, work a request needs in IO before it enters, which runs off its
core's thread: a call that blocks while the core answers other requests, the bound on calls in
flight, work that answers the request itself or throws, and a stop with a call in flight.
-/

namespace Tests.CoresOffload

open Lanes Lanes.Http Tests.Direct Tests.CoresLive

/-- `slow` waits for `held` and enters as `abort`; `refuse` is answered `403` by its work;
`throw` throws; any other request enters as it came. `started` counts the calls of `slow`. -/
def arrive (held : IO.Promise Unit) (started : IO.Ref Nat) (request : Request) :
    IO (Except Response Request) := do
  match request.path with
  | ["slow"] =>
    started.modify (· + 1)
    discard <| IO.wait held.result?
    return .ok { request with path := ["abort"] }
  | ["refuse"] => return .error (.text "no\n" 403)
  | ["throw"] => throw (IO.userError "the work failed")
  | _ => return .ok request

def serve (held : IO.Promise Unit) (started : IO.Ref Nat) (arriving_max : Nat)
    (tick_ms : Nat := 25) : IO Running := do
  serveCores bridge (backend (← IO.mkRef []) (← IO.Promise.new))
    { port := 0, cores := 1, arriving_max, tick_ms } (arrive := some (arrive held started))

def untilStarted (started : IO.Ref Nat) (n : Nat) : IO Bool := do
  for _ in [0:500] do
    if (← started.get) ≥ n then return true
    IO.sleep 10
  return false

def says (r : Except IO.Error Response) (status : Nat) (body : String) : Bool :=
  match r with
  | .ok r => r.status == status && (String.fromUTF8? r.body).getD "" == body
  | .error _ => false

/-- Every request's `arrive` runs off the core, so each holds one of the core's 3 calls while
its work runs. -/
def blocking : IO (List (String × Bool)) := do
  let held ← IO.Promise.new
  let started ← IO.mkRef 0
  let server ← serve held started 3
  let some port := server.port | return [("offload: the server reports its port", false)]
  let first ← IO.asTask (prio := .dedicated) (get port "slow")
  let second ← IO.asTask (prio := .dedicated) (get port "slow")
  let both ← untilStarted started 2
  let meanwhile ← (get port "abort").toBaseIO
  let refused ← (get port "refuse").toBaseIO
  let thrown ← (get port "throw").toBaseIO
  let third ← IO.asTask (prio := .dedicated) (get port "slow")
  let all ← untilStarted started 3
  let past ← (get port "abort").toBaseIO
  held.resolve ()
  let first ← IO.wait first
  let second ← IO.wait second
  let third ← IO.wait third
  let after ← (get port "slow").toBaseIO
  server.stop.block
  return [
    ("offload: while two calls block, the core answers another request",
      both && says meanwhile 504 "unknown\n"),
    ("offload: a request past the core's 3 calls in flight is answered 503 before its work begins",
      all && says past 503 "the system is busy\n"),
    ("offload: a blocked call's request enters as its work made it, once its work is done",
      says first 504 "unknown\n" && says second 504 "unknown\n" && says third 504 "unknown\n"
        && says after 504 "unknown\n"),
    ("offload: work that answers the request itself is that answer, and work that throws is 500",
      says refused 403 "no\n" && says thrown 500 "the request could not be prepared\n") ]

/-- A stop with a call in flight: it returns once the call's work is done, and the request is
answered `503`, since it may not enter once the server stops. -/
def stopping : IO (List (String × Bool)) := do
  let held ← IO.Promise.new
  let started ← IO.mkRef 0
  let server ← serve held started 4
  let some port := server.port | return [("offload: the server reports its port", false)]
  let request ← IO.asTask (prio := .dedicated) (get port "slow")
  let began ← untilStarted started 1
  let stop ← IO.asTask (prio := .dedicated) server.stop.block
  IO.sleep 200
  let waited := !(← IO.hasFinished stop)
  held.resolve ()
  let answer ← IO.wait request
  let mut stopped := false
  for _ in [0:500] do
    if ← IO.hasFinished stop then
      stopped := true
      break
    IO.sleep 10
  return [
    ("offload: a stop with a call in flight waits for its work, answers its request 503, and "
      ++ "returns", began && waited && stopped && says answer 503 "the system is busy\n") ]

/-- A call's result wakes its core: the request is answered well within the 2 s between the
core's ticks. -/
def woken : IO (List (String × Bool)) := do
  let held ← IO.Promise.new
  let started ← IO.mkRef 0
  let server ← serve held started 2 (tick_ms := 2000)
  let some port := server.port | return [("offload: the server reports its port", false)]
  let request ← IO.asTask (prio := .dedicated) (get port "slow")
  let began ← untilStarted started 1
  IO.sleep 100
  let released ← IO.monoMsNow
  held.resolve ()
  let answer ← IO.wait request
  let took ← IO.monoMsNow
  server.stop.block
  return [
    ("offload: a call's result is answered within 500 ms, with 2 s between the core's ticks",
      began && says answer 504 "unknown\n" && took - released < 500) ]

open Std Std.Async in
/-- A client that sends a request needing work and closes at once. -/
def hangUp (port : UInt16) : Async Unit := do
  let socket ← TCP.Socket.Client.mk
  socket.connect (.v4 ⟨.ofParts 127 0 0 1, port⟩)
  socket.send "GET /slow HTTP/1.1\r\nHost: localhost\r\n\r\n".toUTF8
  socket.close

/-- A stop while a call runs whose client has gone: the core holds no connection, and still
waits for the call's thread before it ends. -/
def orphaned : IO (List (String × Bool)) := do
  let held ← IO.Promise.new
  let started ← IO.mkRef 0
  let server ← serve held started 2
  let some port := server.port | return [("offload: the server reports its port", false)]
  (hangUp port).block
  let began ← untilStarted started 1
  IO.sleep 100
  let stop ← IO.asTask (prio := .dedicated) server.stop.block
  IO.sleep 300
  let waited := !(← IO.hasFinished stop)
  held.resolve ()
  let mut stopped := false
  for _ in [0:500] do
    if ← IO.hasFinished stop then
      stopped := true
      break
    IO.sleep 10
  return [
    ("offload: a stop waits for a call whose client has gone, and returns once it ends",
      began && waited && stopped) ]

def live : IO (List (String × Bool)) :=
  return (← blocking) ++ (← stopping) ++ (← woken) ++ (← orphaned)

end Tests.CoresOffload
