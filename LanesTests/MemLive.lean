/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesTests.CoresLive
import LanesTests.ServiceMem

/-!
A server's process memory (the `memory` it is served with): every core of the process steps the one copy,
each step whole, and a server started again, or given a memory already stepped, starts from
`Mem.init`.
-/

namespace LanesTests.MemLive

open Lanes Lanes.Http LanesTests.CoresLive
open LanesTests.ServiceMem (CountOp)

/-- `hit` counts its requests in the server's memory and answers the count it took. -/
def hits : Router Unit String CoreCmd Empty Empty CountOp :=
  Router.of [SubRouter.mount (U := Unit) {
    name := "hits"
    endpoints := [
      Endpoint.read "hit" (.get (.seg "hit")) .anon (policy := RoutePolicy.api) fun _ => do
        let n ← HandlerM.mem CountOp.incr
        return Response.text s!"{n}" ] }]

def serve (cores : Nat) (memory : Mem.Held CountOp := Mem.held LanesTests.ServiceMem.counter) :
    IO Running := do
  Http.serve (Site.serveBackend hits (backend (← IO.mkRef []) (← IO.Promise.new)) (memory := memory))
    { port := 0, cores }

/-- The count already stepped five times: a value a server is given that is not at its start. -/
def stepped : Mem.Held CountOp :=
  (List.range 5).foldl (fun h _ => (h.step CountOp.incr).2) (Mem.held LanesTests.ServiceMem.counter)

def count (r : Except IO.Error Response) : Option Nat :=
  match r with
  | .ok r => if r.status == 200 then (String.fromUTF8? r.body).bind String.toNat? else none
  | .error _ => none

def live : IO (List (String × Bool)) := do
  let server ← serve 2
  let port := server.port
  let (first, together) ← stopOnThrow server do
    let first ← (get port "hit").toBaseIO
    let tasks ← (List.range 40).mapM fun _ => IO.asTask (prio := .dedicated) (get port "hit")
    let together ← tasks.mapM fun t => return count (← IO.wait t)
    server.stop.block
    return (count first, together)
  let again ← serve 1
  let fresh ← stopOnThrow again do
    let fresh ← (get again.port "hit").toBaseIO
    again.stop.block
    return count fresh
  let later ← serve 1 stepped
  let cold ← stopOnThrow later do
    let cold ← (get later.port "hit").toBaseIO
    later.stop.block
    return count cold
  let seen := (together.filterMap id).mergeSort
  return [
    ("memory: a server's first request steps its memory from the start", first == some 1),
    ("memory: 40 requests at once on two cores each take one whole step of the one memory",
      together.all Option.isSome && seen == (List.range 40).map (· + 2)),
    ("memory: a server started again starts its memory again", fresh == some 1),
    ("memory: a server given a memory already stepped starts it at its start",
      (stepped.step CountOp.incr).1 == 6 && cold == some 1) ]

end LanesTests.MemLive
