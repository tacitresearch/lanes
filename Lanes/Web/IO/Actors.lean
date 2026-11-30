/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Runtime.IO.Cores
public import Lanes.Web.IO.Cores

/-!
A system with actors of its own, served on loops (issue #415): each loop's thread is a core of
`Lanes/Runtime/IO/Cores.lean` too, whose host runs the actors that live there, and whose wake is
the loop's pipe. A request enters through the gate of the core its connection is on; its input
goes to its actor's core (`Cores.Host.input`), and the response an actor puts out goes back to
the core whose gate waits for it (`Cores.coreOf`), through that core's mailbox of answers.

- An input another core's mailbox refuses is answered `503` (rule 3.8).
- An answer for another core is posted to its mailbox of answers, which holds as many as its
  gate may have waiting; one past that is dropped, and its request is answered `504` at its
  deadline.
- An output that answers no request goes to `onOutput`, on the thread of the core that put it
  out.

`serveSystem` serves on loops what they can serve, and the rest on tasks.
-/

public section

namespace Lanes.Http

variable {σ : Signature}

/-- Serve `sys` over HTTP on loops, a core each, its actors on the cores `home` names (counted
round), with no streams, views or protocol switches (`actorsServe`). Of `cores`, its bounds and
`budget` count: the cores are `ServerConfig.cores`, and nothing is recorded. Returns once every core has started and the
port is listened on. -/
def serveActors (sys : System σ) [Hashable σ.Id] (bridge : Bridge σ) (config : ServerConfig := {})
    (cores : Lanes.Cores.Config := {}) (home : σ.Id → Nat := fun i => (hash i).toNat)
    (onOutput : σ.Out → BaseIO Unit := fun _ => pure ())
    (arrive : Option (Request → IO (Except Response Request)) := none) : IO Running :=
  serveWith bridge (config := config) (arrive := arrive) fun wakes => do
    let sh ← Lanes.Cores.Shared.new sys { cores with record := false } home wakes
    let answers ← wakes.mapM fun wake =>
      Mailbox.new (α := ReqId × Response) { inputs_max := config.gate.maxPending, mail_max := 0 } wake
    let (booted, armed, outputs, _) := Lanes.Cores.Runtime.boot sys sh.wall
    for out in outputs do
      if (bridge.encode out).isNone then onOutput out
    return fun place => do
      let deliver (out : σ.Out) : BaseIO Unit :=
        match bridge.encode out with
        | some (id, response) =>
          if Cores.coreOf id == place.index then place.answer (id, response)
          else match answers[Cores.coreOf id]? with
            | some mb => discard <| mb.send .input (id, response)
            | none => pure ()
        | none => onOutput out
      let some lane := sh.lane place.index
        | throw (IO.userError s!"lanes: core {place.index} has no lane")
      let h ← Lanes.Cores.Runtime.host sh place.index cores.budget deliver lane
        booted armed
      let mine := answers[place.index]?
      return {
        forward := h.input
        ready := fun _ _ => pure ()
        turn := do
          if let some mb := mine then
            for a in ← mb.take do place.answer a
          h.turn
        tick := pure ()
        -- The host's times are the wall clock at the start plus the monotonic clock since.
        wakeAt := return (← h.wakeAt).map fun at_ms => at_ms + sh.epoch - sh.wall
        stop := sh.stopping.set true }

/-- Whether actors on loops serve what is asked: no stream and no protocol switch; else why
not. -/
def actorsServe (config : ServerConfig) (switches : Bool) : Except String Unit :=
  if switches then .error "a request may switch protocols"
  else if config.streams.isSome then .error "requests may stream, which actors on loops do not take"
  else .ok ()

/-- Serve `sys` over HTTP: on loops (`serveActors`) when `actorsServe` allows it, else on tasks
(`serve`). It says on standard error which way it serves and, on tasks, why; `Running.served`
holds the same. -/
def serveSystem (sys : System σ) [Hashable σ.Id] (bridge : Bridge σ) (config : ServerConfig := {})
    (arrive : Option (Request → IO (Except Response Request)) := none)
    (upgrade : Option Upgrade := none) : Std.Async.Async Running := do
  match actorsServe config upgrade.isSome with
  | .ok () =>
    let running ← serveActors sys bridge config (arrive := arrive)
    IO.eprintln s!"lanes: serving on loops"
    return running
  | .error why =>
    let server ← serve sys bridge config (arrive := arrive) (upgrade := upgrade)
    IO.eprintln s!"lanes: serving on tasks: {why}"
    return .ofServer server why

end Lanes.Http
