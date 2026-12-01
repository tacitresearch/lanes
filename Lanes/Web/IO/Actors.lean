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
- An answer, or a push to a connection that switched protocols, for another core is posted to
  that core's mailbox of answers, which holds `answers_max`. One past that is told to that core
  as lost (`Place.lost`): a connection that switched protocols is then broken, and a request is
  answered `504` at its deadline. The ids lost and not yet told, of requests too, are at most
  `answers_max`; one more is told to `Cores.Config.onOverflow`, which restarts the process.
- An output that answers no request goes to `onOutput`, on the thread of the core that put it
  out.
- A request `upgrade` wants switches its connection to the protocol when its actor answers it
  `101`; an output that answers the head's id is then pushed to the connection, on its core.
- A request `view` names is a read (`Http.View`): it never enters the system. It waits behind
  its core's gate of reads (`ServerConfig.reads`) for a peek (`Cores.Shared.tryPeek`), which
  each core answers for its own actors between two of their steps; the response is made on the
  thread of the core that reads last and goes back through the mailbox of answers. A read is
  answered `503` once a core holds `ServerConfig.reads.maxPending` reads it has not answered.

-/

public section

namespace Lanes.Http

variable {σ : Signature}

/-- Serve `sys` over HTTP on loops, a core each, its actors on the cores `home` names (counted
round), a request `upgrade` wants switching to its protocol when its actor answers it `101`
(`Http.Upgrade`), and a request `view` names answered from a peek of its actors' states. Of `cores`, its bounds and `budget` count: the cores are
`ServerConfig.cores`, and nothing is recorded. Returns once every core has started and the port
is listened on. `onStart` is given, once, before the cores start, a way to give the system an
input from outside a request; it answers whether the input was taken, and is refused once the
server stops. `onStart` must not wait. -/
def serveActors (sys : System σ) [Hashable σ.Id] (bridge : Bridge σ) (config : ServerConfig := {})
    (cores : Lanes.Cores.Config := {}) (home : σ.Id → Nat := fun i => (hash i).toNat)
    (onOutput : σ.Out → BaseIO Unit := fun _ => pure ())
    (arrive : Option (Request → IO (Except Response Request)) := none)
    (upgrade : Option Upgrade := none) (answers_max : Nat := 65536)
    (onStart : (σ.In → BaseIO Bool) → BaseIO Unit := fun _ => pure ())
    (view : Request → Option (View sys) := fun _ => none) : IO Running :=
  serveWith bridge (config := config) (arrive := arrive) (upgrade := upgrade) fun wakes => do
    let sh ← Lanes.Cores.Shared.new sys { cores with record := false } home wakes
    onStart sh.offer
    let answers ← wakes.mapM fun wake =>
      Mailbox.new (α := ReqId × Response) { inputs_max := answers_max, mail_max := 0 } wake
    let lost ← wakes.mapM fun _ => IO.mkRef (∅ : Std.HashSet ReqId)
    let post (a : ReqId × Response) : BaseIO Unit := do
      let c := Cores.coreOf a.1
      let (some mb, some ids, some wake) := (answers[c]?, lost[c]?, wakes[c]?) | return
      match ← mb.send .input a with
      | .taken _ => pure ()
      | .refused | .overflow =>
        if ← ids.modifyGet fun l => if l.size < answers_max then (true, l.insert a.1) else (false, l) then
          wake
        else discard <| (cores.onOverflow (.lost c)).toBaseIO
    let (booted, armed, outputs, _) := Lanes.Cores.Runtime.boot sys sh.wall
    for out in outputs do
      if (bridge.encode out).isNone then onOutput out
    return fun place => do
      let deliver (out : σ.Out) : BaseIO Unit :=
        match bridge.encode out with
        | some (id, response) =>
          if Cores.coreOf id == place.index then place.answer (id, response)
          else post (id, response)
        | none => onOutput out
      let some lane := sh.lane place.index
        | throw (IO.userError s!"lanes: core {place.index} has no lane")
      let h ← Lanes.Cores.Runtime.host sh place.index cores.budget deliver lane
        booted armed
      let mine := answers[place.index]?
      let mineLost := lost[place.index]?
      return {
        forward := h.input
        ready := fun _ _ => pure ()
        turn := do
          -- The lost ids are taken before the answers, so that every answer posted before a refusal,
          -- the `101` of its connection among them, reaches the gate before the lost id does.
          let lostIds ← match mineLost with
            | some ids => ids.modifyGet fun l => (l.toList, ∅)
            | none => pure []
          if let some mb := mine then
            for a in ← mb.take do place.answer a
          for id in lostIds do place.lost id
          h.turn
        tick := pure ()
        -- The host's times are the wall clock at the start plus the monotonic clock since.
        wakeAt := return (← h.wakeAt).map fun at_ms => at_ms + sh.epoch - sh.wall
        stop := do
          sh.stopping.set true
          while (← sh.offering.get) != 0 do IO.sleep 0
        read := fun request => (view request).map fun v id =>
          sh.tryPeek v.reads (every := v.every) (asks_max := config.reads.maxPending) fun peek =>
            let response := match peek with
              | some p => v.respond p
              | none => busy
            post (id, response) }

/-- Serve `sys` over HTTP on loops (`serveActors`), saying so on standard error. -/
def serveSystem (sys : System σ) [Hashable σ.Id] (bridge : Bridge σ) (config : ServerConfig := {})
    (arrive : Option (Request → IO (Except Response Request)) := none)
    (upgrade : Option Upgrade := none)
    (onStart : (σ.In → BaseIO Bool) → BaseIO Unit := fun _ => pure ())
    (view : Request → Option (View sys) := fun _ => none) : Std.Async.Async Running := do
  let running ← serveActors sys bridge config (arrive := arrive) (upgrade := upgrade)
    (onStart := onStart) (view := view)
  IO.eprintln s!"lanes: serving on loops"
  return running

end Lanes.Http
