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

/-- The options of an application with actors of its own (`App.actors`). Of `cores`, its bounds
and `budget` count: the cores are `ServerConfig.cores`, and nothing is recorded. -/
structure App.Actors {σ : Signature} (sys : System σ) [Hashable σ.Id] where
  cores : Lanes.Cores.Config := {}
  /-- The core each actor lives on, counted round. -/
  home : σ.Id → Nat := fun i => (hash i).toNat
  /-- Told each output that answers no request, on the thread of the core that put it out. -/
  onOutput : σ.Out → BaseIO Unit := fun _ => pure ()
  /-- Switches a request it wants to its protocol when its actor answers it `101`. -/
  upgrade : Option Upgrade := none
  /-- Answers and pushes for one core that wait in its mailbox of answers. -/
  answers_max : Nat := 65536
  /-- Given, once, before the cores start, a way to give the system an input from outside a
  request; it answers whether the input was taken, and is refused once the server stops. It must
  not wait. -/
  onStart : (σ.In → BaseIO Bool) → BaseIO Unit := fun _ => pure ()
  /-- A request it names is answered from a peek of its actors' states, and never enters. -/
  view : Request → Option (View sys) := fun _ => none

private def serveOn (sys : System σ) [Hashable σ.Id] (bridge : Bridge σ) (config : ServerConfig)
    (opts : App.Actors sys) : IO Running :=
  serveWith bridge (config := config) (upgrade := opts.upgrade) fun wakes => do
    let sh ← Lanes.Cores.Shared.new sys { opts.cores with record := false } opts.home wakes
    opts.onStart sh.offer
    let answers ← wakes.mapM fun wake =>
      Mailbox.new (α := ReqId × Response) { inputs_max := opts.answers_max, mail_max := 0 } wake
    let lost ← wakes.mapM fun _ => IO.mkRef (∅ : Std.HashSet ReqId)
    let post (a : ReqId × Response) : BaseIO Unit := do
      let c := Cores.coreOf a.1
      let (some mb, some ids, some wake) := (answers[c]?, lost[c]?, wakes[c]?) | return
      match ← mb.send .input a with
      | .taken _ => pure ()
      | .refused | .overflow =>
        if ← ids.modifyGet fun l => if l.size < opts.answers_max then (true, l.insert a.1) else (false, l) then
          wake
        else discard <| (opts.cores.onOverflow (.lost c)).toBaseIO
    let (booted, armed, outputs, _) := Lanes.Cores.Runtime.boot sys sh.wall
    for out in outputs do
      if (bridge.encode out).isNone then opts.onOutput out
    return fun place => do
      let deliver (out : σ.Out) : BaseIO Unit :=
        match bridge.encode out with
        | some (id, response) =>
          if Cores.coreOf id == place.index then place.answer (id, response)
          else post (id, response)
        | none => opts.onOutput out
      let some lane := sh.lane place.index
        | throw (IO.userError s!"lanes: core {place.index} has no lane")
      let h ← Lanes.Cores.Runtime.host sh place.index opts.cores.budget deliver lane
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
        wakeAt := return (← h.wakeAt).map fun at_ms =>
          if at_ms ≤ sh.wall then 0 else (at_ms - sh.wall) + sh.epoch
        stop := do
          sh.stopping.set true
          while (← sh.offering.get) != 0 do IO.sleep 1
        read := fun request => (opts.view request).map fun v id =>
          sh.tryPeek v.reads (every := v.every) (asks_max := config.reads.maxPending) fun peek =>
            let response := match peek with
              | some p => v.respond p
              | none => busy
            post (id, response) }

/-- A system with actors of its own, served on loops, its actors on the cores `opts.home`
names: `bridge` turns a request into an input, and an output into a response. -/
def App.actors (sys : System σ) [Hashable σ.Id] (bridge : Bridge σ) (opts : App.Actors sys := {}) :
    App where
  run config := serveOn sys bridge config opts

end Lanes.Http
