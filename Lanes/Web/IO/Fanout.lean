/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Feed
public import Lanes.Db.Store
public import Std.Sync.Channel

/-! # Fan-out: an instance's hub (`Db.Hub`) over a feed in the store, woken by a timer or a hint, which first numbers what was written, its sends handed to the connections -/

@[expose] public section

namespace Lanes.Db

open Std.Async

/-- What hands the hub's outputs to the connections. Each is called on the hub's thread, so it
hands its work on and does not wait. -/
structure Delivery (C W : Type) where
  send : C → Hub.Item W → IO Unit
  close : C → IO Unit
  resync : C → IO Unit

structure Fanout (C W : Type) where
  inbox : Std.CloseableChannel (Hub.In C W)
  stopping : IO.Ref Bool
  seen : IO.Ref Nat

namespace Fanout

variable {C W : Type} [DecidableEq C]

/-- The feed's reads, as calls of a program whose handler is the application's beside the
feed's, and whose queries take them: a read that is not a query would be a write to the store in
memory, whose hint would wake the hub to read again. -/
def reads {Q A : Type} {app : Handler Q A} (f : Feed W) {p : Program (Q ⊕ Feed.Op) (A ⊕ Feed.Answer W)}
    (calls : Calls p) (_same : p.handler = Jobs.beside app f.handler)
    (_queries : ∀ a, (p.queries (.inr (.read a))).isSome) : Feed.Ask → Async (Option (Feed.Answer W)) :=
  fun a => return Feed.classify (← calls.call (.inr (.read a)))

/-- Number at most `limit` of what waits. It asks first with a read, so that with nothing
written it writes nothing; what its own write numbers hints the fan-out again, so that more
waiting is numbered at the next turn. -/
def sequencer {Q A : Type} {app : Handler Q A} (f : Feed W) {p : Program (Q ⊕ Feed.Op) (A ⊕ Feed.Answer W)}
    (calls : Calls p) (_same : p.handler = Jobs.beside app f.handler)
    (_queries : ∀ a, (p.queries (.inr (.read a))).isSome) (limit : Nat) : Async Unit := do
  if Feed.waits (← calls.call (.inr (.read .waiting))) then
    discard <| calls.call (.inr (.sequence limit))

def perform (inbox : Std.CloseableChannel (Hub.In C W)) (read : Feed.Ask → Async (Option (Feed.Answer W)))
    (delivery : Delivery C W) (o : Hub.Out C W) : IO Unit :=
  match o, Feed.ask o with
  | .head, some a | .read .., some a | .fetch .., some a =>
    -- Not on a thread of the pool that waits: a read needs the pool's threads to finish.
    (background do
      if let some answer ← read a then
        if let some x := Feed.answer o answer then discard <| inbox.trySend x).block
  | .head, none | .read .., none | .fetch .., none => pure ()
  | .send c item, _ => delivery.send c item
  | .close c, _ => delivery.close c
  | .resync c, _ => delivery.resync c

/-- The connection an output lets go of: the hub no longer holds it. -/
def leaving : Hub.Out C W → Option C
  | .close c | .resync c => some c
  | .head | .read .. | .fetch .. | .send .. => none

/-- The hub after a delivery threw: every connection it held closed, and those the step let go of
whose outputs were not performed, and the hub empty, as after a crash (rule 3.3). -/
def recover (delivery : Delivery C W) (s : Hub.State C W) (rest : List (Hub.Out C W))
    (e : IO.Error) : IO (Hub.State C W) := do
  IO.eprintln s!"lanes: the fan-out's delivery failed ({e}): its connections are closed and it starts again"
  for c in s.conns.map (·.1) ++ rest.filterMap leaving do
    match ← (delivery.close c).toBaseIO with
    | .ok () | .error _ => pure ()
  return {}

/-- Start the hub: inputs wait in a queue of at most `inbox_max`, and one more is refused. When
`wait` says something was written, and every `wake_ms`, `sequence` numbers what was written and
the hub is hinted or woken; a wake or a hint already queued is not queued again. -/
def start (cfg : Hub.Config) (inbox_max : Nat) (read : Feed.Ask → Async (Option (Feed.Answer W)))
    (sequence : Async Unit) (delivery : Delivery C W) (wait : Nat → Async Bool) (wake_ms : Nat) :
    IO (Fanout C W) := do
  let inbox ← Std.CloseableChannel.new (some (max 1 inbox_max))
  let stopping ← IO.mkRef false
  let seen ← IO.mkRef 0
  let woken ← IO.mkRef false
  let hinted ← IO.mkRef false
  let hub : IO Unit := do
    let mut s : Hub.State C W := {}
    repeat
      let some x ← inbox.sync.recv | break
      match x with
      | .wake => woken.set false
      | .hint => hinted.set false
      | .head _ | .read _ | .connect .. | .fetched .. | .pull _ | .gone _ => pure ()
      let (s', outs) := Hub.step cfg s x
      s := s'
      seen.set (s'.seen.getD 0)
      let mut rest := outs
      for o in outs do
        rest := rest.drop 1
        match ← (perform inbox read delivery o).toBaseIO with
        | .ok () => pure ()
        | .error e =>
          s ← recover delivery s rest e
          break
  discard <| IO.asTask hub (prio := .dedicated)
  let queue (flag : IO.Ref Bool) (x : Hub.In C W) : BaseIO Unit := do
    unless ← flag.modifyGet fun f => (f, true) do
      unless ← inbox.trySend x do flag.set false
  let waking : Async Unit := do
    -- The timer keeps its own time, so hints that never stop still let reads age.
    let mut next_ms ← IO.monoMsNow
    while !(← stopping.get) do
      let now_ms ← IO.monoMsNow
      if next_ms ≤ now_ms then
        sequence
        queue woken .wake
        next_ms := now_ms + max 1 wake_ms
      else if ← wait (next_ms - now_ms) then
        sequence
        queue hinted .hint
  (background waking).block
  return { inbox, stopping, seen }

/-- The last sequence the hub has read, 0 before it has read the head: every event up to it is
in the feed. -/
def head (fo : Fanout C W) : BaseIO Nat := fo.seen.get

/-- Whether the input was taken: false once `inbox_max` inputs wait, or after the stop. -/
def tell (fo : Fanout C W) (x : Hub.In C W) : BaseIO Bool := fo.inbox.trySend x

def connect (fo : Fanout C W) (c : C) (after : Nat) : BaseIO Bool := fo.tell (.connect c after)

def pull (fo : Fanout C W) (c : C) : BaseIO Bool := fo.tell (.pull c)

def gone (fo : Fanout C W) (c : C) : BaseIO Bool := fo.tell (.gone c)

/-- The hub takes no input after, but steps those already queued, and may hand them on. -/
def stop (fo : Fanout C W) : BaseIO Unit := do
  fo.stopping.set true
  discard <| fo.inbox.close.toBaseIO

end Fanout

end Lanes.Db
