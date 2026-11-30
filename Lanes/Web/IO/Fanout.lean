/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Feed
public import Lanes.Db.Store
public import Std.Sync.Channel

/-! # Fan-out: an instance's hub (`Db.Hub`) over a feed in the store, woken by a timer or a hint, its sends carried to transports -/

@[expose] public section

namespace Lanes.Db

open Std.Async

/-- What carries the hub's outputs to the connections. Each is called on the hub's thread, so it
hands its work on and does not wait. -/
structure Transport (C W : Type) where
  send : C → Hub.Item W → IO Unit
  close : C → IO Unit
  resync : C → IO Unit

structure Fanout (C W : Type) where
  inbox : Std.CloseableChannel (Hub.In C W)
  stopping : IO.Ref Bool

namespace Fanout

variable {C W : Type} [DecidableEq C]

/-- The feed's reads, as a call of a program whose handler is the application's beside the feed's. -/
def reads {Q A : Type} {app : Handler Q A} (f : Feed W) {p : Program (Q ⊕ Feed.Ask) (A ⊕ Feed.Answer W)}
    (calls : Calls p) (_same : p.handler = Jobs.beside app f.handler) :
    Feed.Ask → Async (Option (Feed.Answer W)) :=
  fun a => return Feed.classify (← calls.call (.inr a))

def perform (inbox : Std.CloseableChannel (Hub.In C W)) (read : Feed.Ask → Async (Option (Feed.Answer W)))
    (transport : Transport C W) (o : Hub.Out C W) : IO Unit :=
  match o with
  | .head | .read .. | .fetch .. => do
    if let some a := Feed.ask o then
      -- Not on a thread of the pool that waits: a read needs the pool's threads to finish.
      (background do
        if let some answer ← read a then
          if let some x := Feed.answer o answer then discard <| inbox.trySend x).block
  | .send c item => transport.send c item
  | .close c => transport.close c
  | .resync c => transport.resync c

/-- Start the hub: inputs wait in a queue of at most `inbox_max`, and one more is refused; it
wakes at a hint from `wait`, or `wake_ms` after the last wake. -/
def start (cfg : Hub.Config) (inbox_max : Nat) (read : Feed.Ask → Async (Option (Feed.Answer W)))
    (transport : Transport C W) (wait : Nat → Async Unit) (wake_ms : Nat) : IO (Fanout C W) := do
  let inbox ← Std.CloseableChannel.new (some (max 1 inbox_max))
  let stopping ← IO.mkRef false
  let hub : IO Unit := do
    let mut s : Hub.State C W := {}
    repeat
      let some x ← inbox.sync.recv | break
      let (s', outs) := Hub.step cfg s x
      s := s'
      for o in outs do perform inbox read transport o
  discard <| IO.asTask hub (prio := .dedicated)
  let waking : Async Unit := do
    while !(← stopping.get) do
      discard <| inbox.trySend .wake
      wait wake_ms
  (background waking).block
  return { inbox, stopping }

/-- Whether the input was taken: false once `inbox_max` inputs wait, or after the stop. -/
def tell (fo : Fanout C W) (x : Hub.In C W) : BaseIO Bool := fo.inbox.trySend x

def connect (fo : Fanout C W) (c : C) (after : Nat) : BaseIO Bool := fo.tell (.connect c after)

def pull (fo : Fanout C W) (c : C) : BaseIO Bool := fo.tell (.pull c)

def gone (fo : Fanout C W) (c : C) : BaseIO Bool := fo.tell (.gone c)

def stop (fo : Fanout C W) : BaseIO Unit := do
  fo.stopping.set true
  discard <| fo.inbox.close.toBaseIO

end Fanout

end Lanes.Db
