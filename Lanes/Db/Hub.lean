/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Core.Service

/-!
# Hub: an instance's connections, fed from the store's events

Every instance reads the events of one feed (`Lanes/Db/Feed.lean`) in order of their sequence
number, and its hub hands each to the instance's connections. The hub decides; an adapter
performs: it reads the store when the hub asks (`Out.head`, `Out.read`, `Out.fetch`), carries
`Out.send` to a connection's transport, and brings the answers and the transport's pulls back as
inputs. The step never sees the store, a socket or a clock.

- A connection names the last sequence its client has (`In.connect`). One the hub can serve
  from its reads is live: it is given each event the hub reads after that one. One behind is
  catching: it is fed from the store's rows, a batch at a time, until it reaches what the hub
  has read, and is then live.
- A transport holds one event at a time: the hub sends the next when the connection pulls.
- At most `queue_max` events wait for a connection; a connection that would have one more is
  closed (`Out.close`), and its client connects again from the last event it has.
- A client more than `replay_max` events behind is told to start again from the present
  (`Out.resync`), and so is one the hub has no room for (`conns_max`) told to go (`Out.close`).
- A crash loses the hub's state; its clients connect again with their last sequence, and catch
  up from the rows.
-/

@[expose] public section

namespace Lanes.Db.Hub

structure Config where
  /-- Events one read of the store asks for; 0 reads as 1. -/
  batch_max : Nat := 64
  /-- Events waiting for one connection; 0 reads as 1. -/
  queue_max : Nat := 64
  replay_max : Nat := 10000
  conns_max : Nat := 1000
  deriving DecidableEq, Repr

def Config.batch (cfg : Config) : Nat := max 1 cfg.batch_max

def Config.queue (cfg : Config) : Nat := max 1 cfg.queue_max

/-- What a catching connection asks the store for at once: it fills its queue and no more. -/
def Config.fetch (cfg : Config) : Nat := min cfg.batch cfg.queue

structure Item (W : Type) where
  seq : Nat
  body : W
  deriving DecidableEq, Repr, Hashable

inductive Mode where
  | live
  /-- Fed from the store's rows; `fetching` while a fetch is out. -/
  | catching (fetching : Bool)
  deriving DecidableEq, Repr, Hashable

structure Conn (W : Type) where
  /-- The last sequence the connection has been given, or its client had. -/
  cursor : Nat
  /-- Given and not yet sent. -/
  queue : List (Item W)
  /-- The transport can take an event. -/
  ready : Bool
  mode : Mode
  deriving DecidableEq, Repr, Hashable

structure State (C W : Type) where
  /-- The last sequence this instance has read; none before it has read the store's head. -/
  seen : Option Nat := none
  reading : Bool := false
  conns : List (C × Conn W) := []
  deriving DecidableEq, Repr, Hashable

inductive In (C W : Type) where
  /-- A timer, or a hint that events were written. -/
  | wake
  | head (seq : Nat)
  /-- The events after the one `Out.read` named, in order. -/
  | read (items : List (Item W))
  | connect (c : C) (after : Nat)
  /-- The events after the one `Out.fetch` named for `c`, in order. -/
  | fetched (c : C) (items : List (Item W))
  /-- The transport of `c` can take an event. -/
  | pull (c : C)
  | gone (c : C)
  deriving DecidableEq, Repr, Hashable

inductive Out (C W : Type) where
  /-- Read the sequence of the store's last event. -/
  | head
  /-- Read at most `limit` events after `after`. -/
  | read (after limit : Nat)
  | fetch (c : C) (after limit : Nat)
  | send (c : C) (item : Item W)
  | close (c : C)
  | resync (c : C)
  deriving DecidableEq, Repr, Hashable

variable {C W : Type} [DecidableEq C] (cfg : Config)

/-- The items that follow `after` one by one, up to the first that does not. -/
def contiguous : Nat → List (Item W) → List (Item W)
  | _, [] => []
  | n, i :: is => if i.seq = n + 1 then i :: contiguous (n + 1) is else []

/-- The connection once an event the hub read is offered to it, none if its queue overflows. A
live connection takes the event that follows its cursor: it is sent if the transport can take
it and nothing waits, else queued. -/
def Conn.offer (c : C) (k : Conn W) (i : Item W) : Option (Conn W) × List (Out C W) :=
  match k.mode with
  | .catching _ => (some k, [])
  | .live =>
    if i.seq = k.cursor + 1 then
      if k.ready && k.queue.isEmpty then (some { k with cursor := i.seq, ready := false }, [.send c i])
      else if k.queue.length < cfg.queue then (some { k with cursor := i.seq, queue := k.queue ++ [i] }, [])
      else (none, [.close c])
    else (some k, [])

/-- Every connection offered `i`: those that overflow are dropped and closed. -/
def offerAll (i : Item W) : List (C × Conn W) → List (C × Conn W) × List (Out C W)
  | [] => ([], [])
  | (c, k) :: rest =>
    let (kept, outs) := offerAll i rest
    match k.offer cfg c i with
    | (some k, out) => ((c, k) :: kept, out ++ outs)
    | (none, out) => (kept, out ++ outs)

def deliver (conns : List (C × Conn W)) (items : List (Item W)) :
    List (C × Conn W) × List (Out C W) :=
  items.foldl (fun (conns, outs) i => let (conns, closed) := offerAll cfg i conns
    (conns, outs ++ closed)) (conns, [])

/-- Send the next event if the transport can take it; then, for a catching connection with
nothing left to send, fetch more or go live. -/
def Conn.settle (seen : Option Nat) (c : C) (k : Conn W) : Conn W × List (Out C W) :=
  let (k, sent) := match k.ready, k.queue with
    | true, i :: rest => ({ k with ready := false, queue := rest }, [Out.send c i])
    | _, _ => (k, [])
  match k.mode, k.queue, seen with
  | .catching false, [], some s =>
    if s ≤ k.cursor then ({ k with mode := .live }, sent)
    else ({ k with mode := .catching true }, sent ++ [.fetch c k.cursor cfg.fetch])
  | _, _, _ => (k, sent)

def settleAll (s : State C W) : State C W × List (Out C W) :=
  let pairs := s.conns.map fun (c, k) => let (k, outs) := k.settle cfg s.seen c; ((c, k), outs)
  ({ s with conns := pairs.map (·.1) }, (pairs.map (·.2)).flatten)

/-- Change the connection `c`, if there is one, and settle it. -/
def touch (s : State C W) (c : C) (f : Conn W → Conn W) : State C W × List (Out C W) :=
  let pairs := s.conns.map fun (d, k) =>
    if d = c then let (k, outs) := (f k).settle cfg s.seen c; ((d, k), outs) else ((d, k), [])
  ({ s with conns := pairs.map (·.1) }, (pairs.map (·.2)).flatten)

def connect (s : State C W) (c : C) (after : Nat) : State C W × List (Out C W) :=
  let s := { s with conns := s.conns.filter (·.1 != c) }
  if cfg.conns_max ≤ s.conns.length then (s, [.close c])
  else
    match s.seen with
    | some n =>
      if after + cfg.replay_max < n then (s, [.resync c])
      else
        let mode := if n ≤ after then Mode.live else .catching false
        touch cfg { s with conns := s.conns ++ [(c, { cursor := after, queue := [], ready := true, mode })] } c id
    | none =>
      ({ s with conns := s.conns ++ [(c, { cursor := after, queue := [], ready := true, mode := .catching false })] }, [])

def Conn.fill (items : List (Item W)) (k : Conn W) : Conn W :=
  match k.mode with
  | .catching _ =>
    let got := contiguous k.cursor items
    { k with cursor := k.cursor + got.length, queue := k.queue ++ got, mode := .catching false }
  | .live => k

def read (s : State C W) (items : List (Item W)) : State C W × List (Out C W) :=
  match s.seen with
  | none => ({ s with reading := false }, [])
  | some n =>
    let got := contiguous n items
    let seen := n + got.length
    let more := cfg.batch ≤ got.length
    let (conns, closed) := deliver cfg s.conns got
    let (s, sent) := settleAll cfg { s with seen := some seen, reading := more, conns }
    (s, closed ++ sent ++ if more then [.read seen cfg.batch] else [])

def step (s : State C W) : In C W → State C W × List (Out C W)
  | .wake =>
    if s.reading then (s, [])
    else ({ s with reading := true }, [match s.seen with | none => .head | some n => .read n cfg.batch])
  | .head n =>
    match s.seen with
    | some _ => ({ s with reading := false }, [])
    | none => settleAll cfg { s with seen := some n, reading := false }
  | .read items => read cfg s items
  | .connect c after => connect cfg s c after
  | .fetched c items => touch cfg s c (Conn.fill items)
  | .pull c => touch cfg s c fun k => { k with ready := true }
  | .gone c => ({ s with conns := s.conns.filter (·.1 != c) }, [])

def service : Service (In C W) (Out C W) (State C W) where
  init := {}
  step := step cfg

end Lanes.Db.Hub
