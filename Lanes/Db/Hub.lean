/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Core.Service
public import Lanes.Db.Query

/-! # Hub: an instance's connections, fed in order from a feed's events in the store (`Lanes/Db/Feed.lean`) -/

@[expose] public section

namespace Lanes.Db.Hub

structure Config where
  /-- 0 reads as 1, and more than `Scan.limit_max` as that. -/
  batch_max : Nat := 64
  /-- 0 reads as 1. -/
  queue_max : Nat := 64
  replay_max : Nat := 10000
  conns_max : Nat := 1000
  /-- Wakes an answer of the store may take before its request is made again; 0 reads as 1. -/
  patience_wakes : Nat := 3
  deriving DecidableEq, Repr

def Config.batch (cfg : Config) : Nat := min (max 1 cfg.batch_max) Scan.limit_max

def Config.queue (cfg : Config) : Nat := max 1 cfg.queue_max

def Config.patience (cfg : Config) : Nat := max 1 cfg.patience_wakes

def Config.fetch (cfg : Config) : Nat := min cfg.batch cfg.queue

structure Item (W : Type) where
  seq : Nat
  body : W
  deriving DecidableEq, Repr, Hashable

inductive Mode where
  | live
  /-- Fed from the store's rows; `asked` counts the wakes since a fetch was made. -/
  | catching (asked : Option Nat)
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
  /-- The wakes since a read of the store was made. -/
  reading : Option Nat := none
  /-- A hint came while a read was out: what it announced may be after what the read finds. -/
  again : Bool := false
  conns : List (C × Conn W) := []
  deriving DecidableEq, Repr, Hashable

inductive In (C W : Type) where
  /-- A timer: the reads and fetches still out wait one wake more. -/
  | wake
  /-- That events may have been written. -/
  | hint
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

def contiguous : Nat → List (Item W) → List (Item W)
  | _, [] => []
  | n, i :: is => if i.seq = n + 1 then i :: contiguous (n + 1) is else []

def Conn.offer (c : C) (k : Conn W) (i : Item W) : Option (Conn W) × List (Out C W) :=
  match k.mode with
  | .catching _ => (some k, [])
  | .live =>
    if i.seq = k.cursor + 1 then
      if k.ready && k.queue.isEmpty then (some { k with cursor := i.seq, ready := false }, [.send c i])
      else if k.queue.length < cfg.queue then (some { k with cursor := i.seq, queue := k.queue ++ [i] }, [])
      else (none, [.close c])
    else (some k, [])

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

def Conn.sendNext (c : C) (k : Conn W) : Conn W × List (Out C W) :=
  match k.ready, k.queue with
  | true, i :: rest => ({ k with ready := false, queue := rest }, [Out.send c i])
  | _, _ => (k, [])

def Conn.refill (seen : Option Nat) (c : C) (k : Conn W) : Conn W × List (Out C W) :=
  match k.mode, k.queue, seen with
  | .catching none, [], some s =>
    if s ≤ k.cursor then ({ k with mode := .live }, [])
    else ({ k with mode := .catching (some 0) }, [.fetch c k.cursor cfg.fetch])
  | _, _, _ => (k, [])

def Conn.settle (seen : Option Nat) (c : C) (k : Conn W) : Conn W × List (Out C W) :=
  let (k, sent) := k.sendNext c
  let (k, more) := k.refill cfg seen c
  (k, sent ++ more)

def settleAll (s : State C W) : State C W × List (Out C W) :=
  let pairs := s.conns.map fun (c, k) => let (k, outs) := k.settle cfg s.seen c; ((c, k), outs)
  ({ s with conns := pairs.map (·.1) }, (pairs.map (·.2)).flatten)

/-- A connection the hub does not hold is told to close: the hub may have started again. -/
def touch (s : State C W) (c : C) (f : Conn W → Conn W) : State C W × List (Out C W) :=
  if s.conns.any (·.1 == c) then
    let pairs := s.conns.map fun (d, k) =>
      if d = c then let (k, outs) := (f k).settle cfg s.seen c; ((d, k), outs) else ((d, k), [])
    ({ s with conns := pairs.map (·.1) }, (pairs.map (·.2)).flatten)
  else (s, [.close c])

def connect (s : State C W) (c : C) (after : Nat) : State C W × List (Out C W) :=
  let s := { s with conns := s.conns.filter (·.1 != c) }
  if cfg.conns_max ≤ s.conns.length then (s, [.close c])
  else
    match s.seen with
    | some n =>
      if after + cfg.replay_max < n then (s, [.resync c])
      else
        let mode := if n ≤ after then Mode.live else .catching none
        touch cfg { s with conns := s.conns ++ [(c, { cursor := after, queue := [], ready := true, mode })] } c id
    | none =>
      ({ s with conns := s.conns ++ [(c, { cursor := after, queue := [], ready := true, mode := .catching none })] }, [])

/-- An empty answer waits for a wake to be asked again, so that a store that answers nothing is
not asked in a loop. -/
def Conn.fill (items : List (Item W)) (k : Conn W) : Conn W :=
  match k.mode with
  | .catching _ =>
    let got := (contiguous k.cursor items).take (cfg.queue - k.queue.length)
    { k with cursor := k.cursor + got.length, queue := k.queue ++ got
             mode := .catching (if got.isEmpty then some 0 else none) }
  | .live => k

def Conn.age (k : Conn W) : Conn W :=
  match k.mode with
  | .catching (some w) => { k with mode := .catching (if cfg.patience ≤ w + 1 then none else some (w + 1)) }
  | _ => k

def Conn.behind (n : Nat) (k : Conn W) : Bool :=
  match k.mode with
  | .catching _ => k.cursor + cfg.replay_max < n
  | .live => false

def ask (s : State C W) : Out C W :=
  match s.seen with
  | none => .head
  | some n => .read n cfg.batch

def wake (s : State C W) : State C W × List (Out C W) :=
  let (reading, asked) := match s.reading with
    | none => (some 0, [ask cfg s])
    | some w => if cfg.patience ≤ w + 1 then (some 0, [ask cfg s]) else (some (w + 1), [])
  let (s, outs) := settleAll cfg { s with reading, conns := s.conns.map fun (c, k) => (c, k.age cfg) }
  (s, asked ++ outs)

def hint (s : State C W) : State C W × List (Out C W) :=
  match s.reading with
  | some _ => ({ s with again := true }, [])
  | none => ({ s with reading := some 0 }, [ask cfg s])

def headSeen (s : State C W) (n : Nat) : State C W × List (Out C W) :=
  match s.seen with
  | some _ => (s, [])
  | none =>
    let far := s.conns.filter fun (_, k) => Conn.behind cfg n k
    let (s, outs) := settleAll cfg { s with seen := some n, conns := s.conns.filter fun (_, k) => !k.behind cfg n }
    (s, far.map (fun (c, _) => Out.resync c) ++ outs)

/-- Reads at once after a hint that came while the head was being read. -/
def head (s : State C W) (n : Nat) : State C W × List (Out C W) :=
  let (s, outs) := headSeen cfg s n
  if s.again then ({ s with reading := some 0, again := false }, outs ++ [ask cfg s])
  else ({ s with reading := none }, outs)

def read (s : State C W) (items : List (Item W)) : State C W × List (Out C W) :=
  match s.seen with
  | none => ({ s with reading := none }, [])
  | some n =>
    let got := contiguous n items
    let seen := n + got.length
    let more := cfg.batch ≤ got.length || s.again
    let (conns, closed) := deliver cfg s.conns got
    let (s, sent) := settleAll cfg
      { s with seen := some seen, reading := if more then some 0 else none, again := false, conns }
    (s, closed ++ sent ++ if more then [.read seen cfg.batch] else [])

def step (s : State C W) : In C W → State C W × List (Out C W)
  | .wake => wake cfg s
  | .hint => hint cfg s
  | .head n => head cfg s n
  | .read items => read cfg s items
  | .connect c after => connect cfg s c after
  | .fetched c items => touch cfg s c (Conn.fill cfg items)
  | .pull c => touch cfg s c fun k => { k with ready := true }
  | .gone c => ({ s with conns := s.conns.filter (·.1 != c) }, [])

def service : Service (In C W) (Out C W) (State C W) where
  init := {}
  step := step cfg

end Lanes.Db.Hub
