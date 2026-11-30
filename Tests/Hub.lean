/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Std.Data.HashSet

/-!
Two instances, each running the hub (`Db.Hub.step`), over one store of events, with two clients.
Events are written at any moment; each instance wakes, and the store answers its reads in any
order; an instance crashes and starts again; a client connects to either instance from the last
event it has, takes what its transport holds when it will, or drops. In every state reached,
each client has every event since it last started once and in order, no queue passes its bound,
and no transport is given an event before it asked for one; the runs reach a slow connection
closed, a client told to start again, events served from the rows, a client ahead of its instance
and a client that moved instances; one run gives both clients every event.
-/

namespace Tests.Hub

open Lanes.Db.Hub

abbrev Inst := Fin 2
abbrev Cl := Fin 2

def cfg : Config := { batch_max := 2, queue_max := 1, replay_max := 2, conns_max := 2 }
def events_max : Nat := 3
def crashes_max : Nat := 1
def pending_max : Nat := 3

structure Client where
  at? : Option Inst := none
  prev : Option Inst := none
  last : Nat := 0
  base : Nat := 0
  /-- The events taken since the client last started. -/
  log : List Nat := []
  holding : Option Nat := none
  resync : Bool := false
  /-- What its instance had read when it connected behind it. -/
  behind : Option Nat := none
  deriving DecidableEq, Hashable, Repr

structure World where
  n : Nat := 0
  hubs : List (Option (State Cl Unit)) := [some {}, some {}]
  pending : List (Inst × Out Cl Unit) := []
  clients : List Client := [{}, {}]
  crashes : Nat := 0
  /-- A transport was given an event while it held one. -/
  overSent : Bool := false
  deriving DecidableEq, Hashable, Repr

/-- What a transition showed, for the witnesses. -/
structure Seen where
  closed : Bool := false
  resynced : Bool := false
  fromRows : Bool := false
  ahead : Bool := false
  moved : Bool := false
  /-- A client that connected behind its instance took an event past what it had read. -/
  joined : Bool := false
  deriving DecidableEq, Repr

def Seen.or (a b : Seen) : Seen :=
  ⟨a.closed || b.closed, a.resynced || b.resynced, a.fromRows || b.fromRows, a.ahead || b.ahead,
    a.moved || b.moved, a.joined || b.joined⟩

def hub (w : World) (i : Inst) : Option (State Cl Unit) := w.hubs.getD i none

def client (w : World) (c : Cl) : Client := w.clients.getD c {}

def setClient (w : World) (c : Cl) (k : Client) : World := { w with clients := w.clients.set c k }

def items (n after limit : Nat) : List (Item Unit) :=
  (List.range (min n (after + limit) - after)).map fun k => { seq := after + k + 1, body := () }

/-- The outputs of hub `i` carried out. -/
def perform (i : Inst) (w : World) (seen : Seen) : Out Cl Unit → World × Seen
  | .head => ({ w with pending := w.pending ++ [(i, .head)] }, seen)
  | .read after limit => ({ w with pending := w.pending ++ [(i, .read after limit)] }, seen)
  | .fetch c after limit => ({ w with pending := w.pending ++ [(i, .fetch c after limit)] }, seen)
  | .send c item =>
    let k := client w c
    if k.at? = some i then
      let rows := match hub w i with
        | some s => s.conns.any fun (d, conn) => d = c && conn.mode != .live
        | none => false
      ({ setClient w c { k with holding := some item.seq } with
          overSent := w.overSent || k.holding.isSome }, { seen with fromRows := seen.fromRows || rows })
    else (w, seen)
  | .close c =>
    let k := client w c
    if k.at? = some i then (setClient w c { k with at? := none, holding := none }, { seen with closed := true })
    else (w, seen)
  | .resync c =>
    let k := client w c
    if k.at? = some i then
      (setClient w c { k with at? := none, holding := none, resync := true }, { seen with resynced := true })
    else (w, seen)

def input (w : World) (i : Inst) (x : In Cl Unit) (seen : Seen := {}) : World × Seen :=
  match hub w i with
  | none => (w, seen)
  | some s =>
    let (s, outs) := step cfg s x
    outs.foldl (fun (w, seen) o => perform i w seen o) ({ w with hubs := w.hubs.set i (some s) }, seen)

def answer (w : World) (k : Nat) : World × Seen :=
  match w.pending[k]? with
  | none => (w, ({} : Seen))
  | some (i, req) =>
    let w := { w with pending := w.pending.eraseIdx k }
    match req with
    | .head => input w i (.head w.n)
    | .read after limit => input w i (.read (items w.n after limit))
    | .fetch c after limit => input w i (.fetched c (items w.n after limit))
    | _ => (w, ({} : Seen))

def crash (w : World) (i : Inst) : World :=
  { w with hubs := w.hubs.set i none, crashes := w.crashes + 1
           pending := w.pending.filter (·.1 != i)
           clients := w.clients.map fun k => if k.at? = some i then { k with at? := none, holding := none } else k }

def connect (w : World) (c : Cl) (i : Inst) : World × Seen :=
  let k := client w c
  let k := if k.resync then { k with resync := false, base := w.n, last := w.n, log := [] } else k
  let read := (hub w i).bind (·.seen)
  let ahead := read.any (· < k.last)
  let behind := read.filter (k.last < ·)
  let moved := k.prev.any (· != i) && !k.log.isEmpty
  input (setClient w c { k with at? := some i, prev := some i, behind }) i (.connect c k.last)
    { ahead, moved }

def take (w : World) (c : Cl) : World × Seen :=
  let k := client w c
  match k.at?, k.holding with
  | some i, some e =>
    input (setClient w c { k with log := k.log ++ [e], last := e, holding := none }) i (.pull c)
      { joined := k.behind.any (· < e) }
  | _, _ => (w, ({} : Seen))

def drop (w : World) (c : Cl) : World × Seen :=
  let k := client w c
  match k.at? with
  | some i => input (setClient w c { k with at? := none, holding := none }) i (.gone c)
  | none => (w, ({} : Seen))

def next (w : World) : List (World × Seen) :=
  let insts : List Inst := [0, 1]
  let cls : List Cl := [0, 1]
  (if w.n < events_max then [({ w with n := w.n + 1 }, ({} : Seen))] else [])
    ++ insts.flatMap (fun i =>
      [input w i .wake]
      ++ (if (hub w i).isSome && w.crashes < crashes_max then [(crash w i, ({} : Seen))] else [])
      ++ (if (hub w i).isNone then [({ w with hubs := w.hubs.set i (some {}) }, ({} : Seen))] else []))
    ++ (List.range w.pending.length).map (answer w)
    ++ cls.flatMap (fun c =>
      let k := client w c
      (if k.at?.isNone && w.pending.length < pending_max then
        insts.filterMap fun i => if (hub w i).isSome then some (connect w c i) else none
      else [])
      ++ [take w c, drop w c])

/-- The events the client has since it last started, each once and in order. -/
def Client.inOrder (k : Client) : Bool :=
  k.log == (List.range k.log.length).map (k.base + · + 1) && k.last == k.base + k.log.length

def bounded (s : State Cl Unit) : Bool :=
  s.conns.length ≤ cfg.conns_max && s.conns.all fun (_, k) => k.queue.length ≤ cfg.queue

def ok (w : World) : Bool :=
  w.clients.all (fun k => k.inOrder && k.last ≤ w.n) && !w.overSent
    && w.hubs.all fun h => h.all bounded

/-- Both clients have every event, from the start. -/
def allGot (w : World) : Bool :=
  w.n = events_max && w.clients.all fun k => k.last = events_max && k.base = 0

structure Result where
  states : Nat
  bad : Option World
  seen : Seen
  allGot : Bool

def explore (depth : Nat) (start : World := {}) : Result := Id.run do
  let mut visited : Std.HashSet World := {}
  visited := visited.insert start
  let mut frontier := [start]
  let mut seen : Seen := {}
  let mut got := false
  for _ in [0:depth] do
    let mut next' := []
    for w in frontier do
      for (v, s) in next w do
        seen := seen.or s
        if !visited.contains v then
          if !ok v then return { states := visited.size, bad := some v, seen, allGot := got }
          got := got || allGot v
          visited := visited.insert v
          next' := v :: next'
    frontier := next'
  return { states := visited.size, bad := none, seen, allGot := got }

def depth : Nat := 11

/-- Reached from the start: client 0 has taken event 1 from instance 0, and instance 1 has read
only the store's head, when there were none. -/
def aheadStart : World :=
  { n := 1, hubs := [some { seen := some 1 }, some { seen := some 0 }]
    clients := [{ prev := some 0, last := 1, log := [1] }, {}] }

def aheadDepth : Nat := 6

/-- One run in which both clients are given every event, through reads in batches and a queue. -/
def scripted : World := Id.run do
  let mut w : World := {}
  w := (input w 0 .wake).1
  w := (answer w 0).1
  w := (connect w 0 0).1
  w := (connect w 1 0).1
  for _ in [0:events_max] do w := { w with n := w.n + 1 }
  w := (input w 0 .wake).1
  w := (answer w 0).1
  for _ in [0:2] do
    w := (take w 0).1
    w := (take w 1).1
    w := (answer w 0).1
  w := (take w 0).1
  w := (take w 1).1
  return w

open Lanes.Db in
def feed : Feed.Feed String := { name := "events", payload := Jobs.Payload.text }

open Lanes.Db in
def feedTests : List (String × Bool) :=
  let empty := Db.empty [feed.table]
  let three : Txn (List Int64) := do
    let a ← feed.publish "a"
    let b ← feed.publish "b"
    pure [a, b]
  let ran : Except String (List Int64 × Int64 × List String × List Int64 × List (Feed.Event String)) := do
    let (seqs, db) ← three.run empty
    let (c, db) ← (feed.publish "c").run db
    let (head, _) ← feed.head.txn.run db
    let (all, _) ← (feed.after 0 10).txn.run db
    let (one, _) ← (feed.after 1 1).txn.run db
    let (past, _) ← (feed.after 3 10).txn.run db
    pure (seqs ++ [c], head, all.map (·.body), one.map (·.seq), past)
  let aborted := (do let _ ← feed.publish "x"; Txn.abort "no" : Txn Unit).run empty
  let headEmpty := (feed.head.txn.run empty).toOption.map (·.1)
  [("feed: events written are numbered one after another, read in order after a sequence, at most "
      ++ "the limit, and the head is the last",
      ran.toOption == some ([1, 2, 3], 3, ["a", "b", "c"], [2], [])),
    ("feed: a transaction that aborts takes no sequence, and an empty feed's head is 0",
      aborted.isOk == false && headEmpty == some 0
        && ((feed.publish "y").run empty).toOption.map (·.1) == some 1)]

def tests : List (String × Bool) := feedTests ++
  let r := explore depth
  let a := explore aheadDepth aheadStart
  [("hub: over two instances, either crashing, each client has every event since it last started "
      ++ "once and in order, no queue passes its bound, and no transport holds two events",
      r.bad.isNone && a.bad.isNone),
    ("hub: the runs reach a slow connection closed, a client told to start again, events served "
      ++ "from the rows, a client ahead of its instance, one that moved and one that caught up and went "
      ++ "live; and one run gives both "
      ++ "clients every event",
      r.seen == { closed := true, resynced := true, fromRows := true, ahead := true, moved := true, joined := true }
        && ok scripted && allGot scripted)]

end Tests.Hub
