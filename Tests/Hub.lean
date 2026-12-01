/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Testing
import Std.Data.HashSet

/-! The hub (`Db.Hub.step`) on two instances over one store, with faults, checked over every run to a depth; and the feed's reads and writes. -/

namespace Tests.Hub

open Lanes.Db.Hub

abbrev Inst := Fin 2
abbrev Cl := Fin 2

def cfg : Config := { batch_max := 2, queue_max := 1, replay_max := 2, conns_max := 2, patience_wakes := 2 }
def events_max : Nat := 3
/-- Crashes, starts of a hub alone and answers lost, together. -/
def faults_max : Nat := 1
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
  deriving DecidableEq, Hashable, Repr

structure World where
  n : Nat := 0
  hubs : List (Option (State Cl Unit)) := [some {}, some {}]
  pending : List (Inst × Out Cl Unit) := []
  clients : List Client := [{}, {}]
  /-- Faults so far: crashes, starts of a hub alone and answers lost. -/
  crashes : Nat := 0
  /-- A transport was given an event while it held one. -/
  overSent : Bool := false
  /-- A connection was kept, or fetched for, more than `replay_max` behind what its hub had read. -/
  overReplay : Bool := false
  deriving DecidableEq, Hashable, Repr

/-- What a transition showed, for the witnesses. -/
structure Seen where
  closed : Bool := false
  resynced : Bool := false
  fromRows : Bool := false
  ahead : Bool := false
  moved : Bool := false
  /-- A connection fed from the rows went live. -/
  wentLive : Bool := false
  deriving DecidableEq, Repr

def everySeen : Seen := ⟨true, true, true, true, true, true⟩

def Seen.or (a b : Seen) : Seen :=
  ⟨a.closed || b.closed, a.resynced || b.resynced, a.fromRows || b.fromRows, a.ahead || b.ahead,
    a.moved || b.moved, a.wentLive || b.wentLive⟩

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
    let live := fun (t : State Cl Unit) => t.conns.filterMap fun (c, k) => if k.mode == .live then some c else none
    let wentLive := (live (step cfg s x).1).any fun c => s.conns.any fun (d, k) => d == c && k.mode != .live
    let (s', outs) := step cfg s x
    let past := fun (n : Nat) (k : Conn Unit) => k.mode != .live && k.cursor + cfg.replay_max < n
    let far := match s'.seen, x with
      | some n, .head _ => s.seen.isNone && s'.conns.any fun (_, k) => past n k
      | some n, .connect c _ => s'.conns.any fun (d, k) => d == c && past n k
      | _, _ => false
    let w := { w with overReplay := w.overReplay || far }
    let seen := { seen with wentLive := seen.wentLive || wentLive }
    let s := s'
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

/-- The hub alone starts again: answers still out reach the new one, and whoever runs it closes
the connections it held. -/
def reset (w : World) (i : Inst) : World :=
  { w with hubs := w.hubs.set i (some {}), crashes := w.crashes + 1
           clients := w.clients.map fun k => if k.at? = some i then { k with at? := none, holding := none } else k }

def connect (w : World) (c : Cl) (i : Inst) : World × Seen :=
  let k := client w c
  let k := if k.resync then { k with resync := false, base := w.n, last := w.n, log := [] } else k
  let ahead := ((hub w i).bind (·.seen)).any (· < k.last)
  let moved := k.prev.any (· != i) && !k.log.isEmpty
  input (setClient w c { k with at? := some i, prev := some i }) i (.connect c k.last)
    { ahead, moved }

def take (w : World) (c : Cl) : World × Seen :=
  let k := client w c
  match k.at?, k.holding with
  | some i, some e => input (setClient w c { k with log := k.log ++ [e], last := e, holding := none }) i (.pull c)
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
      [input w i .wake, input w i .hint]
      ++ (if (hub w i).isSome && w.crashes < faults_max then [(crash w i, ({} : Seen)), (reset w i, ({} : Seen))] else [])
      ++ (if (hub w i).isNone then [({ w with hubs := w.hubs.set i (some {}) }, ({} : Seen))] else []))
    ++ (List.range w.pending.length).map (answer w)
    ++ (if w.crashes < faults_max then
      (List.range w.pending.length).map fun k => ({ w with pending := w.pending.eraseIdx k, crashes := w.crashes + 1 }, ({} : Seen))
    else [])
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
  w.clients.all (fun k => k.inOrder && k.last ≤ w.n) && !w.overSent && !w.overReplay
    && w.hubs.all fun h => h.all bounded

/-- One fair turn with nothing new: each instance wakes, the store answers every request, and
each client takes what its transport holds. -/
def drain (w : World) : World := Id.run do
  let mut w := w
  for i in [(0 : Inst), 1] do w := (input w i .wake).1
  for _ in [0:pending_max + 8] do
    if w.pending.isEmpty then break
    w := (answer w 0).1
  for c in [(0 : Cl), 1] do w := (take w c).1
  return w

/-- With no more writes, crashes or losses, fair turns give every client still connected every
event. -/
def progresses (w : World) : Bool := Id.run do
  let mut v := w
  for _ in [0:3 * (cfg.patience + events_max) + 4] do
    let u := drain v
    if u == v then break
    v := u
  return v.clients.all fun k => k.at?.isNone || k.last = v.n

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
          if !ok v || !progresses v then return { states := visited.size, bad := some v, seen, allGot := got }
          got := got || allGot v
          visited := visited.insert v
          next' := v :: next'
    frontier := next'
  return { states := visited.size, bad := none, seen, allGot := got }

def depth : Nat := 9

/-- The nightly version (`Tests/Large.lean`). -/
def largeDepth : Nat := 12

/-- Reached from the start: client 0 has taken event 1 from instance 0, and instance 1 has read
only the store's head, when there were none. -/
def aheadStart : World :=
  { n := 1, hubs := [some { seen := some 1 }, some { seen := some 0 }]
    clients := [{ prev := some 0, last := 1, log := [1] }, {}] }

def aheadDepth : Nat := 6

/-- Reached from the start: instance 0's hub started again while its read of the events after 0
was out, read the head again and took client 0 back, live at event 1. -/
def staleStart : World :=
  { n := 1, crashes := 1, pending := [(0, .read 0 2)]
    hubs := [some { seen := some 1, conns := [(0, { cursor := 1, queue := [], ready := true, mode := .live })] }, some {}]
    clients := [{ at? := some 0, prev := some 0, last := 1, log := [1] }, {}] }

def staleDepth : Nat := 6

def unitTests : List (String × Bool) :=
  let behind : State Cl Unit :=
    { seen := some 3, conns := [(0, { cursor := 0, queue := [], ready := true, mode := .catching (some 0) })] }
  [("hub: an empty answer to a fetch waits for a wake before the store is asked again",
      ((step cfg behind (.fetched 0 [])).2.all fun | .fetch .. => false | _ => true)
        && ((step cfg (step cfg (step cfg behind (.fetched 0 [])).1 .wake).1 .wake).2.any
          fun | .fetch .. => true | _ => false)),
    ("hub: a hint while a read is out makes the hub read again once it is answered, though the "
      ++ "answer was short; a wake does not",
      let reading := (step cfg ({ seen := some 0 } : State Cl Unit) .hint).1
      let one := [{ seq := 1, body := () }]
      ((step cfg (step cfg reading .hint).1 (.read one)).2.any fun | .read 1 _ => true | _ => false)
        && ((step cfg (step cfg reading .wake).1 (.read one)).2.all fun | .read .. => false | _ => true)),
    ("hub: hints do not age a read still out, and a wake past patience asks it again",
      let reading := (step cfg ({ seen := some 0 } : State Cl Unit) .hint).1
      let hinted := [1, 2, 3, 4].foldl (fun s _ => (step cfg s .hint).1) reading
      (step cfg hinted .hint).2.isEmpty
        && ((List.range cfg.patience).foldl (fun (s, outs) _ => let (s, o) := step cfg s .wake; (s, outs ++ o))
          (reading, [])).2.any fun | .read .. => true | _ => false),
    ("hub: a hint while the head is read makes the hub read once it has the head",
      let asked := (step cfg ({} : State Cl Unit) .hint).1
      ((step cfg (step cfg asked .hint).1 (.head 3)).2.any fun | .read 3 _ => true | _ => false)),
    ("hub: a pull or an answer for a connection it does not hold is answered with a close",
      (step cfg ({} : State Cl Unit) (.pull 1)).2 == [.close 1]
        && (step cfg ({} : State Cl Unit) (.fetched 1 [])).2 == [.close 1])]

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
def feed : Feed String := { name := "events", payload := Jobs.Payload.text }

open Lanes.Db in
def feedTests : List (String × Bool) :=
  let empty := Db.empty feed.tables
  let ran : Except String (Bool × Nat × Nat × Bool × Int64 × List (Int64 × Int64 × String) × List Int64 × List (Feed.Event String)) := do
    let ((), db) ← (do feed.publish 10 "a"; feed.publish 5 "b"; feed.publish 7 "c").run empty
    let (before, _) ← feed.waiting.txn.run db
    let (two, db) ← (feed.sequence 2).run db
    let (rest, db) ← (feed.sequence 2).run db
    let (after, _) ← feed.waiting.txn.run db
    let (head, _) ← feed.head.txn.run db
    let (all, _) ← (feed.after 0 10).txn.run db
    let (one, _) ← (feed.after 1 1).txn.run db
    let (past, _) ← (feed.after 3 10).txn.run db
    pure (before, two, rest, after, head, all.map fun e => (e.seq, e.id, e.body), one.map (·.seq), past)
  let headEmpty := (feed.head.txn.run empty).toOption.map (·.1)
  let twice := ((do feed.publish 4 "x"; feed.publish 4 "y").run empty).toOption.isNone
  let idle := ((feed.sequence 5).run empty).toOption.map (·.1)
  [("feed: events written are numbered after the last in the order of their ids, a batch at a time, "
      ++ "read in order after a sequence, at most the limit, and the head is the last",
      ran.toOption == some (true, 2, 1, false, 3,
        [(1, 5, "b"), (2, 7, "c"), (3, 10, "a")], [2], [])),
    ("feed: an empty feed's head is 0, a sequence with nothing written numbers nothing, and an id "
      ++ "written twice aborts its transaction",
      headEmpty == some 0 && idle == some 0 && twice),
    ("feed: the sequencer numbers only when the store answered that an event waits",
      Feed.waits (W := String) (A := Unit) (.committed (.inr (.waiting true)))
        && !Feed.waits (W := String) (A := Unit) (.committed (.inr (.waiting false)))
        && !Feed.waits (W := String) (A := Unit) (.committed (.inr (.head 1)))
        && !Feed.waits (W := String) (A := Unit) (.committed (.inr (.events [])))
        && !Feed.waits (W := String) (A := Unit) (.committed (.inr (.numbered 1)))
        && !Feed.waits (W := String) (A := Unit) (.committed (.inl ()))
        && !Feed.waits (W := String) (A := Unit) (.failed .unavailable)
        && !Feed.waits (W := String) (A := Unit) .unknown)]

namespace Sequenced

open Lanes Lanes.Db

lanes_data inductive Req where
  | publish (body : String)
  | sequence (limit : Nat)
  deriving DecidableEq, Repr, Sample

/-- The store gives no id twice (`Ids.Supply.given_nodup`), so a write under an id already
written is not a call the search need try: it aborts. -/
def fresh (id : Int64) : Txn Bool := do
  let staged ← feed.staged.get [.int id]
  let numbered ← feed.rows.scan { table := feed.table, limit := 10 }
  return staged.isNone && !numbered.any (·.id == id)

def handler : Handler Req Unit where
  ids := 1
  txnAt c
    | .publish body => do
      if ← fresh (c.id 0) then feed.publish (c.id 0) body else .abort "the id was given before"
    | .sequence limit => discard <| feed.sequence limit

/-- The feed's events are numbered 1 to their count, none twice and none skipped. -/
def Contiguous (db : Db) : Prop :=
  let seqs := ((db.rows feed.table.name).filterMap feed.ofRow).map (·.seq.toInt)
  seqs.mergeSort (· ≤ ·) = (List.range seqs.length).map (Int.ofNat · + 1)

instance : DecidablePred Contiguous := fun _ => inferInstanceAs (Decidable (_ = _))

/-- Each event is numbered once: no id twice in the feed, and none both numbered and waiting. -/
def Once (db : Db) : Prop :=
  let ids := ((db.rows feed.table.name).filterMap feed.ofRow).map (·.id)
  let staged := ((db.rows feed.stagedTable.name).filterMap feed.stagedOfRow).map (·.id)
  ids.eraseDups.length = ids.length ∧ ids.all (!staged.contains ·)

instance : DecidablePred Once := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- From every database of at most `rows_max` rows whose feed is contiguous, a write and a
sequence of any batch keep it so. -/
def found (rows_max : Nat) : Find.Report :=
  let problem := Find.Problem.of handler
    [{ name := "the feed's events are numbered 1 to their count", holds := Contiguous },
      { name := "each event is numbered once", holds := Once }]
    feed.tables (pools := { ints := [0, 1, 2, 3], texts := ["a"] })
  Find.Problem.run { problem with rows_max }

end Sequenced

set_option compiler.extract_closed false in
def tests (_ : Unit) : List (String × Bool) := feedTests ++
  (let r := Sequenced.found 3
   [(s!"feed: from every database of three rows whose events are numbered 1 to their count, each "
      ++ s!"once, a write under a fresh id and a sequence keep them so ({r.states} databases)",
      r.found.isNone && r.status == .passed)]) ++
  let r := explore depth
  let a := explore aheadDepth aheadStart
  let t := explore staleDepth staleStart
  unitTests ++ [("hub: over two instances, either crashing, each client has every event since it last started "
      ++ "once and in order, no queue passes its bound, no transport holds two events, none is kept past the replay window, and with nothing new every "
      ++ "client still connected gets every event",
      r.bad.isNone && a.bad.isNone && t.bad.isNone),
    ("hub: the runs reach a slow connection closed, a client told to start again, events served "
      ++ "from the rows, a client ahead of its instance, one that moved and one that caught up and went "
      ++ "live; and one run gives both "
      ++ "clients every event",
      r.seen == everySeen
        && ok scripted && allGot scripted)]

end Tests.Hub
