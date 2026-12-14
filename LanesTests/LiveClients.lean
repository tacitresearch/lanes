/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Std.Data.HashSet

/-! Each client's share of live connections and watches (`Db.Live.Config.conns_per_client_max`,
`watches_per_client_max`), checked over every run of the live machine on small instances: with
connections dropped, notifications lost, and the instance crashing, no client holds more than its
share, and whatever one client does, another that holds nothing opens a connection and watches.
A client not known (`Client.unknown`) is held only to the instance's limits. The same search with
the shares as large as the instance's limits finds a run where one client stops another, so the
check is not vacuous; and the indexed machine answers as the list one on every run.

Then the stream table (`Http.Live.StreamTable`) and the machine together, as `Live.Shell` drives
them through an inbox of one: streams let in, attached, closed (kept detached for the grace),
opened again on their handle, evicted and expired, with `.gone` deferred while the inbox is full.
The table counts a client's connections as the machine may still hold them, so the machine never
answers a stream the table let in `full`. -/

namespace LanesTests.LiveClients

open Lanes.Db Lanes.Db.Live

def footprint : Matcher where
  touches _ _ := true
  sees v k := k.xmax ≤ v.xmax
  atLeast v w := w.xmax ≤ v.xmax

def spec : IndexSpec :=
  { fp := footprint, readBuckets := fun _ => [.tableAll "t"], writeBuckets := fun _ => [.tableAll "t"] }

def a : Client := .session "a"
def b : Client := .peer Lanes.Ip.Addr.localhost
def u : Client := .unknown

/-- A shared connection count big enough for client `b`'s connection beside `a`'s share. -/
def capped : Config :=
  { conns_max := 3, watches_per_conn_max := 2, watches_max := 3, conns_per_client_max := 2
    watches_per_client_max := 2, recheck_max := 1, log_max := 1 }

/-- The shares as large as the instance's limits: no share at all. -/
def uncapped : Config := { capped with conns_per_client_max := 3, watches_per_client_max := 3 }

/-- Shares of one, under which client `u`, not known, opens up to the instance's limits. -/
def single : Config := { capped with conns_per_client_max := 1, watches_per_client_max := 1 }

/-- The version after `n` commits. -/
def ver (n : Nat) : Version := { xmin := n, xmax := n }

def span : List Span := [.wholeTable "t"]

structure Scenario where
  cfg : Config
  clients : List Client
  /-- The connection ids each client opens. -/
  ids : Client → List Nat
  /-- Commits and re-checks among the inputs. -/
  heard : Bool := true
  /-- Whether client `b`, holding nothing, must still be served: not by a client not known, which
  only the instance's limits hold, as they hold a crowd. -/
  isolated : Bool := true

/-- `a` opens 0, 1 and 2; `b` opens 3; `u` opens 4, 5 and 6. -/
def wide (k : Client) : List Nat := if k == a then [0, 1, 2] else if k == b then [3] else [4, 5, 6]

/-- What a client may send, and the faults: a connection gone, notifications lost, ticks; and
commits and re-checks when `heard`. -/
def Scenario.inputs (sc : Scenario) : List In :=
  sc.clients.flatMap (fun k => (sc.ids k).flatMap fun c =>
    [.opened c k, .watch c 0 span (ver 0), .watch c 1 span (ver 0), .unwatch c 0, .gone c])
    ++ [.lost (ver 0), .tick]
    ++ if sc.heard then [.commit (ver 1) [{ table := "t", cells := [] }], .recheck] else []

/-- No client whose shares are applied holds more than its share. -/
def shareKept (cfg : Config) (s : State) : Bool :=
  [a, b, u].all fun k => !k.shared ||
    connsOf s k ≤ cfg.conns_per_client_max && watchesOf s k ≤ cfg.watches_per_client_max

/-- Client `b`, holding nothing, opens a connection and watches on it. -/
def otherServed (cfg : Config) (s : State) : Bool :=
  connsOf s b != 0 ||
    let (s1, o1) := step cfg footprint s (.opened 3 b)
    o1.isEmpty && (step cfg footprint s1 (.watch 3 0 span (ver 0))).2.isEmpty

structure Result where
  states : Nat
  /-- A state reached where a share is passed. -/
  overShare : Option State := none
  /-- A state reached, by others alone, where `b` is stopped. -/
  blocked : Option State := none
  /-- An input on which the indexed machine answered otherwise. -/
  apart : Option (State × In) := none
  /-- A client whose shares are applied was answered `full` or `share` for its share. -/
  sharesHit : Bool := false
  /-- Client `u` held more connections, or watches, than a share. -/
  unknownPast : Bool := false
  /-- Client `u` was answered `share`. -/
  unknownShared : Bool := false

/-- Every run from the empty state of the scenario's inputs; a crash starts the instance again
from the empty state, so its runs are among these. The indexed machine is stepped beside the list
one. -/
def explore (sc : Scenario) : Result := Id.run do
  let cfg := sc.cfg
  let mut visited : Std.HashSet State := {}
  let start : State × IndexedState := ({}, {})
  visited := visited.insert start.1
  let mut frontier := [start]
  let mut r : Result := { states := 1 }
  while !frontier.isEmpty do
    let mut next := []
    for (s, is) in frontier do
      for x in sc.inputs do
        let (s', o) := step cfg footprint s x
        let (is', o') := Indexed.step cfg spec is x
        let held := (Indexed.liveLru is'.watches is'.lruFront is'.lruBack).filterMap fun (_, k) =>
          (is'.watches.get? k).map (Indexed.toWatch k)
        if o != o' || held != s'.watches || is'.conns.size != s'.conns.length
            || [a, b, u].any (fun k => is'.connsOf.getD k 0 != connsOf s' k
              || is'.watchesOf.getD k 0 != watchesOf s' k) then
          return { r with apart := some (s, x) }
        let shareHit := match x with
          | .opened c k => k.shared && o == [.full c]
              && s.conns.length < cfg.conns_max && cfg.conns_per_client_max ≤ connsOf s k
          | .watch c q _ _ => o == [.share c q]
          | _ => false
        let uShared := match x with
          | .watch c q _ _ => o == [.share c q] && clientOf s c == some u
          | _ => false
        r := { r with
          sharesHit := r.sharesHit || shareHit
          unknownPast := r.unknownPast || cfg.conns_per_client_max < connsOf s' u
            || cfg.watches_per_client_max < watchesOf s' u
          unknownShared := r.unknownShared || uShared }
        if !visited.contains s' then
          visited := visited.insert s'
          if !shareKept cfg s' then return { r with states := visited.size, overShare := some s' }
          if sc.isolated && !otherServed cfg s' then
            return { r with states := visited.size, blocked := some s' }
          next := (s', is') :: next
    frontier := next
  return { r with states := visited.size }

/-! ## The stream table and the machine together -/

namespace Table

open Lanes.Http

/-- The table, the machine, the machine's inbox of at most one input, the next connection id, the
clock, and the connections `.gone` was sent for. -/
structure World where
  st : Live.StreamTable := {}
  m : State := {}
  inbox : List In := []
  next : Nat := 0
  now : Nat := 0
  sent : List Nat := []

/-- What the search tells worlds apart by: the table's streams, waits, owners and handles, sorted. -/
def World.key (w : World) : String :=
  let sorted {α} (l : List (Nat × α)) := l.mergeSort (fun x y => x.1 ≤ y.1)
  let slots := sorted (w.st.active.toList.map fun (c, sl) => (c, reprStr sl.client, sl.headId, sl.handle))
  let gone := w.st.gone.toList.mergeSort (· ≤ ·)
  let owners := sorted (w.st.owners.toList.map fun (c, k) => (c, reprStr k))
  let parked := (w.st.parked.toList.map (·.1)).mergeSort (· ≤ ·)
  let detached := (w.st.detached.toList.map fun (h, d) => (h, reprStr d.client, d.at_ms)).mergeSort
    (fun x y => x.1 ≤ y.1)
  let held := (w.st.held.toList.map fun (k, n) => (reprStr k, n)).mergeSort (fun x y => x.1 ≤ y.1)
  reprStr (slots, gone, owners, parked, detached, held, w.m, w.inbox, w.next, w.now, w.sent)

def cfg : Config := { conns_max := 3, conns_per_client_max := 1 }

def ids_max : Nat := 4
def lease_ms : Nat := 4
def grace_ms : Nat := 1

/-- Whether the shell tells the table `.gone` was sent (`told`); a shell that only takes `c` from
`gone` is the refutation. -/
abbrev Faithful := Bool

/-- Send `.gone c` if the inbox has room; else `c` waits in `gone` for the timer. -/
def deferGone (ok : Faithful) (w : World) (c : Nat) : World :=
  if w.inbox.isEmpty then
    let st := if ok then w.st.told c w.now else { w.st with gone := w.st.gone.erase c }
    { w with inbox := [.gone c], st, sent := c :: w.sent }
  else w

structure Seen where
  share : Bool := false
  detached : Bool := false
  reopened : Bool := false
  reopenRefused : Bool := false
  deferred : Bool := false
  expired : Bool := false
  deriving Repr

def Seen.nothing : Seen := {}

def Seen.or (x y : Seen) : Seen :=
  ⟨x.share || y.share, x.detached || y.detached, x.reopened || y.reopened,
    x.reopenRefused || y.reopenRefused, x.deferred || y.deferred, x.expired || y.expired⟩

/-- A stream let in on connection `c`: the machine is told it opened, or, with the inbox full, it
is let go again. -/
def opened (ok : Faithful) (w : World) (st : Live.StreamTable) (c : Nat) (k : Client) : World :=
  if w.inbox.isEmpty then { w with st, inbox := [.opened c k], next := c + 1 }
  else deferGone ok { w with st := st.evict c, next := c + 1 } c

/-- Every step: a client's subscription let in (or refused), a stream attached, closed, a detached
handle opened again (or refused for want of room), a handle closed by its client, the timer, and the
machine taking its input. -/
def steps (ok : Faithful) (w : World) : List (World × Seen) :=
  let creates := if w.next < ids_max then [a, b].map fun k =>
      let c := w.next
      match w.st.createSub cfg c s!"h{c}" none k w.now 100 {} with
      | (.ok, st) =>
        if w.inbox.isEmpty then ({ w with st, inbox := [.opened c k], next := c + 1 }, Seen.nothing)
        else ({ w with st := st.rollbackSub c s!"h{c}", next := c + 1 }, Seen.nothing)
      | (.share, _) => ({ w with next := c + 1 }, { share := true })
      | _ => ({ w with next := c + 1 }, Seen.nothing)
    else []
  let perSlot := w.st.active.toList.flatMap fun (c, slot) =>
    let handle := slot.handle.getD ""
    (if slot.headId.isNone then
      [({ w with st := (w.st.attachSub cfg handle none slot.client w.next w.now 0 (some c)).2 }, Seen.nothing)]
      else [])
    ++ (if slot.headId.isSome then
      match w.st.disconnect c with
      | (some c', st) => [(deferGone ok { w with st } c', { detached := slot.handle.isSome })]
      | (none, _) => []
      else [])
    ++ (match w.st.closeSub handle none with
      | (some c', st) => [(deferGone ok { w with st } c', Seen.nothing)]
      | (none, _) => [])
  let perDetached := w.st.detached.toList.flatMap fun (h, d) =>
    (if w.next < ids_max then [b, d.client].eraseDups.map fun k =>
      match w.st.attachSub cfg h none k w.next w.now 0 (some w.next) with
      | (.reopened c k' _, st) => (opened ok w st c k', { reopened := true })
      | (.refused _, st) => ({ w with st }, { reopenRefused := true })
      | (_, st) => ({ w with st }, Seen.nothing)
      else [])
    ++ [({ w with st := (w.st.closeSub h none).2 }, Seen.nothing)]
  -- The timer: the clock moves on, leases and graces end, and `.gone` waiting is sent.
  let tick :=
    let w1 := { w with now := w.now + 1 }
    let ((stale, _), st) := w1.st.expireCandidates (w1.st.active.toList.map (·.1)).toArray lease_ms w1.now
    let w2 := { w1 with st := st.expireDetached grace_ms w1.now }
    let w3 := stale.foldl (deferGone ok) w2
    let w4 := w3.st.gone.toList.foldl (deferGone ok) w3
    [(w4, { expired := w.st.detached.size > w4.st.detached.size || !stale.isEmpty,
            deferred := !w.st.gone.isEmpty })]
  let machine := match w.inbox with
    | x :: rest => [({ w with m := (step cfg footprint w.m x).1, inbox := rest }, Seen.nothing)]
    | [] => []
  creates ++ perSlot ++ perDetached ++ (if w.now < 5 then tick else []) ++ machine

/-- What must hold of every world: the table accounts for each stream once (`accounted`); `.gone`
was sent for each connection at most once; and the machine, once it takes what waits in its
inbox, holds no more of a client's connections than the table counts. -/
def sound (w : World) : Bool :=
  let m := w.inbox.foldl (fun m x => (step cfg footprint m x).1) w.m
  w.st.accounted && w.sent.eraseDups.length == w.sent.length
    && [a, b].all fun k => connsOf m k ≤ w.st.clientConns k

structure Result where
  states : Nat
  /-- A world where an invariant fails, or the machine answered a stream the table let in `full`. -/
  bad : Option (String × World) := none
  seen : Seen := {}

def explore (ok : Faithful := true) : Result := Id.run do
  let mut visited : Std.HashSet String := {}
  let start : World := {}
  visited := visited.insert start.key
  let mut frontier := [start]
  let mut r : Result := { states := 1 }
  while !frontier.isEmpty do
    let mut next := []
    for w in frontier do
      for (w', seen) in steps ok w do
        r := { r with seen := r.seen.or seen }
        let full := match w.inbox with
          | x :: _ => (step cfg footprint w.m x).2.any (· matches .full _)
          | [] => false
        if full && w'.inbox.length < w.inbox.length then
          return { r with bad := some ("full", w) }
        if !sound w' then return { r with bad := some ("unsound", w') }
        let k := w'.key
        if !visited.contains k then
          visited := visited.insert k
          next := w' :: next
    frontier := next
  return { r with states := visited.size }

end Table

def tests (_ : Unit) : List (String × Bool) :=
  let alone := explore { cfg := capped, clients := [a], ids := wide }
  let both := explore { cfg := capped, clients := [a, b], heard := true
                        ids := fun k => if k == a then [0, 1] else [3] }
  let unknown := explore { cfg := single, clients := [u], ids := wide, isolated := false }
  let open_ := explore { cfg := uncapped, clients := [a], ids := wide }
  let table := Table.explore
  let forgetful := Table.explore (ok := false)
  [(s!"live clients: client a alone, with connections dropped and notifications lost, never passes its share, "
      ++ s!"and client b holding nothing still opens and watches ({alone.states} states)",
      alone.overShare.isNone && alone.blocked.isNone && alone.apart.isNone && alone.sharesHit),
    (s!"live clients: clients a and b together, with commits, re-checks and faults, keep their shares, and "
      ++ s!"the indexed machine answers as the list one ({both.states} states)",
      both.overShare.isNone && both.apart.isNone && both.sharesHit),
    (s!"live clients: a client not known is held only to the instance's limits: it holds past a share and is "
      ++ s!"never answered share ({unknown.states} states)",
      unknown.overShare.isNone && unknown.apart.isNone && unknown.unknownPast && !unknown.unknownShared),
    (s!"live clients: with shares as large as the instance's limits, client a alone stops client b "
      ++ s!"(refuted after {open_.states} states)",
      open_.blocked.isSome && open_.apart.isNone),
    (s!"live clients: the stream table and the machine through an inbox of one, with streams closed, kept "
      ++ s!"detached, opened again or refused for want of room, closed, expired and `.gone` deferred: the table "
      ++ s!"accounts for each stream once against one client, `.gone` is sent at most once, and the machine "
      ++ s!"never holds more of a client than the table counts nor answers a stream it let in full "
      ++ s!"({table.states} states)",
      table.bad.isNone && table.seen.share && table.seen.detached && table.seen.reopened
        && table.seen.reopenRefused && table.seen.deferred && table.seen.expired),
    (s!"live clients: a shell that sends `.gone` and does not tell the table breaks its accounting "
      ++ s!"(refuted after {forgetful.states} states)",
      forgetful.bad.any (·.1 == "unsound"))]

end LanesTests.LiveClients
