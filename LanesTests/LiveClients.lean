/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Std.Data.HashSet

/-! Each client's share of live connections and watches (`Db.Live.Config.connsShare`,
`Db.Live.Config.watchesShare`: a session's, or the larger one of an address), checked over every run of the live machine on small instances: with
connections dropped, notifications lost, and the instance crashing, no client holds more than its
share, and whatever one client does, another that holds nothing opens a connection and watches.
A client not known (`Client.unknown`) is held only to the instance's limits. The same search with
the shares as large as the instance's limits finds a run where one client stops another, so the
check is not vacuous; and the indexed machine answers as the list one on every run.

Then the stream table (`Http.Live.StreamTable`) and the machine together, as `Live.Shell` drives
them through an inbox of one: streams let in by `POST` or from the cookie, their `.opened` or
`.watch` finding the inbox full, attached, their sockets closed, their handles closed and expired,
with `.gone` deferred while the inbox is full and sent by request threads and the timer, each a
step of its own, so they race as the shell's threads do. The table counts a client's
connections as the machine may still hold them (`StreamTable.accounted`), so the machine never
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
  { conns_max := 3, watches_per_conn_max := 2, watches_max := 3, conns_per_session_max := 2
    conns_per_peer_max := 2, watches_per_session_max := 2, watches_per_peer_max := 2, recheck_max := 1,
    log_max := 1 }

/-- The shares as large as the instance's limits: no share at all. -/
def uncapped : Config :=
  { capped with conns_per_session_max := 3, conns_per_peer_max := 3, watches_per_session_max := 3,
                watches_per_peer_max := 3 }

/-- Shares of one, under which client `u`, not known, opens up to the instance's limits. -/
def single : Config :=
  { capped with conns_per_session_max := 1, conns_per_peer_max := 1, watches_per_session_max := 1,
                watches_per_peer_max := 1 }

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

/-- No client with a share holds more than it. -/
def shareKept (cfg : Config) (s : State) : Bool :=
  [a, b, u].all fun k =>
    (cfg.connsShare k).all (connsOf s k ≤ ·.1) && (cfg.watchesShare k).all (watchesOf s k ≤ ·)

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
          | .opened c k => (cfg.connsShare k).any fun (cap, why) => o == [.full c why]
              && s.conns.length < cfg.conns_max && cap ≤ connsOf s k
          | .watch c q _ _ => o == [.share c q]
          | _ => false
        let uShared := match x with
          | .watch c q _ _ => o == [.share c q] && clientOf s c == some u
          | _ => false
        r := { r with
          sharesHit := r.sharesHit || shareHit
          unknownPast := r.unknownPast || cfg.conns_per_session_max < connsOf s' u
            || cfg.watches_per_session_max < watchesOf s' u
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

/-- A sender of `.gone c` on its way (`Live.Shell.tellGone`): a request's (`deferGone`, which does
not wait for room) or the timer's (which does), before or after it claims `c`. -/
structure Sender where
  c : Nat
  blocking : Bool
  claimed : Bool := false
  deriving Repr, BEq, Inhabited

/-- What the timer has yet to do in its turn, in order: send a `.gone` waiting, or end leases. -/
inductive TimerStep where
  | gone (s : Sender)
  | expire
  deriving Repr, BEq

/-- The table, the machine, the machine's inbox of at most one input, the next connection id, the
clock, the connections `.gone` was sent for; the requests' senders of `.gone`, the connections
whose `.opened` went in and whose `.watch` is yet to be sent, and the timer's turn. Each is its own
step, so the search interleaves them as the shell's threads may. -/
structure World where
  st : Live.StreamTable := {}
  m : State := {}
  inbox : List In := []
  next : Nat := 0
  now : Nat := 0
  sent : List Nat := []
  senders : List Sender := []
  watching : List Nat := []
  timer : List TimerStep := []

/-- What the search tells worlds apart by: the table's streams, waits, owners and handles, sorted. -/
def World.key (w : World) : String :=
  let sorted {α} (l : List (Nat × α)) := l.mergeSort (fun x y => x.1 ≤ y.1)
  let slots := sorted (w.st.active.toList.map fun (c, sl) => (c, reprStr sl.client, sl.headId, sl.handle))
  let gone := sorted (w.st.gone.toList.map fun (c, t) => (c, reprStr t))
  let owners := sorted (w.st.owners.toList.map fun (c, k) => (c, reprStr k))
  let held := (w.st.held.toList.map fun (k, n) => (reprStr k, n)).mergeSort (fun x y => x.1 ≤ y.1)
  let senders := (w.senders.map reprStr).mergeSort (· ≤ ·)
  reprStr (slots, gone, owners, held, w.m, w.inbox, w.next, w.now, w.sent, senders,
    w.watching.mergeSort (· ≤ ·), w.timer)

/-- Room for both clients, each at its share of one. -/
def roomy : Config := { conns_max := 2, conns_per_session_max := 1, conns_per_peer_max := 1 }

/-- Room for one stream: the second client's is one past `conns_max`. -/
def tight : Config := { roomy with conns_max := 1 }

def ids_max : Nat := 2
def lease_ms : Nat := 2

/-- How the shell sends `.gone`: as it does (claiming `c` first, and telling the table once sent);
or, for the refutations, telling the table nothing (`forgetful`), or not claiming, so that a sender
that saw `c` waiting sends it whoever else does (`unclaimed`). -/
inductive Shell where
  | faithful
  | forgetful
  | unclaimed
  deriving BEq

/-- One step of sender `s`: `none` while it waits for room in the inbox; else the world after it,
and the sender if it has more to do. -/
def Sender.step (sh : Shell) (w : World) (s : Sender) : Option (World × Option Sender) :=
  if !s.claimed then
    if sh == .unclaimed then
      if w.st.gone.contains s.c then some (w, some { s with claimed := true }) else some (w, none)
    else
      match w.st.claim s.c with
      | (true, st) => some ({ w with st }, some { s with claimed := true })
      | (false, _) => some (w, none)
  else if w.inbox.isEmpty then
    let st := if sh == .forgetful then { w.st with gone := w.st.gone.erase s.c } else w.st.told s.c
    some ({ w with inbox := [.gone s.c], st, sent := s.c :: w.sent }, none)
  else if s.blocking then none
  else some ({ w with st := w.st.unclaim s.c }, none)

/-- Let go of `c` on a request, which then sends `.gone` if it can (`deferGone`). -/
def letGo (w : World) (c : Nat) : World :=
  { w with senders := w.senders ++ [{ c, blocking := false }] }

structure Seen where
  share : Bool := false
  disconnected : Bool := false
  closed : Bool := false
  deferred : Bool := false
  expired : Bool := false
  /-- A stream let in whose `.opened` or `.watch` found the inbox full, and was let go. -/
  busy : Bool := false
  /-- A sender that found `c` claimed or told by another. -/
  raced : Bool := false
  /-- A stream refused at `conns_max`. -/
  full : Bool := false
  deriving Repr

def Seen.nothing : Seen := {}

def Seen.or (x y : Seen) : Seen :=
  ⟨x.share || y.share, x.disconnected || y.disconnected, x.closed || y.closed,
    x.deferred || y.deferred, x.expired || y.expired, x.busy || y.busy, x.raced || y.raced,
    x.full || y.full⟩

/-- `.opened c k` sent for a stream let in, and its `.watch` waits its turn; or, the inbox full,
the stream let go (`Live.Shell.tellOpened`). -/
def tellOpened (w : World) (c : Nat) (k : Client) : World × Seen :=
  if w.inbox.isEmpty then ({ w with inbox := [.opened c k], watching := w.watching ++ [c] }, Seen.nothing)
  else (letGo { w with st := w.st.evict c } c, { busy := true })

/-- Every step: a client's subscription let in (or refused) by `POST` or from its cookie, a
stream's `.watch` sent or, the inbox full, the stream let go, a stream attached, its socket
closed, its handle closed by its client, each sender of `.gone`, the timer, and the machine taking
its input. -/
def steps (cfg : Config) (sh : Shell) (w : World) : List (World × Seen) :=
  let refused (c : Nat) : Live.Shell.Room → World × Seen
    | .over .conns_max => ({ w with next := c + 1 }, { full := true })
    | .over _ => ({ w with next := c + 1 }, { share := true })
    | .ok => ({ w with next := c + 1 }, Seen.nothing)
  let creates := if w.next < ids_max then [a, b].flatMap fun k =>
      let c := w.next
      let posted := match w.st.createSub cfg c s!"h{c}" none k w.now 100 {} with
        | (.ok, st) =>
          if w.inbox.isEmpty then
            ({ w with st, inbox := [.opened c k], next := c + 1, watching := w.watching ++ [c] },
              Seen.nothing)
          else ({ w with st := st.rollbackSub c s!"h{c}", next := c + 1 }, { busy := true })
        | (.over why, _) => refused c (.over why)
        | (.taken, _) => ({ w with next := c + 1 }, Seen.nothing)
      let cookie := match w.st.hydrateStateless cfg c { handle := s!"h{c}", watches := [] } none k
          w.now 0 100 (some c) (registerHandle := false) with
        | (.ok, st) => tellOpened { w with st, next := c + 1 } c k
        | (.over why, _) => refused c (.over why)
      [posted, cookie]
    else []
  let watches := w.watching.map fun c =>
    let w := { w with watching := w.watching.erase c }
    if w.inbox.isEmpty then ({ w with inbox := [.watch c 0 span (ver 0)] }, Seen.nothing)
    else if w.st.active.contains c then (letGo { w with st := w.st.evict c } c, { busy := true })
    else (w, Seen.nothing)
  let perSlot := w.st.active.toList.flatMap fun (c, slot) =>
    let handle := slot.handle.getD ""
    (if slot.headId.isNone then
      [({ w with st := (w.st.attachSub handle none w.now 0 (some c)).2 }, Seen.nothing)]
      else [])
    ++ (if slot.headId.isSome then
      match w.st.disconnect c with
      | (some c', st) => [(letGo { w with st } c', { disconnected := true })]
      | (none, _) => []
      else [])
    ++ (match w.st.closeSub handle none with
      | (some c', st) => [(letGo { w with st } c', { closed := true })]
      | (none, _) => [])
  let senders := (List.range w.senders.length).filterMap fun i =>
    let s := w.senders[i]!
    let rest := w.senders.eraseIdx i
    (s.step sh w).map fun (w', more) =>
      let raced := !s.claimed && more.isNone
      ({ w' with senders := rest ++ more.toList }, { raced := raced })
  -- The timer's turn: the clock moves on and it sees what waits for `.gone`; then it sends each,
  -- blocking, and ends leases, sending `.gone` for each ended. It starts again once done.
  let timer := match w.timer with
    | [] =>
      if w.now < 4 then
        let waiting := w.st.waiting
        [({ w with now := w.now + 1
                   timer := waiting.map (fun c => .gone { c, blocking := true }) ++ [.expire] },
          { deferred := !waiting.isEmpty })]
      else []
    | .expire :: rest =>
      let ((stale, _), st) := w.st.expireCandidates (w.st.active.toList.map (·.1)).toArray lease_ms w.now
      [({ w with st, timer := stale.toList.map (fun c => .gone { c, blocking := true }) ++ rest },
        { expired := !stale.isEmpty })]
    | .gone s :: rest =>
      match s.step sh w with
      | some (w', more) =>
        [({ w' with timer := (more.map TimerStep.gone).toList ++ rest }, { raced := !s.claimed && more.isNone })]
      | none => []
  let machine := match w.inbox with
    | x :: rest => [({ w with m := (step cfg footprint w.m x).1, inbox := rest }, Seen.nothing)]
    | [] => []
  creates ++ watches ++ perSlot ++ senders ++ timer ++ machine

/-- What must hold of every world: the table accounts for each stream once (`accounted`); `.gone`
was sent for each connection at most once; and the machine, once it takes what waits in its
inbox, holds no more of a client's connections than the table counts. -/
def sound (cfg : Config) (w : World) : Bool :=
  let m := w.inbox.foldl (fun m x => (step cfg footprint m x).1) w.m
  w.st.accounted && w.sent.eraseDups.length == w.sent.length
    && [a, b].all fun k => connsOf m k ≤ w.st.clientConns k

structure Result where
  states : Nat
  /-- A world where an invariant fails, or the machine answered a stream the table let in `full`. -/
  bad : Option (String × World) := none
  seen : Seen := {}

def explore (sh : Shell := .faithful) (cfg : Config := roomy) : Result := Id.run do
  let mut visited : Std.HashSet String := {}
  let start : World := {}
  visited := visited.insert start.key
  let mut frontier := [start]
  let mut r : Result := { states := 1 }
  while !frontier.isEmpty do
    let mut next := []
    for w in frontier do
      for (w', seen) in steps cfg sh w do
        r := { r with seen := r.seen.or seen }
        let full := match w.inbox with
          | x :: _ => (step cfg footprint w.m x).2.any (· matches .full ..)
          | [] => false
        if full && w'.inbox.length < w.inbox.length then
          return { r with bad := some ("full", w) }
        if !sound cfg w' then return { r with bad := some ("unsound", w') }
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
  let forgetful := Table.explore .forgetful
  let unclaimed := Table.explore .unclaimed
  let tight := Table.explore (cfg := Table.tight)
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
    (s!"live clients: the stream table and the machine through an inbox of one, with streams let in by POST "
      ++ s!"and from the cookie, their `.opened` or `.watch` finding the inbox full and let go, attached, their "
      ++ s!"sockets closed, their handles closed, expired, and `.gone` deferred and sent by requests and the "
      ++ s!"timer racing: the table accounts for each stream once against one client, `.gone` is sent at most "
      ++ s!"once, and the machine never holds more of a client than the table counts nor answers a stream it "
      ++ s!"let in full ({table.states} states)",
      table.bad.isNone && table.seen.share && table.seen.disconnected && table.seen.closed
        && table.seen.deferred && table.seen.expired && table.seen.busy && table.seen.raced),
    (s!"live clients: the same with room for one stream: the other client's is refused at conns_max, and "
      ++ s!"the table and the machine agree ({tight.states} states)",
      tight.bad.isNone && tight.seen.full && tight.seen.disconnected && tight.seen.raced),
    (s!"live clients: a shell that sends `.gone` and does not tell the table breaks its accounting "
      ++ s!"(refuted after {forgetful.states} states)",
      forgetful.bad.any (·.1 == "unsound")),
    (s!"live clients: a shell whose senders of `.gone` do not claim the connection first sends it twice "
      ++ s!"(refuted after {unclaimed.states} states)",
      unclaimed.bad.any (·.1 == "unsound"))]

end LanesTests.LiveClients
