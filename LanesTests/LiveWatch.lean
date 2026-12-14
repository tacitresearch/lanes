/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Std.Data.HashSet

/-! Live watches (`Db.Live.step`) on one instance over a store of two tables, with clients that refetch, and with notifications lost and late, the instance crashing and connections dropped, checked over every run. -/

namespace LanesTests.LiveWatch

open Lanes.Db Lanes.Db.Live

abbrev Cl := Nat
abbrev Qy := Nat

inductive Tbl where
  | a
  | b
  deriving DecidableEq, Hashable, Repr

abbrev Server := State

def Tbl.name : Tbl → String
  | .a => "a"
  | .b => "b"

/-- Whom client `c`'s connection is counted against. -/
def who (c : Cl) : Live.Client := .session (toString c)

/-- The version after `n` commits, one after another. -/
def ver (n : Nat) : Version := { xmin := n, xmax := n }

def rd (ts : List Tbl) : List Span := ts.map (.wholeTable ·.name)

def wr (ts : List Tbl) : List Change := ts.map fun t => { table := t.name, cells := [] }

def touches (w r : List Tbl) : Bool := w.any r.contains

def footprint : Matcher where
  touches w r := w.any fun c => r.any c.meets
  sees v k := k.xmax ≤ v.xmax
  atLeast v w := w.xmax ≤ v.xmax

structure Bounds where
  cfg : Config
  commits_max : Nat
  /-- Notifications lost or noticed lost, crashes and connections dropped, together. -/
  faults_max : Nat
  /-- Fetches a client starts on its own, beside those it is told to make. -/
  refreshes_max : Nat
  /-- Live connections a client opens. -/
  opens_max : Nat
  /-- The clients that act; client 1 watches only query 0. -/
  clients : List Cl
  deriving Repr

def cfg : Config := { conns_max := 2, watches_per_conn_max := 2, watches_max := 2, recheck_max := 1, log_max := 1 }

/-- One client, with a fault of every kind, and opening its connection again after one. -/
def faulty : Bounds :=
  { cfg, commits_max := 2, faults_max := 1, refreshes_max := 0, opens_max := 2, clients := [0] }

/-- One client, two fetches of a query out at once. -/
def refreshing : Bounds := { faulty with commits_max := 1, faults_max := 0, refreshes_max := 1, opens_max := 1 }

/-- Two clients, client 0 over `watches_per_conn_max` and client 1 over `watches_max`. -/
def crowded : Bounds :=
  { refreshing with cfg := { cfg with watches_per_conn_max := 1, watches_max := 1 }, refreshes_max := 0
                    clients := [0, 1] }

def scenarios : List (String × Bounds) :=
  [("one client with a fault", faulty), ("one client fetching twice at once", refreshing),
    ("two clients over the bounds", crowded)]

/-- The nightly versions (`LanesTests/Large.lean`). -/
def largeScenarios : List (String × Bounds) :=
  [("one client with two faults", { faulty with faults_max := 2 }),
    ("one client with a fault, fetching twice at once", { faulty with refreshes_max := 1 }),
    ("two clients over the bounds, two commits", { crowded with commits_max := 2 })]

/-- The tables' values after each commit; the version of a response is its index. -/
abbrev Db := Nat × Nat

def answer : Qy → Db → Nat × Nat
  | 0, (a, _) => (a, 0)
  | _, (a, b) => if b % 2 = 1 then (b, a) else (b, 0)

/-- What the query reads: `1` reads `a` only while `b` is odd. -/
def reads : Qy → Db → List Tbl
  | 0, _ => [.a]
  | _, (_, b) => if b % 2 = 1 then [.b, .a] else [.b]

structure Fetch where
  q : Qy
  v : Nat
  deriving DecidableEq, Hashable, Repr

structure Watching where
  /-- The version and answer it shows. -/
  shown : Option (Nat × (Nat × Nat)) := none
  inflight : Nat := 0
  /-- Told while a fetch was out: fetch again when it is answered. -/
  again : Bool := false
  deriving DecidableEq, Hashable, Repr

structure Client where
  live : Bool := false
  opens : Nat := 0
  qs : List Watching := [{}, {}]
  /-- Watches sent and not yet taken by the server, in order; a newer one of a query replaces it. -/
  ups : List (Qy × List Tbl × Nat) := []
  /-- Answers on their way back, in any order. -/
  answers : List Fetch := []
  /-- For each query, what the client last watched it under on this connection: a response whose
  reads it covers is not watched again (`lanes-rewatch`). -/
  sent : List (Option (List Tbl)) := [none, none]
  deriving DecidableEq, Hashable, Repr

/-- Whether reads watched cover new ones: every table read is among them. -/
def covers (old new : List Tbl) : Bool := new.all old.contains

structure World where
  history : List Db := [(0, 0)]
  /-- At its start the server reads the version, as it does after notifications are lost. -/
  server : Option Server := some { heardSince := some (ver 0) }
  /-- Notifications on their way, in the order of their commits, as PostgreSQL sends them. -/
  notes : List (Nat × List Tbl) := []
  clients : List Client := [{}, {}]
  faults : Nat := 0
  refreshes : Nat := 0
  /-- For each client and query, the ticks since a commit touched what it shows and it was not
  told since, while the server holds its watch; counted from when it was first watched, if later. -/
  owed : List (Option Nat) := [none, none, none, none]
  /-- A client took a response older than the one it showed. -/
  wentBack : Bool := false
  /-- The server was told notifications were lost, and has not ticked since. -/
  noticed : Bool := false
  /-- A tick after notifications were noticed lost did not tell every watch held. -/
  lostSlow : Bool := false
  /-- The last commit whose notification reached the server, or was noticed lost. -/
  heardUpTo : Nat := 0
  /-- Commits whose notification was lost and nobody noticed. -/
  silent : List Nat := []
  /-- A watch first held whose version missed a commit heard that touched it was not marked. -/
  slowMark : Bool := false
  deriving DecidableEq, Hashable, Repr

structure Seen where
  rechecked : Bool := false
  logged : Bool := false
  resynced : Bool := false
  refusedConn : Bool := false
  refusedAll : Bool := false
  /-- A watch that came after its connection was gone. -/
  refusedGone : Bool := false
  /-- A watch marked at once because its version is older than what the server last read after a
  loss, or than a commit dropped from its log. -/
  floored : Bool := false
  rejected : Bool := false
  coalesced : Bool := false
  late : Bool := false
  evicted : Bool := false
  /-- A watch held waited one tick short of `interval`. -/
  waited : Bool := false
  /-- A response whose reads the watch covered was not watched again. -/
  kept : Bool := false
  deriving DecidableEq, Repr

def everySeen : Seen := ⟨true, true, true, true, true, true, true, true, true, true, true, true, true⟩

def Seen.or (a b : Seen) : Seen :=
  ⟨a.rechecked || b.rechecked, a.logged || b.logged, a.resynced || b.resynced,
    a.refusedConn || b.refusedConn, a.refusedAll || b.refusedAll, a.refusedGone || b.refusedGone,
    a.floored || b.floored, a.rejected || b.rejected, a.coalesced || b.coalesced, a.late || b.late,
    a.evicted || b.evicted, a.waited || b.waited, a.kept || b.kept⟩

variable (bd : Bounds)

def World.n (w : World) : Nat := w.history.length - 1

def World.db (w : World) (v : Nat) : Db := w.history.getD v (0, 0)

def World.client (w : World) (c : Cl) : Client := w.clients.getD c {}

def World.setClient (w : World) (c : Cl) (k : Client) : World := { w with clients := w.clients.set c k }

def slot (c : Cl) (q : Qy) : Nat := 2 * c + q

/-- Client 0 watches both queries, client 1 only the first. -/
def queries : Cl → List Qy
  | 0 => [0, 1]
  | _ => [0]

def World.owes (w : World) (c : Cl) (q : Qy) : Option Nat := w.owed.getD (slot c q) none

def World.setOwed (w : World) (c : Cl) (q : Qy) (o : Option Nat) : World :=
  { w with owed := w.owed.set (slot c q) o }

def Client.at (k : Client) (q : Qy) : Watching := k.qs.getD q {}

def Client.set (k : Client) (q : Qy) (x : Watching) : Client := { k with qs := k.qs.set q x }

def holds (w : World) (c : Cl) (q : Qy) : Bool :=
  w.server.any fun s => s.watches.any (Watch.is c q)

/-- The client sends a fetch, which answers at a commit at or after this one: what it owed is
paid. -/
def fetch (w : World) (c : Cl) (q : Qy) : World :=
  let k := w.client c
  let x := k.at q
  if x.inflight < 2 then
    (w.setClient c { k.set q { x with inflight := x.inflight + 1 } with
      answers := k.answers ++ [{ q, v := w.n }] }).setOwed c q none
  else w

/-- Told to refetch `q`: now, or once the fetch out is answered. -/
def told (w : World) (c : Cl) (q : Qy) : World :=
  let w := w.setOwed c q none
  let k := w.client c
  let x := k.at q
  if x.inflight = 0 then fetch w c q else w.setClient c (k.set q { x with again := true })

/-- The server's outputs, carried to live clients at once and in order. -/
def deliver (w : World) (seen : Seen) : Out → World × Seen
  | .changed c qs => if (w.client c).live then (qs.foldl (fun w q => told w c q) w, seen) else (w, seen)
  | .resync c =>
    if (w.client c).live then ((queries c).foldl (fun w q => told w c q) w, { seen with resynced := true })
    else (w, seen)
  | .refused _ _ | .share _ _ | .full .. => (w, seen)

def input (w : World) (x : In) (seen : Seen := {}) : World × Seen :=
  match w.server with
  | none => (w, seen)
  | some s =>
    let (s', outs) := step bd.cfg footprint s x
    let w := { w with server := some s' }
    outs.foldl (fun (w, seen) o => deliver w seen o) (w, seen)

/-- A commit writing table `t`: each watch held whose client shows what it touched owes a tell. -/
def commit (w : World) (t : Tbl) : World :=
  let (a, b) := w.db w.n
  let db := match t with | .a => (a + 1, b) | .b => (a, b + 1)
  let notes := if w.server.isSome then w.notes ++ [(w.n + 1, [t])] else w.notes
  let w := { w with history := w.history ++ [db], notes }
  [0, 1].foldl (fun w c => (queries c).foldl (fun w q =>
    match ((w.client c).at q).shown with
    | some (v, _) =>
      if holds w c q && (reads q (w.db v)).contains t && (w.owes c q).isNone then w.setOwed c q (some 0)
      else w
    | none => w) w) w

def note (w : World) : World × Seen :=
  match w.notes with
  | [] => (w, {})
  | (k, ws) :: rest =>
    let late := k < w.n
    let dirty := w.server.any fun s => s.watches.any fun x => x.dirty && footprint.touches (wr ws) x.reads
    let evicted := w.server.any fun s => bd.cfg.log_max ≤ s.log.length
    input bd { w with notes := rest, heardUpTo := max w.heardUpTo k } (.commit (ver k) (wr ws)) { late, coalesced := dirty, evicted }

/-- A tick, after a re-check when `re`: what it tells pays what was owed, and only a re-check
counts towards `interval`. -/
def tick (w : World) (re : Bool) : World × Seen :=
  match w.server with
  | none => (w, {})
  | some s0 =>
    let s := if re then (step bd.cfg footprint s0 .recheck).1 else s0
    let clean := s0.watches.filter (!·.dirty) |>.map fun x => (x.conn, x.query)
    let owedClean := clean.any fun (c, q) => (w.owes c q).isSome && !s.lost
    let outs := (step bd.cfg footprint s .tick).2
    let names := fun (x : Watch) => outs.any fun
      | .resync c => c == x.conn
      | .changed c qs => c == x.conn && qs.contains x.query
      | .refused .. | .share .. | .full .. => false
    let slow := w.noticed && !s.watches.all names
    let owed := if re then w.owed.map (·.map (· + 1)) else w.owed
    let (w', seen) := input bd { w with server := some s, owed, noticed := false
                                        lostSlow := w.lostSlow || slow } .tick
    let paid := clean.any fun (c, q) => (w.owes c q).isSome && (w'.owes c q).isNone
    let waited := w'.owed.any (· == some (bd.cfg.interval - 1))
    (w', { seen with rechecked := re && owedClean && paid, waited })

/-- A response arrives: taken unless older than what is shown, then watched under what it read. -/
def arrive (w : World) (c : Cl) (i : Nat) : World × Seen :=
  let k := w.client c
  match k.answers[i]? with
  | none => (w, {})
  | some f =>
    let x := k.at f.q
    let had := x.shown.map (·.1)
    let take := accepts footprint (had.map ver) (ver f.v)
    let x := { x with inflight := x.inflight - 1 }
    let x := if take then { x with shown := some (f.v, answer f.q (w.db f.v)) } else x
    let k := { k.set f.q x with answers := k.answers.eraseIdx i }
    let rs := reads f.q (w.db f.v)
    let watched := (k.sent.getD f.q none).any (covers · rs)
    let k := if take && k.live && !watched then
      { k with ups := k.ups.filter (·.1 != f.q) ++ [(f.q, rs, f.v)], sent := k.sent.set f.q (some rs) } else k
    let w := { w.setClient c k with wentBack := w.wentBack || (take && had.any (f.v < ·)) }
    let w := if x.again && x.inflight = 0 then fetch (w.setClient c ((w.client c).set f.q { x with again := false })) c f.q else w
    (w, { rejected := !take, kept := take && k.live && watched })

/-- What commit `k` wrote. -/
def World.wrote (w : World) (k : Nat) : List Tbl :=
  let (a, b) := w.db (k - 1)
  let (a', b') := w.db k
  (if a != a' then [.a] else []) ++ (if b != b' then [.b] else [])

/-- Whether a commit after `v` wrote what the query read at `v`. -/
def World.stale (w : World) (q : Qy) (v : Nat) : Bool :=
  (List.range (w.n - v)).any fun i => touches (w.wrote (v + i + 1)) (reads q (w.db v))

/-- The server takes the client's first watch sent, which may come after its connection is gone.
A watch first held whose client shows a version a later commit touched owes a tell from now. -/
def up (w : World) (c : Cl) : World × Seen :=
  let k := w.client c
  match k.ups with
  | [] => (w, {})
  | (q, rs, v) :: rest =>
    let fresh := !holds w c q
    let seen : Seen := match w.server with
      | none => {}
      | some s =>
        let clean := !(s.watches.any fun x => x.is c q && x.dirty)
        let hit := s.log.any fun (n, ws) => !footprint.sees (ver v) n && footprint.touches ws (rd rs)
        { logged := clean && hit, floored := clean && !hit && missed footprint s (rd rs) (ver v)
          refusedGone := fresh && !(clientOf s c).isSome
          refusedConn := fresh && (clientOf s c).isSome && bd.cfg.watches_per_conn_max ≤ held s c
          refusedAll := fresh && (clientOf s c).isSome && held s c < bd.cfg.watches_per_conn_max
            && bd.cfg.watches_max ≤ s.watches.length }
    let (w, seen) := input bd (w.setClient c { k with ups := rest }) (.watch c q (rd rs) (ver v)) seen
    let shows := ((w.client c).at q).shown.map (·.1)
    let missedHeard := (List.range (w.heardUpTo - v)).any fun i =>
      !w.silent.contains (v + i + 1) && touches (w.wrote (v + i + 1)) rs
    let marked := w.server.any fun s => s.lost || s.watches.any fun x => x.is c q && x.dirty
    let w := { w with slowMark := w.slowMark || (fresh && holds w c q && missedHeard && !marked) }
    let w := if fresh && holds w c q && (shows.any (w.stale q ·) || (w.owes c q).isSome)
      then w.setOwed c q (some 0) else w
    (w, seen)

/-- A client opens its live connection, and refetches everything, those with a fetch out once it is
answered, since what it was sent before may be older than what it shows. -/
def openLive (w : World) (c : Cl) : World :=
  let k := w.client c
  let w := (input bd (w.setClient c { k with live := true, opens := k.opens + 1, sent := [none, none] }) (.opened c (who c))).1
  (queries c).foldl (fun w q => told w c q) w

def unheld (w : World) (c : Cl) : World := [0, 1].foldl (fun w q => w.setOwed c q none) w

def dropLive (w : World) (c : Cl) : World :=
  let k := w.client c
  let w := unheld (w.setClient c { k with live := false }) c
  let w := { w with faults := w.faults + 1 }
  (input bd w (.gone c)).1

def crash (w : World) : World :=
  let w := { w with server := none, faults := w.faults + 1, notes := [], noticed := false
                    clients := w.clients.map fun k => { k with live := false } }
  unheld (unheld w 0) 1

/-- A notification lost, and nobody noticed. -/
def dropNote (w : World) (i : Nat) : World :=
  { w with notes := w.notes.eraseIdx i, faults := w.faults + 1, silent := w.silent ++ (w.notes[i]?.map (·.1)).toList }

def next (w : World) : List (World × Seen) :=
  let cls := bd.clients
  let noFault := fun (v : World) => (v, ({} : Seen))
  (if w.n < bd.commits_max then [noFault (commit w .a), noFault (commit w .b)] else [])
    ++ [tick bd w true, tick bd w false]
    ++ (if w.notes.isEmpty then [] else [note bd w])
    ++ (if w.faults < bd.faults_max then
          (List.range w.notes.length).map (fun i => noFault (dropNote w i))
          ++ (List.range w.notes.length).map (fun i =>
            input bd { w with notes := w.notes.eraseIdx i, faults := w.faults + 1, noticed := w.server.isSome,
                              heardUpTo := w.n }
              (.lost (ver w.n)))
          ++ (if w.server.isSome then [noFault (crash w)] else [])
          ++ cls.filterMap fun c => if (w.client c).live then some (noFault (dropLive bd w c)) else none
        else [])
    ++ (if w.server.isNone then [noFault { w with server := some { heardSince := some (ver w.n) }, heardUpTo := w.n }] else [])
    ++ cls.flatMap fun c =>
      let k := w.client c
      (if !k.live && k.opens < bd.opens_max && w.server.isSome then [noFault (openLive bd w c)] else [])
      ++ (if w.refreshes < bd.refreshes_max then
            (queries c).filterMap fun q =>
              if (k.at q).inflight < 2 then some (noFault (fetch { w with refreshes := w.refreshes + 1 } c q)) else none
          else [])
      ++ (List.range k.answers.length).map (arrive w c)
      ++ (if k.ups.isEmpty then [] else [up bd w c])

/-- No client took a response older than the one it showed. -/
def versionsForward (w : World) : Bool := !w.wentBack

/-- A watch first held whose version missed a commit that wrote what it reads, whose notification
reached the server or was noticed lost, is marked to be told at once. -/
def markedAtOnce (w : World) : Bool := !w.slowMark

/-- Every watch the server holds is of a client whose connection is open. -/
def noOrphans (w : World) : Bool :=
  w.server.all fun s => s.watches.all fun x => (w.client x.conn).live

/-- The first tick after notifications were noticed lost tells every watch held. -/
def resyncsAfterLoss (w : World) : Bool := !w.lostSlow

/-- A watch the server holds is told within `interval` re-checks of a commit that touched what its
client shows, or of when it was first watched, if later. -/
def toldInTime (w : World) : Bool :=
  [0, 1].all fun c => [0, 1].all fun q =>
    !holds w c q || (w.owes c q).all (· < bd.cfg.interval)

/-- A watch held whose client shows the version it last sent, fetches nothing, and was not told of a
commit still in the server's log that touched what it shows, is marked to be told. -/
def prompt (w : World) : Bool :=
  w.server.all fun s => bd.clients.all fun c => (queries c).all fun q =>
    let k := w.client c
    let x := k.at q
    match x.shown with
    | none => true
    | some (v, _) =>
      let current := holds w c q && k.live && !k.ups.any (·.1 == q) && x.inflight = 0
      let missedOne := s.log.any fun (n, ws) => v < n.xmax && footprint.touches ws (rd (reads q (w.db v)))
      !(current && missedOne) || s.lost
        || s.watches.any fun x => x.is c q && x.dirty

/-- The server holds at most `watches_max` watches, at most `watches_per_conn_max` of a
connection, and at most `log_max` commits. -/
def bounded (w : World) : Bool :=
  w.server.all fun s =>
    s.watches.length ≤ bd.cfg.watches_max && s.log.length ≤ bd.cfg.log_max
      && [0, 1].all fun c => held s c ≤ bd.cfg.watches_per_conn_max

def ok (w : World) : Bool :=
  versionsForward w && resyncsAfterLoss w && markedAtOnce w && noOrphans w && toldInTime bd w && prompt bd w
    && bounded bd w

structure Result where
  states : Nat
  bad : Option World
  seen : Seen
  frontier : List World := []

def explore (start : World := {}) (levels_max : Nat := 1000000) : Result := Id.run do
  let mut visited : Std.HashSet World := {}
  visited := visited.insert start
  let mut frontier := [start]
  let mut seen : Seen := {}
  for _ in [0:levels_max] do
    if frontier.isEmpty then break
    let mut next' := []
    for w in frontier do
      for (v, s) in next bd w do
        seen := seen.or s
        if !visited.contains v then
          if !ok bd v then return { states := visited.size, bad := some v, seen }
          visited := visited.insert v
          next' := v :: next'
    frontier := next'
  return { states := visited.size, bad := none, seen, frontier }

def Seen.all (s : Seen) : Bool := s == everySeen

def unitTests : List (String × Bool) :=
  let watchOf (c q : Nat) (ts : List Tbl) (v : Nat) : In := .watch c q (rd ts) (ver v)
  let commitOf (cfg : Config) (s : Server) (k : Nat) (ts : List Tbl) : Server :=
    Lanes.Db.Live.commit cfg footprint s (ver k) (wr ts)
  let one : Server :=
    { conns := [⟨0, who 0⟩, ⟨1, who 1⟩], heardSince := some (ver 0), watches := [{ conn := 0, query := 0, reads := rd [.a], dirty := false }] }
  let two := (step cfg footprint one (watchOf 0 1 [.b] 0)).1
  let dirtyAfter (s : Server) (v : Nat) : Bool :=
    (step cfg footprint s (watchOf 1 1 [.b] v)).1.watches.any fun w => w.conn == 1 && w.dirty
  [("live: a connection's watch past watches_per_conn_max is refused, one past watches_max, and one "
      ++ "from a connection not open, or gone",
      (step { cfg with watches_per_conn_max := 1 } footprint one (watchOf 0 1 [.b] 0)).2 == [.refused 0 1]
        && (step cfg footprint two (watchOf 1 0 [.a] 0)).2 == [.refused 1 0]
        && (step cfg footprint { one with conns := [⟨0, who 0⟩] } (watchOf 1 0 [.a] 0)).2 == [.refused 1 0]
        && (step cfg footprint (step cfg footprint one (.gone 1)).1 (watchOf 1 0 [.a] 0)).2 == [.refused 1 0]),
    ("live: a connection past conns_max is answered full",
      let first : Server := { one with conns := [⟨0, who 0⟩] }
      (step { cfg with conns_max := 1 } footprint first (.opened 1 (who 1))).2 == [.full 1 .conns_max]
        && (step cfg footprint first (.opened 1 (who 1))).2 == [] && (step cfg footprint first (.opened 0 (who 0))).2 == []),
    ("live: a session's connection past conns_per_session_max and an address's past conns_per_peer_max "
      ++ "are answered full with the limit, and a watch past its share answered share, each at the bound and "
      ++ "one past it, while another client's are taken; a client not known is held only to conns_max",
      let shares : Config := { cfg with conns_max := 8, watches_max := 8, conns_per_session_max := 1,
                                        conns_per_peer_max := 2, watches_per_session_max := 1,
                                        watches_per_peer_max := 2 }
      let a : Live.Client := .session "a"
      let b : Live.Client := .session "b"
      let p : Live.Client := .peer Lanes.Ip.Addr.localhost
      let run (s : Server) (xs : List In) : Server × List Out :=
        xs.foldl (fun (s, o) x => let (s', o') := step shares footprint s x; (s', o ++ o')) (s, [])
      let (s1, o1) := run { heardSince := some (ver 0) } [.opened 0 a, .opened 1 a, .opened 2 b]
      let (s2, o2) := run s1 [.opened 3 p, .opened 4 p, .opened 5 p]
      let (s3, o3) := run s2 [watchOf 0 0 [.a] 0, watchOf 0 1 [.a] 0, watchOf 2 0 [.a] 0]
      let (s4, o4) := run s3 [watchOf 3 0 [.a] 0, watchOf 4 0 [.a] 0, watchOf 3 1 [.a] 0]
      let (s5, o5) := run s4 [.opened 6 .unknown, .opened 7 .unknown]
      o1 == [.full 1 .conns_per_session_max] && connsOf s1 a == 1 && connsOf s1 b == 1
        && o2 == [.full 5 .conns_per_peer_max] && connsOf s2 p == 2
        && o3 == [.share 0 1] && watchesOf s3 a == 1 && watchesOf s3 b == 1
        && o4 == [.share 3 1] && watchesOf s4 p == 2
        && o5 == [] && connsOf s5 .unknown == 2),
    ("live: a watch made again keeps its place and stays dirty, under what it now reads",
      let s := (step cfg footprint (commitOf cfg two 1 [.a]) (watchOf 0 0 [.b] 1)).1
      s.watches.map (fun w => (w.query, w.reads, w.dirty)) == [(0, rd [.b], true), (1, rd [.b], false)]),
    ("live: a watch made after a commit it did not see, which wrote what it reads, is dirty at once; "
      ++ "after one it saw, it is not",
      let heard := commitOf cfg one 3 [.b]
      dirtyAfter heard 2 && !dirtyAfter heard 3),
    ("live: a commit heard after a watch whose version saw it marks the watch when it wrote what "
      ++ "the watch reads, and a tick tells it; one that wrote something else does not",
      let watching := (step cfg footprint one (watchOf 1 1 [.b] 3)).1
      let late := commitOf cfg watching 3 [.b]
      let apart := commitOf cfg watching 3 [.a]
      (step cfg footprint late .tick).2 == [.changed 1 [1]]
        && (step cfg footprint apart .tick).2 == [.changed 0 [0]]),
    ("live: a watch whose version is older than the one read after a loss, or than a commit dropped "
      ++ "from the log, is dirty at once; before any version is read, every one is",
      let s := { one with watches := [] }
      dirtyAfter { s with heardSince := some (ver 4) } 3 && !dirtyAfter { s with heardSince := some (ver 4) } 4
        && dirtyAfter { s with dropped := some (ver 4) } 3 && !dirtyAfter { s with dropped := some (ver 4) } 4
        && dirtyAfter { s with heardSince := none } 9
        && (commitOf { cfg with log_max := 1 } (commitOf { cfg with log_max := 1 } s 5 [.a]) 6 [.a]).dropped
          == some (ver 5)),
    ("live: a re-check marks the first recheck_max watches, and a tick tells every marked one, one output a "
      ++ "connection, and moves them to the end in order",
      let three : Server := { one with watches := [⟨0, 0, rd [.a], false⟩, ⟨1, 0, rd [.b], false⟩, ⟨0, 1, rd [.b], true⟩] }
      let (s, outs) := step cfg footprint (step cfg footprint three .recheck).1 .tick
      outs == [.changed 0 [0, 1]] && s.watches.map (fun w => (w.conn, w.query, w.dirty))
        == [(1, 0, false), (0, 0, false), (0, 1, false)]),
    ("live: a tick with no re-check tells only the watches a commit marked",
      let three : Server := { one with watches := [⟨0, 0, rd [.a], false⟩, ⟨1, 0, rd [.b], false⟩, ⟨0, 1, rd [.b], true⟩] }
      (step cfg footprint three .tick).2 == [.changed 0 [1]]),
    ("live: after notifications are lost, the next tick resyncs every connection, those that watch "
      ++ "after the loss included",
      let s := (step cfg footprint (step cfg footprint one (.lost (ver 0))).1 (watchOf 1 0 [.a] 0)).1
      (step cfg footprint s .tick).2 == [.resync 0, .resync 1]),
    ("live: the log keeps the last log_max commits, and a connection gone leaves no watch",
      let s := [1, 2, 3].foldl (fun s k => commitOf { cfg with log_max := 2 } s k [.a]) one
      s.log.map (·.1) == [ver 2, ver 3] && (step cfg footprint two (.gone 0)).1.watches.isEmpty),
    ("live: a client takes a first response, and no response older than the one it shows",
      accepts footprint none (ver 0) && accepts footprint (some (ver 2)) (ver 2)
        && !accepts footprint (some (ver 2)) (ver 1)),
    ("live: Indexed.step matches the list reference step on every input kind (including unwatch and bucketed commits)",
      let spec : IndexSpec :=
        { fp := footprint, readBuckets := fun rs => (rs.flatMap Span.buckets).eraseDups
          writeBuckets := fun ws => (ws.flatMap Change.buckets).eraseDups }
      let trace : List In :=
        [.lost (ver 0), .opened 0 (who 0), .opened 1 (who 1),
         watchOf 0 0 [.a] 0, watchOf 0 1 [.b] 0, watchOf 1 0 [.a, .b] 0,
         .commit (ver 1) (wr [.a]), .tick,
         watchOf 0 0 [.b] 1, .unwatch 0 1,
         .commit (ver 2) (wr [.b]), .recheck, .tick,
         .gone 1, .commit (ver 3) (wr [.a, .b]), .tick]
      let runBoth := trace.foldl (fun (acc : Bool × Server × IndexedState) inp =>
        let (ok, s, is) := acc
        let (s', os) := step cfg footprint s inp
        let (is', oi) := Indexed.step cfg spec is inp
        let iWatches := (Indexed.liveLru is'.watches is'.lruFront is'.lruBack).filterMap fun (_, k) =>
          (is'.watches.get? k).map (Indexed.toWatch k)
        let ok' := ok && os == oi && iWatches == s'.watches
          && is'.log == s'.log && is'.lost == s'.lost
          && is'.heardSince == s'.heardSince && is'.dropped == s'.dropped
        (ok', s', is')) (true, {}, {})
      runBoth.1)]

/-- The scenarios, each checked over every run: what they reach together, and the first that fails. -/
def check (scenarios : List (String × Bounds)) : List (String × Result) :=
  scenarios.map fun (name, bd) => (name, explore bd)

def report (label : String) (results : List (String × Result)) : List (String × Bool) :=
  let seen := results.foldl (fun (s : Seen) (_, r) => s.or r.seen) {}
  results.map (fun (name, r) =>
    (s!"live{label}, {name}: no version goes back, a watch made after a commit heard that it missed is marked at once, none is held of a closed connection, "
      ++ s!"a tick after a loss tells every watch, every watch is told within interval re-checks of a commit "
      ++ s!"that touched it and at the first tick once both reached the server, and no bound is passed "
      ++ s!"({r.states} states)", r.bad.isNone))
  ++ [(s!"live{label}: the scenarios reach a recheck that tells, a watch marked from the log and one from "
      ++ "a floor, a resync, refusals at each bound and after the connection was gone, an older response "
      ++ "refused, two commits told once, a late and an evicted notification, and a watch waiting "
      ++ "interval - 1 re-checks, and a response whose reads its watch covered not watched again", seen.all)]

/-- Spawn each scenario in its own task so callers can join them without nested waits. -/
def spawnChecks (scenarios : List (String × Bounds)) : List (String × Task Result) :=
  scenarios.map fun (name, bd) => (name, Task.spawn fun _ => explore bd)

set_option compiler.extract_closed false in
def tests (_ : Unit) : List (String × Bool) :=
  let tasks := spawnChecks scenarios
  unitTests ++ report "" (tasks.map fun (name, t) => (name, t.get))

end LanesTests.LiveWatch
