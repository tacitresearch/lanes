/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Std.Data.HashSet

/-! Live watches (`Db.Live.step`) on one instance over a store of two tables, with clients that refetch, and with notifications lost and late, the instance crashing and connections dropped, checked over every run. -/

namespace Tests.LiveWatch

open Lanes.Db.Live

abbrev Cl := Fin 2
abbrev Qy := Fin 2

inductive Tbl where
  | a
  | b
  deriving DecidableEq, Hashable, Repr

abbrev Server := State Cl Qy Nat (List Tbl) (List Tbl)

def footprint : Footprint Nat Nat (List Tbl) (List Tbl) where
  touches w r := w.any r.contains
  sees v k := k ≤ v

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

def cfg : Config := { watches_per_conn_max := 2, watches_max := 2, recheck_max := 1, log_max := 1 }

/-- One client, with a fault of every kind, and opening its connection again after one. -/
def faulty : Bounds :=
  { cfg, commits_max := 2, faults_max := 1, refreshes_max := 0, opens_max := 2, clients := [0] }

/-- One client, two fetches of a query out at once. -/
def refreshing : Bounds := { faulty with commits_max := 1, faults_max := 0, refreshes_max := 1, opens_max := 1 }

/-- Two clients, over `watches_max` together. -/
def crowded : Bounds := { refreshing with refreshes_max := 0, clients := [0, 1] }

def scenarios : List (String × Bounds) :=
  [("one client with a fault", faulty), ("one client fetching twice at once", refreshing),
    ("two clients over watches_max", crowded)]

/-- The nightly versions (`Tests/Large.lean`). -/
def largeScenarios : List (String × Bounds) :=
  [("one client with a fault, fetching twice at once", { faulty with refreshes_max := 1 }),
    ("two clients over watches_max, two commits", { crowded with commits_max := 2 })]

/-- The tables' values after each commit; the version of a response is its index. -/
abbrev Db := Nat × Nat

def answer : Qy → Db → Nat × Nat
  | 0, (a, _) => (a, 0)
  | 1, (a, b) => if b % 2 = 1 then (b, a) else (b, 0)

/-- What the query reads: `1` reads `a` only while `b` is odd. -/
def reads : Qy → Db → List Tbl
  | 0, _ => [.a]
  | 1, (_, b) => if b % 2 = 1 then [.b, .a] else [.b]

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
  deriving DecidableEq, Hashable, Repr

structure World where
  history : List Db := [(0, 0)]
  server : Option Server := some {}
  /-- Notifications on their way, in any order. -/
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
  deriving DecidableEq, Hashable, Repr

structure Seen where
  rechecked : Bool := false
  logged : Bool := false
  resynced : Bool := false
  refused : Bool := false
  rejected : Bool := false
  coalesced : Bool := false
  late : Bool := false
  evicted : Bool := false
  /-- A watch held waited one tick short of `interval`. -/
  waited : Bool := false
  deriving DecidableEq, Repr

def everySeen : Seen := ⟨true, true, true, true, true, true, true, true, true⟩

def Seen.or (a b : Seen) : Seen :=
  ⟨a.rechecked || b.rechecked, a.logged || b.logged, a.resynced || b.resynced, a.refused || b.refused,
    a.rejected || b.rejected, a.coalesced || b.coalesced, a.late || b.late, a.evicted || b.evicted,
    a.waited || b.waited⟩

variable (bd : Bounds)

def World.n (w : World) : Nat := w.history.length - 1

def World.db (w : World) (v : Nat) : Db := w.history.getD v (0, 0)

def World.client (w : World) (c : Cl) : Client := w.clients.getD c {}

def World.setClient (w : World) (c : Cl) (k : Client) : World := { w with clients := w.clients.set c k }

def slot (c : Cl) (q : Qy) : Nat := 2 * c.val + q.val

/-- Client 0 watches both queries, client 1 only the first. -/
def queries : Cl → List Qy
  | 0 => [0, 1]
  | 1 => [0]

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
def deliver (w : World) (seen : Seen) : Out Cl Qy → World × Seen
  | .changed c qs => if (w.client c).live then (qs.foldl (fun w q => told w c q) w, seen) else (w, seen)
  | .resync c =>
    if (w.client c).live then ((queries c).foldl (fun w q => told w c q) w, { seen with resynced := true })
    else (w, seen)
  | .refused _ _ => (w, { seen with refused := true })

def input (w : World) (x : In Cl Qy Nat Nat (List Tbl) (List Tbl)) (seen : Seen := {}) : World × Seen :=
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
  let w := { w with history := w.history ++ [db], notes := w.notes ++ [(w.n + 1, [t])] }
  [(0 : Cl), 1].foldl (fun w c => (queries c).foldl (fun w q =>
    match ((w.client c).at q).shown with
    | some (v, _) =>
      if holds w c q && (reads q (w.db v)).contains t && (w.owes c q).isNone then w.setOwed c q (some 0)
      else w
    | none => w) w) w

def note (w : World) (i : Nat) : World × Seen :=
  match w.notes[i]? with
  | none => (w, {})
  | some (k, ws) =>
    let late := (w.notes.eraseIdx i).any (·.1 < k)
    let dirty := w.server.any fun s => s.watches.any fun x => x.dirty && footprint.touches ws x.reads
    let evicted := w.server.any fun s => bd.cfg.log_max ≤ s.log.length
    input bd { w with notes := w.notes.eraseIdx i } (.commit k ws) { late, coalesced := dirty, evicted }

def tick (w : World) : World × Seen :=
  match w.server with
  | none => (w, {})
  | some s =>
    let clean := s.watches.filter (!·.dirty) |>.map fun x => (x.conn, x.query)
    let owedClean := clean.any fun (c, q) => (w.owes c q).isSome && !s.lost
    let outs := (step bd.cfg footprint s .tick).2
    let names := fun (x : Watch Cl Qy (List Tbl)) => outs.any fun
      | .resync c => c == x.conn
      | .changed c qs => c == x.conn && qs.contains x.query
      | .refused .. => false
    let slow := w.noticed && !s.watches.all names
    let (w', seen) := input bd { w with owed := w.owed.map (·.map (· + 1)), noticed := false
                                        lostSlow := w.lostSlow || slow } .tick
    let paid := clean.any fun (c, q) => (w.owes c q).isSome && (w'.owes c q).isNone
    let waited := w'.owed.any (· == some (bd.cfg.interval - 1))
    (w', { seen with rechecked := owedClean && paid, waited })

/-- A response arrives: taken unless older than what is shown, then watched under what it read. -/
def arrive (w : World) (c : Cl) (i : Nat) : World × Seen :=
  let k := w.client c
  match k.answers[i]? with
  | none => (w, {})
  | some f =>
    let x := k.at f.q
    let had := x.shown.map (·.1)
    let take := accepts (fun h v => h ≤ v) had f.v
    let x := { x with inflight := x.inflight - 1 }
    let x := if take then { x with shown := some (f.v, answer f.q (w.db f.v)) } else x
    let k := { k.set f.q x with answers := k.answers.eraseIdx i }
    let k := if take && k.live then
      { k with ups := k.ups.filter (·.1 != f.q) ++ [(f.q, reads f.q (w.db f.v), f.v)] } else k
    let w := { w.setClient c k with wentBack := w.wentBack || (take && had.any (f.v < ·)) }
    let w := if x.again && x.inflight = 0 then fetch (w.setClient c ((w.client c).set f.q { x with again := false })) c f.q else w
    (w, { rejected := !take })

/-- The server takes the client's first watch sent. -/
def up (w : World) (c : Cl) : World × Seen :=
  let k := w.client c
  match k.ups with
  | [] => (w, {})
  | (q, rs, v) :: rest =>
    let fresh := !holds w c q
    let logged := w.server.any fun s => missed footprint s rs v && !(s.watches.any fun x => x.is c q && x.dirty)
    let (w, seen) := input bd (w.setClient c { k with ups := rest }) (.watch c q rs v) { logged }
    let w := if fresh && holds w c q then w.setOwed c q ((w.owes c q).map fun _ => 0) else w
    (w, seen)

/-- A client opens its live connection, and refetches everything, since it may have missed some. -/
def openLive (w : World) (c : Cl) : World :=
  let k := w.client c
  let w := w.setClient c { k with live := true, opens := k.opens + 1 }
  (queries c).foldl (fun w q => if ((w.client c).at q).inflight = 0 then fetch w c q else w) w

def unheld (w : World) (c : Cl) : World := [(0 : Qy), 1].foldl (fun w q => w.setOwed c q none) w

def dropLive (w : World) (c : Cl) : World :=
  let k := w.client c
  let w := unheld (w.setClient c { k with live := false, ups := [] }) c
  let w := { w with faults := w.faults + 1 }
  (input bd w (.gone c)).1

def crash (w : World) : World :=
  let w := { w with server := none, faults := w.faults + 1, notes := []
                    clients := w.clients.map fun k => { k with live := false, ups := [] } }
  unheld (unheld w 0) 1

def next (w : World) : List (World × Seen) :=
  let cls := bd.clients
  let noFault := fun (v : World) => (v, ({} : Seen))
  (if w.n < bd.commits_max then [noFault (commit w .a), noFault (commit w .b)] else [])
    ++ [tick bd w]
    ++ (List.range w.notes.length).map (note bd w)
    ++ (if w.faults < bd.faults_max then
          (List.range w.notes.length).map (fun i => noFault { w with notes := w.notes.eraseIdx i, faults := w.faults + 1 })
          ++ (List.range w.notes.length).map (fun i =>
            input bd { w with notes := w.notes.eraseIdx i, faults := w.faults + 1, noticed := w.server.isSome } .lost)
          ++ (if w.server.isSome then [noFault (crash w)] else [])
          ++ cls.filterMap fun c => if (w.client c).live then some (noFault (dropLive bd w c)) else none
        else [])
    ++ (if w.server.isNone then [noFault { w with server := some {} }] else [])
    ++ cls.flatMap fun c =>
      let k := w.client c
      (if !k.live && k.opens < bd.opens_max && w.server.isSome then [noFault (openLive w c)] else [])
      ++ (if w.refreshes < bd.refreshes_max then
            (queries c).filterMap fun q =>
              if (k.at q).inflight < 2 then some (noFault (fetch { w with refreshes := w.refreshes + 1 } c q)) else none
          else [])
      ++ (List.range k.answers.length).map (arrive w c)
      ++ (if k.ups.isEmpty then [] else [up bd w c])

/-- Every answer a client shows is its query's answer at the commit of its version. -/
def answersAtCommit (w : World) : Bool :=
  [(0 : Cl), 1].all fun c => [(0 : Qy), 1].all fun q =>
    (((w.client c).at q).shown).all fun (v, ans) => v ≤ w.n && ans == answer q (w.db v)

/-- No client took a response older than the one it showed. -/
def versionsForward (w : World) : Bool := !w.wentBack

/-- The first tick after notifications were noticed lost tells every watch held. -/
def resyncsAfterLoss (w : World) : Bool := !w.lostSlow

/-- A watch the server holds is told within `interval` ticks of a commit that touched what its
client shows, or of when it was first watched, if later. -/
def toldInTime (w : World) : Bool :=
  [(0 : Cl), 1].all fun c => [(0 : Qy), 1].all fun q =>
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
      let missedOne := s.log.any fun (n, ws) => v < n && footprint.touches ws (reads q (w.db v))
      !(current && missedOne) || s.lost
        || s.watches.any fun x => x.is c q && x.dirty

/-- The server holds at most `watches_max` watches, at most `watches_per_conn_max` of a
connection, and at most `log_max` commits. -/
def bounded (w : World) : Bool :=
  w.server.all fun s =>
    s.watches.length ≤ bd.cfg.watches_max && s.log.length ≤ bd.cfg.log_max
      && [(0 : Cl), 1].all fun c => held s c ≤ bd.cfg.watches_per_conn_max

def ok (w : World) : Bool :=
  answersAtCommit w && versionsForward w && resyncsAfterLoss w && toldInTime bd w && prompt bd w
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
  let one : Server := { watches := [{ conn := 0, query := 0, reads := [.a], dirty := false }] }
  let two := (step cfg footprint one (.watch 0 1 [.b] 0)).1
  [("live: a connection's watch past watches_per_conn_max is refused, and one past watches_max",
      (step { cfg with watches_per_conn_max := 1 } footprint one (.watch 0 1 [.b] 0)).2 == [.refused 0 1]
        && (step cfg footprint two (.watch 1 0 [.a] 0)).2 == [.refused 1 0]),
    ("live: a watch made again keeps its place and stays dirty, under what it now reads",
      let s := (step cfg footprint (Lanes.Db.Live.commit cfg footprint two 1 [.a]) (.watch 0 0 [.b] 1)).1
      s.watches.map (fun w => (w.query, w.reads, w.dirty)) == [(0, [.b], true), (1, [.b], false)]),
    ("live: a watch made after a commit it did not see, which wrote what it reads, is dirty at once; "
      ++ "after one it saw, it is not",
      let heard := Lanes.Db.Live.commit cfg footprint one 3 [.b]
      ((step cfg footprint heard (.watch 0 1 [.b] 2)).1.watches.any fun w => w.query == 1 && w.dirty)
        && ((step cfg footprint heard (.watch 0 1 [.b] 3)).1.watches.all fun w => !w.dirty)),
    ("live: a tick tells the first recheck_max and every dirty watch, one output a connection, "
      ++ "and moves them to the end in order",
      let three : Server := { watches := [⟨0, 0, [.a], false⟩, ⟨1, 0, [.b], false⟩, ⟨0, 1, [.b], true⟩] }
      let (s, outs) := step cfg footprint three .tick
      outs == [.changed 0 [0, 1]] && s.watches.map (fun w => (w.conn, w.query, w.dirty))
        == [(1, 0, false), (0, 0, false), (0, 1, false)]),
    ("live: after notifications are lost, the next tick resyncs every connection, those that watch "
      ++ "after the loss included",
      let s := (step cfg footprint (step cfg footprint one .lost).1 (.watch 1 0 [.a] 0)).1
      (step cfg footprint s .tick).2 == [.resync 0, .resync 1]),
    ("live: the log keeps the last log_max commits, and a connection gone leaves no watch",
      let s := [1, 2, 3].foldl (fun s k => Lanes.Db.Live.commit { cfg with log_max := 2 } footprint s k [.a]) one
      s.log.map (·.1) == [2, 3] && (step cfg footprint two (.gone 0)).1.watches.isEmpty),
    ("live: a client takes a first response, and no response older than the one it shows",
      accepts (fun h v => decide (h ≤ v)) none 0 && accepts (fun h v => decide (h ≤ v)) (some 2) 2
        && !accepts (fun h v => decide (h ≤ v)) (some 2) 1)]

/-- The scenarios, each checked over every run: what they reach together, and the first that fails. -/
def check (scenarios : List (String × Bounds)) : List (String × Result) :=
  scenarios.map fun (name, bd) => (name, explore bd)

def report (label : String) (results : List (String × Result)) : List (String × Bool) :=
  let seen := results.foldl (fun (s : Seen) (_, r) => s.or r.seen) {}
  results.map (fun (name, r) =>
    (s!"live{label}, {name}: every answer shown is its query's at its version, no version goes back, "
      ++ s!"a tick after a loss tells every watch, every watch is told within interval ticks of a commit "
      ++ s!"that touched it and at the first tick once both reached the server, and no bound is passed "
      ++ s!"({r.states} states)", r.bad.isNone))
  ++ [(s!"live{label}: the scenarios reach a recheck that tells, the log, a resync, a refusal, an older "
      ++ "response refused, two commits told once, a late and an evicted notification, and a watch "
      ++ "waiting interval - 1 ticks", seen.all)]

set_option compiler.extract_closed false in
def tests (_ : Unit) : List (String × Bool) := unitTests ++ report "" (check scenarios)

end Tests.LiveWatch
