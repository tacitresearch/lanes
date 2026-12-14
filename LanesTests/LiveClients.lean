/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Db.Live
import Std.Data.HashSet

/-! Each client's share of live connections and watches (`Db.Live.Config.conns_per_client_max`,
`watches_per_client_max`), checked over every run of the live machine on small instances: with
connections dropped, notifications lost, and the instance crashing, no client holds more than its
share, and whatever one client does, another that holds nothing opens a connection and watches.
The same search with the shares as large as the instance's limits finds a run where one client
stops another, so the check is not vacuous; and the indexed machine answers as the list one on
every run. -/

namespace LanesTests.LiveClients

open Lanes.Db Lanes.Db.Live

def footprint : Matcher where
  touches _ _ := true
  sees v k := k.xmax ≤ v.xmax
  atLeast v w := w.xmax ≤ v.xmax

def spec : IndexSpec :=
  { fp := footprint, readBuckets := fun _ => [.tableAll "t"], writeBuckets := fun _ => [.tableAll "t"] }

def a : Client := .session "a"
def b : Client := .peer none

/-- A shared connection count big enough for client `b`'s connection beside `a`'s share. -/
def capped : Config :=
  { conns_max := 3, watches_per_conn_max := 2, watches_max := 3, conns_per_client_max := 2
    watches_per_client_max := 2, recheck_max := 1, log_max := 1 }

/-- The shares as large as the instance's limits: no share at all. -/
def uncapped : Config := { capped with conns_per_client_max := 3, watches_per_client_max := 3 }

/-- Connection ids `a` and `b` use: `a` opens 0, 1 and 2; `b` opens 3. -/
def connsOfClient (k : Client) : List Nat := if k == a then [0, 1, 2] else [3]

/-- The version after `n` commits. -/
def ver (n : Nat) : Version := { xmin := n, xmax := n }

def span : List Span := [.wholeTable "t"]

/-- What a client may send, and the faults: a connection gone, notifications lost, ticks; and
commits and re-checks when `heard`. -/
def inputs (clients : List Client) (heard : Bool) : List In :=
  clients.flatMap (fun k => (connsOfClient k).flatMap fun c =>
    [.opened c k, .watch c 0 span (ver 0), .watch c 1 span (ver 0), .unwatch c 0, .gone c])
    ++ [.lost (ver 0), .tick]
    ++ if heard then [.commit (ver 1) [{ table := "t", cells := [] }], .recheck] else []

def shareKept (cfg : Config) (s : State) : Bool :=
  [a, b].all fun k => connsOf s k ≤ cfg.conns_per_client_max && watchesOf s k ≤ cfg.watches_per_client_max

/-- Client `b`, holding nothing, opens a connection and watches on it. -/
def otherServed (cfg : Config) (s : State) : Bool :=
  connsOf s b != 0 ||
    let (s1, o1) := step cfg footprint s (.opened 3 b)
    o1.isEmpty && (step cfg footprint s1 (.watch 3 0 span (ver 0))).2.isEmpty

structure Result where
  states : Nat
  /-- A state reached where a share is passed. -/
  overShare : Option State := none
  /-- A state reached, by `a` alone, where `b` is stopped. -/
  blocked : Option State := none
  /-- An input on which the indexed machine answered otherwise. -/
  apart : Option (State × In) := none
  /-- Some client was answered `full` or refused for its share. -/
  sharesHit : Bool := false

/-- Every run from the empty state of the inputs of `clients`; a crash starts the instance again
from the empty state, so its runs are among these. The indexed machine is stepped beside the list
one. -/
def explore (cfg : Config) (clients : List Client) (heard : Bool := true) : Result := Id.run do
  let mut visited : Std.HashSet State := {}
  let start : State × IndexedState := ({}, {})
  visited := visited.insert start.1
  let mut frontier := [start]
  let mut r : Result := { states := 1 }
  while !frontier.isEmpty do
    let mut next := []
    for (s, is) in frontier do
      for x in inputs clients heard do
        let (s', o) := step cfg footprint s x
        let (is', o') := Indexed.step cfg spec is x
        let held := (Indexed.liveLru is'.watches is'.lruFront is'.lruBack).filterMap fun (_, k) =>
          (is'.watches.get? k).map (Indexed.toWatch k)
        if o != o' || held != s'.watches || is'.conns.size != s'.conns.length
            || [a, b].any (fun k => is'.connsOf.getD k 0 != connsOf s' k
              || is'.watchesOf.getD k 0 != watchesOf s' k) then
          return { r with apart := some (s, x) }
        let shareHit := match x with
          | .opened c k => o == [.full c]
              && s.conns.length < cfg.conns_max && cfg.conns_per_client_max ≤ connsOf s k
          | .watch c _ _ _ => !o.isEmpty && (clientOf s c).any fun k =>
              cfg.watches_per_client_max ≤ watchesOf s k && held_lt cfg s c
          | _ => false
        r := { r with sharesHit := r.sharesHit || shareHit }
        if !visited.contains s' then
          visited := visited.insert s'
          if !shareKept cfg s' then return { r with states := visited.size, overShare := some s' }
          if !otherServed cfg s' then return { r with states := visited.size, blocked := some s' }
          next := (s', is') :: next
    frontier := next
  return { r with states := visited.size }
where
  held_lt (cfg : Config) (s : State) (c : Nat) : Bool :=
    held s c < cfg.watches_per_conn_max && s.watches.length < cfg.watches_max

def tests (_ : Unit) : List (String × Bool) :=
  let alone := explore capped [a]
  let both := explore capped [a, b] (heard := false)
  let open_ := explore uncapped [a]
  [(s!"live clients: client a alone, with connections dropped and notifications lost, never passes its share, "
      ++ s!"and client b holding nothing still opens and watches ({alone.states} states)",
      alone.overShare.isNone && alone.blocked.isNone && alone.apart.isNone && alone.sharesHit),
    (s!"live clients: clients a and b together keep their shares, and the indexed machine answers as the "
      ++ s!"list one ({both.states} states)",
      both.overShare.isNone && both.apart.isNone && both.sharesHit),
    (s!"live clients: with shares as large as the instance's limits, client a alone stops client b "
      ++ s!"(refuted after {open_.states} states)",
      open_.blocked.isSome && open_.apart.isNone)]

end LanesTests.LiveClients
