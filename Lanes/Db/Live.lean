/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Core.Service
public import Std.Data.HashMap
public import Std.Data.HashSet

/-! # Live: an instance's watches of queries, told "may have changed" after a commit that writes what one reads, and re-checked oldest first -/

@[expose] public section

namespace Lanes.Db.Live

structure Config where
  conns_max : Nat := 10000
  watches_per_conn_max : Nat := 64
  watches_max : Nat := 10000
  /-- Watches each `recheck` marks to be told without a commit naming them; 0 reads as 1. -/
  recheck_max : Nat := 16
  /-- Recent commits kept, so that a watch made after one of them is told at once. -/
  log_max : Nat := 256
  deriving DecidableEq, Repr

def Config.recheck (cfg : Config) : Nat := max 1 cfg.recheck_max

/-- Re-checks within which every watch is told, whatever commits were heard: the watches over
`recheck` a re-check, rounded up. -/
def Config.interval (cfg : Config) : Nat := (cfg.watches_max + cfg.recheck - 1) / cfg.recheck

/-- What a commit wrote meets what a query read (`W`, `R`); what a response's version saw of a
commit (`V`, `K`), every commit before it included; and whether one version is at least another.
Each may answer `true` when unsure, but `atLeast`: the cost is a refetch. -/
structure Footprint (K V W R : Type) where
  touches : W → R → Bool
  sees : V → K → Bool
  atLeast : V → V → Bool

structure Watch (C Q R : Type) where
  conn : C
  query : Q
  reads : R
  /-- A commit or a re-check named it since it was last told. -/
  dirty : Bool
  deriving DecidableEq, Repr, Hashable

structure State (C Q K V W R : Type) where
  conns : List C := []
  /-- Least recently told first: a tick tells the first `recheck` and every dirty one, and moves
  each told to the end. -/
  watches : List (Watch C Q R) := []
  /-- Notifications were lost since the last tick, so every watch may have changed. -/
  lost : Bool := false
  /-- The last commits heard, oldest first, at most `log_max`. -/
  log : List (K × W) := []
  /-- The version read after notifications were last lost: commits it did not see may have gone
  unheard. None before one was read. -/
  heardSince : Option V := none
  /-- The newest commit dropped from the log. -/
  dropped : Option K := none
  deriving DecidableEq, Repr, Hashable

inductive In (C Q K V W R : Type) where
  | opened (c : C)
  /-- After a fetch whose response had version `v` and read `reads`. A watch held already keeps its
  place. -/
  | watch (c : C) (q : Q) (reads : R) (v : V)
  | unwatch (c : C) (q : Q)
  | gone (c : C)
  /-- A notification: commit `k` wrote `writes`. -/
  | commit (k : K) (writes : W)
  /-- Notifications may have been lost, and `v` was read after: at the start, when the listener
  connected again, or when its inbox was full. -/
  | lost (v : V)
  /-- Tell the watches marked, or every watch after a loss. -/
  | tick
  /-- Mark the `recheck` watches least recently told, which the next tick tells. -/
  | recheck
  deriving DecidableEq, Repr, Hashable

inductive Out (C Q : Type) where
  | changed (c : C) (qs : List Q)
  /-- Every watched query may have changed. -/
  | resync (c : C)
  /-- Over `watches_per_conn_max` or `watches_max`, or from a connection not open. -/
  | refused (c : C) (q : Q)
  /-- Over `conns_max`. -/
  | full (c : C)
  deriving DecidableEq, Repr, Hashable

variable {C Q K V W R : Type} [DecidableEq C] [DecidableEq Q] (cfg : Config) (fp : Footprint K V W R)

def Watch.is (c : C) (q : Q) (w : Watch C Q R) : Bool := w.conn == c && w.query == q

def held (s : State C Q K V W R) (c : C) : Nat := (s.watches.filter (·.conn == c)).length

/-- A commit `v` did not see may have written what `reads` reads, as far as the instance knows. -/
def missed (s : State C Q K V W R) (reads : R) (v : V) : Bool :=
  s.log.any (fun (k, w) => !fp.sees v k && fp.touches w reads)
    || s.heardSince.all (!fp.atLeast v ·) || s.dropped.any (!fp.sees v ·)

def opened (s : State C Q K V W R) (c : C) : State C Q K V W R × List (Out C Q) :=
  if s.conns.contains c then (s, [])
  else if cfg.conns_max ≤ s.conns.length then (s, [.full c])
  else ({ s with conns := s.conns ++ [c] }, [])

def watch (s : State C Q K V W R) (c : C) (q : Q) (reads : R) (v : V) :
    State C Q K V W R × List (Out C Q) :=
  let dirty := missed fp s reads v
  if s.watches.any (Watch.is c q) then
    ({ s with watches := s.watches.map fun w =>
        if w.is c q then { w with reads, dirty := w.dirty || dirty } else w }, [])
  else if !s.conns.contains c || cfg.watches_per_conn_max ≤ held s c || cfg.watches_max ≤ s.watches.length then
    (s, [.refused c q])
  else ({ s with watches := s.watches ++ [{ conn := c, query := q, reads, dirty }] }, [])

def commit (s : State C Q K V W R) (k : K) (writes : W) : State C Q K V W R :=
  let log := s.log ++ [(k, writes)]
  let cut := log.length - cfg.log_max
  { s with
    watches := s.watches.map fun w => { w with dirty := w.dirty || fp.touches writes w.reads }
    log := log.drop cut
    dropped := ((log.take cut).getLast?.map (·.1)).or s.dropped }

def recheck (ws : List (Watch C Q R)) : List (Watch C Q R) :=
  (ws.take cfg.recheck).map ({ · with dirty := true }) ++ ws.drop cfg.recheck

def told (s : State C Q K V W R) (w : Watch C Q R) : Bool := w.dirty || s.lost

/-- One output for each connection with a watch told, in the order of its first. -/
def tell [Hashable C] (s : State C Q K V W R) (ws : List (Watch C Q R)) : List (Out C Q) :=
  if s.lost then
    let (_, rev) := ws.foldl (init := ((∅ : Std.HashSet C), ([] : List (Out C Q)))) fun (seen, acc) w =>
      if seen.contains w.conn then (seen, acc)
      else (seen.insert w.conn, .resync w.conn :: acc)
    rev.reverse
  else
    let (revOrder, grouped) := ws.foldl
      (init := (([] : List C), (∅ : Std.HashMap C (List Q))))
      fun (order, map) w =>
        match map[w.conn]? with
        | some qs => (order, map.insert w.conn (w.query :: qs))
        | none => (w.conn :: order, map.insert w.conn [w.query])
    revOrder.reverse.map fun c =>
      .changed c (grouped.getD c []).reverse

def tick [Hashable C] (s : State C Q K V W R) : State C Q K V W R × List (Out C Q) :=
  let ws := s.watches
  let out := ws.filter (told s)
  ({ s with watches := ws.filter (!told s ·) ++ out.map ({ · with dirty := false }), lost := false },
    tell s out)

def step [Hashable C] (s : State C Q K V W R) : In C Q K V W R → State C Q K V W R × List (Out C Q)
  | .opened c => opened cfg s c
  | .watch c q reads v => watch cfg fp s c q reads v
  | .unwatch c q => ({ s with watches := s.watches.filter (!·.is c q) }, [])
  | .gone c => ({ s with conns := s.conns.filter (· != c), watches := s.watches.filter (·.conn != c) }, [])
  | .commit k writes => (commit cfg fp s k writes, [])
  | .lost v => ({ s with lost := true, heardSince := some v }, [])
  | .tick => tick s
  | .recheck => ({ s with watches := recheck cfg s.watches }, [])

def service [Hashable C] : Service (In C Q K V W R) (Out C Q) (State C Q K V W R) where
  init := {}
  step := step cfg fp

/-- Whether a client takes a response of version `v` for a query whose last taken had version
`had`: never one older than what it shows. -/
def accepts (fp : Footprint K V W R) (had : Option V) (v : V) : Bool :=
  match had with
  | none => true
  | some h => fp.atLeast v h

end Lanes.Db.Live
