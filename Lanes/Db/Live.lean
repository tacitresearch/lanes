/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Core.Service

/-! # Live: an instance's watches of queries, told "may have changed" after a commit that writes what one reads, and re-checked oldest first -/

@[expose] public section

namespace Lanes.Db.Live

structure Config where
  watches_per_conn_max : Nat := 64
  watches_max : Nat := 10000
  /-- Watches told each tick without a commit naming them; 0 reads as 1. -/
  recheck_max : Nat := 16
  /-- Recent commits kept, so that a watch made after one of them is told at once. -/
  log_max : Nat := 256
  deriving DecidableEq, Repr

def Config.recheck (cfg : Config) : Nat := max 1 cfg.recheck_max

/-- Ticks within which every watch is told, whatever commits were heard: the watches over
`recheck` a tick, rounded up. -/
def Config.interval (cfg : Config) : Nat := (cfg.watches_max + cfg.recheck - 1) / cfg.recheck

/-- What a commit wrote meets what a query read (`W`, `R`), and what a response's version saw of
a commit (`V`, `K`). Both may answer `true` when unsure: the cost is a refetch. -/
structure Footprint (K V W R : Type) where
  touches : W → R → Bool
  sees : V → K → Bool

structure Watch (C Q R : Type) where
  conn : C
  query : Q
  reads : R
  /-- A commit or a re-check named it since it was last told. -/
  dirty : Bool
  deriving DecidableEq, Repr, Hashable

structure State (C Q K W R : Type) where
  /-- Least recently told first: a tick tells the first `recheck` and every dirty one, and moves
  each told to the end. -/
  watches : List (Watch C Q R) := []
  /-- Notifications were lost since the last tick, so every watch may have changed. -/
  lost : Bool := false
  /-- The last commits heard, oldest first, at most `log_max`. -/
  log : List (K × W) := []
  deriving DecidableEq, Repr, Hashable

inductive In (C Q K V W R : Type) where
  /-- After a fetch whose response had version `v` and read `reads`. A watch held already keeps its
  place. -/
  | watch (c : C) (q : Q) (reads : R) (v : V)
  | unwatch (c : C) (q : Q)
  | gone (c : C)
  /-- A notification: commit `k` wrote `writes`. -/
  | commit (k : K) (writes : W)
  /-- Notifications may have been lost: the listener connected again, or its inbox was full. -/
  | lost
  | tick
  deriving DecidableEq, Repr, Hashable

inductive Out (C Q : Type) where
  /-- Refetch `qs`. -/
  | changed (c : C) (qs : List Q)
  /-- Refetch every watched query. -/
  | resync (c : C)
  /-- Not watched: over `watches_per_conn_max` or `watches_max`. -/
  | refused (c : C) (q : Q)
  deriving DecidableEq, Repr, Hashable

variable {C Q K V W R : Type} [DecidableEq C] [DecidableEq Q] (cfg : Config) (fp : Footprint K V W R)

def Watch.is (c : C) (q : Q) (w : Watch C Q R) : Bool := w.conn == c && w.query == q

def held (s : State C Q K W R) (c : C) : Nat := (s.watches.filter (·.conn == c)).length

/-- A commit heard that `v` did not see wrote what `reads` reads. -/
def missed (s : State C Q K W R) (reads : R) (v : V) : Bool :=
  s.log.any fun (k, w) => !fp.sees v k && fp.touches w reads

def watch (s : State C Q K W R) (c : C) (q : Q) (reads : R) (v : V) :
    State C Q K W R × List (Out C Q) :=
  let dirty := missed fp s reads v
  if s.watches.any (Watch.is c q) then
    ({ s with watches := s.watches.map fun w =>
        if w.is c q then { w with reads, dirty := w.dirty || dirty } else w }, [])
  else if cfg.watches_per_conn_max ≤ held s c || cfg.watches_max ≤ s.watches.length then
    (s, [.refused c q])
  else ({ s with watches := s.watches ++ [{ conn := c, query := q, reads, dirty }] }, [])

def commit (s : State C Q K W R) (k : K) (writes : W) : State C Q K W R :=
  { s with
    watches := s.watches.map fun w => { w with dirty := w.dirty || fp.touches writes w.reads }
    log := (s.log ++ [(k, writes)]).drop (s.log.length + 1 - cfg.log_max) }

/-- The first `recheck` watches made dirty. -/
def recheck (ws : List (Watch C Q R)) : List (Watch C Q R) :=
  (ws.take cfg.recheck).map ({ · with dirty := true }) ++ ws.drop cfg.recheck

def told (s : State C Q K W R) (w : Watch C Q R) : Bool := w.dirty || s.lost

/-- One output for each connection with a watch told, in the order of its first. -/
def tell (s : State C Q K W R) (ws : List (Watch C Q R)) : List (Out C Q) :=
  let conns := ws.foldl (fun cs w => if cs.contains w.conn then cs else cs ++ [w.conn]) []
  conns.map fun c =>
    if s.lost then .resync c
    else .changed c ((ws.filter (·.conn == c)).map (·.query))

def tick (s : State C Q K W R) : State C Q K W R × List (Out C Q) :=
  let ws := recheck cfg s.watches
  let out := ws.filter (told s)
  ({ s with watches := ws.filter (!told s ·) ++ out.map ({ · with dirty := false }), lost := false },
    tell s out)

def step (s : State C Q K W R) : In C Q K V W R → State C Q K W R × List (Out C Q)
  | .watch c q reads v => watch cfg fp s c q reads v
  | .unwatch c q => ({ s with watches := s.watches.filter (!·.is c q) }, [])
  | .gone c => ({ s with watches := s.watches.filter (·.conn != c) }, [])
  | .commit k writes => (commit cfg fp s k writes, [])
  | .lost => ({ s with lost := true }, [])
  | .tick => tick cfg s

def service : Service (In C Q K V W R) (Out C Q) (State C Q K W R) where
  init := {}
  step := step cfg fp

/-- Whether a client takes a response of version `v` for a query whose last taken had version
`had`: never one older than what it shows. -/
def accepts {V : Type} (newer : V → V → Bool) (had : Option V) (v : V) : Bool :=
  match had with
  | none => true
  | some h => newer h v

end Lanes.Db.Live
