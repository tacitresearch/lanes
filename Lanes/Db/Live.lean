/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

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

private def opened (s : State C Q K V W R) (c : C) : State C Q K V W R × List (Out C Q) :=
  if s.conns.contains c then (s, [])
  else if cfg.conns_max ≤ s.conns.length then (s, [.full c])
  else ({ s with conns := c :: s.conns }, [])

private def watch (s : State C Q K V W R) (c : C) (q : Q) (reads : R) (v : V) :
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

private def recheck (ws : List (Watch C Q R)) : List (Watch C Q R) :=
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

private def tick [Hashable C] (s : State C Q K V W R) : State C Q K V W R × List (Out C Q) :=
  let ws := s.watches
  if !s.lost && !ws.any (·.dirty) then (s, [])
  else
    let out := ws.filter (told s)
    ({ s with watches := ws.filter (!told s ·) ++ out.map ({ · with dirty := false }), lost := false },
      tell s out)

@[no_expose] def step [Hashable C] (s : State C Q K V W R) : In C Q K V W R → State C Q K V W R × List (Out C Q)
  | .opened c => opened cfg s c
  | .watch c q reads v => watch cfg fp s c q reads v
  | .unwatch c q => ({ s with watches := s.watches.filter (!·.is c q) }, [])
  | .gone c => ({ s with conns := s.conns.filter (· != c), watches := s.watches.filter (·.conn != c) }, [])
  | .commit k writes => (commit cfg fp s k writes, [])
  | .lost v => ({ s with lost := true, heardSince := some v }, [])
  | .tick => tick s
  | .recheck => ({ s with watches := recheck cfg s.watches }, [])

/-- Whether a client takes a response of version `v` for a query whose last taken had version
`had`: never one older than what it shows. -/
def accepts (fp : Footprint K V W R) (had : Option V) (v : V) : Bool :=
  match had with
  | none => true
  | some h => fp.atLeast v h

/-! ## Indexed watch engine (`HashMap` / `HashSet` implementation, proved equivalent to `State`) -/

/-- Partitioning of reads `R` and writes `W` into index buckets `B` so `commit` only visits
candidate watches instead of scanning all watches. -/
structure IndexSpec (K V W R B : Type) where
  fp : Footprint K V W R
  readBuckets : R → List B
  writeBuckets : W → List B

/-- Soundness of an `IndexSpec`: whenever a write touches a read, they share at least one bucket. -/
def IndexSpec.Sound {K V W R B : Type} (spec : IndexSpec K V W R B) : Prop :=
  ∀ w r, spec.fp.touches w r = true → ∃ b, b ∈ spec.writeBuckets w ∧ b ∈ spec.readBuckets r

structure WatchEntry (R B : Type) where
  reads : R
  dirty : Bool
  seq : Nat
  buckets : List B
  deriving DecidableEq, Repr

/-- Indexed live-watch state using `Std.HashMap` / `Std.HashSet` indexes keyed by connection,
bucket, and watch ID `(C × Q)`, plus a monotonic `seq` and banker's LRU queue. Proved functionally
equivalent to the list reference `State` in `Lanes/Db/LiveSound.lean`. -/
structure IndexedState (C Q K V W R B : Type) [BEq C] [Hashable C] [BEq Q] [Hashable Q]
    [BEq B] [Hashable B] where
  conns : Std.HashSet C := ∅
  watches : Std.HashMap (C × Q) (WatchEntry R B) := {}
  byConn : Std.HashMap C (Std.HashSet Q) := {}
  byBucket : Std.HashMap B (Std.HashSet (C × Q)) := {}
  dirtySet : Std.HashSet (C × Q) := ∅
  lruFront : List (Nat × C × Q) := []
  lruBack : List (Nat × C × Q) := []
  nextSeq : Nat := 0
  lost : Bool := false
  log : List (K × W) := []
  heardSince : Option V := none
  dropped : Option K := none

namespace Indexed

variable {C Q K V W R B : Type} [DecidableEq C] [Hashable C] [DecidableEq Q] [Hashable Q]
  [DecidableEq B] [Hashable B]

def held (s : IndexedState C Q K V W R B) (c : C) : Nat :=
  (s.byConn[c]?.map (·.size)).getD 0

private def addConn (byC : Std.HashMap C (Std.HashSet Q)) (c : C) (q : Q) :
    Std.HashMap C (Std.HashSet Q) :=
  byC.insert c ((byC[c]?.getD ∅).insert q)

private def removeConn (byC : Std.HashMap C (Std.HashSet Q)) (c : C) (q : Q) :
    Std.HashMap C (Std.HashSet Q) :=
  match byC[c]? with
  | none => byC
  | some s =>
    let s' := s.erase q
    if s'.isEmpty then byC.erase c else byC.insert c s'

private def addBuckets (byB : Std.HashMap B (Std.HashSet (C × Q))) (k : C × Q) (bs : List B) :
    Std.HashMap B (Std.HashSet (C × Q)) :=
  bs.foldl (init := byB) fun m b => m.insert b ((m[b]?.getD ∅).insert k)

private def removeBuckets (byB : Std.HashMap B (Std.HashSet (C × Q))) (k : C × Q) (bs : List B) :
    Std.HashMap B (Std.HashSet (C × Q)) :=
  bs.foldl (init := byB) fun m b =>
    match m[b]? with
    | none => m
    | some s =>
      let s' := s.erase k
      if s'.isEmpty then m.erase b else m.insert b s'

private def isLive (watches : Std.HashMap (C × Q) (WatchEntry R B)) (item : Nat × C × Q) : Bool :=
  match watches[(item.2.1, item.2.2)]? with
  | some e => e.seq == item.1
  | none => false

@[no_expose] def liveLru (watches : Std.HashMap (C × Q) (WatchEntry R B))
    (front back : List (Nat × C × Q)) : List (Nat × C × Q) :=
  (front ++ back.reverse).filter (isLive watches)

/-- Pop up to `n` live `(seq, c, q)` entries from the front of the banker's LRU queue,
discarding stale entries whose `seq` no longer matches `watches[(c, q)]`. -/
private def popLive (watches : Std.HashMap (C × Q) (WatchEntry R B)) :
    Nat → List (Nat × C × Q) → List (Nat × C × Q) →
    List (Nat × C × Q) × List (Nat × C × Q) × List (Nat × C × Q)
  | 0, front, back => ([], front, back)
  | _ + 1, [], [] => ([], [], [])
  | n + 1, [], b :: bs => popLive watches (n + 1) (b :: bs).reverse []
  | n + 1, (seq, c, q) :: front, back =>
    match watches[(c, q)]? with
    | some e =>
      if e.seq == seq then
        let (rest, f', b') := popLive watches n front back
        ((seq, c, q) :: rest, f', b')
      else popLive watches (n + 1) front back
    | none => popLive watches (n + 1) front back
termination_by _ front back => (front.length + back.length, if front.isEmpty then 1 else 0)
decreasing_by
  all_goals simp_wf
  · right; simp
  · left; omega
  · left; omega
  · left; omega

def toWatch (k : C × Q) (e : WatchEntry R B) : Watch C Q R :=
  { conn := k.1, query := k.2, reads := e.reads, dirty := e.dirty }

private def missed (spec : IndexSpec K V W R B) (s : IndexedState C Q K V W R B) (reads : R) (v : V) : Bool :=
  s.log.any (fun (k, w) => !spec.fp.sees v k && spec.fp.touches w reads)
    || s.heardSince.all (!spec.fp.atLeast v ·) || s.dropped.any (!spec.fp.sees v ·)

private def opened (cfg : Config) (s : IndexedState C Q K V W R B) (c : C) :
    IndexedState C Q K V W R B × List (Out C Q) :=
  if s.conns.contains c then (s, [])
  else if cfg.conns_max ≤ s.conns.size then (s, [.full c])
  else ({ s with conns := s.conns.insert c }, [])

@[no_expose] private def watch (cfg : Config) (spec : IndexSpec K V W R B) (s : IndexedState C Q K V W R B)
    (c : C) (q : Q) (reads : R) (v : V) : IndexedState C Q K V W R B × List (Out C Q) :=
  let dirty := missed spec s reads v
  let newBuckets := spec.readBuckets reads
  match s.watches[(c, q)]? with
  | some e =>
    let dirty' := e.dirty || dirty
    let byB := addBuckets (removeBuckets s.byBucket (c, q) e.buckets) (c, q) newBuckets
    let ds' := if dirty' then s.dirtySet.insert (c, q) else s.dirtySet
    ({ s with
        watches := s.watches.insert (c, q) { e with reads, dirty := dirty', buckets := newBuckets }
        byBucket := byB
        dirtySet := ds' }, [])
  | none =>
    if !s.conns.contains c || cfg.watches_per_conn_max ≤ held s c || cfg.watches_max ≤ s.watches.size then
      (s, [.refused c q])
    else
      let seq := s.nextSeq
      let entry : WatchEntry R B := { reads, dirty, seq, buckets := newBuckets }
      ({ s with
          watches := s.watches.insert (c, q) entry
          byConn := addConn s.byConn c q
          byBucket := addBuckets s.byBucket (c, q) newBuckets
          dirtySet := if dirty then s.dirtySet.insert (c, q) else s.dirtySet
          lruBack := (seq, c, q) :: s.lruBack
          nextSeq := seq + 1 }, [])

@[no_expose] private def unwatch (s : IndexedState C Q K V W R B) (c : C) (q : Q) : IndexedState C Q K V W R B :=
  match s.watches[(c, q)]? with
  | none => s
  | some e =>
    { s with
        watches := s.watches.erase (c, q)
        byConn := removeConn s.byConn c q
        byBucket := removeBuckets s.byBucket (c, q) e.buckets
        dirtySet := s.dirtySet.erase (c, q) }

private def gone (s : IndexedState C Q K V W R B) (c : C) : IndexedState C Q K V W R B :=
  let s1 := match s.byConn[c]? with
    | none => s
    | some qs => qs.fold (init := s) fun acc q => unwatch acc c q
  { s1 with conns := s1.conns.erase c, byConn := s1.byConn.erase c }

private def commit (cfg : Config) (spec : IndexSpec K V W R B) (s : IndexedState C Q K V W R B)
    (k : K) (writes : W) : IndexedState C Q K V W R B :=
  let log := s.log ++ [(k, writes)]
  let cut := log.length - cfg.log_max
  let (watches', dirty') := (spec.writeBuckets writes).foldl (init := (s.watches, s.dirtySet)) fun acc b =>
    match s.byBucket[b]? with
    | none => acc
    | some ks =>
      ks.fold (init := acc) fun (ws, ds) key =>
        match ws[key]? with
        | none => (ws, ds)
        | some e =>
          if e.dirty then (ws, ds)
          else if spec.fp.touches writes e.reads then
            (ws.insert key { e with dirty := true }, ds.insert key)
          else (ws, ds)
  { s with
      watches := watches'
      dirtySet := dirty'
      log := log.drop cut
      dropped := ((log.take cut).getLast?.map (·.1)).or s.dropped }

@[no_expose] private def recheck (cfg : Config) (s : IndexedState C Q K V W R B) : IndexedState C Q K V W R B :=
  let (taken, f', b') := popLive s.watches cfg.recheck s.lruFront s.lruBack
  let (ws', ds') := taken.foldl (init := (s.watches, s.dirtySet)) fun (ws, ds) (_, c, q) =>
    match ws[(c, q)]? with
    | some e => (ws.insert (c, q) { e with dirty := true }, ds.insert (c, q))
    | none => (ws, ds)
  { s with watches := ws', dirtySet := ds', lruFront := taken ++ f', lruBack := b' }

private def tick (cfg : Config) (s : IndexedState C Q K V W R B) :
    IndexedState C Q K V W R B × List (Out C Q) :=
  if !s.lost && s.dirtySet.isEmpty then (s, [])
  else
    let raw : List ((C × Q) × WatchEntry R B) :=
      if s.lost then s.watches.toList
      else s.dirtySet.toList.filterMap fun k => s.watches[k]?.map (k, ·)
    let sorted := raw.mergeSort (fun a b => decide (a.2.seq ≤ b.2.seq))
    let outWatches := sorted.map fun (k, e) => toWatch k e
    let outs := tell (K := K) (V := V) (W := W) { lost := s.lost } outWatches
    let (ws', nextSeq', lruBack') := sorted.foldl
      (init := (s.watches, s.nextSeq, s.lruBack))
      fun (ws, seq, back) (k, e) =>
        (ws.insert k { e with dirty := false, seq }, seq + 1, (seq, k.1, k.2) :: back)
    let (lruFront', lruBack'') :=
      if lruBack'.length > 2 * cfg.watches_max + 64 then
        (liveLru ws' s.lruFront lruBack', [])
      else (s.lruFront, lruBack')
    ({ s with
        watches := ws'
        dirtySet := ∅
        nextSeq := nextSeq'
        lruFront := lruFront'
        lruBack := lruBack''
        lost := false }, outs)

@[no_expose] def step (cfg : Config) (spec : IndexSpec K V W R B) (s : IndexedState C Q K V W R B) :
    In C Q K V W R → IndexedState C Q K V W R B × List (Out C Q)
  | .opened c => opened cfg s c
  | .watch c q reads v => watch cfg spec s c q reads v
  | .unwatch c q => (unwatch s c q, [])
  | .gone c => (gone s c, [])
  | .commit k writes => (commit cfg spec s k writes, [])
  | .lost v => ({ s with lost := true, heardSince := some v }, [])
  | .tick => tick cfg s
  | .recheck => (recheck cfg s, [])

end Indexed

end Lanes.Db.Live
