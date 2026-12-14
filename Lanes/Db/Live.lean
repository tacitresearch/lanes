/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
public import Std.Data.HashSet
public import Lanes.Db.Version
public import Lanes.Lib.Net.Ip

/-! # Live: an instance's watches of queries, told "may have changed" after a commit that writes what one reads, and re-checked oldest first -/

@[expose] public section

namespace Lanes.Db.Live

/-- Whom a connection is counted against (`Config.connsShare`, `Config.watchesShare`): its session
where it has one, else the address it came from. -/
inductive Client where
  | session (id : String)
  | peer (addr : Ip.Addr)
  /-- No address known: counted only against the instance's limits. -/
  | unknown
  deriving DecidableEq, Hashable, Repr

/-- A limit a connection was refused at. -/
inductive Limit where
  | conns_max
  | conns_per_session_max
  | conns_per_peer_max
  deriving DecidableEq, Hashable, Repr

/-- The limit's name, as the server says it to a client. -/
def Limit.name : Limit → String
  | .conns_max => "conns_max"
  | .conns_per_session_max => "conns_per_session_max"
  | .conns_per_peer_max => "conns_per_peer_max"

structure Config where
  conns_max : Nat := 10000
  watches_per_conn_max : Nat := 64
  watches_max : Nat := 10000
  /-- Connections of one session; one past it is answered `full`, so one client cannot hold
  `conns_max`. -/
  conns_per_session_max : Nat := 16
  /-- Connections of one address with no session. Larger than a session's: an office or a
  carrier's NAT puts many people behind one address. -/
  conns_per_peer_max : Nat := 64
  /-- Watches of one session, across its connections; one past it is answered `share`. -/
  watches_per_session_max : Nat := 256
  /-- Watches of one address with no session, across its connections. -/
  watches_per_peer_max : Nat := 1024
  /-- Watches each `recheck` marks to be told without a commit naming them; 0 reads as 1. -/
  recheck_max : Nat := 16
  /-- Recent commits kept, so that a watch made after one of them is told at once. -/
  log_max : Nat := 256
  deriving DecidableEq, Repr

def Config.recheck (cfg : Config) : Nat := max 1 cfg.recheck_max

/-- The connections client `k` may hold, and the limit named when it holds them; none for a client
not known, which only `conns_max` holds. -/
def Config.connsShare (cfg : Config) : Client → Option (Nat × Limit)
  | .session _ => some (cfg.conns_per_session_max, .conns_per_session_max)
  | .peer _ => some (cfg.conns_per_peer_max, .conns_per_peer_max)
  | .unknown => none

/-- The watches client `k` may hold; none for a client not known, which only `watches_max` holds. -/
def Config.watchesShare (cfg : Config) : Client → Option Nat
  | .session _ => some cfg.watches_per_session_max
  | .peer _ => some cfg.watches_per_peer_max
  | .unknown => none

/-- Re-checks within which every watch is told, whatever commits were heard: the watches over
`recheck` a re-check, rounded up. -/
def Config.interval (cfg : Config) : Nat := (cfg.watches_max + cfg.recheck - 1) / cfg.recheck

/-- What a commit wrote meets what a query read; what a response's version saw of a commit, every
commit before it included; and whether one version is at least another.
Each may answer `true` when unsure, but `atLeast`: the cost is a refetch. -/
structure Matcher where
  touches : List Change → List Span → Bool
  sees : Version → Version → Bool
  atLeast : Version → Version → Bool

structure Watch where
  conn : Nat
  query : Nat
  reads : List Span
  /-- A commit or a re-check named it since it was last told. -/
  dirty : Bool
  deriving DecidableEq, Repr, Hashable

/-- An open connection and the client it is counted against. -/
structure Conn where
  id : Nat
  client : Client
  deriving DecidableEq, Repr, Hashable

structure State where
  conns : List Conn := []
  /-- Least recently told first: a tick tells the first `recheck` and every dirty one, and moves
  each told to the end. -/
  watches : List Watch := []
  /-- Notifications were lost since the last tick, so every watch may have changed. -/
  lost : Bool := false
  /-- The last commits heard, oldest first, at most `log_max`. -/
  log : List (Version × List Change) := []
  /-- The version read after notifications were last lost: commits it did not see may have gone
  unheard. None before one was read. -/
  heardSince : Option Version := none
  /-- The newest commit dropped from the log. -/
  dropped : Option Version := none
  deriving DecidableEq, Repr, Hashable

inductive In where
  /-- Connection `c` of client `k` opened. -/
  | opened (c : Nat) (k : Client)
  /-- After a fetch whose response had version `v` and read `reads`. A watch held already keeps its
  place. -/
  | watch (c : Nat) (q : Nat) (reads : List Span) (v : Version)
  | unwatch (c : Nat) (q : Nat)
  | gone (c : Nat)
  /-- A notification: commit `k` wrote `writes`. -/
  | commit (k : Version) (writes : List Change)
  /-- Notifications may have been lost, and `v` was read after: at the start, when the listener
  connected again, or when its inbox was full. -/
  | lost (v : Version)
  /-- Tell the watches marked, or every watch after a loss. -/
  | tick
  /-- Mark the `recheck` watches least recently told, which the next tick tells. -/
  | recheck
  deriving DecidableEq, Repr, Hashable

inductive Out where
  | changed (c : Nat) (qs : List Nat)
  /-- Every watched query may have changed. -/
  | resync (c : Nat)
  /-- Over `watches_per_conn_max` or `watches_max`, or from a connection not open. -/
  | refused (c : Nat) (q : Nat)
  /-- Over its client's share of watches (`Config.watchesShare`): nothing is kept of it, and it may
  be watched again once the client holds fewer. -/
  | share (c : Nat) (q : Nat)
  /-- Over `conns_max`, or its client's share of connections (`Config.connsShare`). -/
  | full (c : Nat) (why : Limit)
  deriving DecidableEq, Repr, Hashable

/-- The connection an output is for. -/
def Out.conn : Out → Nat
  | .changed c _ | .resync c | .refused c _ | .share c _ | .full c _ => c

variable (cfg : Config) (fp : Matcher)

def Watch.is (c : Nat) (q : Nat) (w : Watch) : Bool := w.conn == c && w.query == q

def held (s : State) (c : Nat) : Nat := (s.watches.filter (·.conn == c)).length

/-- The client connection `c` is counted against, while it is open. -/
def clientOf (s : State) (c : Nat) : Option Client := (s.conns.find? (·.id == c)).map (·.client)

/-- The connections client `k` holds. -/
def connsOf (s : State) (k : Client) : Nat := (s.conns.filter (·.client == k)).length

/-- The watches client `k` holds, across its connections. -/
def watchesOf (s : State) (k : Client) : Nat :=
  (s.watches.filter (fun w => clientOf s w.conn == some k)).length

/-- A commit `v` did not see may have written what `reads` reads, as far as the instance knows. -/
def missed (s : State) (reads : List Span) (v : Version) : Bool :=
  s.log.any (fun (k, w) => !fp.sees v k && fp.touches w reads)
    || s.heardSince.all (!fp.atLeast v ·) || s.dropped.any (!fp.sees v ·)

def opened (s : State) (c : Nat) (k : Client) : State × List Out :=
  if (clientOf s c).isSome then (s, [])
  else if cfg.conns_max ≤ s.conns.length then (s, [.full c .conns_max])
  else match cfg.connsShare k with
    | some (cap, why) => if cap ≤ connsOf s k then (s, [.full c why]) else ({ s with conns := ⟨c, k⟩ :: s.conns }, [])
    | none => ({ s with conns := ⟨c, k⟩ :: s.conns }, [])

def watch (s : State) (c : Nat) (q : Nat) (reads : List Span) (v : Version) :
    State × List Out :=
  let dirty := missed fp s reads v
  if s.watches.any (Watch.is c q) then
    ({ s with watches := s.watches.map fun w =>
        if w.is c q then { w with reads, dirty := w.dirty || dirty } else w }, [])
  else match clientOf s c with
    | none => (s, [.refused c q])
    | some k =>
      if cfg.watches_per_conn_max ≤ held s c || cfg.watches_max ≤ s.watches.length then
        (s, [.refused c q])
      else if (cfg.watchesShare k).any (· ≤ watchesOf s k) then (s, [.share c q])
      else ({ s with watches := s.watches ++ [{ conn := c, query := q, reads, dirty }] }, [])

def commit (s : State) (k : Version) (writes : List Change) : State :=
  let log := s.log ++ [(k, writes)]
  let cut := log.length - cfg.log_max
  { s with
    watches := s.watches.map fun w => { w with dirty := w.dirty || fp.touches writes w.reads }
    log := log.drop cut
    dropped := ((log.take cut).getLast?.map (·.1)).or s.dropped }

def recheck (ws : List Watch) : List Watch :=
  (ws.take cfg.recheck).map ({ · with dirty := true }) ++ ws.drop cfg.recheck

def told (s : State) (w : Watch) : Bool := w.dirty || s.lost

/-- One output for each connection with a watch told, in the order of its first. -/
def tell (s : State) (ws : List Watch) : List Out :=
  if s.lost then
    let (_, rev) := ws.foldl (init := ((∅ : Std.HashSet Nat), ([] : List Out))) fun (seen, acc) w =>
      if seen.contains w.conn then (seen, acc)
      else (seen.insert w.conn, .resync w.conn :: acc)
    rev.reverse
  else
    let (revOrder, grouped) := ws.foldl
      (init := (([] : List Nat), (∅ : Std.HashMap Nat (List Nat))))
      fun (order, map) w =>
        match map[w.conn]? with
        | some qs => (order, map.insert w.conn (w.query :: qs))
        | none => (w.conn :: order, map.insert w.conn [w.query])
    revOrder.reverse.map fun c =>
      .changed c (grouped.getD c []).reverse

def tick (s : State) : State × List Out :=
  let ws := s.watches
  if !s.lost && !ws.any (·.dirty) then (s, [])
  else
    let out := ws.filter (told s)
    ({ s with watches := ws.filter (!told s ·) ++ out.map ({ · with dirty := false }), lost := false },
      tell s out)

def step (s : State) : In → State × List Out
  | .opened c k => opened cfg s c k
  | .watch c q reads v => watch cfg fp s c q reads v
  | .unwatch c q => ({ s with watches := s.watches.filter (!·.is c q) }, [])
  | .gone c => ({ s with conns := s.conns.filter (·.id != c), watches := s.watches.filter (·.conn != c) }, [])
  | .commit k writes => (commit cfg fp s k writes, [])
  | .lost v => ({ s with lost := true, heardSince := some v }, [])
  | .tick => tick s
  | .recheck => ({ s with watches := recheck cfg s.watches }, [])

/-- Whether a client takes a response of version `v` for a query whose last taken had version
`had`: never one older than what it shows. -/
def accepts (fp : Matcher) (had : Option Version) (v : Version) : Bool :=
  match had with
  | none => true
  | some h => fp.atLeast v h

/-! ## Indexed watch engine (`HashMap` / `HashSet` implementation, proved equivalent to `State`) -/

/-- Partitioning of reads and writes into index buckets so `commit` only visits
candidate watches instead of scanning all watches. -/
structure IndexSpec where
  fp : Matcher
  readBuckets : List Span → List SpanBucket
  writeBuckets : List Change → List SpanBucket

/-- Soundness of an `IndexSpec`: whenever a write touches a read, they share at least one bucket. -/
def IndexSpec.Sound (spec : IndexSpec) : Prop :=
  ∀ w r, spec.fp.touches w r = true → ∃ b, b ∈ spec.writeBuckets w ∧ b ∈ spec.readBuckets r

structure WatchEntry where
  reads : List Span
  dirty : Bool
  seq : Nat
  buckets : List SpanBucket
  deriving DecidableEq, Repr

/-- Indexed live-watch state using `Std.HashMap` / `Std.HashSet` indexes keyed by connection,
bucket, and watch ID (connection, query), plus a monotonic `seq` and banker's LRU queue. Proved functionally
equivalent to the list reference `State` in `Lanes/Db/LiveSound.lean`. -/
structure IndexedState where
  /-- Each open connection's client. -/
  conns : Std.HashMap Nat Client := {}
  /-- Each client's open connections, for clients with one. -/
  connsOf : Std.HashMap Client Nat := {}
  /-- Each client's watches, for clients with one. -/
  watchesOf : Std.HashMap Client Nat := {}
  watches : Std.HashMap (Nat × Nat) WatchEntry := {}
  byConn : Std.HashMap Nat (Std.HashSet Nat) := {}
  byBucket : Std.HashMap SpanBucket (Std.HashSet (Nat × Nat)) := {}
  dirtySet : Std.HashSet (Nat × Nat) := ∅
  lruFront : List (Nat × Nat × Nat) := []
  lruBack : List (Nat × Nat × Nat) := []
  nextSeq : Nat := 0
  lost : Bool := false
  log : List (Version × List Change) := []
  heardSince : Option Version := none
  dropped : Option Version := none

namespace Indexed

def held (s : IndexedState) (c : Nat) : Nat :=
  (s.byConn[c]?.map (·.size)).getD 0

/-- One more of `k`. -/
def bump (m : Std.HashMap Client Nat) (k : Client) : Std.HashMap Client Nat :=
  m.insert k (m.getD k 0 + 1)

/-- One fewer of `k`, which is erased at none. -/
def drop (m : Std.HashMap Client Nat) (k : Client) : Std.HashMap Client Nat :=
  if m.getD k 0 ≤ 1 then m.erase k else m.insert k (m.getD k 0 - 1)

def addConn (byC : Std.HashMap Nat (Std.HashSet Nat)) (c : Nat) (q : Nat) :
    Std.HashMap Nat (Std.HashSet Nat) :=
  byC.insert c ((byC[c]?.getD ∅).insert q)

def removeConn (byC : Std.HashMap Nat (Std.HashSet Nat)) (c : Nat) (q : Nat) :
    Std.HashMap Nat (Std.HashSet Nat) :=
  match byC[c]? with
  | none => byC
  | some s =>
    let s' := s.erase q
    if s'.isEmpty then byC.erase c else byC.insert c s'

def addBuckets (byB : Std.HashMap SpanBucket (Std.HashSet (Nat × Nat))) (k : Nat × Nat) (bs : List SpanBucket) :
    Std.HashMap SpanBucket (Std.HashSet (Nat × Nat)) :=
  bs.foldl (init := byB) fun m b => m.insert b ((m[b]?.getD ∅).insert k)

def removeBuckets (byB : Std.HashMap SpanBucket (Std.HashSet (Nat × Nat))) (k : Nat × Nat) (bs : List SpanBucket) :
    Std.HashMap SpanBucket (Std.HashSet (Nat × Nat)) :=
  bs.foldl (init := byB) fun m b =>
    match m[b]? with
    | none => m
    | some s =>
      let s' := s.erase k
      if s'.isEmpty then m.erase b else m.insert b s'

def isLive (watches : Std.HashMap (Nat × Nat) WatchEntry) (item : Nat × Nat × Nat) : Bool :=
  match watches[(item.2.1, item.2.2)]? with
  | some e => e.seq == item.1
  | none => false

def liveLru (watches : Std.HashMap (Nat × Nat) WatchEntry)
    (front back : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  (front ++ back.reverse).filter (isLive watches)

/-- Pop up to `n` live `(seq, c, q)` entries from the front of the banker's LRU queue,
discarding stale entries whose `seq` no longer matches `watches[(c, q)]`. -/
def popLive (watches : Std.HashMap (Nat × Nat) WatchEntry) :
    Nat → List (Nat × Nat × Nat) → List (Nat × Nat × Nat) →
    List (Nat × Nat × Nat) × List (Nat × Nat × Nat) × List (Nat × Nat × Nat)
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

def toWatch (k : Nat × Nat) (e : WatchEntry) : Watch :=
  { conn := k.1, query := k.2, reads := e.reads, dirty := e.dirty }

def missed (spec : IndexSpec) (s : IndexedState) (reads : List Span) (v : Version) : Bool :=
  s.log.any (fun (k, w) => !spec.fp.sees v k && spec.fp.touches w reads)
    || s.heardSince.all (!spec.fp.atLeast v ·) || s.dropped.any (!spec.fp.sees v ·)

def opened (cfg : Config) (s : IndexedState) (c : Nat) (k : Client) :
    IndexedState × List Out :=
  if s.conns.contains c then (s, [])
  else if cfg.conns_max ≤ s.conns.size then (s, [.full c .conns_max])
  else match cfg.connsShare k with
    | some (cap, why) =>
      if cap ≤ s.connsOf.getD k 0 then (s, [.full c why])
      else ({ s with conns := s.conns.insert c k, connsOf := bump s.connsOf k }, [])
    | none => ({ s with conns := s.conns.insert c k, connsOf := bump s.connsOf k }, [])

def watch (cfg : Config) (spec : IndexSpec) (s : IndexedState)
    (c : Nat) (q : Nat) (reads : List Span) (v : Version) : IndexedState × List Out :=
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
    match s.conns[c]? with
    | none => (s, [.refused c q])
    | some k =>
      if cfg.watches_per_conn_max ≤ held s c || cfg.watches_max ≤ s.watches.size then
        (s, [.refused c q])
      else if (cfg.watchesShare k).any (· ≤ s.watchesOf.getD k 0) then (s, [.share c q])
      else
        let seq := s.nextSeq
        let entry : WatchEntry := { reads, dirty, seq, buckets := newBuckets }
        ({ s with
            watches := s.watches.insert (c, q) entry
            watchesOf := bump s.watchesOf k
            byConn := addConn s.byConn c q
            byBucket := addBuckets s.byBucket (c, q) newBuckets
            dirtySet := if dirty then s.dirtySet.insert (c, q) else s.dirtySet
            lruBack := (seq, c, q) :: s.lruBack
            nextSeq := seq + 1 }, [])

def unwatch (s : IndexedState) (c : Nat) (q : Nat) : IndexedState :=
  match s.watches[(c, q)]? with
  | none => s
  | some e =>
    { s with
        watches := s.watches.erase (c, q)
        watchesOf := match s.conns[c]? with
          | some k => drop s.watchesOf k
          | none => s.watchesOf
        byConn := removeConn s.byConn c q
        byBucket := removeBuckets s.byBucket (c, q) e.buckets
        dirtySet := s.dirtySet.erase (c, q) }

def gone (s : IndexedState) (c : Nat) : IndexedState :=
  let s1 := match s.byConn[c]? with
    | none => s
    | some qs => qs.fold (init := s) fun acc q => unwatch acc c q
  { s1 with
      conns := s1.conns.erase c
      connsOf := match s1.conns[c]? with
        | some k => drop s1.connsOf k
        | none => s1.connsOf
      byConn := s1.byConn.erase c }

def commit (cfg : Config) (spec : IndexSpec) (s : IndexedState)
    (k : Version) (writes : List Change) : IndexedState :=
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

def recheck (cfg : Config) (s : IndexedState) : IndexedState :=
  let (taken, f', b') := popLive s.watches cfg.recheck s.lruFront s.lruBack
  let (ws', ds') := taken.foldl (init := (s.watches, s.dirtySet)) fun (ws, ds) (_, c, q) =>
    match ws[(c, q)]? with
    | some e => (ws.insert (c, q) { e with dirty := true }, ds.insert (c, q))
    | none => (ws, ds)
  { s with watches := ws', dirtySet := ds', lruFront := taken ++ f', lruBack := b' }

def tick (cfg : Config) (s : IndexedState) :
    IndexedState × List Out :=
  if !s.lost && s.dirtySet.isEmpty then (s, [])
  else
    let raw : List ((Nat × Nat) × WatchEntry) :=
      if s.lost then s.watches.toList
      else s.dirtySet.toList.filterMap fun k => s.watches[k]?.map (k, ·)
    let sorted := raw.mergeSort (fun a b => decide (a.2.seq ≤ b.2.seq))
    let outWatches := sorted.map fun (k, e) => toWatch k e
    let outs := tell { lost := s.lost } outWatches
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

def step (cfg : Config) (spec : IndexSpec) (s : IndexedState) :
    In → IndexedState × List Out
  | .opened c k => opened cfg s c k
  | .watch c q reads v => watch cfg spec s c q reads v
  | .unwatch c q => (unwatch s c q, [])
  | .gone c => (gone s c, [])
  | .commit k writes => (commit cfg spec s k writes, [])
  | .lost v => ({ s with lost := true, heardSince := some v }, [])
  | .tick => tick cfg s
  | .recheck => (recheck cfg s, [])

end Indexed

end Lanes.Db.Live
