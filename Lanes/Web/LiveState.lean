/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Live
public import Lanes.Db.Store
public import Lanes.Web.Http.LiveWire
public import Lanes.Web.Http.Gate
public import Lanes.Web.Http.Router
public import Lanes.Lib.Net.Percent
public import Std.Data.HashMap
public import Std.Data.HashSet

/-! Pure live-route subscription table state machine, lease min-heap, token/watch verification,
expiry/revocation transitions, and pull/disconnect decisions (`Lanes/Web/IO/Live.lean`). -/

@[expose] public section

namespace Lanes.Http.Live

open Lanes.Db

structure Options where
  /-- The first signs tokens, and any verifies the tokens that name its id, so keys rotate
  without breaking a client mid-roll. A program with live routes and no key is refused. -/
  keys : List Auth.Signer := []
  cfg : Db.Live.Config := { watches_per_conn_max := subWatches_max }
  /-- Each tick waits `tick_ms` and up to `jitter_ms` more. -/
  tick_ms : Nat := 50
  jitter_ms : Nat := 25
  /-- Every watch is told within `cfg.interval` re-checks of this, whatever the store announced
  (`docs/LIVE.md`, "Timing"). -/
  recheck_ms : Nat := 30000
  /-- A stream not pulled for this long is gone. -/
  lease_ms : Nat := 30000
  /-- How long a token is good for. -/
  token_s : Nat := 86400
  /-- Maximum byte size of emitted watch tokens (default `Live.token_max`; raise up to
  `Live.subToken_max` for POST-only subscriptions to avoid coarsening wide spans). -/
  token_max : Nat := Live.token_max
  /-- Inputs waiting for the machine; a pull or a tick past it is refused. -/
  inbox_max : Nat := 4096
  /-- Extracts the session binding for watch tokens from a request (`""` when unauthenticated). -/
  sessionOf : Request → String := fun _ => ""
  /-- Optional database-backed session revocation check (`session → IO Bool`): returning `false`
  immediately revokes all live streams for that session and rejects new POST subscriptions. -/
  checkAuth : Option (String → IO Bool) := none
  /-- How often the background timer polls `checkAuth` for active sessions. -/
  revocationCheck_ms : Nat := 1000
  /-- Whether to set the `Secure` attribute on the `Path=/_lanes/live` stateless subscription cookie. -/
  cookieSecure : Bool := false

def Options.signing (o : Options) : Option Auth.Keys :=
  match o.keys with
  | [] => none
  | current :: previous => some { current, previous }

abbrev In := Db.Live.In Nat Nat Version Version (List Change) (List Span)

abbrev Out := Db.Live.Out Nat Nat

abbrev State := Db.Live.State Nat Nat Version Version (List Change) (List Span)

abbrev IndexedState :=
  Db.Live.IndexedState Nat Nat Version Version (List Change) (List Span) SpanBucket

def footprint : Db.Live.Footprint Version Version (List Change) (List Span) :=
  { touches := Change.touches, sees := Version.atLeast, atLeast := Version.atLeast }

/-- Bucket index spec tying `Db.Live.Indexed` to `Span.buckets` and `Change.buckets`. -/
def indexSpec : Db.Live.IndexSpec Version Version (List Change) (List Span) SpanBucket where
  fp := footprint
  readBuckets spans := (spans.flatMap Span.buckets).eraseDups
  writeBuckets cs := (cs.flatMap Change.buckets).eraseDups

/-- Per-stream lease timestamp, event counter, session binding, watch expiry, revocation flag,
optional POST subscription handle, watch table `(watchId → (Watch, expires_s))`, and pending events
stored atomically together so eviction, auth re-check, and delivery cannot race. -/
structure StreamSlot where
  lastPulled_ms : Nat
  lastEvent : Nat
  session : String := ""
  expires_s : Nat := 0
  pending : Pending := {}
  revoked : Bool := false
  handle : Option String := none
  watches : Std.HashMap Nat (Watch × Nat) := {}
  /-- Owning HTTP stream `headId` on its core loop, used for <1ms push wake-pipe delivery (#647). -/
  headId : Option ReqId := none

/-- Active streams, POST handle index, HTTP headId reverse index, and connections awaiting `.gone`
delivery to `Db.Live`, held in one reference so `active.size + gone.size ≤ conns_max` and handles
never leak. -/
structure StreamTable where
  active : Std.HashMap Nat StreamSlot := {}
  handles : Std.HashMap String Nat := {}
  byHead : Std.HashMap ReqId Nat := {}
  gone : Std.HashSet Nat := ∅

namespace Runner

def heapPush (h : Array (Nat × Nat)) (item : Nat × Nat) : Array (Nat × Nat) :=
  siftUp h.size (h.push item) h.size
where
  siftUp : Nat → Array (Nat × Nat) → Nat → Array (Nat × Nat)
    | 0, a, _ => a
    | fuel + 1, a, i =>
      if i == 0 then a
      else
        let p := (i - 1) / 2
        if a[i]!.1 < a[p]!.1 then siftUp fuel (a.swapIfInBounds i p) p
        else a

private def heapPop (h : Array (Nat × Nat)) : Option ((Nat × Nat) × Array (Nat × Nat)) :=
  if h.isEmpty then none
  else
    let top := h[0]!
    let last := h[h.size - 1]!
    let rest := h.pop
    if rest.isEmpty then some (top, rest)
    else some (top, siftDown rest.size (rest.set! 0 last) 0)
where
  siftDown : Nat → Array (Nat × Nat) → Nat → Array (Nat × Nat)
    | 0, a, _ => a
    | fuel + 1, a, i =>
      let l := 2 * i + 1
      let r := l + 1
      if l < a.size then
        let best := if r < a.size && a[r]!.1 < a[l]!.1 then r else l
        if a[best]!.1 < a[i]!.1 then siftDown fuel (a.swapIfInBounds i best) best
        else a
      else a

/-- Drain every `(dueAt, connId)` entry with `dueAt < now` from the lease min-heap. -/
@[no_expose] def popDueLeases (leases : Array (Nat × Nat)) (now : Nat) :
    Array Nat × Array (Nat × Nat) :=
  go leases.size leases #[]
where
  go : Nat → Array (Nat × Nat) → Array Nat → Array Nat × Array (Nat × Nat)
    | 0, h, acc => (acc, h)
    | fuel + 1, h, acc =>
      match h[0]? with
      | some (dueAt, _) =>
        if dueAt < now then
          match heapPop h with
          | some ((_, c), rest) => go fuel rest (acc.push c)
          | none => (acc, h)
        else (acc, h)
      | none => (acc, h)

/-- Compute the earliest expiry timestamp across a watch map, or `fallback` if empty. -/
def minExpiry (ws : Std.HashMap Nat (Watch × Nat)) (fallback : Nat) : Nat :=
  match ws.fold (init := (none : Option Nat)) fun acc _ (_, exp) =>
    match acc with
    | none => some exp
    | some cur => some (min cur exp) with
  | some m => m
  | none => fallback

/-- Verify all POST subscription watch tokens against `keys`, `now_s`, `session`, and `maxTokBytes`. -/
def verifySubWatches (keys : Auth.Keys) (now_s : Nat) (session : String) (maxTokBytes : Nat)
    (ws : List SubWatch) : Option (List (Nat × Watch × Nat)) :=
  ws.mapM fun sw =>
    (Watch.ofTokenWithExpiryMax? keys now_s sw.token session maxTokBytes).map fun (w, exp) =>
      (sw.id, w, exp)

/-- Build the `watchId → (Watch, expires_s)` map from verified POST watch entries. -/
def watchExpiryMap (verified : List (Nat × Watch × Nat)) : Std.HashMap Nat (Watch × Nat) :=
  verified.foldl (init := ({} : Std.HashMap Nat (Watch × Nat))) fun m (id, w, exp) =>
    m.insert id (w, exp)

/-- Build a `StatelessSub` snapshot from a handle and its validated watch map. -/
def statelessSubOf (handle : String) (ws : Std.HashMap Nat (Watch × Nat)) : StatelessSub :=
  { handle
    watches := ws.toList.map fun (id, (watch, expires_s)) => { id, watch, expires_s } }

/-- Whether an input to `Db.Live.Indexed.step` should trigger immediate coalescing and `.tick` flush. -/
def needsFlush (x : In) (s : IndexedState) : Bool :=
  match x with
  | .commit .. | .lost _ => !s.dirtySet.isEmpty || s.lost
  | .opened _ | .watch .. | .unwatch .. | .gone _ | .tick | .recheck => false

inductive SubLookup where
  | missing
  | revoked (c : Nat)
  | mismatch
  | limit
  | ok (c : Nat) (count : Nat)

/-- Partition a `SubLookup` into either an HTTP error response (plus optional evicted conn id) or
the accepted `(connId, watchCount)` pair. -/
def SubLookup.asExcept : SubLookup → Except (Option Nat × Response) (Nat × Nat)
  | .missing => .error (none, SubResponse.toHttpResponse 404 (.err "not_found" "unknown subscription handle"))
  | .revoked c => .error (some c, SubResponse.toHttpResponse 401 (.err "expired" "session revoked"))
  | .mismatch => .error (none, SubResponse.toHttpResponse 403 (.err "denied" "session mismatch"))
  | .limit => .error (none, SubResponse.toHttpResponse 400 (.err "limit" "watches_per_conn_max"))
  | .ok c count => .ok (c, count)

/-- What one `upsertSub` wrote on connection `c`: each watch id it set, with the entry before and
the entry it wrote. -/
structure UpsertUndo where
  c : Nat
  touched : List (Nat × Option (Watch × Nat) × Option (Watch × Nat))
  fallback_s : Nat

inductive AttachOutcome where
  | missing
  | revoked (c : Nat)
  | denied (c : Nat)
  | ok (c : Nat) (evId : Nat) (count : Nat)

def AttachOutcome.response : AttachOutcome → Option Nat × Response
  | .missing => (none, event 0 0 "denied" "unknown subscription handle")
  | .revoked c => (some c, event 0 0 "expired" "session revoked")
  | .denied c => (some c, event 0 0 "denied" "session or token expired")
  | .ok c evId count => (none, event c evId "watching" (toString count))

inductive PullOutcome where
  | finished
  | denied
  | expired
  | nothing
  | emit (evId : Nat) (name data : String)

def PullOutcome.response (c : Nat) : PullOutcome → Bool × Response
  | .finished => (false, Response.finished)
  | .expired => (true, event 0 0 "expired" "session revoked")
  | .denied => (true, event 0 0 "denied" "session or token expired")
  | .nothing => (false, Response.nothing)
  | .emit evId name data => (false, event c evId name data)

/-- A route as its client fetches it again: its path and query, percent-encoded. -/
def route (r : Request) : String :=
  "/" ++ "/".intercalate (r.path.map percentEncode) ++
    if r.query.isEmpty then ""
    else "?" ++ "&".intercalate (r.query.map fun (k, v) => percentEncode k ++ "=" ++ percentEncode v)

/-- What a live query that read `spans` at `v` gives its route at `now_s`: a token of the route,
the version and the spans under the first key, and whether the token the request watches under
must be replaced. -/
def mint (opts : Options) (keys : Auth.Keys) (now_s : Nat) (req : Request) (topic : String)
    (v : Version) (spans : List Span) : Effect.LiveToken :=
  let session := opts.sessionOf req
  let w : Watch := { route := if topic.startsWith "/" then topic else route req, version := v, spans }
  let old? := (req.header? watchingHeader).bind fun t =>
    Watch.ofTokenWithMax? keys now_s t session opts.token_max
  { topic, version := v.xmax
    token := w.tokenWithMax keys (now_s + opts.token_s) session opts.token_max
    versionHeader := some (version v), rewatch := rewatch old? w }

end Runner

namespace StreamTable

open Runner

def evict (st : StreamTable) (c : Nat) : StreamTable :=
  let (handles', byHead') := match st.active.get? c with
    | some slot =>
      let hs := match slot.handle with
        | some h => st.handles.erase h
        | none => st.handles
      let bh := match slot.headId with
        | some hid => st.byHead.erase hid
        | none => st.byHead
      (hs, bh)
    | none => (st.handles, st.byHead)
  { active := st.active.erase c, handles := handles', byHead := byHead', gone := st.gone.insert c }

/-- Enqueue a `Db.Live.Out` onto its stream slot and return its owning `headId` to wake, if active. -/
def takeOut (st : StreamTable) (out : Out) : Option ReqId × StreamTable :=
  let c := match out with | .changed c _ | .resync c | .refused c _ | .full c => c
  match st.active.get? c with
  | some slot =>
    if slot.revoked then (none, st)
    else (slot.headId, { st with active := st.active.insert c { slot with pending := slot.pending.add out } })
  | none => (none, st)

/-- Mark every non-revoked stream belonging to `session` as revoked, returning `(count, wakeHeadIds)`. -/
def revokeSession (st : StreamTable) (session : String) : (Nat × Array ReqId) × StreamTable :=
  let (count, wakeIds, active') := st.active.fold (init := (0, (#[] : Array ReqId), st.active))
    fun (n, ws, m) c slot =>
      if slot.session == session && !slot.revoked then
        let ws' := match slot.headId with | some hid => ws.push hid | none => ws
        (n + 1, ws', m.insert c { slot with revoked := true, pending := {} })
      else (n, ws, m)
  ((count, wakeIds), { st with active := active' })

/-- Distinct non-revoked session strings currently active in `st`. -/
def activeSessions (st : StreamTable) : Array String :=
  (st.active.fold (init := (∅ : Std.HashSet String)) fun acc _ slot =>
    if slot.revoked then acc else acc.insert slot.session).toArray

/-- Partition candidate lease expirations into `(staleConns, renewedLeases)` and evict stale streams. -/
def expireCandidates (st : StreamTable) (candidates : Array Nat) (lease_ms now : Nat) :
    (Array Nat × Array (Nat × Nat)) × StreamTable :=
  let (stale, renew, st') := candidates.foldl (init := (#[], #[], st))
    fun (stale, renew, tbl) c =>
      match tbl.active.get? c with
      | none => (stale, renew, tbl)
      | some slot =>
        if slot.lastPulled_ms + lease_ms < now then
          (stale.push c, renew, tbl.evict c)
        else
          (stale, renew.push (slot.lastPulled_ms + lease_ms, c), tbl)
  ((stale, renew), st')

/-- Reserve a POST subscription slot if below `conns_max` and `handle` is unused. -/
def createSub (st : StreamTable) (conns_max c : Nat) (handle session : String)
    (now expires_s : Nat) (watchMap : Std.HashMap Nat (Watch × Nat)) : Bool × StreamTable :=
  if st.active.size + st.gone.size < conns_max && !st.handles.contains handle then
    let slot : StreamSlot := {
      lastPulled_ms := now, lastEvent := 0, session, expires_s,
      handle := some handle, watches := watchMap }
    (true, { st with active := st.active.insert c slot, handles := st.handles.insert handle c })
  else (false, st)

def rollbackSub (st : StreamTable) (c : Nat) (handle : String) : StreamTable :=
  { st with active := st.active.erase c, handles := st.handles.erase handle }

/-- Hydrate a verified stateless subscription onto this instance (zero shared RAM across replicas). -/
def hydrateStateless (st : StreamTable) (conns_max c : Nat) (sub : StatelessSub)
    (session : String) (now now_s token_s : Nat) (headId : Option ReqId) : Bool × StreamTable :=
  if st.active.size + st.gone.size < conns_max then
    let watchMap := sub.watches.foldl (init := ({} : Std.HashMap Nat (Watch × Nat)))
      fun m sw => m.insert sw.id (sw.watch, sw.expires_s)
    let expires_s := minExpiry watchMap (now_s + token_s)
    let byHead' := match headId with
      | some hid => st.byHead.insert hid c
      | none => st.byHead
    let lastEvent := if headId.isSome then 1 else 0
    let slot : StreamSlot := {
      lastPulled_ms := now, lastEvent, session, expires_s,
      handle := some sub.handle, watches := watchMap, headId }
    let handles' := if st.handles.contains sub.handle then st.handles else st.handles.insert sub.handle c
    (true, { st with active := st.active.insert c slot, handles := handles', byHead := byHead' })
  else (false, st)

/-- Insert or update watches on an existing POST subscription handle, returning the updated
`(StatelessSub, expires_s)` snapshot on success for minting a fresh stateless cookie. -/
def upsertSub (st : StreamTable) (watches_max token_s now now_s : Nat)
    (handle session : String) (verified : List (Nat × Watch × Nat)) :
    (SubLookup × Option (StatelessSub × Nat × UpsertUndo)) × StreamTable :=
  match st.handles.get? handle with
  | none => ((.missing, none), st)
  | some c =>
    match st.active.get? c with
    | none => ((.missing, none), { st with handles := st.handles.erase handle })
    | some slot =>
      if slot.revoked then ((.revoked c, none), st.evict c)
      else if slot.session != session then ((.mismatch, none), st)
      else
        let watches' := verified.foldl (init := slot.watches) fun m (id, w, exp) => m.insert id (w, exp)
        if watches'.size > watches_max then ((.limit, none), st)
        else
          let expires_s := minExpiry watches' (now_s + token_s)
          let slot' := { slot with lastPulled_ms := now, watches := watches', expires_s }
          let undo : UpsertUndo := {
            c, fallback_s := now_s + token_s
            touched := verified.map fun (id, _, _) => (id, slot.watches.get? id, watches'.get? id) }
          ((.ok c watches'.size, some (statelessSubOf handle watches', expires_s, undo)),
            { st with active := st.active.insert c slot' })

/-- Undo what one `upsertSub` wrote on `u.c`, leaving every other connection as it is: an id in
`sent` (unwatched in `Db.Live`) is erased, any other id it set goes back to its entry before, and
an id written since by someone else is left alone. -/
def undoUpsert (st : StreamTable) (u : UpsertUndo) (sent : List Nat) : StreamTable :=
  match st.active.get? u.c with
  | none => st
  | some slot =>
    let watches' := u.touched.foldl (init := slot.watches) fun m (id, before, wrote) =>
      if m.get? id != wrote then m
      else if id ∈ sent then m.erase id
      else match before with
        | some e => m.insert id e
        | none => m.erase id
    let slot' := { slot with watches := watches', expires_s := minExpiry watches' u.fallback_s }
    { st with active := st.active.insert u.c slot' }

theorem undoUpsert_other (st : StreamTable) (u : UpsertUndo) (sent : List Nat) (c : Nat)
    (h : c ≠ u.c) : (st.undoUpsert u sent).active.get? c = st.active.get? c := by
  unfold undoUpsert
  split
  · rfl
  · simp only [Std.HashMap.get?_insert]
    have : (u.c == c) = false := by simpa [beq_iff_eq] using Ne.symm h
    simp [this]

theorem upsertSub_undo_other {st st' : StreamTable} {watches_max token_s now now_s : Nat}
    {handle session : String} {verified : List (Nat × Watch × Nat)} {l : SubLookup}
    {sub : StatelessSub} {exp : Nat} {u : UpsertUndo} (sent : List Nat) (c : Nat)
    (hrun : st.upsertSub watches_max token_s now now_s handle session verified =
      ((l, some (sub, exp, u)), st'))
    (h : c ≠ u.c) : (st'.undoUpsert u sent).active.get? c = st.active.get? c := by
  rw [undoUpsert_other _ _ _ _ h]
  unfold upsertSub at hrun
  split at hrun
  · simp at hrun
  · rename_i c0 _
    split at hrun
    · simp at hrun
    · split at hrun
      · simp at hrun
      · split at hrun
        · simp at hrun
        · dsimp only at hrun
          split at hrun
          · simp at hrun
          · simp only [Prod.mk.injEq, Option.some.injEq] at hrun
            obtain ⟨⟨-, -, -, rfl⟩, rfl⟩ := hrun
            simp only [Std.HashMap.get?_insert]
            have : (c0 == c) = false := by simpa [beq_iff_eq] using Ne.symm h
            simp [this]

theorem undoUpsert_index (st : StreamTable) (u : UpsertUndo) (sent : List Nat) :
    (st.undoUpsert u sent).handles = st.handles ∧ (st.undoUpsert u sent).byHead = st.byHead ∧
      (st.undoUpsert u sent).gone = st.gone := by
  unfold undoUpsert
  split <;> exact ⟨rfl, rfl, rfl⟩

/-- Remove watch ids from an existing POST subscription handle, returning the updated
`(StatelessSub, expires_s)` snapshot on success for minting a fresh stateless cookie. -/
def removeSub (st : StreamTable) (token_s now now_s : Nat)
    (handle session : String) (ids : List Nat) :
    (SubLookup × Option (StatelessSub × Nat)) × StreamTable :=
  match st.handles.get? handle with
  | none => ((.missing, none), st)
  | some c =>
    match st.active.get? c with
    | none => ((.missing, none), { st with handles := st.handles.erase handle })
    | some slot =>
      if slot.revoked then ((.revoked c, none), st.evict c)
      else if slot.session != session then ((.mismatch, none), st)
      else
        let watches' := ids.foldl (init := slot.watches) fun m id => m.erase id
        let expires_s := minExpiry watches' (now_s + token_s)
        let slot' := { slot with lastPulled_ms := now, watches := watches', expires_s }
        ((.ok c watches'.size, some (statelessSubOf handle watches', expires_s)),
          { st with active := st.active.insert c slot' })

/-- Close a POST subscription handle if owned by `session` or already revoked. -/
def closeSub (st : StreamTable) (handle session : String) : Option Nat × StreamTable :=
  match st.handles.get? handle with
  | none => (none, st)
  | some c =>
    match st.active.get? c with
    | none => (none, { st with handles := st.handles.erase handle })
    | some slot =>
      if slot.session == session || slot.revoked then (some c, st.evict c)
      else (none, st)

/-- Attach an SSE stream (`headId`) to a POST subscription handle on its first pull. -/
def attachSub (st : StreamTable) (handle session : String) (now now_s : Nat)
    (headId : Option ReqId) : AttachOutcome × StreamTable :=
  match st.handles.get? handle with
  | none => (.missing, st)
  | some c =>
    match st.active.get? c with
    | none => (.missing, { st with handles := st.handles.erase handle })
    | some slot =>
      if slot.revoked then (.revoked c, st.evict c)
      else if session != slot.session || (!slot.watches.isEmpty && !(now_s < slot.expires_s)) then
        (.denied c, st.evict c)
      else
        let nextEv := slot.lastEvent + 1
        let byHead0 := match slot.headId with
          | some old => st.byHead.erase old
          | none => st.byHead
        let byHead' := match headId with
          | some hid => byHead0.insert hid c
          | none => byHead0
        let slot' := { slot with lastPulled_ms := now, lastEvent := nextEv, headId }
        (.ok c nextEv slot.watches.size,
          { st with active := st.active.insert c slot', byHead := byHead' })

/-- Process a subsequent SSE pull on connection `c`: validate revocation/expiry/session, refresh
lease + `headId`, and dequeue the next pending event if any. -/
def pull (st : StreamTable) (c now : Nat) (now_s? : Option Nat) (session : String)
    (headId : Option ReqId) : PullOutcome × StreamTable :=
  match st.active.get? c with
  | none => (.finished, st)
  | some slot =>
    if slot.revoked then
      (.expired, st.evict c)
    else
      let validTime := match now_s? with
        | some now_s => slot.watches.isEmpty && slot.handle.isSome || now_s < slot.expires_s
        | none => false
      if !validTime || session != slot.session then
        (.denied, st.evict c)
      else
        let (slotHead, byHead') := match headId with
          | some hid =>
            if slot.headId == some hid then (slot.headId, st.byHead)
            else
              let bh0 := match slot.headId with | some old => st.byHead.erase old | none => st.byHead
              (some hid, bh0.insert hid c)
          | none => (slot.headId, st.byHead)
        match slot.pending.next with
        | none =>
          (.nothing,
            { st with
              active := st.active.insert c { slot with lastPulled_ms := now, headId := slotHead }
              byHead := byHead' })
        | some (e, rest) =>
          let nextEv := slot.lastEvent + 1
          (.emit nextEv e.1 e.2,
            { st with
              active := st.active.insert c { slot with lastPulled_ms := now, lastEvent := nextEv,
                                                       pending := rest, headId := slotHead }
              byHead := byHead' })

/-- Handle SSE socket disconnect for `headId`: evict the live stream immediately so closing an SSE
socket frees its `conns_max` slot without waiting `lease_ms` (stateless signed cookies re-hydrate
seamlessly on any reconnect or subsequent `POST /_lanes/live`). -/
def disconnect (st : StreamTable) (headId : ReqId) : Option Nat × StreamTable :=
  match st.byHead.get? headId with
  | none => (none, st)
  | some c => (some c, st.evict c)

end StreamTable

end Lanes.Http.Live
