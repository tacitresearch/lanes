/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Live
public import Lanes.Db.Store
public import Lanes.Web.Http.LiveWire
public import Lanes.Web.Http.Stream
public import Std.Sync.Channel
public import Std.Data.HashMap
public import Lanes.Db.Relay
public import Lanes.Web.Http.Gate
public import Lanes.Lib.Crypto.Random
public import Lanes.Runtime.IO.Log
public import Lanes.Web.Http.Static
public import Lanes.Web.IO.Cores
public import Lanes.Lib.Net.Percent

/-! # Live routes served: the live machine (`Db.Live`) on a thread of its own, fed by the store's announcements, a timer and the streams' pulls, its outputs handed to each stream's next pull -/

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

/-- The client: `lanesLive.watch(url, render)` fetches `url`, calls `render` with each body it
takes, and fetches it again when the server says it may have changed (`docs/LIVE.md`). -/
def script : String := include_str "live.js"

/-- Static asset metadata for `/_lanes/live.js` (SHA-256 ETag, `Cache-Control`, `nosniff`). -/
def scriptAsset : Static.Asset :=
  Static.Asset.ofText scriptPath script "text/javascript; charset=utf-8" "public, max-age=3600"

/-- Answer `GET /_lanes/live.js` with ETag/`304`/`nosniff`/`Cache-Control`, or `none` for other
paths or non-`GET` methods. -/
def scriptResponse? (request : Request) : Option Response :=
  Static.serve [scriptAsset] request

/-- Per-stream lease timestamp, event counter, session binding, watch expiry, revocation flag,
optional POST subscription handle, watch-id expiry table, and pending events stored atomically
together so eviction, auth re-check, and delivery cannot race. -/
structure StreamSlot where
  lastPulled_ms : Nat
  lastEvent : Nat
  session : String := ""
  expires_s : Nat := 0
  pending : Pending := {}
  revoked : Bool := false
  handle : Option String := none
  watches : Std.HashMap Nat Nat := {}

/-- Active streams, POST handle index, and connections awaiting `.gone` delivery to `Db.Live`,
held in one reference so `active.size + gone.size ≤ conns_max` and handles never leak. -/
structure StreamTable where
  active : Std.HashMap Nat StreamSlot := {}
  handles : Std.HashMap String Nat := {}
  gone : Std.HashSet Nat := ∅

def StreamTable.evict (st : StreamTable) (c : Nat) : StreamTable :=
  let handles' := match st.active.get? c with
    | some slot => match slot.handle with
      | some h => st.handles.erase h
      | none => st.handles
    | none => st.handles
  { active := st.active.erase c, handles := handles', gone := st.gone.insert c }

structure Runner where
  inbox : Std.CloseableChannel In
  /-- Active streams, POST handles, and pending `.gone` cleanups (`active.size + gone.size ≤ conns_max`). -/
  streams : IO.Ref StreamTable
  /-- Newly opened streams waiting to be registered in the timer's local lease heap (bounded by `conns_max`). -/
  newConns : IO.Ref (Std.HashMap Nat Nat)
  nextConn : IO.Ref Nat
  stopping : IO.Ref Bool
  stopListening : IO.Ref (BaseIO Unit)
  opts : Options
  keys : Auth.Keys
  /-- Dedicated machine thread handle, joined in `Runner.stop`. -/
  machineTask : Option (Task (Except IO.Error Unit)) := none
  /-- Dedicated timer/lease/revocation thread handle, joined in `Runner.stop`. -/
  timerTask : Option (Task (Except IO.Error Unit)) := none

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

def heapPop (h : Array (Nat × Nat)) : Option ((Nat × Nat) × Array (Nat × Nat)) :=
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

/-- Sleep up to `total_ms` in small clamped chunks so `Runner.stop` joins the timer promptly. -/
def sleepInterruptible (stopping : IO.Ref Bool) (total_ms : Nat) : BaseIO Unit := do
  let mut rem := total_ms
  while rem > 0 do
    if ← stopping.get then break
    let step := min rem 50
    IO.sleep (clampUInt32 step)
    rem := rem - step

/-- Try to tell the machine that `c` is gone; if its inbox is full, `c` stays in `streams.gone`
(retaining its `conns_max` slot) until the timer delivers `.gone c` blocking. -/
def deferGone (r : Runner) (c : Nat) : BaseIO Unit := do
  if ← r.inbox.trySend (.gone c) then
    r.streams.modify fun st => { st with gone := st.gone.erase c }

/-- Keep an output for its stream's next pull; one for a stream let go of is dropped atomically. -/
def take (r : Runner) (out : Out) : BaseIO Unit := do
  let c := match out with | .changed c _ | .resync c | .refused c _ | .full c => c
  r.streams.modify fun st =>
    match st.active.get? c with
    | some slot =>
      if slot.revoked then st
      else { st with active := st.active.insert c { slot with pending := slot.pending.add out } }
    | none => st

/-- Immediately mark all active streams belonging to `session` as revoked so their next pull emits
`expired` and closes cleanly. Returns the number of streams marked revoked. -/
def revokeSession (r : Runner) (session : String) : BaseIO Nat := do
  r.streams.modifyGet fun st =>
    let (count, active') := st.active.fold (init := (0, st.active)) fun (n, m) c slot =>
      if slot.session == session && !slot.revoked then
        (n + 1, m.insert c { slot with revoked := true, pending := {} })
      else (n, m)
    (count, { st with active := active' })

/-- Compute the earliest expiry timestamp across a watch map, or `fallback` if empty. -/
def minExpiry (ws : Std.HashMap Nat Nat) (fallback : Nat) : Nat :=
  match ws.fold (init := (none : Option Nat)) fun acc _ exp =>
    match acc with
    | none => some exp
    | some cur => some (min cur exp) with
  | some m => m
  | none => fallback

/-- Start the indexed live machine, its timer/revocation checker, and a listener of `announcements`.
If `announcements.listen` throws, stops and joins both background threads before rethrowing. -/
def start (opts : Options) (keys : Auth.Keys) (announcements : Announcements) : IO Runner := do
  let inbox ← Std.CloseableChannel.new (some (max 1 opts.inbox_max))
  let r : Runner := { inbox, streams := ← IO.mkRef {}, newConns := ← IO.mkRef {}
                      nextConn := ← IO.mkRef ((← Random.randomNat 4) + 1)
                      stopping := ← IO.mkRef false, stopListening := ← IO.mkRef (pure ()), opts, keys }
  let machine : IO Unit := do
    let mut s : IndexedState := {}
    repeat
      let some x ← inbox.sync.recv | break
      let (s', outs) := Db.Live.Indexed.step opts.cfg indexSpec s x
      s := s'
      for o in outs do r.take o
  let machineTask ← IO.asTask machine (prio := .dedicated)
  let timer : IO Unit := do
    let mut rechecked_ms ← IO.monoMsNow
    let mut authChecked_ms ← IO.monoMsNow
    let mut leases : Array (Nat × Nat) := #[]
    while !(← r.stopping.get) do
      let jitter := (← Random.randomNat 2) % (opts.jitter_ms + 1)
      sleepInterruptible r.stopping (opts.tick_ms + jitter)
      if ← r.stopping.get then break
      let deferred := (← r.streams.get).gone.toArray
      for c in deferred do
        if (← (inbox.sync.send (.gone c)).toBaseIO) matches .ok () then
          r.streams.modify fun st => { st with gone := st.gone.erase c }
      let now ← IO.monoMsNow
      if rechecked_ms + opts.recheck_ms ≤ now then
        if ← inbox.trySend .recheck then rechecked_ms := now
      discard <| inbox.trySend .tick
      match opts.checkAuth with
      | some check =>
        if authChecked_ms + opts.revocationCheck_ms ≤ now then
          authChecked_ms := now
          let st ← r.streams.get
          let sessions := st.active.fold (init := (∅ : Std.HashSet String)) fun acc _ slot =>
            if slot.revoked then acc else acc.insert slot.session
          for sess in sessions.toArray do
            if ← r.stopping.get then break
            match ← (check sess).toBaseIO with
            | .ok true => pure ()
            | .ok false => discard <| r.revokeSession sess
            | .error _ => pure ()
      | none => pure ()
      let added ← r.newConns.modifyGet fun m => (m, {})
      leases := added.fold (init := leases) fun h c dueAt => heapPush h (dueAt, c)
      let mut candidates : Array Nat := #[]
      repeat
        match leases[0]? with
        | some (dueAt, _) =>
          if dueAt < now then
            match heapPop leases with
            | some ((_, c), rest) =>
              leases := rest
              candidates := candidates.push c
            | none => break
          else break
        | none => break
      unless candidates.isEmpty do
        let (stale, renew) ← r.streams.modifyGet fun st =>
          let (stale, renew, st') := candidates.foldl (init := (#[], #[], st))
            fun (stale, renew, tbl) c =>
              match tbl.active.get? c with
              | none => (stale, renew, tbl)
              | some slot =>
                if slot.lastPulled_ms + opts.lease_ms < now then
                  (stale.push c, renew, tbl.evict c)
                else
                  (stale, renew.push (slot.lastPulled_ms + opts.lease_ms, c), tbl)
          ((stale, renew), st')
        for item in renew do
          leases := heapPush leases item
        for c in stale do
          if (← (inbox.sync.send (.gone c)).toBaseIO) matches .ok () then
            r.streams.modify fun st => { st with gone := st.gone.erase c }
  let timerTask ← IO.asTask timer (prio := .dedicated)
  let r := { r with machineTask := some machineTask, timerTask := some timerTask }
  -- Sent blocking: an announcement is never dropped for a full inbox; the store holds the rest.
  match ← (announcements.listen fun
    | .commit k cs => discard (inbox.sync.send (.commit k cs)).toBaseIO
    | .lost v => discard (inbox.sync.send (.lost v)).toBaseIO).toBaseIO with
  | .ok stop =>
    r.stopListening.set stop
    return r
  | .error e =>
    r.stopping.set true
    discard <| r.inbox.close.toBaseIO
    discard <| IO.wait machineTask
    discard <| IO.wait timerTask
    throw e

/-- Stop the listener, close the machine inbox, and join both `machineTask` and `timerTask`. -/
def stop (r : Runner) : BaseIO Unit := do
  r.stopping.set true
  (← r.stopListening.get)
  discard <| r.inbox.close.toBaseIO
  match r.machineTask with
  | some t => discard <| IO.wait t
  | none => pure ()
  match r.timerTask with
  | some t => discard <| IO.wait t
  | none => pure ()

inductive SubLookup where
  | missing
  | revoked (c : Nat)
  | mismatch
  | limit
  | ok (c : Nat) (count : Nat)

/-- Handle `POST /_lanes/live`: create, update, remove watches on, or close a server-side
subscription handle off the URL query string. Safe to run on an offload thread so `checkAuth`
may query the database. -/
def handleSub (r : Runner) (req : Request) : IO Response := do
  let subReq ← match SubRequest.parseBody req.body with
    | .ok sr => pure sr
    | .error msg => return SubResponse.toHttpResponse 400 (.err "bad_request" msg)
  let now_s ← match ← Clock.wallMs.toBaseIO with
    | .ok ms => pure (ms / 1000)
    | .error _ => return SubResponse.toHttpResponse 503 (.err "unavailable" "wall clock unavailable")
  let session := r.opts.sessionOf req
  match r.opts.checkAuth with
  | some check =>
    match ← (check session).toBaseIO with
    | .ok true => pure ()
    | .ok false =>
      discard <| r.revokeSession session
      return SubResponse.toHttpResponse 401 (.err "expired" "session revoked")
    | .error _ =>
      return SubResponse.toHttpResponse 503 (.err "unavailable" "auth check unavailable")
  | none => pure ()
  let maxTokBytes := max r.opts.token_max subToken_max
  let verifyAll (ws : List SubWatch) : Option (List (Nat × Watch × Nat)) :=
    ws.mapM fun sw =>
      (Watch.ofTokenWithExpiryMax? r.keys now_s sw.token session maxTokBytes).map fun (w, exp) =>
        (sw.id, w, exp)
  match subReq with
  | .create ws =>
    let some verified := verifyAll ws
      | return SubResponse.toHttpResponse 403 (.err "denied" "a token does not verify")
    let watchMap := verified.foldl (init := ({} : Std.HashMap Nat Nat)) fun m (id, _, exp) => m.insert id exp
    if watchMap.size > r.opts.cfg.watches_per_conn_max then
      return SubResponse.toHttpResponse 400 (.err "limit" "watches_per_conn_max")
    let c ← r.nextConn.modifyGet fun n => (n, n + 1)
    let handle := b64 (← Random.randomBytes 24)
    let now ← IO.monoMsNow
    let expires_s := minExpiry watchMap (now_s + r.opts.token_s)
    let taken ← r.streams.modifyGet fun st =>
      if st.active.size + st.gone.size < r.opts.cfg.conns_max && !st.handles.contains handle then
        let slot : StreamSlot := {
          lastPulled_ms := now, lastEvent := 0, session, expires_s,
          handle := some handle, watches := watchMap }
        (true, { st with active := st.active.insert c slot, handles := st.handles.insert handle c })
      else (false, st)
    unless taken do
      return SubResponse.toHttpResponse 503 (.err "full" "conns_max")
    unless ← r.inbox.trySend (.opened c) do
      r.streams.modify fun st => { st with active := st.active.erase c, handles := st.handles.erase handle }
      return SubResponse.toHttpResponse 503 (.err "busy" "inbox_max")
    for (id, w, _) in verified do
      unless ← r.inbox.trySend (.watch c id w.spans w.version) do
        r.streams.modify (·.evict c)
        r.deferGone c
        return SubResponse.toHttpResponse 503 (.err "busy" "inbox_max")
    r.newConns.modify (·.insert c (now + r.opts.lease_ms))
    return SubResponse.toHttpResponse 200 (.subscribed handle watchMap.size [])
  | .upsert handle ws =>
    let some verified := verifyAll ws
      | return SubResponse.toHttpResponse 403 (.err "denied" "a token does not verify")
    let now ← IO.monoMsNow
    let outcome ← r.streams.modifyGet fun st =>
      match st.handles.get? handle with
      | none => (SubLookup.missing, st)
      | some c =>
        match st.active.get? c with
        | none => (SubLookup.missing, { st with handles := st.handles.erase handle })
        | some slot =>
          if slot.revoked then (SubLookup.revoked c, st.evict c)
          else if slot.session != session then (SubLookup.mismatch, st)
          else
            let watches' := verified.foldl (init := slot.watches) fun m (id, _, exp) => m.insert id exp
            if watches'.size > r.opts.cfg.watches_per_conn_max then
              (SubLookup.limit, st)
            else
              let expires_s := minExpiry watches' (now_s + r.opts.token_s)
              let slot' := { slot with lastPulled_ms := now, watches := watches', expires_s }
              (SubLookup.ok c watches'.size, { st with active := st.active.insert c slot' })
    match outcome with
    | .missing => return SubResponse.toHttpResponse 404 (.err "not_found" "unknown subscription handle")
    | .revoked c =>
      r.newConns.modify (·.erase c)
      r.deferGone c
      return SubResponse.toHttpResponse 401 (.err "expired" "session revoked")
    | .mismatch => return SubResponse.toHttpResponse 403 (.err "denied" "session mismatch")
    | .limit => return SubResponse.toHttpResponse 400 (.err "limit" "watches_per_conn_max")
    | .ok c count =>
      for (id, w, _) in verified do
        unless ← r.inbox.trySend (.watch c id w.spans w.version) do
          return SubResponse.toHttpResponse 503 (.err "busy" "inbox_max")
      return SubResponse.toHttpResponse 200 (.subscribed handle count [])
  | .remove handle ids =>
    let now ← IO.monoMsNow
    let outcome ← r.streams.modifyGet fun st =>
      match st.handles.get? handle with
      | none => (SubLookup.missing, st)
      | some c =>
        match st.active.get? c with
        | none => (SubLookup.missing, { st with handles := st.handles.erase handle })
        | some slot =>
          if slot.revoked then (SubLookup.revoked c, st.evict c)
          else if slot.session != session then (SubLookup.mismatch, st)
          else
            let watches' := ids.foldl (init := slot.watches) fun m id => m.erase id
            let expires_s := minExpiry watches' (now_s + r.opts.token_s)
            let slot' := { slot with lastPulled_ms := now, watches := watches', expires_s }
            (SubLookup.ok c watches'.size, { st with active := st.active.insert c slot' })
    match outcome with
    | .missing => return SubResponse.toHttpResponse 404 (.err "not_found" "unknown subscription handle")
    | .revoked c =>
      r.newConns.modify (·.erase c)
      r.deferGone c
      return SubResponse.toHttpResponse 401 (.err "expired" "session revoked")
    | .mismatch => return SubResponse.toHttpResponse 403 (.err "denied" "session mismatch")
    | .limit => return SubResponse.toHttpResponse 400 (.err "limit" "watches_per_conn_max")
    | .ok c count =>
      for id in ids do
        discard <| r.inbox.trySend (.unwatch c id)
      return SubResponse.toHttpResponse 200 (.removed handle count)
  | .close handle =>
    let closedConn ← r.streams.modifyGet fun st =>
      match st.handles.get? handle with
      | none => (none, st)
      | some c =>
        match st.active.get? c with
        | none => (none, { st with handles := st.handles.erase handle })
        | some slot =>
          if slot.session == session || slot.revoked then (some c, st.evict c)
          else (none, st)
    match closedConn with
    | some c =>
      r.newConns.modify (·.erase c)
      r.deferGone c
    | none => pure ()
    return SubResponse.toHttpResponse 200 (.closed handle)

inductive AttachOutcome where
  | missing
  | revoked (c : Nat)
  | denied (c : Nat)
  | ok (c : Nat) (evId : Nat) (count : Nat)

def openedSub (r : Runner) (handle : String) (now_s : Nat) (session : String) : BaseIO Response := do
  let now ← IO.monoMsNow
  let outcome ← r.streams.modifyGet fun st =>
    match st.handles.get? handle with
    | none => (AttachOutcome.missing, st)
    | some c =>
      match st.active.get? c with
      | none => (AttachOutcome.missing, { st with handles := st.handles.erase handle })
      | some slot =>
        if slot.revoked then (AttachOutcome.revoked c, st.evict c)
        else if session != slot.session || (!slot.watches.isEmpty && !(now_s < slot.expires_s)) then
          (AttachOutcome.denied c, st.evict c)
        else
          let nextEv := slot.lastEvent + 1
          let slot' := { slot with lastPulled_ms := now, lastEvent := nextEv }
          (AttachOutcome.ok c nextEv slot.watches.size, { st with active := st.active.insert c slot' })
  match outcome with
  | .missing => return event 0 0 "denied" "unknown subscription handle"
  | .revoked c =>
    r.newConns.modify (·.erase c)
    r.deferGone c
    return event 0 0 "expired" "session revoked"
  | .denied c =>
    r.newConns.modify (·.erase c)
    r.deferGone c
    return event 0 0 "denied" "session or token expired"
  | .ok c evId count =>
    return event c evId "watching" (toString count)

def openedLegacy (r : Runner) (head : Request) (now_s : Nat) (session : String) : BaseIO Response := do
  match tokens head with
  | .error why => return event 0 0 "denied" why
  | .ok ts =>
    let some watches := ts.mapM (Watch.ofTokenWithExpiry? r.keys now_s · session)
      | return event 0 0 "denied" "a token does not verify"
    let expires_s := match watches with
      | [] => 0
      | (_, exp0) :: rest => rest.foldl (fun acc (_, exp) => min acc exp) exp0
    let c ← r.nextConn.modifyGet fun n => (n, n + 1)
    let now ← IO.monoMsNow
    -- Held before the machine hears of it, so that its first outputs are kept, bounded by conns_max.
    let taken ← r.streams.modifyGet fun st =>
      if st.active.size + st.gone.size < r.opts.cfg.conns_max then
        (true, { st with active := st.active.insert c { lastPulled_ms := now, lastEvent := 1, session, expires_s } })
      else (false, st)
    unless taken do return event 0 0 "full" "conns_max"
    unless ← r.inbox.trySend (.opened c) do
      r.streams.modify fun st => { st with active := st.active.erase c }
      return event 0 0 "busy" "inbox_max"
    for ((w, _), i) in watches.zipIdx do
      unless ← r.inbox.trySend (.watch c i w.spans w.version) do
        -- Move `c` from active to gone atomically before trying `.gone`, so no output is kept and no slot leaks.
        r.streams.modify (·.evict c)
        r.deferGone c
        return event 0 0 "busy" "inbox_max"
    r.newConns.modify (·.insert c (now + r.opts.lease_ms))
    return event c 1 "watching" (toString watches.length)

/-- A stream's first pull: attaches to a POST-negotiated subscription handle (`?sub=<handle>`),
or opens a legacy `?w=…` stream from URL tokens. -/
def opened (r : Runner) (head : Request) : BaseIO Response := do
  let now_s ← match ← Clock.wallMs.toBaseIO with
    | .ok ms => pure (ms / 1000)
    | .error _ => return event 0 0 "denied" "wall clock unavailable"
  let session := r.opts.sessionOf head
  match subHandle? head with
  | some handle => r.openedSub handle now_s session
  | none => r.openedLegacy head now_s session

inductive PullOutcome where
  | finished
  | denied
  | expired
  | nothing
  | emit (evId : Nat) (name data : String)

/-- A stream's later pull: checks DB-backed session revocation (`expired`), watch token expiry,
and stateless `sessionOf` identity (`denied`), then delivers pending events or nothing yet. -/
def pulled (r : Runner) (request : Request) (after : Option String) : BaseIO Response := do
  match after.bind eventId? with
  | some (c, _) =>
    let now_s? : Option Nat ← match ← Clock.wallMs.toBaseIO with
      | .ok ms => pure (some (ms / 1000))
      | .error _ => pure none
    let session := r.opts.sessionOf request
    let now ← IO.monoMsNow
    let outcome ← r.streams.modifyGet fun st =>
      match st.active.get? c with
      | none => (PullOutcome.finished, st)
      | some slot =>
        if slot.revoked then
          (PullOutcome.expired, st.evict c)
        else
          let validTime := match now_s? with
            | some now_s => slot.watches.isEmpty && slot.handle.isSome || now_s < slot.expires_s
            | none => false
          if !validTime || session != slot.session then
            (PullOutcome.denied, st.evict c)
          else
            match slot.pending.next with
            | none =>
              (PullOutcome.nothing, { st with active := st.active.insert c { slot with lastPulled_ms := now } })
            | some (e, rest) =>
              let nextEv := slot.lastEvent + 1
              (PullOutcome.emit nextEv e.1 e.2,
                { st with active := st.active.insert c { slot with lastPulled_ms := now, lastEvent := nextEv, pending := rest } })
    match outcome with
    | .finished => return Response.finished
    | .expired =>
      r.newConns.modify (·.erase c)
      r.deferGone c
      return event 0 0 "expired" "session revoked"
    | .denied =>
      r.newConns.modify (·.erase c)
      r.deferGone c
      return event 0 0 "denied" "session or token expired"
    | .nothing => return Response.nothing
    | .emit evId name data => return event c evId name data
  | none => return Response.finished

/-- Answer a pull of a live stream (`GET /_lanes/live`): the first opens or attaches it. -/
def pull (r : Runner) (request : Request) : BaseIO (Option Response) := do
  match Stream.msg? request with
  | some (.pull _ index after) =>
    if request.method != .get || request.path != streamPath then return none
    if index == 0 then return some (← r.opened request) else return some (← r.pulled request after)
  | some (.piece ..) | some (.abort _) | none => return none

/-- A route as its client fetches it again: its path and query, percent-encoded. -/
def route (r : Request) : String :=
  "/" ++ "/".intercalate (r.path.map percentEncode) ++
    if r.query.isEmpty then ""
    else "?" ++ "&".intercalate (r.query.map fun (k, v) => percentEncode k ++ "=" ++ percentEncode v)

end Runner

end Lanes.Http.Live
