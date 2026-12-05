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
  cfg : Db.Live.Config := { watches_per_conn_max := tokens_max }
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
  /-- Inputs waiting for the machine; a pull or a tick past it is refused. -/
  inbox_max : Nat := 4096
  /-- Extracts the session binding for watch tokens from a request (`""` when unauthenticated). -/
  sessionOf : Request → String := fun _ => ""

def Options.signing (o : Options) : Option Auth.Keys :=
  match o.keys with
  | [] => none
  | current :: previous => some { current, previous }

abbrev In := Db.Live.In Nat Nat Version Version (List Change) (List Span)

abbrev Out := Db.Live.Out Nat Nat

abbrev State := Db.Live.State Nat Nat Version Version (List Change) (List Span)

def footprint : Db.Live.Footprint Version Version (List Change) (List Span) :=
  { touches := Change.touches, sees := Version.atLeast, atLeast := Version.atLeast }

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

/-- Per-stream lease timestamp, event counter, session binding, watch token expiry, and pending
events stored atomically together so eviction, auth re-check, and delivery cannot race. -/
structure StreamSlot where
  lastPulled_ms : Nat
  lastEvent : Nat
  session : String := ""
  expires_s : Nat := 0
  pending : Pending := {}

/-- Active streams and connections awaiting `.gone` delivery to `Db.Live`, held in one reference
so `active.size + gone.size ≤ conns_max` and a deferred `.gone` is never dropped. -/
structure StreamTable where
  active : Std.HashMap Nat StreamSlot := {}
  gone : Std.HashSet Nat := ∅

structure Runner where
  inbox : Std.CloseableChannel In
  /-- Active streams and pending `.gone` cleanups (`active.size + gone.size ≤ conns_max`). -/
  streams : IO.Ref StreamTable
  /-- Newly opened streams waiting to be registered in the timer's local lease heap (bounded by `conns_max`). -/
  newConns : IO.Ref (Std.HashMap Nat Nat)
  nextConn : IO.Ref Nat
  stopping : IO.Ref Bool
  stopListening : IO.Ref (BaseIO Unit)
  opts : Options
  keys : Auth.Keys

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
    | some slot => { st with active := st.active.insert c { slot with pending := slot.pending.add out } }
    | none => st

/-- Start the machine, its timer, and a listener of `announcements`. If `announcements.listen`
throws, stops and joins the background threads before rethrowing. -/
def start (opts : Options) (keys : Auth.Keys) (announcements : Announcements) : IO Runner := do
  let inbox ← Std.CloseableChannel.new (some (max 1 opts.inbox_max))
  let r : Runner := { inbox, streams := ← IO.mkRef {}, newConns := ← IO.mkRef {}
                      nextConn := ← IO.mkRef ((← Random.randomNat 4) + 1)
                      stopping := ← IO.mkRef false, stopListening := ← IO.mkRef (pure ()), opts, keys }
  let machine : IO Unit := do
    let mut s : State := {}
    repeat
      let some x ← inbox.sync.recv | break
      let (s', outs) := Db.Live.step opts.cfg footprint s x
      s := s'
      for o in outs do r.take o
  let machineTask ← IO.asTask machine (prio := .dedicated)
  let timer : IO Unit := do
    let mut rechecked_ms ← IO.monoMsNow
    let mut leases : Array (Nat × Nat) := #[]
    while !(← r.stopping.get) do
      let jitter := (← Random.randomNat 2) % (opts.jitter_ms + 1)
      IO.sleep (clampUInt32 (opts.tick_ms + jitter))
      if ← r.stopping.get then break
      let deferred := (← r.streams.get).gone.toArray
      for c in deferred do
        if (← (inbox.sync.send (.gone c)).toBaseIO) matches .ok () then
          r.streams.modify fun st => { st with gone := st.gone.erase c }
      let now ← IO.monoMsNow
      if rechecked_ms + opts.recheck_ms ≤ now then
        if ← inbox.trySend .recheck then rechecked_ms := now
      discard <| inbox.trySend .tick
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
          let (stale, renew, active', gone') := candidates.foldl (init := (#[], #[], st.active, st.gone))
            fun (stale, renew, m, g) c =>
              match m.get? c with
              | none => (stale, renew, m, g)
              | some slot =>
                if slot.lastPulled_ms + opts.lease_ms < now then
                  (stale.push c, renew, m.erase c, g.insert c)
                else
                  (stale, renew.push (slot.lastPulled_ms + opts.lease_ms, c), m, g)
          ((stale, renew), { active := active', gone := gone' })
        for item in renew do
          leases := heapPush leases item
        for c in stale do
          if (← (inbox.sync.send (.gone c)).toBaseIO) matches .ok () then
            r.streams.modify fun st => { st with gone := st.gone.erase c }
  let timerTask ← IO.asTask timer (prio := .dedicated)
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

def stop (r : Runner) : BaseIO Unit := do
  r.stopping.set true
  (← r.stopListening.get)
  discard <| r.inbox.close.toBaseIO

/-- A stream's first pull: its watches, from the tokens of its request; or why it is refused. -/
def opened (r : Runner) (head : Request) : BaseIO Response := do
  let now_s ← match ← Clock.wallMs.toBaseIO with
    | .ok ms => pure (ms / 1000)
    | .error _ => return event 0 0 "denied" "wall clock unavailable"
  let session := r.opts.sessionOf head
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
        r.streams.modify fun st => { active := st.active.erase c, gone := st.gone.insert c }
        r.deferGone c
        return event 0 0 "busy" "inbox_max"
    r.newConns.modify (·.insert c (now + r.opts.lease_ms))
    return event c 1 "watching" (toString watches.length)

inductive PullOutcome where
  | finished
  | denied
  | nothing
  | emit (evId : Nat) (name data : String)

/-- A stream's later pull: re-checks watch token expiry and the stateless `sessionOf` identity
(not database-backed session revocation), then delivers what was given for it since the last pull,
or nothing yet; a stream whose token expired, whose `sessionOf` changed, or that was evicted ends
immediately. -/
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
        let validTime := match now_s? with
          | some now_s => now_s < slot.expires_s
          | none => false
        if !validTime || session != slot.session then
          (PullOutcome.denied, { active := st.active.erase c, gone := st.gone.insert c })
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
    | .denied =>
      r.newConns.modify (·.erase c)
      r.deferGone c
      return event 0 0 "denied" "session or token expired"
    | .nothing => return Response.nothing
    | .emit evId name data => return event c evId name data
  | none => return Response.finished

/-- Answer a pull of a live stream (`GET /_lanes/live`): the first opens it. -/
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
