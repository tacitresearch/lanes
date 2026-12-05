/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.LiveState
public import Lanes.Web.Http.Stream
public import Std.Sync.Channel
public import Lanes.Lib.Crypto.Random
public import Lanes.Runtime.IO.Log
public import Lanes.Web.Http.Static
public import Lanes.Web.IO.Cores

/-! # Live routes served: thin IO shell driving `Db.Live` and `Live.StreamTable` (`Lanes/Web/LiveState.lean`) -/

@[expose] public section

namespace Lanes.Http.Live

open Lanes.Db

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

structure Runner where
  inbox : Std.CloseableChannel In
  /-- Active streams, POST handles, and pending `.gone` cleanups (`active.size + gone.size ≤ conns_max`). -/
  streams : IO.Ref StreamTable
  /-- Newly opened streams waiting to be registered in the timer's local lease heap (bounded by `conns_max`). -/
  newConns : IO.Ref (Std.HashMap Nat Nat)
  nextConn : IO.Ref Nat
  stopping : IO.Ref Bool
  stopListening : IO.Ref (BaseIO Unit)
  /-- Callback waking the core loop that owns `headId` for immediate push-on-notify SSE (#647). -/
  onWake : IO.Ref (ReqId → BaseIO Unit)
  opts : Options
  keys : Auth.Keys
  /-- Dedicated machine thread handle, joined in `Runner.stop`. -/
  machineTask : Option (Task (Except IO.Error Unit)) := none
  /-- Dedicated timer/lease/revocation thread handle, joined in `Runner.stop`. -/
  timerTask : Option (Task (Except IO.Error Unit)) := none

namespace Runner

/-- Attach the server's core-loop stream waker (`Shared.wakeStream`) for immediate push delivery (#647). -/
def attachWake (r : Runner) (wake : ReqId → BaseIO Unit) : BaseIO Unit :=
  r.onWake.set wake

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

/-- Keep an output for its stream and immediately wake the stream's core loop via wake pipe (#647). -/
def take (r : Runner) (out : Out) : BaseIO Unit := do
  if let some hid ← r.streams.modifyGet (·.takeOut out) then
    (← r.onWake.get) hid

/-- Immediately mark all active streams belonging to `session` as revoked and wake their core loops
so they emit `expired` and close immediately. Returns the number of streams marked revoked. -/
def revokeSession (r : Runner) (session : String) : BaseIO Nat := do
  let (count, toWake) ← r.streams.modifyGet (·.revokeSession session)
  let wake ← r.onWake.get
  for hid in toWake do wake hid
  return count

/-- Start the indexed live machine, its timer/revocation checker, and a listener of `announcements`.
If `announcements.listen` throws, stops and joins both background threads before rethrowing. -/
def start (opts : Options) (keys : Auth.Keys) (announcements : Announcements) : IO Runner := do
  let inbox ← Std.CloseableChannel.new (some (max 1 opts.inbox_max))
  let r : Runner := { inbox, streams := ← IO.mkRef {}, newConns := ← IO.mkRef {}
                      nextConn := ← IO.mkRef ((← Random.randomNat 4) + 1)
                      stopping := ← IO.mkRef false, stopListening := ← IO.mkRef (pure ())
                      onWake := ← IO.mkRef (fun _ => pure ()), opts, keys }
  let machine : IO Unit := do
    let mut s : IndexedState := {}
    repeat
      let some x ← inbox.sync.recv | break
      let (s1, outs1) := Db.Live.Indexed.step opts.cfg indexSpec s x
      s := s1
      for o in outs1 do r.take o
      if needsFlush x s then
        for _ in [0:64] do
          match ← inbox.tryRecv with
          | some more =>
            let (s', outs') := Db.Live.Indexed.step opts.cfg indexSpec s more
            s := s'
            for o in outs' do r.take o
          | none => break
        if !s.dirtySet.isEmpty || s.lost then
          let (s2, outs2) := Db.Live.Indexed.step opts.cfg indexSpec s .tick
          s := s2
          for o in outs2 do r.take o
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
          for sess in (← r.streams.get).activeSessions do
            if ← r.stopping.get then break
            match ← (check sess).toBaseIO with
            | .ok true => pure ()
            | .ok false => discard <| r.revokeSession sess
            | .error _ => pure ()
      | none => pure ()
      let added ← r.newConns.modifyGet fun m => (m, {})
      leases := added.fold (init := leases) fun h c dueAt => heapPush h (dueAt, c)
      let (candidates, restLeases) := popDueLeases leases now
      leases := restLeases
      unless candidates.isEmpty do
        let (stale, renew) ← r.streams.modifyGet (·.expireCandidates candidates opts.lease_ms now)
        for item in renew do leases := heapPush leases item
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
  match subReq with
  | .create ws =>
    let some verified := verifySubWatches r.keys now_s session maxTokBytes ws
      | return SubResponse.toHttpResponse 403 (.err "denied" "a token does not verify")
    let watchMap := watchExpiryMap verified
    if watchMap.size > r.opts.cfg.watches_per_conn_max then
      return SubResponse.toHttpResponse 400 (.err "limit" "watches_per_conn_max")
    let c ← r.nextConn.modifyGet fun n => (n, n + 1)
    let handle := b64 (← Random.randomBytes 24)
    let now ← IO.monoMsNow
    let expires_s := minExpiry watchMap (now_s + r.opts.token_s)
    unless ← r.streams.modifyGet (·.createSub r.opts.cfg.conns_max c handle session now expires_s watchMap) do
      return SubResponse.toHttpResponse 503 (.err "full" "conns_max")
    unless ← r.inbox.trySend (.opened c) do
      r.streams.modify (·.rollbackSub c handle)
      return SubResponse.toHttpResponse 503 (.err "busy" "inbox_max")
    for (id, w, _) in verified do
      unless ← r.inbox.trySend (.watch c id w.spans w.version) do
        r.streams.modify (·.evict c)
        r.deferGone c
        return SubResponse.toHttpResponse 503 (.err "busy" "inbox_max")
    r.newConns.modify (·.insert c (now + r.opts.lease_ms))
    return SubResponse.toHttpResponse 200 (.subscribed handle watchMap.size [])
  | .upsert handle ws =>
    let some verified := verifySubWatches r.keys now_s session maxTokBytes ws
      | return SubResponse.toHttpResponse 403 (.err "denied" "a token does not verify")
    let now ← IO.monoMsNow
    match (← r.streams.modifyGet (·.upsertSub r.opts.cfg.watches_per_conn_max r.opts.token_s now now_s handle session verified)).asExcept with
    | .error (evicted?, resp) =>
      if let some c := evicted? then r.newConns.modify (·.erase c); r.deferGone c
      return resp
    | .ok (c, count) =>
      for (id, w, _) in verified do
        unless ← r.inbox.trySend (.watch c id w.spans w.version) do
          return SubResponse.toHttpResponse 503 (.err "busy" "inbox_max")
      return SubResponse.toHttpResponse 200 (.subscribed handle count [])
  | .remove handle ids =>
    let now ← IO.monoMsNow
    match (← r.streams.modifyGet (·.removeSub r.opts.token_s now now_s handle session ids)).asExcept with
    | .error (evicted?, resp) =>
      if let some c := evicted? then r.newConns.modify (·.erase c); r.deferGone c
      return resp
    | .ok (c, count) =>
      for id in ids do discard <| r.inbox.trySend (.unwatch c id)
      return SubResponse.toHttpResponse 200 (.removed handle count)
  | .close handle =>
    if let some c ← r.streams.modifyGet (·.closeSub handle session) then
      r.newConns.modify (·.erase c); r.deferGone c
    return SubResponse.toHttpResponse 200 (.closed handle)

def openedSub (r : Runner) (handle : String) (now_s : Nat) (session : String)
    (headId : Option ReqId := none) : BaseIO Response := do
  let outcome ← r.streams.modifyGet (·.attachSub handle session (← IO.monoMsNow) now_s headId)
  let (evicted?, resp) := outcome.response
  if let some c := evicted? then r.newConns.modify (·.erase c); r.deferGone c
  return resp

def openedLegacy (r : Runner) (head : Request) (now_s : Nat) (session : String)
    (headId : Option ReqId := none) : BaseIO Response := do
  match tokens head with
  | .error why => return event 0 0 "denied" why
  | .ok ts =>
    let some watches := ts.mapM (Watch.ofTokenWithExpiry? r.keys now_s · session)
      | return event 0 0 "denied" "a token does not verify"
    let expires_s := minLegacyExpiry watches
    let c ← r.nextConn.modifyGet fun n => (n, n + 1)
    let now ← IO.monoMsNow
    -- Held before the machine hears of it, so that its first outputs are kept, bounded by conns_max.
    unless ← r.streams.modifyGet (·.openLegacy r.opts.cfg.conns_max c now expires_s session headId) do
      return event 0 0 "full" "conns_max"
    unless ← r.inbox.trySend (.opened c) do
      r.streams.modify (·.rollbackLegacy c headId)
      return event 0 0 "busy" "inbox_max"
    for ((w, _), i) in watches.zipIdx do
      unless ← r.inbox.trySend (.watch c i w.spans w.version) do
        -- Move `c` from active to gone atomically before trying `.gone`, so no output is kept and no slot leaks.
        r.streams.modify (·.evict c); r.deferGone c
        return event 0 0 "busy" "inbox_max"
    r.newConns.modify (·.insert c (now + r.opts.lease_ms))
    return event c 1 "watching" (toString watches.length)

/-- A stream's first pull: attaches to a POST-negotiated subscription handle (`?sub=<handle>`),
or opens a legacy `?w=…` stream from URL tokens. -/
def opened (r : Runner) (head : Request) (headId : Option ReqId := none) : BaseIO Response := do
  let now_s ← match ← Clock.wallMs.toBaseIO with
    | .ok ms => pure (ms / 1000)
    | .error _ => return event 0 0 "denied" "wall clock unavailable"
  let session := r.opts.sessionOf head
  match subHandle? head with
  | some handle => r.openedSub handle now_s session headId
  | none => r.openedLegacy head now_s session headId

/-- A stream's later pull: checks DB-backed session revocation (`expired`), watch token expiry,
and stateless `sessionOf` identity (`denied`), then delivers pending events or nothing yet. -/
def pulled (r : Runner) (request : Request) (after : Option String)
    (headId : Option ReqId := none) : BaseIO Response := do
  match after.bind eventId? with
  | some (c, _) =>
    let now_s? : Option Nat ← match ← Clock.wallMs.toBaseIO with
      | .ok ms => pure (some (ms / 1000))
      | .error _ => pure none
    let outcome ← r.streams.modifyGet (·.pull c (← IO.monoMsNow) now_s? (r.opts.sessionOf request) headId)
    let (evict, resp) := outcome.response c
    if evict then r.newConns.modify (·.erase c); r.deferGone c
    return resp
  | none => return Response.finished

/-- Typed live stream pull called directly by `Cores` without colon-header encoding (#647). -/
def pullTyped (r : Runner) (head : Request) (headId : ReqId) (index : Nat) (after : Option String) :
    BaseIO (Option Response) := do
  if head.method != .get || head.path != streamPath then return none
  if index == 0 then return some (← r.opened head (some headId))
  else return some (← r.pulled head after (some headId))

/-- Immediate disconnect cleanup when a live SSE client disconnects (`Conn.step .ended`, #647):
evicts and unwatches legacy `?w=` streams immediately; detaches socket `headId` on POST handles
so the handle remains valid until explicit `close` or lease expiry. -/
def disconnect (r : Runner) (headId : ReqId) : BaseIO Unit := do
  if let some c ← r.streams.modifyGet (·.disconnect headId) then
    r.newConns.modify (·.erase c)
    r.deferGone c

/-- Legacy pull entry point taking a `Stream.tag`-encoded `Request`. -/
def pull (r : Runner) (request : Request) : BaseIO (Option Response) := do
  match Stream.msg? request with
  | some (.pull headId index after) => r.pullTyped request headId index after
  | some (.piece ..) | some (.abort _) | none => return none

end Runner

end Lanes.Http.Live
