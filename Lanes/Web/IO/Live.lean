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
open Lanes.Runtime (ReqId)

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

structure Shell where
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
  /-- The router's trusted proxies, through which a request's address is read (`clientOf`). -/
  proxy : TrustedProxyConfig := {}
  /-- Whether a request through an unlisted proxy was warned of: once per start. -/
  warned : IO.Ref Bool
  /-- Whether an address share refused to a peer on the host or a private network was warned of:
  once per start. -/
  warnedShare : IO.Ref Bool
  checkSession : Option (String → IO Bool) := none
  /-- Dedicated machine thread handle, joined in `Shell.stop`. -/
  machineTask : Option (Task (Except IO.Error Unit)) := none
  /-- Dedicated timer/lease/revocation thread handle, joined in `Shell.stop`. -/
  timerTask : Option (Task (Except IO.Error Unit)) := none

namespace Shell

/-- Attach the server's core-loop stream waker (`Shared.wakeStream`) for immediate push delivery (#647). -/
def attachWake (r : Shell) (wake : ReqId → BaseIO Unit) : BaseIO Unit :=
  r.onWake.set wake

/-- Sleep up to `total_ms` in small clamped chunks so `Shell.stop` joins the timer promptly. -/
private def sleepInterruptible (stopping : IO.Ref Bool) (total_ms : Nat) : BaseIO Unit := do
  let mut rem := total_ms
  while rem > 0 do
    if ← stopping.get then break
    let step := min rem 50
    IO.sleep (clampUInt32 step)
    rem := rem - step

/-- Send `.gone c` if this sender claims it (`StreamTable.claim`), blocking or not: told once
sent; waiting again for the timer if not. Another sender's claim leaves it to that sender. -/
private def tellGone (r : Shell) (c : Nat) (blocking : Bool) : BaseIO Unit := do
  unless ← r.streams.modifyGet (·.claim c) do return
  let sent ← if blocking then
      pure ((← (r.inbox.sync.send (.gone c)).toBaseIO) matches .ok ())
    else r.inbox.trySend (.gone c)
  r.streams.modify fun st => if sent then st.told c else st.unclaim c

/-- Try to tell the machine that `c` is gone; if its inbox is full, `c` stays in `streams.gone`
(retaining its `conns_max` slot) until the timer delivers `.gone c` blocking. -/
private def deferGone (r : Shell) (c : Nat) : BaseIO Unit :=
  r.tellGone c (blocking := false)

/-- Keep an output for its stream and immediately wake the stream's core loop via wake pipe (#647). -/
private def take (r : Shell) (out : Out) : BaseIO Unit := do
  if let some hid ← r.streams.modifyGet (·.takeOut out) then
    (← r.onWake.get) hid

/-- Immediately mark all active streams belonging to `session` as revoked and wake their core loops
so they emit `expired` and close immediately. Returns the number of streams marked revoked. -/
private def revokeSession (r : Shell) (session : String) : BaseIO Nat := do
  let (count, toWake) ← r.streams.modifyGet (·.revokeSession session)
  let wake ← r.onWake.get
  for hid in toWake do wake hid
  return count

/-- Start the indexed live machine, its timer/revocation checker, and a listener of `announcements`.
If `announcements.listen` throws, stops and joins both background threads before rethrowing. -/
@[no_expose] def start (opts : Options) (keys : Auth.Keys) (announcements : Announcements)
    (checkSession : Option (String → IO Bool) := none) (proxy : TrustedProxyConfig := {}) :
    IO Shell := do
  let inbox ← Std.CloseableChannel.new (some (max 1 opts.inbox_max))
  let r : Shell := { inbox, streams := ← IO.mkRef {}, newConns := ← IO.mkRef {}
                     nextConn := ← IO.mkRef ((← Random.randomNat 4) + 1)
                     stopping := ← IO.mkRef false, stopListening := ← IO.mkRef (pure ())
                     onWake := ← IO.mkRef (fun _ => pure ()), opts, keys, proxy, checkSession
                     warned := ← IO.mkRef false, warnedShare := ← IO.mkRef false }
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
    let authBusy ← IO.mkRef false
    let mut authTask? : Option (Task (Except IO.Error Unit)) := none
    let mut leases : Array (Nat × Nat) := #[]
    while !(← r.stopping.get) do
      let jitter := (← Random.randomNat 2) % (opts.jitter_ms + 1)
      sleepInterruptible r.stopping (opts.tick_ms + jitter)
      if ← r.stopping.get then break
      for c in (← r.streams.get).waiting do
        r.tellGone c (blocking := true)
      let now ← IO.monoMsNow
      if rechecked_ms + opts.recheck_ms ≤ now then
        if ← inbox.trySend .recheck then rechecked_ms := now
      discard <| inbox.trySend .tick
      match r.checkSession with
      | some check =>
        if authChecked_ms + opts.revocationCheck_ms ≤ now then
          let wasBusy ← authBusy.modifyGet fun b => (b, true)
          if !wasBusy then
            authChecked_ms := now
            let sessions := (← r.streams.get).activeSessions
            let poll : IO Unit := do
              try
                for sess in sessions do
                  if ← r.stopping.get then break
                  match ← (check sess).toBaseIO with
                  | .ok true => pure ()
                  | .ok false => discard <| r.revokeSession sess
                  | .error _ => pure ()
              finally
                authBusy.set false
            authTask? := some (← IO.asTask poll)
      | none => pure ()
      let added ← r.newConns.modifyGet fun m => (m, {})
      leases := added.fold (init := leases) fun h c dueAt => heapPush h (dueAt, c)
      let (candidates, restLeases) := popDueLeases leases now
      leases := restLeases
      unless candidates.isEmpty do
        let (stale, renew) ← r.streams.modifyGet (·.expireCandidates candidates opts.lease_ms now)
        for item in renew do leases := heapPush leases item
        for c in stale do
          r.tellGone c (blocking := true)
    if let some t := authTask? then discard <| IO.wait t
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
def stop (r : Shell) : BaseIO Unit := do
  r.stopping.set true
  (← r.stopListening.get)
  discard <| r.inbox.close.toBaseIO
  match r.machineTask with
  | some t => discard <| IO.wait t
  | none => pure ()
  match r.timerTask with
  | some t => discard <| IO.wait t
  | none => pure ()

/-- Whom `req`'s stream is counted against (`clientOf`), warning once when a proxy the router does
not list passed it on, so that its clients share no address. -/
def clientOfReq (r : Shell) (req : Request) : BaseIO Client := do
  -- The flag is read only for a request an unlisted proxy passed on and with no session, the one
  -- counted by the peer's address, so the warning is not spent on a request it does not describe.
  if (r.opts.sessionOf req).isNone && unlistedProxy r.proxy req then
    if !(← r.warned.modifyGet fun w => (w, true)) then
      ({} : Log.Logger).warn ("live: a request says it was passed on by a peer not listed in "
        ++ "Router.proxy.trustedCidrs; it is counted by that peer's address, so the clients behind it "
        ++ "share conns_per_peer_max: list the proxy's addresses so each client is read from X-Forwarded-For")
        [("peer", .str ((req.peerAddr.map Ip.print).getD ""))]
  return clientOf r.opts r.proxy req

/-- A stream refused at its address's share (`conns_per_peer_max`) and counted by its peer's own
address, the peer being the host itself or on a private network: likely a proxy in front that is
not listed, or one that does not forward `X-Forwarded-For`, so every client behind it shares its
share. Warned once, at the refusal. -/
def warnShare (r : Shell) (peer : Option Ip.Addr) (k : Client) (why : Db.Live.Limit) : BaseIO Unit := do
  let byPeer := peer.any fun a => (a.isLoopback || a.isPrivate) && k == .peer a.clientKey
  if why == .conns_per_peer_max && byPeer then
    if !(← r.warnedShare.modifyGet fun w => (w, true)) then
      ({} : Log.Logger).warn ("live: a stream was refused at conns_per_peer_max for a peer on this "
        ++ "host or a private network, likely a proxy: list it in Router.proxy.trustedCidrs and have "
        ++ "it forward X-Forwarded-For, so each client behind it is held to its own share")
        [("peer", .str ((peer.map Ip.print).getD ""))]

private def mintSubToken (r : Shell) (now_s expires_s : Nat) (sub : StatelessSub)
    (session : Option String) : Option String × Option Cookie :=
  match sub.token r.keys expires_s session with
  | some tok =>
    let maxAge := if expires_s > now_s then some (expires_s - now_s) else some 0
    (some tok, some (subCookie tok maxAge r.opts.cookieSecure))
  | none => (none, none)

/-- Tell the machine stream `c` of client `k`, let in at `now`, opened with `watches`; if its inbox
is full, the stream is let go again and answered `busy`. -/
private def tellOpened (r : Shell) (c : Nat) (k : Client) (watches : List (Nat × Watch)) (now : Nat) :
    BaseIO (Except Stream.Part Nat) := do
  unless ← r.inbox.trySend (.opened c k) do
    r.streams.modify (·.evict c)
    r.deferGone c
    return .error (event 0 0 "busy" "inbox_max")
  for (id, w) in watches do
    unless ← r.inbox.trySend (.watch c id w.spans w.version) do
      r.streams.modify (·.evict c)
      r.deferGone c
      return .error (event 0 0 "busy" "inbox_max")
  r.newConns.modify (·.insert c (now + r.opts.lease_ms))
  return .ok c

private def hydrateStatelessConn (r : Shell) (sub : StatelessSub) (now_s : Nat)
    (session : Option String) (k : Client) (peer : Option Ip.Addr) (headId : Option ReqId)
    (registerHandle : Bool := true) :
    BaseIO (Except Stream.Part Nat) := do
  let c ← r.nextConn.modifyGet fun n => (n, n + 1)
  let now ← IO.monoMsNow
  match ← r.streams.modifyGet
      (·.hydrateStateless r.opts.cfg c sub session k now now_s r.opts.token_s headId registerHandle) with
  | .ok => pure ()
  | .over why =>
    r.warnShare peer k why
    return .error (event 0 0 "full" why.name)
  r.tellOpened c k (sub.watches.map fun sw => (sw.id, sw.watch)) now

/-- Handle `POST /_lanes/live`: create, update, remove watches on, or close a subscription off the
URL query string, minting a stateless authenticated cookie strictly scoped to `Path=/_lanes/live`
so any replica sharing `Auth.Keys` can serve `GET /_lanes/live` with zero shared RAM. -/
@[no_expose] def handleSub (r : Shell) (req : Request) : IO Response := do
  if let some origin := r.opts.origin then
    unless req.sameOrigin origin do
      return SubResponse.toHttpResponse 403 (.err "denied" "cross-origin request")
  let subReq ← match SubRequest.parseBody req.body with
    | .ok sr => pure sr
    | .error msg => return SubResponse.toHttpResponse 400 (.err "bad_request" msg)
  let now_s ← match ← Clock.wallMs.toBaseIO with
    | .ok ms => pure (ms / 1000)
    | .error _ => return SubResponse.toHttpResponse 503 (.err "unavailable" "wall clock unavailable")
  let session := r.opts.sessionOf req
  match r.checkSession, session with
  | some check, some s =>
    match ← (check s).toBaseIO with
    | .ok true => pure ()
    | .ok false =>
      discard <| r.revokeSession s
      return SubResponse.toHttpResponse 401 (.err "expired" "session revoked")
    | .error _ =>
      return SubResponse.toHttpResponse 503 (.err "unavailable" "auth check unavailable")
  | some _, none | none, _ => pure ()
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
    let k ← r.clientOfReq req
    match ← r.streams.modifyGet (·.createSub r.opts.cfg c handle session k now expires_s watchMap) with
    | .ok => pure ()
    | .over .conns_max => return SubResponse.toHttpResponse 503 (.err "full" "conns_max")
    | .over why =>
      r.warnShare req.peerAddr k why
      return SubResponse.toHttpResponse 429 (.err "limit" why.name)
    | .taken => return SubResponse.toHttpResponse 503 (.err "busy" "handle")
    unless ← r.inbox.trySend (.opened c k) do
      r.streams.modify (·.rollbackSub c handle)
      return SubResponse.toHttpResponse 503 (.err "busy" "inbox_max")
    for (id, w, _) in verified do
      unless ← r.inbox.trySend (.watch c id w.spans w.version) do
        r.streams.modify (·.evict c)
        r.deferGone c
        return SubResponse.toHttpResponse 503 (.err "busy" "inbox_max")
    r.newConns.modify (·.insert c (now + r.opts.lease_ms))
    let (tok?, cookie?) := mintSubToken r now_s expires_s (statelessSubOf handle watchMap) session
    return SubResponse.toHttpResponse 200 (.subscribed handle watchMap.size [] tok?) cookie?
  | .upsert handle ws =>
    let some verified := verifySubWatches r.keys now_s session maxTokBytes ws
      | return SubResponse.toHttpResponse 403 (.err "denied" "a token does not verify")
    let now ← IO.monoMsNow
    let (lookup, snap?) ← r.streams.modifyGet
      (·.upsertSub r.opts.cfg.watches_per_conn_max r.opts.token_s now now_s handle session verified)
    match lookup.asExcept with
    | .error (evicted?, resp) =>
      if let some c := evicted? then r.newConns.modify (·.erase c); r.deferGone c
      return resp
    | .ok (c, count) =>
      let mut sentIds : List Nat := []
      for (id, w, _) in verified do
        unless ← r.inbox.trySend (.watch c id w.spans w.version) do
          for sid in sentIds do discard <| r.inbox.trySend (.unwatch c sid)
          if let some (_, _, undo) := snap? then r.streams.modify (·.undoUpsert undo sentIds)
          return SubResponse.toHttpResponse 503 (.err "busy" "inbox_max")
        sentIds := id :: sentIds
      let (tok?, cookie?) := match snap? with
        | some (sub, exp, _) => mintSubToken r now_s exp sub session
        | none => (none, none)
      return SubResponse.toHttpResponse 200 (.subscribed handle count [] tok?) cookie?
  | .remove handle ids =>
    let now ← IO.monoMsNow
    let (lookup, snap?) ← r.streams.modifyGet (·.removeSub r.opts.token_s now now_s handle session ids)
    match lookup.asExcept with
    | .error (evicted?, resp) =>
      if let some c := evicted? then r.newConns.modify (·.erase c); r.deferGone c
      return resp
    | .ok (c, count) =>
      for id in ids do discard <| r.inbox.trySend (.unwatch c id)
      let (tok?, cookie?) := match snap? with
        | some (sub, exp) => mintSubToken r now_s exp sub session
        | none => (none, none)
      return SubResponse.toHttpResponse 200 (.removed handle count tok?) cookie?
  | .close handle =>
    if let some c ← r.streams.modifyGet (·.closeSub handle session) then
      r.newConns.modify (·.erase c); r.deferGone c
    return SubResponse.toHttpResponse 200 (.closed handle) (some (clearSubCookie r.opts.cookieSecure))

private def openedStateless (r : Shell) (head : Request) (sub : StatelessSub) (now_s : Nat)
    (session : Option String) (headId : Option ReqId) (registerHandle : Bool := true) :
    BaseIO Stream.Part := do
  let k ← r.clientOfReq head
  match ← hydrateStatelessConn r sub now_s session k head.peerAddr headId registerHandle with
  | .error part => return part
  | .ok c => return event c 1 "watching" (toString sub.watches.length)

private def openedSub (r : Shell) (head : Request) (handle : String) (now_s : Nat)
    (session : Option String) (headId : Option ReqId) : BaseIO Stream.Part := do
  let outcome ← r.streams.modifyGet (·.attachSub handle session (← IO.monoMsNow) now_s headId)
  match outcome with
  | .missing =>
    match subCookie? head with
    | some tok =>
      match StatelessSub.ofToken? r.keys now_s tok session with
      | some sub =>
        if sub.handle == handle then
          r.openedStateless head sub now_s session headId true
        else return event 0 0 "denied" "subscription handle mismatch"
      | none => return event 0 0 "denied" "subscription token does not verify"
    | none => return event 0 0 "denied" "unknown subscription handle"
  | .revoked _ | .denied _ | .ok _ _ _ =>
    let (evicted?, part) := outcome.response
    if let some c := evicted? then r.newConns.modify (·.erase c); r.deferGone c
    return part

/-- A stream's first pull: attaches to a POST-negotiated subscription handle (`?sub=<handle>` with
stateless cookie fallback across instances) or hydrates directly from the `Path=/_lanes/live`
stateless cookie. Fails closed with `denied` if neither is present. -/
@[no_expose] def opened (r : Shell) (head : Request) (headId : Option ReqId) :
    BaseIO Stream.Part := do
  let now_s ← match ← Clock.wallMs.toBaseIO with
    | .ok ms => pure (ms / 1000)
    | .error _ => return event 0 0 "denied" "wall clock unavailable"
  let session := r.opts.sessionOf head
  match subHandle? head with
  | some handle => r.openedSub head handle now_s session headId
  | none =>
    match subCookie? head with
    | some tok =>
      match StatelessSub.ofToken? r.keys now_s tok session with
      | some sub => r.openedStateless head sub now_s session headId false
      | none => return event 0 0 "denied" "subscription token does not verify"
    | none => return event 0 0 "denied" "missing live subscription handle or cookie"

/-- A stream's later pull: checks DB-backed session revocation (`expired`), watch token expiry,
and stateless `sessionOf` identity (`denied`), then delivers pending events or nothing yet. -/
@[no_expose] def pulled (r : Shell) (request : Request) (after : Option String)
    (headId : Option ReqId) : BaseIO Stream.Part := do
  match after.bind eventId? with
  | some (c, _) =>
    let now_s? : Option Nat ← match ← Clock.wallMs.toBaseIO with
      | .ok ms => pure (some (ms / 1000))
      | .error _ => pure none
    let outcome ← r.streams.modifyGet (·.pull c (← IO.monoMsNow) now_s? (r.opts.sessionOf request) headId)
    let (evict, part) := outcome.response c
    if evict then r.newConns.modify (·.erase c); r.deferGone c
    return part
  | none => return .finish

/-- A live stream's pull, which `Serving.step` sends here (`Serving.Effect.livePull`). -/
def pull (r : Shell) (head : Request) (headId : ReqId) (index : Nat) (after : Option String) :
    BaseIO (Option Stream.Part) := do
  if head.method != .get || head.path != streamPath then return none
  if index == 0 then return some (← r.opened head (some headId))
  else return some (← r.pulled head after (some headId))

/-- Immediate disconnect cleanup when a live SSE client disconnects (`Conn.step .ended`, #647):
its stream is let go at once, handle and all, and counts against its client no more once `.gone`
is sent. -/
@[no_expose] def disconnect (r : Shell) (headId : ReqId) : BaseIO Unit := do
  if let some c ← r.streams.modifyGet (·.disconnect headId) then
    r.newConns.modify (·.erase c)
    r.deferGone c

end Shell

end Lanes.Http.Live
