/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Declare
public import Lanes.Lib.Environment
public import Lanes.Web.Auth.Password
public import Lanes.Web.Http.Router
public import Lanes.Web.IO.Client
public import Lanes.Web.IO.Live
public import Lanes.Db.IO.Counts
public import Lanes.Db.IO.Backend
public import Lanes.Db.IO.Memory

/-! Running route effects on a core: offload IO, the stream puller, and live-token minting. -/

public section

namespace Lanes.Http

open Lanes.Db Std.Async

universe u v

/-- Runtime options for serving an `Effect.Router Q Cmd Ext E` on per-core event loops.
DB `.query`, `.watch`, and `.txn` run directly on each core's `Cores.EffectDriver` (zero
offload hop); only `.hashPassword`, `.verifyPassword`, `.httpCall`, `.ext`, and `.ext`-bearing
`StreamSource` pulls offload off the core thread. -/
structure EffectOptions (Ext : Type → Type := Effect.NoExt) where
  runExt : ∀ {β : Type}, Ext β → IO β := fun _ => throw (IO.userError "unhandled external effect")
  password : Auth.Password := { cost := { ops := 3, mem_kib := 65536 } }
  httpConfig : Client.Config := {}
  wsConfig : WebSocket.Session.Config := {}
  /-- Optional live subscription options (requires `announcements` to enable `/_lanes/live`). -/
  live : Live.Options := {}
  /-- Store commit announcements feeding `/_lanes/live` when `live.keys` is non-empty. -/
  announcements : Option Db.Announcements := none
  /-- Additional metrics families reported on `/metrics`. -/
  metrics : BaseIO (List Metrics.Family) := pure []

def defaultEffectHttpCall (pool : Client.Pool) (req : Effect.OutboundHttpReq) :
    IO (Except String Effect.OutboundHttpResp) := do
  match Url.parse req.url with
  | none => return .error s!"invalid url: {req.url}"
  | some u =>
    match u.scheme, u.authority with
    | some s, some a =>
      let origin := s ++ "://" ++ String.ofList a.chars
      let trimmed := if u.path.startsWith "/" then (u.path.drop 1).toString else u.path
      let segs := if trimmed.isEmpty then [] else trimmed.splitOn "/"
      let query := match u.query with
        | none => []
        | some q => parseForm q
      let httpReq : Request := {
        method := req.method, path := segs, query, headers := req.headers, body := req.body
      }
      match Client.Call.at origin httpReq with
      | none => return .error s!"unsupported url: {req.url}"
      | some call =>
        match ← (pool.exchange call).block with
        | some resp => return .ok { status := resp.status, headers := resp.headers, body := resp.body }
        | none => return .error "outbound http call failed"
    | none, none | none, some _ | some _, none =>
      return .error s!"relative url not allowed: {req.url}"

def hashPasswordIO (cfg : Auth.Password) (pw : String) : IO String := do
  let salt ← Random.randomBytes 16
  if h : salt.size = 16 then
    match cfg.hash salt h pw with
    | some phc => return phc.encode
    | none => throw (IO.userError "password hashing failed")
  else throw (IO.userError "csprng returned unexpected salt length")

def verifyPasswordIO (cfg : Auth.Password) (pw stored : String) : IO Bool := do
  match Auth.Stored.read? stored with
  | none => return false
  | some st =>
    match cfg.verify pw st with
    | .ok | .rehash => return true
    | .wrong => return false

def execOffloadIO {Ext : Type → Type} {β : Type} (opts : EffectOptions Ext)
    (httpPool : Client.Pool) (mint : String → Db.Version → List Db.Span → BaseIO Effect.LiveToken) :
    Effect.OffloadOp Ext β → IO β
  | .hashPassword pw => hashPasswordIO opts.password pw
  | .verifyPassword pw stored => verifyPasswordIO opts.password pw stored
  | .randomBytes n => Random.randomBytes n.toUSize
  | .httpCall outReq => defaultEffectHttpCall httpPool outReq
  | .liveToken topic v spans => mint topic v spans
  | .ext op => opts.runExt op

partial def evalPullStepIO {Ext : Type → Type} {S : Type}
    (runExt : ∀ {β : Type}, Ext β → IO β) : Effect.PullStep Ext S → IO (Option (ByteArray × S))
  | .done => return none
  | .yield chunk next => return some (chunk, next)
  | .ext op k => do
    let r ← runExt op
    evalPullStepIO runExt (k r)

inductive StreamPullResult where
  | chunk (bytes : ByteArray)
  | eof

structure StreamPuller where
  pull : BaseIO Response
  cancel : BaseIO Unit

/-- Build a non-blocking `O(1)`-RAM puller for `StreamSource Ext`: pure `.yield`/`.done` steps
execute inline on the core loop with zero offload; `.ext` steps offload cleanly via
`place.offloadCancellable`, return `Response.nothing` immediately so the core epoll thread never
blocks, and wake the stream via `place.wakeStream` when the chunk arrives. -/
def makeStreamPuller {Ext : Type → Type}
    (runExt : ∀ {β : Type}, Ext β → IO β) (place : Cores.Place) (headId : ReqId)
    (src : Effect.StreamSource Ext) : BaseIO StreamPuller := do
  let stRef ← IO.mkRef (some src.init)
  let readyRef ← IO.mkRef (none : Option StreamPullResult)
  let inflightRef ← IO.mkRef (none : Option (BaseIO Unit))
  let pull : BaseIO Response := do
    if let some res ← readyRef.modifyGet fun r => (r, none) then
      match res with
      | .chunk bs => return Response.part bs
      | .eof => return Response.finished
    if (← inflightRef.get).isSome then
      return Response.nothing
    let cur? ← stRef.modifyGet fun s => (s, none)
    match cur? with
    | none => return Response.finished
    | some st =>
      match src.step st with
      | .done => return Response.finished
      | .yield chunk next =>
        stRef.set (some next)
        return Response.part chunk
      | step@(.ext _ _) =>
        let resRef ← IO.mkRef (none : Option (Option (ByteArray × src.State)))
        let cancelFn ← place.offloadCancellable (do
          let r ← evalPullStepIO runExt step
          resRef.set (some r)) fun told => do
          inflightRef.set none
          match told with
          | .done () =>
            match ← resRef.get with
            | some (some (chunk, next)) =>
              stRef.set (some next)
              readyRef.set (some (.chunk chunk))
            | some none | none =>
              readyRef.set (some .eof)
          | .failed | .expired | .stopped | .refused =>
            readyRef.set (some .eof)
          place.wakeStream headId
        inflightRef.set (some cancelFn)
        return Response.nothing
  let cancel : BaseIO Unit := do
    stRef.set none
    readyRef.set none
    if let some fn ← inflightRef.modifyGet fun c => (c, none) then fn
  return { pull, cancel }

/-- A socket's correlated DB calls on its core: what `Effect.WsCalls` holds of them, and the driver
call under each correlation id in flight. -/
structure WsSocket where
  gate : GateConfig
  calls : IO.Ref Effect.WsCalls
  driverIds : IO.Ref (Std.HashMap ReqId ReqId)

structure EffectWsHandlers where
  onMsg : WebSocket.Message → BaseIO Unit
  onClose : BaseIO Unit
  /-- Expire the socket's calls due at this time on the monotonic clock. -/
  expire : Nat → BaseIO Unit

def mintEffectLiveToken (liveRunner : Option Live.Runner) (req : Request) (topic : String)
    (v : Db.Version) (spans : List Db.Span) : BaseIO Effect.LiveToken := do
  match liveRunner with
  | none =>
    return { topic, version := v.xmax, versionHeader := some (Db.Live.version v) }
  | some runner =>
    let now_s ← match ← Clock.wallMs.toBaseIO with
      | .ok ms => pure (ms / 1000)
      | .error _ => pure 0
    return Live.Runner.mint runner.opts runner.keys now_s req topic v spans

end Lanes.Http
