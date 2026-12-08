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

/-!
Serving typed `Effect.Router` on per-core event loops (`Lanes/Web/IO/Cores.lean`):
`App.serve` serves a router on a `Db.Store` (`App.serveBackend` on the store's per-core drivers). It executes pure routes inline on the core loop, DB `.query`/`.liveQuery`/`.txn` directly on each core's `Cores.EffectDriver`,
crypto/HTTP/extension effects on offload threads, chunked streaming via typed `onPull`, live
subscriptions via `Live.Runner`, and first-class WebSockets via typed `Upgrade`.
-/

public section

namespace Lanes.Http

open Lanes.Db Std.Async

/-! ## Serving an `Router` on loops (`App.serve`, `App.serveBackend`) -/

universe u v

/-- Runtime options for serving an `Effect.Router Q Cmd Ext E` on per-core event loops.
DB `.query`, `.liveQuery`, and `.txn` run directly on each core's `Cores.EffectDriver` (zero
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

private def defaultEffectHttpCall (pool : Client.Pool) (req : Effect.OutboundHttpReq) :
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

private def hashPasswordIO (cfg : Auth.Password) (pw : String) : IO String := do
  let salt ← Random.randomBytes 16
  if h : salt.size = 16 then
    match cfg.hash salt h pw with
    | some phc => return phc.encode
    | none => throw (IO.userError "password hashing failed")
  else throw (IO.userError "csprng returned unexpected salt length")

private def verifyPasswordIO (cfg : Auth.Password) (pw stored : String) : IO Bool := do
  match Auth.Stored.read? stored with
  | none => return false
  | some st =>
    match cfg.verify pw st with
    | .ok | .rehash => return true
    | .wrong => return false

private def execOffloadIO {Ext : Type → Type} {β : Type} (opts : EffectOptions Ext)
    (httpPool : Client.Pool) : Effect.OffloadOp Ext β → IO β
  | .hashPassword pw => hashPasswordIO opts.password pw
  | .verifyPassword pw stored => verifyPasswordIO opts.password pw stored
  | .randomBytes n => Random.randomBytes n.toUSize
  | .httpCall outReq => defaultEffectHttpCall httpPool outReq
  | .ext op => opts.runExt op

private partial def evalPullStepIO {Ext : Type → Type} {S : Type}
    (runExt : ∀ {β : Type}, Ext β → IO β) : Effect.PullStep Ext S → IO (Option (ByteArray × S))
  | .done => return none
  | .yield chunk next => return some (chunk, next)
  | .ext op k => do
    let r ← runExt op
    evalPullStepIO runExt (k r)

private inductive StreamPullResult where
  | chunk (bytes : ByteArray)
  | eof

private structure StreamPuller where
  pull : BaseIO Response
  cancel : BaseIO Unit

/-- Build a non-blocking `O(1)`-RAM puller for `StreamSource Ext`: pure `.yield`/`.done` steps
execute inline on the core loop with zero offload; `.ext` steps offload cleanly via
`place.offloadCancellable`, return `Response.nothing` immediately so the core epoll thread never
blocks, and wake the stream via `place.wakeStream` when the chunk arrives. -/
private def makeStreamPuller {Ext : Type → Type}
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
private structure WsSocket where
  gate : GateConfig
  calls : IO.Ref Effect.WsCalls
  driverIds : IO.Ref (Std.HashMap ReqId ReqId)

private structure EffectWsHandlers where
  onMsg : WebSocket.Message → BaseIO Unit
  onClose : BaseIO Unit
  /-- Expire the socket's calls due at this time on the monotonic clock. -/
  expire : Nat → BaseIO Unit

private def mintEffectLiveToken (liveRunner : Option Live.Runner) (req : Request) (topic : String)
    (v : Db.Version) (spans : List Db.Span) : BaseIO Effect.LiveToken := do
  match liveRunner with
  | none =>
    return { topic, version := v.xmax, versionHeader := some (Db.Live.version v) }
  | some runner =>
    let now_s ← match ← Clock.wallMs.toBaseIO with
      | .ok ms => pure (ms / 1000)
      | .error _ => pure 0
    return Live.Runner.mint runner.opts runner.keys now_s req topic v spans

/-- Serve an `Effect.Router Q Cmd Ext E` directly on per-core event loops using an on-loop
`Cores.EffectBackend Q Cmd E`, which `App.serve` makes of a store:
- Fails closed at startup if any two mounted endpoints share a name (`Router.duplicateNames`).
- Routes each request once in `behind.forward` (zero triple routing); pure `.pure (.response _)`
  answers inline on the core loop with zero offload.
- DB `.query`, `.liveQuery`, `.txn`, and WS `.onConnect`/`.query`/`.txn` execute directly on the
  core's `EffectDriver` with zero blocking offload hop.
- All `.offload` operations (crypto, large CSPRNG, pooled outbound HTTP via `Client.Pool`, `Ext`)
  flow through one single offload branch tracked in one per-core `inFlight` cancel table.
- Gate `504` timeout invokes BOTH `driver.cancel id` (firing PostgreSQL `CancelRequest`) and any
  in-flight offload cancellation. -/
def App.serveBackend {Q : Type → Type u} {Cmd : Type → Type v}
    {Ext : Type → Type} {E : Type}
    (router : Effect.Router Q Cmd Ext E) (backend : Cores.EffectBackend Q Cmd E)
    (opts : EffectOptions Ext := {}) : App where
  run config := do
    let dups := router.duplicateNames
    unless dups.isEmpty do
      throw (IO.userError s!"duplicate endpoint names in router: {", ".intercalate dups}")
    let httpPool ← Client.Pool.new { client := opts.httpConfig }
    let liveRunner : Option Live.Runner ←
      match opts.live.signing, opts.announcements with
      | some keys, some heard => pure (some (← Live.Runner.start opts.live keys heard))
      | some _, none | none, some _ | none, none => pure none
    let streamPullers ← IO.mkRef ({} : Std.HashMap ReqId StreamPuller)
    let prevOnPull := config.onPull
    let prevOnClose := config.onStreamClose
    let prevStreams := config.streams
    let prevArrive := config.arrive
    let prevArrives := config.arrives
    let prevMetrics := config.ops.metrics
    let upgradeOpt : Option Upgrade :=
      some ({ wants := Effect.isWsUpgrade, config := opts.wsConfig : WebSocket.Server }.upgrade)
    let hasLive := liveRunner.isSome
    let cfg : ServerConfig := { config with
      streams := some fun r =>
        (hasLive && r.method == .get && r.path == Live.streamPath)
        || (match router.findEndpoint r with
          | some (_, .pure (.stream ..)) | some (_, .pure (.streamPull ..)) => true
          | some (_, .pure (.response _)) | some (_, .pure (.ws ..))
          | some (_, .query ..) | some (_, .liveQuery ..) | some (_, .txn ..)
          | some (_, .offload ..) | none => false)
        || match prevStreams with | some f => f r | none => false
      onPull := some fun head headId index after => do
        match liveRunner with
        | some runner =>
          match ← runner.pull head headId index after with
          | some resp => return some resp
          | none =>
            match (← streamPullers.get)[headId]? with
            | some puller =>
              let resp ← puller.pull
              if resp == Response.finished then
                streamPullers.modify (·.erase headId)
              return some resp
            | none =>
              match prevOnPull with
              | some f => f head headId index after
              | none => return none
        | none =>
          match (← streamPullers.get)[headId]? with
          | some puller =>
            let resp ← puller.pull
            if resp == Response.finished then
              streamPullers.modify (·.erase headId)
            return some resp
          | none =>
            match prevOnPull with
            | some f => f head headId index after
            | none => return none
      onStreamClose := some fun headId => do
        if let some runner := liveRunner then runner.disconnect headId
        if let some puller ← streamPullers.modifyGet fun m => (m[headId]?, m.erase headId) then
          puller.cancel
        if let some cb := prevOnClose then cb headId
      arrive := match liveRunner with
        | some runner =>
          if runner.opts.checkAuth.isSome then
            some fun req => do
              if Live.isSubRequest req then
                return .error (Cors.applyOpt router.cors req (← runner.handleSub req))
              else match prevArrive with
                | some f => f req
                | none => return .ok req
          else prevArrive
        | none => prevArrive
      arrives := match liveRunner with
        | some runner =>
          if runner.opts.checkAuth.isSome then
            fun req => Live.isSubRequest req || (prevArrive.isSome && prevArrives req)
          else prevArrives
        | none => prevArrives
      ops := { config.ops with metrics := return (← prevMetrics) ++ (← opts.metrics) } }
    let dispatch : Cores.Dispatch (ReqId × Request) := {
      prepare := Effect.Router.prepareRequest
      decode := fun id req =>
        if hasLive && req.method == .get && req.path == Live.streamPath then
          .error (Response.events [])
        else if hasLive && Live.isSubRequest req then
          .ok (id, req)
        else if hasLive then
          match Live.scriptResponse? req with
          | some resp => .error resp
          | none => .ok (id, req)
        else .ok (id, req)
    }
    let stopAll : BaseIO Unit := do
      if let some runner := liveRunner then runner.stop
      match ← httpPool.close.asTask.toBaseIO with
      | .ok t => discard <| IO.wait t
      | .error _ => pure ()
    let startCores :=
      serveDispatch dispatch (config := cfg) (upgrade := upgradeOpt) fun _wakes wakeStream => do
        if let some runner := liveRunner then runner.attachWake wakeStream
        return fun place => do
          let backendSt ← backend.openCore place.toLoopPlace
          let driver := backend.driver backendSt
          let topRl ← IO.mkRef ({} : RateLimit.Table String)
          let subRls ← IO.mkRef ({} : Std.HashMap String (RateLimit.Table String))
          let wsStates ← IO.mkRef ({} : Std.HashMap ReqId EffectWsHandlers)
          -- Single per-core in-flight table: maps each active `ReqId` to its current cancel hook
          -- (default `pure ()` while on-loop, replaced by offload cancel while offloaded).
          let inFlight ← IO.mkRef ({} : Std.HashMap ReqId (BaseIO Unit))
          let wsCallSeq ← IO.mkRef ((place.index + 1) * Cores.idSpan - 1)
          let finishReq (id : ReqId) (resp : Response) : BaseIO Unit := do
            inFlight.modify (·.erase id)
            place.answer (id, resp)
          let nextMoment : BaseIO Moment := do
            let now ← place.wall_ms
            let seed := match ← (Random.randomUInt64).toBaseIO with
              | .ok s => s
              | .error _ => 0
            return { now_ms := now, seed }
          let pushMsg (sockId : ReqId) : WebSocket.Message → BaseIO Unit
            | .text s => place.push sockId (.text s)
            | .binary b => place.push sockId (.binary b)
          let wsCall (sock : WsSocket) (sockId corrId : ReqId)
              (start : ReqId → Moment → (List WebSocket.Message → BaseIO Unit) → BaseIO Unit) :
              BaseIO Unit := do
            let now ← place.now_ms
            if ← sock.calls.modifyGet (Effect.WsCalls.admit sock.gate now · corrId) then
              let callId ← wsCallSeq.modifyGet fun n => (n, n - 1)
              sock.driverIds.modify (·.insert corrId callId)
              start callId (← nextMoment) fun msgs => do
                -- A result of a call that expired is not the result of a later call under its id.
                if (← sock.driverIds.get)[corrId]? == some callId then
                  sock.driverIds.modify (·.erase corrId)
                  if ← sock.calls.modifyGet (·.complete corrId) then
                    for m in msgs do pushMsg sockId m
            else pushMsg sockId (Effect.wsBusy corrId)
          let wsExpire (sock : WsSocket) (now_ms : Nat) : BaseIO Unit := do
            for corrId in ← sock.calls.modifyGet (·.expire now_ms) do
              if let some callId ← sock.driverIds.modifyGet fun m => (m[corrId]?, m.erase corrId) then
                driver.cancel callId
          let runWsActions (sock : WsSocket) (sockId : ReqId)
              (actions : List (Effect.WsAction Q Cmd E)) : BaseIO Unit := do
            for a in actions do
              match a with
              | .send m => pushMsg sockId m
              | .close code reason => place.push sockId (.close code reason)
              | .query corrId q onRes =>
                wsCall sock sockId corrId fun callId mom done =>
                  driver.query callId mom q fun res => done (onRes res)
              | .txn corrId c onRes =>
                wsCall sock sockId corrId fun callId mom done =>
                  driver.txn callId mom c fun res => done (onRes res)
          let finishResult (id : ReqId) (req : Request) (livePost : Response → Response) :
              Effect.RouteResult Q Cmd Ext E → BaseIO Unit
            | .response resp => finishReq id (livePost resp)
            | .stream status headers chunks => do
              let puller ← makeStreamPuller opts.runExt place id (Effect.StreamSource.ofList chunks)
              streamPullers.modify (·.insert id puller)
              finishReq id (Response.stream status headers)
            | .streamPull status headers src => do
              let puller ← makeStreamPuller opts.runExt place id src
              streamPullers.modify (·.insert id puller)
              finishReq id (Response.stream status headers)
            | .ws handler post => do
              unless Effect.isWsUpgrade req do
                return ← finishReq id (Effect.wsUpgradeRequired post)
              let mom ← nextMoment
              driver.query id mom handler.onConnect fun outcome => do
                if ← inFlight.modifyGet fun m => (m.contains id, m.erase id) then
                  match Effect.wsConnectOutcome post outcome with
                  | .error resp => place.answer (id, resp)
                  | .ok initState =>
                    -- Take state out of `stRef` on each message so `rc = 1` enables in-place updates of `S`.
                    let stRef ← IO.mkRef (some initState)
                    let sock : WsSocket :=
                      { gate := handler.gate, calls := ← IO.mkRef {}, driverIds := ← IO.mkRef {} }
                    let handlers : EffectWsHandlers := {
                      onMsg := fun m => do
                        let cur? ← stRef.modifyGet fun s => (s, none)
                        match cur? with
                        | none => pure ()
                        | some st =>
                          let (st', actions) := handler.onMessage st m
                          stRef.set (some st')
                          runWsActions sock id actions
                      onClose := do
                        let cur? ← stRef.modifyGet fun s => (s, none)
                        match cur? with
                        | none => pure ()
                        | some st => runWsActions sock id (handler.onDisconnect st)
                      expire := wsExpire sock }
                    wsStates.modify (·.insert id handlers)
                    place.answer (id, Effect.wsAcceptResponse handler post)
                    runWsActions sock id (handler.onOpen initState)
          let rec stepEff (id : ReqId) (req : Request) (livePost : Response → Response) :
              Effect.RouteEff Q Cmd Ext E (Effect.RouteResult Q Cmd Ext E) → BaseIO Unit
            | .pure res => finishResult id req livePost res
            | .query q k => do
              let mom ← nextMoment
              driver.query id mom q fun outcome => do
                if (← inFlight.get).contains id then stepEff id req livePost (k outcome)
            | .liveQuery q topic k => do
              let mom ← nextMoment
              match driver.watchQuery with
              | some wq =>
                wq id mom q fun outcome => do
                  if (← inFlight.get).contains id then
                    match outcome with
                    | .ok (a, v, spans) =>
                      let tok ← mintEffectLiveToken liveRunner req topic v spans
                      stepEff id req (fun r => livePost (tok.applyHeaders r)) (k (.ok a) (some tok))
                    | .aborted e => stepEff id req livePost (k (.aborted e) none)
                    | .failed why => stepEff id req livePost (k (.failed why) none)
                    | .unknown why => stepEff id req livePost (k (.unknown why) none)
              | none =>
                driver.query id mom q fun outcome => do
                  if (← inFlight.get).contains id then stepEff id req livePost (k outcome none)
            | .txn c k => do
              let mom ← nextMoment
              driver.txn id mom c fun outcome => do
                if (← inFlight.get).contains id then stepEff id req livePost (k outcome)
            | .offload op k => do
              let runOffload {γ : Type} (op : Effect.OffloadOp Ext γ)
                  (onDone : γ → BaseIO Unit) : BaseIO Unit := do
                let outRef ← IO.mkRef (none : Option γ)
                let cancelFn ← place.offloadCancellable (do
                  let r ← execOffloadIO opts httpPool op
                  outRef.set (some r)) fun told => do
                  if (← inFlight.get).contains id then
                    inFlight.modify (·.insert id (pure ()))
                    match told with
                    | .done () =>
                      match ← outRef.get with
                      | some r => onDone r
                      | none => finishReq id (Response.text "internal error\n" 500)
                    | .failed => finishReq id (Response.text "internal error\n" 500)
                    | .expired => finishReq id timedOut
                    | .stopped | .refused => finishReq id busy
                inFlight.modify (·.insert id cancelFn)
              let dispatchOffload : {γ : Type} → Effect.OffloadOp Ext γ → (γ → BaseIO Unit) → BaseIO Unit
                | _, .randomBytes n, onDone => do
                  if n ≤ 4096 then
                    match ← (Random.randomBytes n.toUSize).toBaseIO with
                    | .ok bs =>
                      if (← inFlight.get).contains id then onDone bs
                    | .error _ => finishReq id (Response.text "csprng unavailable\n" 503)
                  else runOffload (.randomBytes n) onDone
                | _, .hashPassword pw, onDone => runOffload (.hashPassword pw) onDone
                | _, .verifyPassword pw stored, onDone => runOffload (.verifyPassword pw stored) onDone
                | _, .httpCall r, onDone => runOffload (.httpCall r) onDone
                | _, .ext op, onDone => runOffload (.ext op) onDone
              dispatchOffload op fun r => stepEff id req livePost (k r)
          return {
            forward := fun (id, req) => do
              if let some runner := liveRunner then
                if Live.isSubRequest req then
                  let resp ← match ← (runner.handleSub req).toBaseIO with
                    | .ok r => pure r
                    | .error _ => pure (Live.SubResponse.toHttpResponse 503 (.err "unavailable" "live subscription unavailable"))
                  place.answer (id, Cors.applyOpt router.cors req resp)
                  return true
              if let some rl := router.rateLimit then
                let rlCore := rl.forCore place.cores
                let lim? ← topRl.modifyGet fun tab => rlCore.check router.proxy tab req
                if let some resp := lim? then
                  place.answer (id, Cors.applyOpt router.cors req resp)
                  return true
              let routed := router.route req
              if let some ep := routed.endpoint then
                if let some rl := ep.rateLimit then
                  let rlCore := rl.forCore place.cores
                  let key := "/" ++ "/".intercalate ep.prefixSegs
                  let lim? ← subRls.modifyGet fun m =>
                    let tab := m[key]?.getD {}
                    let (res, tab') := rlCore.check router.proxy tab req
                    (res, m.insert key tab')
                  if let some resp := lim? then
                    place.answer (id, Cors.applyOpt router.cors req resp)
                    return true
              inFlight.modify (·.insert id (pure ()))
              stepEff id req (fun r => r) routed.eff
              return true
            onUpgrade := fun sockId msg reply => do
              match msg with
              | .text s =>
                match (← wsStates.get)[sockId]? with
                | none => reply (.text "no such socket\n" 400)
                | some hs =>
                  reply .taken
                  hs.onMsg (.text s)
              | .binary b =>
                match (← wsStates.get)[sockId]? with
                | none => reply (.text "no such socket\n" 400)
                | some hs =>
                  reply .taken
                  hs.onMsg (.binary b)
              | .closed _ =>
                let hs? ← wsStates.modifyGet fun m => (m[sockId]?, m.erase sockId)
                if let some hs := hs? then hs.onClose
                reply .taken
            ready := driver.ready
            turn := pure false
            tick := do
              driver.tick
              let now ← place.now_ms
              for (_, hs) in ← wsStates.get do hs.expire now
            wakeAt := driver.wakeAt
            stop := do
              let all ← inFlight.modifyGet fun m => (m.toList, {})
              for (_, fn) in all do fn
              wsStates.set {}
              driver.stop
            cancel := fun id => do
              driver.cancel id
              if let some fn ← inFlight.modifyGet fun m => (m[id]?, m.erase id) then fn
          }
    try return (← startCores).alsoStop stopAll
    catch e =>
      stopAll
      throw e

/-- Raw `TxnM` commands (used in direct store tests) report `"txn"`; application command types
derive `Lanes.CmdKind` via `lanes_data inductive ... : Type → Type where ... deriving CmdKind`. -/
instance {S E : Type} [Db.Tables S] : Lanes.CmdKind (Db.TxnM S E) where
  cmdKind _ := "txn"

/-- Serve `router` on per-core event loops over `store`: `run` gives each command its
transaction, counted under `CmdKind.cmdKind` (or an explicit `kind`). -/
def App.serve {S E : Type} [Db.Tables S] {Cmd : Type → Type v} [Lanes.CmdKind Cmd] {Ext : Type → Type}
    (router : Effect.Router (Db.QueryM S E) Cmd Ext E) (store : Db.Store S E)
    (run : {R : Type} → Cmd R → Db.TxnM S E R)
    (kind : {R : Type} → Cmd R → String := Lanes.CmdKind.cmdKind)
    (opts : EffectOptions Ext := {}) : App :=
  App.serveBackend router (store.backend.mapCmd fun c => (kind c, run c)) opts

/-- Standard environment settings shared by Lanes server binaries. -/
structure App.EnvConfig where
  host : String
  origin : Option String
  idle_ms : Nat
  drain_ms : Nat
  database : Option Secret
  liveKey : Option Secret

/-- `Environment.Reader` for `App.EnvConfig` (`LANES_HOST`, `LANES_ORIGIN`, `LANES_IDLE_MS`,
`LANES_DRAIN_MS`, `DATABASE_URL`, `LANES_LIVE_KEY`). -/
def App.envReader : Environment.Reader App.EnvConfig := do
  return {
    host := ← Environment.get "LANES_HOST" "127.0.0.1" (doc := "Listen address (0.0.0.0 behind a load balancer).")
    origin := ← Environment.opt "LANES_ORIGIN" (doc := "Public origin for same-origin CSRF checks.")
    idle_ms := ← Environment.get "LANES_IDLE_MS" 10000 (doc := "Idle connection timeout in ms.")
    drain_ms := ← Environment.get "LANES_DRAIN_MS" 10000 (doc := "Graceful shutdown drain timeout in ms.")
    database := ← Environment.secret? "DATABASE_URL" (doc := "postgresql:// URI, libpq conninfo, or sqlite:PATH.")
    liveKey := ← Environment.secret? "LANES_LIVE_KEY" (doc := "Shared HMAC key for multi-instance /_lanes/live.") }

/-- Parse an optional CLI port argument (defaulting to `defaultPort`). -/
def App.parsePort (args : List String) (defaultPort : UInt16 := 8080) : Except String UInt16 :=
  match args with
  | [] => .ok defaultPort
  | raw :: _ =>
    match raw.toNat? with
    | some p => if p < 65536 then .ok p.toUInt16 else .error s!"invalid port '{raw}' (must be 0..65535)"
    | none => .error s!"invalid port '{raw}' (must be 0..65535)"

/-- Resolve the public origin for same-origin CSRF checks. Ephemeral port `0` requires an explicit
`origin` because the bound port is unknown before listening. -/
def App.defaultOrigin (server : ServerConfig) (origin : Option String) : Except String String :=
  match origin with
  | some o => .ok o
  | none =>
    if server.port == 0 then
      .error "origin is required when server.port is 0 (set LANES_ORIGIN or pass origin)"
    else
      let host := if server.host == "0.0.0.0" || server.host == "::" then "localhost" else server.host
      .ok s!"http://{host}:{server.port}"

/-- Start serving a `DbRouter` over an already-opened `Db.Store` on per-core event loops,
resolving the public `origin` for same-origin CSRF checks. Shared by `App.runMain` and live tests. -/
def App.start {S E : Type} [Db.Tables S] {Cmd : Type → Type v} [Lanes.CmdKind Cmd] {Ext : Type → Type}
    (mkRouter : String → Effect.Router (Db.QueryM S E) Cmd Ext E)
    (store : Db.Store S E)
    (runCmd : {R : Type} → Cmd R → Db.TxnM S E R)
    (server : ServerConfig)
    (origin : Option String := none)
    (opts : EffectOptions Ext := {})
    (kind : {R : Type} → Cmd R → String := Lanes.CmdKind.cmdKind) :
    IO (Except (List String) Running) := do
  let origin ← match App.defaultOrigin server origin with
    | .ok o => pure o
    | .error why => return .error [why]
  return .ok (← Http.serve (App.serve (mkRouter origin) store runCmd kind opts) server)

/-- Start and run a Lanes HTTP app over an already-opened `Db.Store`, wiring port parsing, origin
resolution, live HMAC keys, `/readyz`/`/healthz`/`/metrics`, listening announcement, and graceful
signal shutdown. -/
def App.runMain {S E : Type} [Db.Tables S] {Cmd : Type → Type v} [Lanes.CmdKind Cmd] {Ext : Type → Type}
    (appName : String) (env : App.EnvConfig) (portArgs : List String)
    (store : Db.Store S E) (announcements : Db.Announcements) (counts : Db.Counts)
    (mkRouter : String → Effect.Router (Db.QueryM S E) Cmd Ext E)
    (runCmd : {R : Type} → Cmd R → Db.TxnM S E R)
    (kind : {R : Type} → Cmd R → String := Lanes.CmdKind.cmdKind)
    (defaultPort : UInt16 := 8080)
    (extraOpts : EffectOptions Ext → EffectOptions Ext := id)
    (waitForStop : Option (Running → IO Unit) := none) : IO UInt32 := do
  let port ← match App.parsePort portArgs defaultPort with
    | .ok p => pure p
    | .error why => IO.eprintln s!"{appName}: {why}"; return 2
  let keyBytes ← match env.liveKey with
    | some s => pure s.reveal.toUTF8
    | none => Random.randomBytes 32
  let opts : EffectOptions Ext := extraOpts
    { live := { keys := [⟨0, Hmac.Key.of keyBytes⟩] }
      announcements := some announcements
      metrics := counts.metrics }
  let server : ServerConfig :=
    { host := env.host, port, idle_ms := env.idle_ms
      ops := { readinessPath := some "/readyz", livenessPath := some "/healthz",
               metricsPath := some "/metrics", requestIds := true, accessLog := .stderr } }
  let running ← match ← App.start mkRouter store runCmd server env.origin opts kind with
    | .ok r => pure r
    | .error ps =>
      for p in ps do IO.eprintln s!"{appName}: {p}"
      return 1
  IO.println s!"{appName} listening on http://{env.host}:{running.port}"
  (← IO.getStdout).flush
  match waitForStop with
  | some f => f running
  | none => Lanes.block (running.stopOnSignal env.drain_ms)
  return 0

end Lanes.Http

namespace Lanes.App

open Lanes.Http

/-- Pluggable database backend (PostgreSQL or SQLite) for `Lanes.App.withStore` and `Lanes.App.run`.
Services provide these independently so PostgreSQL-only apps never link SQLite. -/
structure StoreBackend (S E : Type) [Db.Tables S] where
  named : String → IO Bool := fun _ => pure false
  naming : String := ""
  withOpened : String → Db.Schema → List String → Db.Counts →
    (Db.Store S E → Db.Announcements → IO UInt32) → IO (Except (List String) UInt32)

/-- Open the store selected by `args` / `conninfo` (`--memory`, `sqlite:PATH`, or PostgreSQL),
verify/migrate `schema`, run `body`, and always close the store on exit. -/
def withStore {S E : Type} [Db.Tables S]
    (appName : String) (schema : Db.Schema)
    (args : List String) (conninfo : String)
    (postgres : Option (StoreBackend S E) := none)
    (sqlite : Option (StoreBackend S E) := none)
    (liveTables : List String := schema.map (·.name))
    (body : List String → Db.Store S E → Db.Announcements → Db.Counts → IO UInt32) : IO UInt32 := do
  let fail (ps : List String) : IO UInt32 := do
    for p in ps do IO.eprintln s!"{appName}: {p}"
    return 1
  let named ← match postgres with
    | some pg => pg.named (if (Db.Choice.sqlite? conninfo).isSome then "" else conninfo)
    | none => pure false
  let naming := (postgres.map (·.naming)).getD ""
  let counts ← Db.Counts.new
  match Db.Choice.of args conninfo named naming with
  | .error why => fail [s!"not started: {why}"]
  | .ok (.memory, rest) =>
    let mem ← Db.Memory.Database.new (counts := some counts)
    if let .error ps ← mem.declareSchema schema then return ← fail ps
    body rest (mem.store S E liveTables) { listen := mem.listen } counts
  | .ok (.sqlite path, rest) =>
    match sqlite with
    | none => fail ["not started: this app does not link SQLite"]
    | some sq =>
      match ← sq.withOpened path schema liveTables counts (fun store ann => body rest store ann counts) with
      | .error ps => fail ps
      | .ok code => return code
  | .ok (.database, rest) =>
    match postgres with
    | none => fail ["not started: this app does not link PostgreSQL"]
    | some pg =>
      match ← pg.withOpened conninfo schema liveTables counts (fun store ann => body rest store ann counts) with
      | .error ps => fail ps
      | .ok code => return code

/-- Open the selected store (`--memory`, `sqlite:PATH`, or PostgreSQL), verify/migrate `schema`,
optionally start background tasks via `around`, and serve `mkRouter` on per-core event loops until
signaled to stop. -/
def run {S E : Type} [Db.Tables S] {Cmd : Type → Type} [Lanes.CmdKind Cmd] {Ext : Type → Type}
    (appName : String) (schema : Db.Schema)
    (mkRouter : String → Effect.Router (Db.QueryM S E) Cmd Ext E)
    (handler : Db.CmdHandler S E Cmd)
    (args : List String)
    (postgres : Option (StoreBackend S E) := none)
    (sqlite : Option (StoreBackend S E) := none)
    (liveTables : List String := schema.map (·.name))
    (defaultPort : UInt16 := 8080)
    (extraOpts : EffectOptions Ext → EffectOptions Ext := id)
    (envOverride : Option Http.App.EnvConfig := none)
    (around : Db.Store S E → IO (IO Unit) := fun _ => pure (pure ()))
    (kind : {R : Type} → Cmd R → String := Lanes.CmdKind.cmdKind)
    (waitForStop : Option (Running → IO Unit) := none) : IO UInt32 := do
  let env ← match envOverride with
    | some e => pure e
    | none => Environment.load Http.App.envReader appName
  let conninfo := (env.database.map (·.reveal)).getD ""
  withStore appName schema args conninfo postgres sqlite liveTables fun rest store ann counts => do
    let stopBg ← around store
    try
      Http.App.runMain appName env rest store ann counts mkRouter handler.run kind defaultPort
        extraOpts waitForStop
    finally
      stopBg

end Lanes.App
