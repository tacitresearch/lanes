/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Auth.Password
public import Lanes.Web.Http.EffectRouter
public import Lanes.Web.IO.Client
public import Lanes.Web.IO.Hub
public import Lanes.Web.IO.Live
public import Lanes.Web.IO.Store

/-!
Serving typed `Effect.EffectRouter` on per-core event loops (`Lanes/Web/IO/Cores.lean`):
`App.effectRouterOnLoops` / `App.effectRouter` / `App.serveEffect` execute pure routes inline on
the core loop, DB `.query`/`.liveQuery`/`.txn` directly on each core's `Cores.EffectDriver`,
crypto/HTTP/extension effects on offload threads, chunked streaming via typed `onPull`, live
subscriptions via `Live.Runner`, and first-class WebSockets via typed `Upgrade` + sharded `Hub`.
-/

public section

namespace Lanes.Http

open Lanes.Db Std.Async

/-! ## Unified `EffectRouter` on-loop serving engine (`App.effectRouterOnLoops` / `App.effectRouter` / `App.serveEffect`) -/

universe u v

/-- Runtime options for serving an `Effect.EffectRouter Q Cmd Ext E` on per-core event loops.
DB `.query`, `.liveQuery`, and `.txn` run directly on each core's `Cores.EffectDriver` (zero
offload hop); only `.hashPassword`, `.verifyPassword`, `.httpCall`, `.ext`, and `.ext`-bearing
`StreamSource` pulls offload off the core thread. -/
structure EffectOptions (Ext : Type → Type := Effect.NoExt) where
  runExt : ∀ {β : Type}, Ext β → IO β := fun _ => throw (IO.userError "unhandled external effect")
  password : Auth.Password := { cost := { ops := 3, mem_kib := 65536 } }
  httpConfig : Client.Config := {}
  hub : Option Hub := none
  hubConfig : Hub.Config := {}
  onStart : Hub → BaseIO Unit := fun _ => pure ()
  wsConfig : WebSocket.Session.Config := {}
  /-- Optional live subscription options (requires `announcements` to enable `/_lanes/live`). -/
  live : Live.Options := {}
  /-- Store commit announcements feeding `/_lanes/live` when `live.keys` is non-empty. -/
  announcements : Option Db.Announcements := none
  /-- Additional metrics families reported on `/metrics`. -/
  metrics : BaseIO (List Metrics.Family) := pure []

/-- Blocking-IO adapter hooks for serving an `Effect.EffectRouter Q Cmd Ext E` when a store does
not provide a native on-loop `Cores.EffectBackend`. Prefer `App.effectRouterOnLoops` /
`App.serveEffect` with a native on-loop `EffectBackend` (`Postgres.Database.effectBackend`,
`Memory.Database.effectBackend`, `Sqlite.Database.effectBackend`) for zero-offload DB serving. -/
structure EffectExecutor (Q : Type → Type u) (Cmd : Type → Type v)
    (Ext : Type → Type := Effect.NoExt) (E : Type := String) : Type (max 1 u v) where
  runQuery : ∀ {β : Type}, Moment → Q β → IO (Db.Outcome E β)
  runLiveQuery : ∀ {β : Type}, Moment → Q β → String → IO (Db.Outcome E β × Option Effect.LiveToken) :=
    fun m q _ => do return (← runQuery m q, none)
  runTxn : ∀ {R : Type}, Moment → Cmd R → IO (Db.Outcome E R)
  runExt : ∀ {β : Type}, Ext β → IO β := fun _ => throw (IO.userError "unhandled external effect")
  password : Auth.Password := { cost := { ops := 3, mem_kib := 65536 } }
  httpConfig : Client.Config := {}
  hub : Option Hub := none
  hubConfig : Hub.Config := {}
  onStart : Hub → BaseIO Unit := fun _ => pure ()
  wsConfig : WebSocket.Session.Config := {}

/-- Adapt an off-loop `EffectExecutor` into a cancellable `Cores.EffectBackend`. -/
def EffectExecutor.toBackend {Q : Type → Type u} {Cmd : Type → Type v}
    {Ext : Type → Type} {E : Type} (exec : EffectExecutor Q Cmd Ext E) :
    Cores.EffectBackend Q Cmd E where
  State := Cores.Place × IO.Ref (Std.HashMap ReqId (BaseIO Unit))
  openCore := fun place => do
    let cancels ← IO.mkRef ({} : Std.HashMap ReqId (BaseIO Unit))
    return (place, cancels)
  driver := fun (place, cancels) => {
    query := fun id moment q onDone => do
      let outRef ← IO.mkRef (none : Option (Db.Outcome E _))
      let cancelFn ← place.offloadCancellable (do
        let r ← exec.runQuery moment q
        outRef.set (some r)) fun told => do
        cancels.modify (·.erase id)
        match told with
        | .done () =>
          match ← outRef.get with
          | some r => onDone r
          | none => onDone (.failed "query produced no result")
        | .failed => onDone (.failed "query failed")
        | .expired => onDone (.unknown "query timed out")
        | .stopped | .refused => onDone (.failed "server busy")
      cancels.modify (·.insert id cancelFn)
    txn := fun id moment c onDone => do
      let outRef ← IO.mkRef (none : Option (Db.Outcome E _))
      let cancelFn ← place.offloadCancellable (do
        let r ← exec.runTxn moment c
        outRef.set (some r)) fun told => do
        cancels.modify (·.erase id)
        match told with
        | .done () =>
          match ← outRef.get with
          | some r => onDone r
          | none => onDone (.failed "transaction produced no result")
        | .failed => onDone (.failed "transaction failed")
        | .expired => onDone (.unknown "transaction timed out")
        | .stopped | .refused => onDone (.failed "server busy")
      cancels.modify (·.insert id cancelFn)
    cancel := fun id => do
      if let some fn ← cancels.modifyGet fun m => (m[id]?, m.erase id) then fn
    stop := do
      let all ← cancels.modifyGet fun m => (m.toList, {})
      for (_, fn) in all do fn
  }

def EffectExecutor.toOptions {Q : Type → Type u} {Cmd : Type → Type v}
    {Ext : Type → Type} {E : Type} (exec : EffectExecutor Q Cmd Ext E) : EffectOptions Ext where
  runExt := exec.runExt
  password := exec.password
  httpConfig := exec.httpConfig
  hub := exec.hub
  hubConfig := exec.hubConfig
  onStart := exec.onStart
  wsConfig := exec.wsConfig

private def defaultEffectHttpCall (cfg : Client.Config) (req : Effect.OutboundHttpReq) :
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
        match ← (Client.exchange call cfg).block with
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

private structure EffectWsHandlers where
  onMsg : WebSocket.Message → BaseIO Unit
  onClose : BaseIO Unit

private def isWsUpgradeRequest (req : Request) : Bool :=
  req.method == .get && (req.header? "upgrade").any (·.toLower == "websocket")

private def mintEffectLiveToken (liveRunner : Option Live.Runner) (req : Request) (topic : String)
    (v : Db.Version) (spans : List Db.Span) : BaseIO Effect.LiveToken := do
  match liveRunner with
  | none =>
    return { topic, version := v.xmax, versionHeader := some (Live.version v) }
  | some runner =>
    let now_s ← match ← Clock.wallMs.toBaseIO with
      | .ok ms => pure (ms / 1000)
      | .error _ => pure 0
    let session := runner.opts.sessionOf req
    let route := if topic.startsWith "/" then topic else Live.Runner.route req
    let w : Live.Watch := { route, version := v, spans }
    let tok := w.tokenWithMax runner.keys (now_s + runner.opts.token_s) session runner.opts.token_max
    let old? := (req.header? Live.watchingHeader).bind fun t =>
      Live.Watch.ofTokenWithMax? runner.keys now_s t session runner.opts.token_max
    let again := Live.rewatch old? w
    return { topic, version := v.xmax, token := tok, versionHeader := some (Live.version v), rewatch := again }

/-- Serve a unified `Effect.EffectRouter Q Cmd Ext E` directly on per-core event loops using an
on-loop `Cores.EffectBackend Q Cmd E`:
- Pure `.pure` responses (without rate limits) answer inline on the core loop with zero offload.
- DB `.query`, `.liveQuery`, `.txn`, and WS `.onConnect`/`.query`/`.txn` execute directly on the
  core's `EffectDriver` with **zero blocking offload hop**!
- Only `.hashPassword`, `.verifyPassword`, `.httpCall`, `.ext`, and `.ext`-bearing `StreamSource`
  pulls offload off the core loop.
- Gate `504` timeout invokes BOTH `driver.cancel id` (firing PostgreSQL `CancelRequest`) and any
  in-flight offload cancellation.
- Single-pass `EffectRouter.prepareRequest` (lowercase headers, `parseMultipart`,
  `Form.overrideMethod`), top-level AND sub-router `RateLimit.Table` (including on `.pure` routes),
  and terminal `.stream`/`.streamPull`/`.ws` headers match `Loopback` 100%. -/
def App.effectRouterOnLoops {Q : Type → Type u} {Cmd : Type → Type v}
    {Ext : Type → Type} {E : Type}
    (router : Effect.EffectRouter Q Cmd Ext E) (backend : Cores.EffectBackend Q Cmd E)
    (opts : EffectOptions Ext := {}) : App where
  run config := do
    let liveRunner : Option Live.Runner ←
      match opts.live.signing, opts.announcements with
      | some keys, some heard => pure (some (← Live.Runner.start opts.live keys heard))
      | some _, none | none, some _ | none, none => pure none
    let hub ← match opts.hub with
      | some h => pure h
      | none => Hub.new opts.hubConfig
    let streamPullers ← IO.mkRef ({} : Std.HashMap ReqId StreamPuller)
    let prevOnPull := config.onPull
    let prevOnClose := config.onStreamClose
    let prevStreams := config.streams
    let prevArrive := config.arrive
    let prevArrives := config.arrives
    let prevMetrics := config.ops.metrics
    let upgradeOpt : Option Upgrade :=
      some ({ wants := isWsUpgradeRequest, config := opts.wsConfig : WebSocket.Server }.upgrade)
    let hasLive := liveRunner.isSome
    let cfg : ServerConfig := { config with
      streams := some fun r =>
        (hasLive && r.method == .get && r.path == Live.streamPath)
        || (match router.findEndpoint r with
          | some (_, .stream ..) | some (_, .streamPull ..) => true
          | some (_, .pure _) | some (_, .query ..) | some (_, .liveQuery ..) | some (_, .txn ..)
          | some (_, .hashPassword ..) | some (_, .verifyPassword ..) | some (_, .randomBytes ..)
          | some (_, .httpCall ..) | some (_, .ws ..) | some (_, .ext ..) | none => false)
        || match prevStreams with | some f => f r | none => false
      onPull := some fun head headId index after => do
        match liveRunner with
        | some runner =>
          match ← runner.pullTyped head headId index after with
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
      prepare := Effect.EffectRouter.prepareRequest
      decode := fun id req =>
        if hasLive && req.method == .get && req.path == Live.streamPath then
          .error (Response.events [])
        else if hasLive && Live.isSubRequest req then
          .ok (id, req)
        else if hasLive then
          match Live.scriptResponse? req with
          | some resp => .error resp
          | none =>
            if !router.hasRateLimitFor req then
              match router.decide req with
              | .pure resp => .error resp
              | .query .. | .liveQuery .. | .txn .. | .hashPassword .. | .verifyPassword ..
              | .randomBytes .. | .httpCall .. | .stream .. | .streamPull .. | .ws .. | .ext .. =>
                .ok (id, req)
            else .ok (id, req)
        else if !router.hasRateLimitFor req then
          match router.decide req with
          | .pure resp => .error resp
          | .query .. | .liveQuery .. | .txn .. | .hashPassword .. | .verifyPassword ..
          | .randomBytes .. | .httpCall .. | .stream .. | .streamPull .. | .ws .. | .ext .. =>
            .ok (id, req)
        else .ok (id, req)
    }
    let stopAll : BaseIO Unit := do
      if let some runner := liveRunner then runner.stop
      hub.stop
    let startCores :=
      serveDispatchWith dispatch (config := cfg) (upgrade := upgradeOpt) fun wakes wakeStream => do
        if let some runner := liveRunner then runner.attachWake wakeStream
        let mailboxes ← wakes.mapM fun _ =>
          IO.mkRef (Hub.Mailboxes.empty : Hub.Mailboxes ReqId Upgrade.Push)
        let sendPush : ReqId → Upgrade.Push → BaseIO Hub.EnqueueResult := fun sockId payload => do
          let c := Cores.coreOf sockId
          let (some mb, some wake) := (mailboxes[c]?, wakes[c]?) | return .full
          let res ← mb.modifyGet fun m => m.push hub.config.mailbox_max sockId payload
          wake
          return res
        hub.attach wakes.size sendPush
        opts.onStart hub
        return fun place => do
          let backendSt ← backend.openCore place
          let driver := backend.driver backendSt
          let topRl ← IO.mkRef ({} : RateLimit.Table String)
          let subRls ← IO.mkRef ({} : Std.HashMap String (RateLimit.Table String))
          let wsStates ← IO.mkRef ({} : Std.HashMap ReqId EffectWsHandlers)
          let activeReqs ← IO.mkRef ({} : Std.HashSet ReqId)
          let cancels ← IO.mkRef ({} : Std.HashMap ReqId (BaseIO Unit))
          let wsCallSeq ← IO.mkRef ((place.index + 1) * Cores.idSpan - 1)
          let mineMb := mailboxes[place.index]?
          let nextMoment : BaseIO Moment := do
            let now ← place.wall_ms
            let seed := match ← (Random.randomUInt64).toBaseIO with
              | .ok s => s
              | .error _ => 0
            return { now_ms := now, seed }
          let runWsActions (sockId : ReqId) (actions : List (Effect.WsAction Q Cmd E)) : BaseIO Unit := do
            for a in actions do
              match a with
              | .send m => discard <| hub.send sockId m
              | .close code reason => discard <| hub.close sockId code reason
              | .subscribe topic => discard <| hub.subscribe topic sockId
              | .unsubscribe topic => hub.unsubscribe topic sockId
              | .publish topic m => discard <| hub.publish topic m
              | .query _ q onRes =>
                let callId ← wsCallSeq.modifyGet fun n => (n, n - 1)
                let mom ← nextMoment
                driver.query callId mom q fun res => do
                  for m in onRes res do discard <| hub.send sockId m
              | .txn _ c onRes =>
                let callId ← wsCallSeq.modifyGet fun n => (n, n - 1)
                let mom ← nextMoment
                driver.txn callId mom c fun res => do
                  for m in onRes res do discard <| hub.send sockId m
          let rec stepEff (id : ReqId) (req : Request) :
              Effect.RouteEff Q Cmd Ext E Response → BaseIO Unit
            | .pure resp => do
              activeReqs.modify (·.erase id)
              place.answer (id, resp)
            | .stream status headers chunks => do
              activeReqs.modify (·.erase id)
              let puller ← makeStreamPuller opts.runExt place id (Effect.StreamSource.ofList chunks)
              streamPullers.modify (·.insert id puller)
              place.answer (id, Response.stream status headers)
            | .streamPull status headers src => do
              activeReqs.modify (·.erase id)
              let puller ← makeStreamPuller opts.runExt place id src
              streamPullers.modify (·.insert id puller)
              place.answer (id, Response.stream status headers)
            | .randomBytes n k => do
              if n ≤ 4096 then
                match ← (Random.randomBytes n.toUSize).toBaseIO with
                | .ok bs =>
                  if (← activeReqs.get).contains id then stepEff id req (k bs)
                | .error _ =>
                  activeReqs.modify (·.erase id)
                  place.answer (id, Response.text "csprng unavailable\n" 503)
              else
                let outRef ← IO.mkRef (none : Option ByteArray)
                let cancelFn ← place.offloadCancellable (do
                  let bs ← Random.randomBytes n.toUSize
                  outRef.set (some bs)) fun told => do
                  cancels.modify (·.erase id)
                  if (← activeReqs.get).contains id then
                    match told with
                    | .done () =>
                      match ← outRef.get with
                      | some bs => stepEff id req (k bs)
                      | none => activeReqs.modify (·.erase id); place.answer (id, Response.text "internal error\n" 500)
                    | .failed => activeReqs.modify (·.erase id); place.answer (id, Response.text "internal error\n" 500)
                    | .expired => activeReqs.modify (·.erase id); place.answer (id, timedOut)
                    | .stopped | .refused => activeReqs.modify (·.erase id); place.answer (id, busy)
                cancels.modify (·.insert id cancelFn)
            | .query q k => do
              let mom ← nextMoment
              driver.query id mom q fun outcome => do
                if (← activeReqs.get).contains id then stepEff id req (k outcome)
            | .liveQuery q topic k => do
              let mom ← nextMoment
              match driver.watchQuery with
              | some wq =>
                wq id mom q fun outcome => do
                  if (← activeReqs.get).contains id then
                    match outcome with
                    | .ok (a, v, spans) =>
                      let tok ← mintEffectLiveToken liveRunner req topic v spans
                      stepEff id req (k (.ok a) (some tok))
                    | .aborted e => stepEff id req (k (.aborted e) none)
                    | .failed why => stepEff id req (k (.failed why) none)
                    | .unknown why => stepEff id req (k (.unknown why) none)
              | none =>
                driver.query id mom q fun outcome => do
                  if (← activeReqs.get).contains id then stepEff id req (k outcome none)
            | .txn c k => do
              let mom ← nextMoment
              driver.txn id mom c fun outcome => do
                if (← activeReqs.get).contains id then stepEff id req (k outcome)
            | .ws handler post => do
              let mom ← nextMoment
              driver.query id mom handler.onConnect fun outcome => do
                if ← activeReqs.modifyGet fun s => (s.contains id, s.erase id) then
                  match Effect.wsConnectOutcome post outcome with
                  | .error resp => place.answer (id, resp)
                  | .ok initState =>
                    -- Take state out of `stRef` on each message so `rc = 1` enables in-place updates of `S`.
                    let stRef ← IO.mkRef (some initState)
                    let handlers : EffectWsHandlers := {
                      onMsg := fun m => do
                        let cur? ← stRef.modifyGet fun s => (s, none)
                        match cur? with
                        | none => pure ()
                        | some st =>
                          let (st', actions) := handler.onMessage st m
                          stRef.set (some st')
                          runWsActions id actions
                      onClose := do
                        let cur? ← stRef.modifyGet fun s => (s, none)
                        match cur? with
                        | none => pure ()
                        | some st => runWsActions id (handler.onDisconnect st) }
                    wsStates.modify (·.insert id handlers)
                    place.answer (id, Effect.wsAcceptResponse handler post)
            | .hashPassword pw k => do
              let outRef ← IO.mkRef (none : Option String)
              let cancelFn ← place.offloadCancellable (do
                let h ← hashPasswordIO opts.password pw
                outRef.set (some h)) fun told => do
                cancels.modify (·.erase id)
                if (← activeReqs.get).contains id then
                  match told with
                  | .done () =>
                    match ← outRef.get with
                    | some h => stepEff id req (k h)
                    | none => activeReqs.modify (·.erase id); place.answer (id, Response.text "internal error\n" 500)
                  | .failed => activeReqs.modify (·.erase id); place.answer (id, Response.text "internal error\n" 500)
                  | .expired => activeReqs.modify (·.erase id); place.answer (id, timedOut)
                  | .stopped | .refused => activeReqs.modify (·.erase id); place.answer (id, busy)
              cancels.modify (·.insert id cancelFn)
            | .verifyPassword pw stored k => do
              let outRef ← IO.mkRef (none : Option Bool)
              let cancelFn ← place.offloadCancellable (do
                let ok ← verifyPasswordIO opts.password pw stored
                outRef.set (some ok)) fun told => do
                cancels.modify (·.erase id)
                if (← activeReqs.get).contains id then
                  match told with
                  | .done () =>
                    match ← outRef.get with
                    | some ok => stepEff id req (k ok)
                    | none => activeReqs.modify (·.erase id); place.answer (id, Response.text "internal error\n" 500)
                  | .failed => activeReqs.modify (·.erase id); place.answer (id, Response.text "internal error\n" 500)
                  | .expired => activeReqs.modify (·.erase id); place.answer (id, timedOut)
                  | .stopped | .refused => activeReqs.modify (·.erase id); place.answer (id, busy)
              cancels.modify (·.insert id cancelFn)
            | .httpCall outReq k => do
              let outRef ← IO.mkRef (none : Option (Except String Effect.OutboundHttpResp))
              let cancelFn ← place.offloadCancellable (do
                let r ← defaultEffectHttpCall opts.httpConfig outReq
                outRef.set (some r)) fun told => do
                cancels.modify (·.erase id)
                if (← activeReqs.get).contains id then
                  match told with
                  | .done () =>
                    match ← outRef.get with
                    | some r => stepEff id req (k r)
                    | none => activeReqs.modify (·.erase id); place.answer (id, Response.text "internal error\n" 500)
                  | .failed => activeReqs.modify (·.erase id); place.answer (id, Response.text "internal error\n" 500)
                  | .expired => activeReqs.modify (·.erase id); place.answer (id, timedOut)
                  | .stopped | .refused => activeReqs.modify (·.erase id); place.answer (id, busy)
              cancels.modify (·.insert id cancelFn)
            | .ext op k => do
              let outRef ← IO.mkRef (none : Option _)
              let cancelFn ← place.offloadCancellable (do
                let r ← opts.runExt op
                outRef.set (some r)) fun told => do
                cancels.modify (·.erase id)
                if (← activeReqs.get).contains id then
                  match told with
                  | .done () =>
                    match ← outRef.get with
                    | some r => stepEff id req (k r)
                    | none => activeReqs.modify (·.erase id); place.answer (id, Response.text "internal error\n" 500)
                  | .failed => activeReqs.modify (·.erase id); place.answer (id, Response.text "internal error\n" 500)
                  | .expired => activeReqs.modify (·.erase id); place.answer (id, timedOut)
                  | .stopped | .refused => activeReqs.modify (·.erase id); place.answer (id, busy)
              cancels.modify (·.insert id cancelFn)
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
                let lim? ← topRl.modifyGet fun tab => rl.check router.proxy tab req
                if let some resp := lim? then
                  place.answer (id, Cors.applyOpt router.cors req resp)
                  return true
              if let some (ep, _) := router.findEndpoint req then
                if let some rl := ep.rateLimit then
                  let key := "/" ++ "/".intercalate ep.prefixSegs
                  let lim? ← subRls.modifyGet fun m =>
                    let tab := m[key]?.getD {}
                    let (res, tab') := rl.check router.proxy tab req
                    (res, m.insert key tab')
                  if let some resp := lim? then
                    place.answer (id, Cors.applyOpt router.cors req resp)
                    return true
              let eff := router.decide req
              activeReqs.modify (·.insert id)
              stepEff id req eff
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
                hub.leave sockId
                if let some mb := mineMb then mb.modify (·.remove sockId)
                reply .taken
            ready := driver.ready
            turn := do
              if let some mb := mineMb then
                let (batches, overflowed) ← mb.modifyGet fun m =>
                  let (bs, ov, m') := m.drain
                  ((bs, ov), m')
                for (sockId, msgs) in batches do
                  for payload in msgs do
                    place.push sockId payload
                for sockId in overflowed do
                  place.lost sockId
              return false
            tick := driver.tick
            wakeAt := driver.wakeAt
            stop := do
              activeReqs.set {}
              let all ← cancels.modifyGet fun m => (m.toList, {})
              for (_, fn) in all do fn
              wsStates.set {}
              driver.stop
            cancel := fun id => do
              activeReqs.modify (·.erase id)
              driver.cancel id
              if let some fn ← cancels.modifyGet fun m => (m[id]?, m.erase id) then fn
          }
    try return (← startCores).alsoStop stopAll
    catch e =>
      stopAll
      throw e

/-- Serve an `Effect.EffectRouter Q Cmd Ext E` using a blocking-IO `EffectExecutor` (offloading DB
steps through the cancellable offload pool). For zero-offload per-core DB serving, prefer
`App.effectRouterOnLoops` / `App.serveEffect`. -/
def App.effectRouter {Q : Type → Type u} {Cmd : Type → Type v}
    {Ext : Type → Type} {E : Type}
    (router : Effect.EffectRouter Q Cmd Ext E) (exec : EffectExecutor Q Cmd Ext E) : App :=
  App.effectRouterOnLoops router exec.toBackend exec.toOptions

/-- Primary v0.1 alias for serving an `Effect.EffectRouter` directly on per-core event loops. -/
abbrev App.serveEffect {Q : Type → Type u} {Cmd : Type → Type v}
    {Ext : Type → Type} {E : Type} :=
  @App.effectRouterOnLoops Q Cmd Ext E

end Lanes.Http
