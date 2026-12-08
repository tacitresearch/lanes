/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.IO.Router.Run

/-! Serving an `Effect.Router` on per-core event loops (`App.serveBackend`, `App.serve`). -/

public section

namespace Lanes.Http

open Lanes.Db Std.Async

universe u v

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

end Lanes.Http
