/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Auth.Password
public import Lanes.Web.Http.EffectRouter
public import Lanes.Web.Http.Router
public import Lanes.Web.IO.Client
public import Lanes.Web.IO.Hub
public import Lanes.Web.IO.SignIn
public import Lanes.Web.IO.Store

/-!
Serving typed HTTP routers on per-core event loops (`Lanes/Web/IO/Cores.lean`):
- `App.effectRouter` / `App.serve`: first-class serving path for the unified `Effect.EffectRouter`
  effect algebra (`Lanes/Web/Http/EffectRouter.lean`), executing pure routes inline on the core
  loop, DB/crypto/HTTP effects via off-core threads, chunked streaming via typed `onPull` (zero
  colon headers), and first-class WebSockets via typed `Upgrade.Incoming`/`Upgrade.Push` + sharded
  `Http.Hub`.
- `App.router` / `App.routerBackend`: backward-compatible serving path for `Http.Router` +
  `EdgeRoute` + `Live.Runner` (with push-on-notify wake pipes `#647`, immediate disconnect cleanup,
  single unified gate, `Driver.cancel` `#323`, and zero colon-header smuggling internally).
- `OAuth.SignIn.routes`: typed OAuth/OIDC sign-in routes.
-/

public section

namespace Lanes.Http

open Lanes.Db Std.Async

/-- A route whose handler performs blocking IO off the core loop (such as Argon2id password
hashing or an OAuth token exchange) before optionally running a store call. Only matching requests
enter the server's offload pool. -/
structure EdgeRoute (U Q A : Type) where
  policy : RoutePolicy := {}
  /-- Fast pure matcher checked on the core thread to decide whether this request needs offload. -/
  accepts : Request → Bool
  /-- Off-loop IO step producing a typed `Action Q A`. -/
  run : Ctx U → Option (AuthenticatedAs U) → IO (Action Q A)

namespace EdgeRoute

/-- An off-loop IO route that answers directly (e.g., proxying or signing a URL). -/
def io {α U Q A : Type} (route : Route α)
    (handle : α → Ctx U → IO Response) (policy : RoutePolicy := {}) : EdgeRoute U Q A where
  policy
  accepts req := (route.match? req).isSome
  run ctx _ := do
    match route.match? ctx.request with
    | some a => return .respond (← handle a ctx)
    | none => return .respond (Response.text "not found\n" 404)

/-- An authenticated off-loop IO route that answers directly. -/
def ioAuth {α U Q A : Type} (route : Route α)
    (handle : α → Ctx U → AuthenticatedAs U → IO Response)
    (policy : RoutePolicy := {}) : EdgeRoute U Q A where
  policy := { policy with auth := .required }
  accepts req := (route.match? req).isSome
  run ctx auth := do
    match route.match? ctx.request, auth with
    | some a, some me => return .respond (← handle a ctx me)
    | _, none => return .respond (Response.text "unauthorized\n" 401)
    | none, some _ => return .respond (Response.text "not found\n" 404)

/-- A route with an off-loop IO `edge` step (producing a typed `β`) followed by a pure store
transaction and typed render receiving `β` directly — no header smuggling. -/
def txn {α β U Q A : Type} (route : Route α)
    (edge : α → Ctx U → IO (Except Response β))
    (handle : α → Ctx U → β → Except Response (Q × (A → Response)))
    (policy : RoutePolicy := {}) : EdgeRoute U Q A where
  policy
  accepts req := (route.match? req).isSome
  run ctx _ := do
    match route.match? ctx.request with
    | none => return .respond (Response.text "not found\n" 404)
    | some a =>
      match ← edge a ctx with
      | .error resp => return .respond resp
      | .ok b =>
        match handle a ctx b with
        | .error resp => return .respond resp
        | .ok (q, render) => return .txn q (defaultStoreError render)

/-- An authenticated route with an off-loop IO `edge` step followed by a pure store transaction. -/
def txnAuth {α β U Q A : Type} (route : Route α)
    (edge : α → Ctx U → AuthenticatedAs U → IO (Except Response β))
    (handle : α → Ctx U → AuthenticatedAs U → β → Except Response (Q × (A → Response)))
    (policy : RoutePolicy := {}) : EdgeRoute U Q A where
  policy := { policy with auth := .required }
  accepts req := (route.match? req).isSome
  run ctx auth := do
    match route.match? ctx.request, auth with
    | _, none => return .respond (Response.text "unauthorized\n" 401)
    | none, some _ => return .respond (Response.text "not found\n" 404)
    | some a, some me =>
      match ← edge a ctx me with
      | .error resp => return .respond resp
      | .ok b =>
        match handle a ctx me b with
        | .error resp => return .respond resp
        | .ok (q, render) => return .txn q (defaultStoreError render)

end EdgeRoute

/-- Finalize a live query response: encode the watch token (using `watchRoute` when given so SSR
pages match their fragment route) and append `lanes-live`, `lanes-version`, and `lanes-rewatch`. -/
def finishLive {A : Type} (runner : Live.Runner) (request : Request)
    (render : Db.Result A → Option (String × String) → Response)
    (watchRoute : Option String)
    (result : Db.Result (A × Db.Version × List Db.Span)) : BaseIO Response := do
  match result with
  | .failed why => return render (.failed why) none
  | .unknown => return render .unknown none
  | .committed (a, v, spans) =>
    let now_s ← match ← Clock.wallMs.toBaseIO with
      | .ok ms => pure (ms / 1000)
      | .error _ => return Response.text "service unavailable\n" 503
    let session := runner.opts.sessionOf request
    let route := watchRoute.getD (Live.Runner.route request)
    let w : Live.Watch := { route, version := v, spans }
    let old := (request.header? Live.watchingHeader).bind
      (Live.Watch.ofTokenWithMax? runner.keys now_s · session (max runner.opts.token_max Live.subToken_max))
    let tok := w.tokenWithMax runner.keys (now_s + runner.opts.token_s) session runner.opts.token_max
    let ver := Live.version v
    let base := render (.committed a) (tok.map (·, ver))
    let added := Live.headers v tok (Live.rewatch old w)
    return { base with headers := base.headers ++ added }

/-- Fast-path static/SSE/`live.js` responses in `Dispatch.decode` without calling `router.decide`
twice; all other requests pass `(id, request)` through the single core gate to `forwardRouterRequest`. -/
def routerDispatch {U Q A : Type} (router : Router U Q A) (hasLive : Bool) :
    Cores.Dispatch (ReqId × Request) where
  decode id request :=
    if hasLive && request.method == .get && request.path == Live.streamPath then
      .error (Response.events [])
    else if hasLive then
      match Live.scriptResponse? request with
      | some resp => .error resp
      | none =>
        if let some resp := router.cors.bind (·.preflight? request) then
          .error resp
        else
          match router.findEndpoint request with
          | some (ep, run) =>
            if !ep.isLive && ep.bypassContext && ep.policy.auth == .any && !ep.policy.csrf
                && ep.policy.maxBodyBytes.isNone then
              match run { request, arrived_ms := request.arrived_ms, auth := none } none with
              | .respond resp => .error (Cors.applyOpt router.cors request resp)
              | .query .. | .txn .. | .liveQuery .. => .ok (id, request)
            else .ok (id, request)
          | none => .error (Cors.applyOpt router.cors request (router.notFound request))
    else if let some resp := router.cors.bind (·.preflight? request) then
      .error resp
    else
      match router.findEndpoint request with
      | some (ep, run) =>
        if ep.bypassContext && ep.policy.auth == .any && !ep.policy.csrf
            && ep.policy.maxBodyBytes.isNone then
          match run { request, arrived_ms := request.arrived_ms, auth := none } none with
          | .respond resp => .error (Cors.applyOpt router.cors request resp)
          | .query .. | .txn .. | .liveQuery .. => .ok (id, request)
        else .ok (id, request)
      | none => .error (Cors.applyOpt router.cors request (router.notFound request))

/-- Execute a pre-decided `Action` on a core's store driver, dispatching `.liveQuery` directly to
`driver.watch` when live routes are enabled (single unified gate, no dual `reads` gate). -/
def forwardRouterAction {Q A : Type} (isLiveQuery : Q → Bool) (place : Cores.Place)
    (driver : Cores.Driver Q)
    (pending : IO.Ref (Std.HashMap ReqId (Db.Result A → Response)))
    (waits : IO.Ref (Std.HashMap ReqId (Db.Result (A × Db.Version × List Db.Span) → BaseIO Unit)))
    (live : Option Live.Runner) (id : ReqId) (request : Request) (action : Action Q A) :
    BaseIO Unit := do
  match action with
  | .respond resp => place.answer (id, resp)
  | .query q render =>
    pending.modify (·.insert id render)
    driver.call { id, request := q }
  | .txn q render =>
    pending.modify (·.insert id render)
    driver.call { id, request := q }
  | .liveQuery q render watchRoute =>
    match live, driver.watch with
    | some runner, some startWatch =>
      if isLiveQuery q then
        waits.modify (·.insert id fun result => do
          place.answer (id, ← finishLive runner request render watchRoute result))
        startWatch { id, request := q }
      else
        pending.modify (·.insert id fun res => render res none)
        driver.call { id, request := q }
    | some _, none | none, some _ | none, none =>
      pending.modify (·.insert id fun res => render res none)
      driver.call { id, request := q }

/-- Evaluate `router.decide` once and dispatch the resulting `Action` on a core's store driver. -/
def forwardRouterRequest {U Q A : Type} (isLiveQuery : Q → Bool) (router : Router U Q A)
    (place : Cores.Place) (driver : Cores.Driver Q)
    (pending : IO.Ref (Std.HashMap ReqId (Db.Result A → Response)))
    (waits : IO.Ref (Std.HashMap ReqId (Db.Result (A × Db.Version × List Db.Span) → BaseIO Unit)))
    (live : Option Live.Runner) (id : ReqId) (request : Request) : BaseIO Unit :=
  forwardRouterAction isLiveQuery place driver pending waits live id request (router.decide request)

/-- Build a single-gate `Cores.Behind` backed by a typed `Router` and store `Driver`. -/
def behindRouter {U Q A : Type} (isLiveQuery : Q → Bool) (router : Router U Q A)
    (place : Cores.Place) (driver : Cores.Driver Q)
    (pending : IO.Ref (Std.HashMap ReqId (Db.Result A → Response)))
    (waits : IO.Ref (Std.HashMap ReqId (Db.Result (A × Db.Version × List Db.Span) → BaseIO Unit)))
    (live : Option Live.Runner) : Cores.Behind (ReqId × Request) where
  forward x := do
    forwardRouterRequest isLiveQuery router place driver pending waits live x.1 x.2
    return true
  ready := driver.ready
  turn := pure false
  tick := driver.tick
  wakeAt := driver.wakeAt
  stop := do
    pending.set {}
    waits.set {}
    driver.stop
  cancel := fun id => do
    pending.modify (·.erase id)
    waits.modify (·.erase id)
    driver.cancel id

private def runEdge {U Q A : Type} {p : Db.Program Q A} (router : Router U Q A)
    (edges : List (EdgeRoute U Q A)) (calls : Db.Calls p) (request : Request) :
    IO (Except Response Request) := do
  if let some resp := router.cors.bind (·.preflight? request) then
    return .error resp
  match edges.find? (·.accepts request) with
  | none => return .ok request
  | some ep =>
    let finish := Cors.applyOpt router.cors request
    let ctx := router.auth.context request
    match checkPolicy router.auth ep.policy ctx with
    | .error resp => return .error (finish resp)
    | .ok auth =>
      let action ← ep.run ctx auth
      let action := action.mapResponse fun r => finish (finalizeResponse router.auth ep.policy ctx r)
      match action with
      | .respond final => return .error final
      | .query q render =>
        let res ← (calls.call q).block
        return .error (render res)
      | .txn q render =>
        let res ← (calls.call q).block
        return .error (render res)
      | .liveQuery q render _ =>
        let res ← (calls.call q).block
        return .error (render res none)

/-- Start an optional `Live.Runner` and wire typed live streams (`onPull`, `onStreamClose`, no
colon headers), chained `EdgeRoute` offload, and store metrics into `config`. -/
def prepareRouterConfig {U Q A : Type} [DecidableEq Q] [DecidableEq A] {p : Db.Program Q A}
    (started : Started p) (router : Router U Q A) (edges : List (EdgeRoute U Q A))
    (opts : App.Store) (config : ServerConfig) : IO (Option Live.Runner × ServerConfig) := do
  let liveRunner : Option Live.Runner ←
    if p.liveTables.isEmpty then pure none
    else
      let some keys := opts.live.signing
        | throw (.userError "live routes need a key: App.Store.live.keys is empty")
      if started.calls.watch.isNone then throw (.userError "this store serves no live route")
      let some heard := started.announcements
        | throw (.userError "this store announces no commit, which live routes need")
      let liveOpts : Live.Options := { opts.live with
        sessionOf := fun req =>
          let custom := opts.live.sessionOf req
          if !custom.isEmpty then custom
          else ((router.auth.authenticate (req.arrived_ms / 1000) req).map (·.sessionKey)).getD "" }
      pure (some (← Live.Runner.start liveOpts keys heard))
  let count ← Cores.count config
  let config := match liveRunner with
    | none => config
    | some runner =>
      let prevArrive := config.arrive
      let prevArrives := config.arrives
      let prevOnPull := config.onPull
      let prevOnClose := config.onStreamClose
      let threads := if config.offloadThreads == 1 then max 2 count else config.offloadThreads
      { config with
        offloadThreads := threads
        streams := some fun (r : Request) =>
          (r.method == Method.get && r.path == Live.streamPath)
            || match config.streams with | some f => f r | none => false
        onPull := some fun head headId index after => do
          match ← runner.pullTyped head headId index after with
          | some response => return some response
          | none => match prevOnPull with
            | some ask => ask head headId index after
            | none => return none
        onStreamClose := some fun headId => do
          runner.disconnect headId
          if let some cb := prevOnClose then cb headId
        arrive := some fun req => do
          if Live.isSubRequest req then
            return .error (Cors.applyOpt router.cors req (← runner.handleSub req))
          else match prevArrive with
            | some f => f req
            | none => return .ok req
        arrives := fun req =>
          Live.isSubRequest req || (prevArrive.isSome && prevArrives req) }
  let config :=
    if edges.isEmpty then config
    else
      let prevArrive := config.arrive
      let prevArrives := config.arrives
      let threads := if config.offloadThreads == 1 then max 4 count else config.offloadThreads
      { config with
        offloadThreads := threads
        arrive := some fun req => do
          if edges.any (·.accepts req) then
            runEdge router edges started.calls req
          else match prevArrive with
            | some f => f req
            | none => return .ok req
        arrives := fun req =>
          edges.any (·.accepts req) || (prevArrive.isSome && prevArrives req) }
  let given := config.ops.metrics
  let config := { config with
    ops := { config.ops with metrics := return (← given) ++ (← started.metrics) ++ (← opts.metrics) } }
  return (liveRunner, config)

private def serveRouter {U Q A : Type} [DecidableEq Q] [DecidableEq A] {p : Db.Program Q A}
    (started : Started p) (router : Router U Q A) (edges : List (EdgeRoute U Q A))
    (opts : App.Store) (config : ServerConfig) : IO Running := do
  let (liveRunner, config) ← prepareRouterConfig started router edges opts config
  let dispatch := routerDispatch router liveRunner.isSome
  let launch (backend : Cores.Backend Q A) (cfg : ServerConfig) : IO Running :=
    serveDispatchWith dispatch (fun _ wakeStream => do
      if let some runner := liveRunner then runner.attachWake wakeStream
      return fun place => do
        let pending ← IO.mkRef {}
        let waits ← IO.mkRef {}
        let seat := place.toSeat
          (reply := fun r => do
            if let some render ← pending.modifyGet fun m => (m[r.id]?, m.erase r.id) then
              place.answer (r.id, render r.result))
          (watched := fun r => do
            if let some k ← waits.modifyGet fun m => (m[r.id]?, m.erase r.id) then
              k r.result)
        let driver ← backend seat
        if liveRunner.isSome && driver.watch.isNone then
          throw (.userError "live routes need a store whose driver on a loop watches (`Cores.Driver.watch`)")
        return behindRouter p.live router place driver pending waits liveRunner) cfg
  let startCores : IO Running := do
    let count ← Cores.count config
    match started.loops with
    | .ok l =>
      let cores := match l.cores_max with
        | some most => min count most
        | none => count
      launch l.backend { config with cores }
    | .error why =>
      let running ← launch (Cores.offloaded started.calls.call started.calls.watch)
        (Cores.offloadedConfig { config with cores := count })
      return running.offloadedFor why
  match liveRunner with
  | none => startCores
  | some runner =>
    try return (← startCores).alsoStop runner.stop
    catch e =>
      runner.stop
      throw e

/-- Serve a typed `Router` (and optional per-route off-loop `edges`) over a started `Db.Program`. -/
def App.router {U Q A : Type} [DecidableEq Q] [DecidableEq A] {p : Db.Program Q A}
    (started : Started p) (router : Router U Q A) (edges : List (EdgeRoute U Q A) := [])
    (opts : App.Store := {}) : App where
  run := serveRouter started router edges opts

/-- Serve a typed `Router` directly over a custom `Cores.Backend Q A` (without a `Db.Program`). -/
def App.routerBackend {U Q A : Type} (router : Router U Q A) (backend : Cores.Backend Q A)
    (isLiveQuery : Q → Bool := fun _ => false) : App where
  run config :=
    let dispatch := routerDispatch router false
    serveDispatch dispatch (fun _ => return fun place => do
      let pending ← IO.mkRef {}
      let waits ← IO.mkRef {}
      let seat := place.toSeat
        (reply := fun r => do
          if let some render ← pending.modifyGet fun m => (m[r.id]?, m.erase r.id) then
            place.answer (r.id, render r.result))
        (watched := fun r => do
          if let some k ← waits.modifyGet fun m => (m[r.id]?, m.erase r.id) then
            k r.result)
      let driver ← backend seat
      return behindRouter isLiveQuery router place driver pending waits none) config

/-! ## First-class `EffectRouterEx` / `EffectRouter` serving path (`App.effectRouterEx` / `App.effectRouter`) -/

/-- Runtime interpreter hooks for serving an extensible `Effect.EffectRouterEx Q Cmd Ext` on
per-core event loops. `runExt` executes custom `Ext` effects off the core loop. -/
structure EffectExecutorEx (Q : Type → Type) (Cmd : Type → Type) (Ext : Type → Type) where
  runQuery : ∀ {β : Type}, Moment → Q β → IO (Except String β)
  runLiveQuery : ∀ {β : Type}, Moment → Q β → String → IO (Except String β × Option Effect.LiveToken) :=
    fun m q _ => do return (← runQuery m q, none)
  runTxn : ∀ {R : Type}, Moment → Cmd R → IO (Except String R)
  runExt : ∀ {β : Type}, Ext β → IO β
  password : Auth.Password := { cost := { ops := 3, mem_kib := 65536 } }
  httpConfig : Client.Config := {}
  hub : Option Hub := none
  hubConfig : Hub.Config := {}
  onStart : Hub → BaseIO Unit := fun _ => pure ()
  wsConfig : WebSocket.Session.Config := {}

/-- Zero-boilerplate runtime interpreter hooks for `Effect.EffectRouter Q Cmd` (`Ext = NoExt`,
defaulting `runExt` to `Empty.elim`). -/
structure EffectExecutor (Q : Type → Type) (Cmd : Type → Type) where
  runQuery : ∀ {β : Type}, Moment → Q β → IO (Except String β)
  runLiveQuery : ∀ {β : Type}, Moment → Q β → String → IO (Except String β × Option Effect.LiveToken) :=
    fun m q _ => do return (← runQuery m q, none)
  runTxn : ∀ {R : Type}, Moment → Cmd R → IO (Except String R)
  password : Auth.Password := { cost := { ops := 3, mem_kib := 65536 } }
  httpConfig : Client.Config := {}
  hub : Option Hub := none
  hubConfig : Hub.Config := {}
  onStart : Hub → BaseIO Unit := fun _ => pure ()
  wsConfig : WebSocket.Session.Config := {}

def EffectExecutor.toEx {Q : Type → Type} {Cmd : Type → Type}
    (e : EffectExecutor Q Cmd) : EffectExecutorEx Q Cmd Effect.NoExt where
  runQuery := e.runQuery
  runLiveQuery := e.runLiveQuery
  runTxn := e.runTxn
  runExt := fun op => Empty.elim op
  password := e.password
  httpConfig := e.httpConfig
  hub := e.hub
  hubConfig := e.hubConfig
  onStart := e.onStart
  wsConfig := e.wsConfig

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

/-- Build a `Type 0` pull closure for a `StreamSource Ext` keeping its state at `rc = 1` by
taking it out of the ref before stepping and restoring the updated state. -/
private def makeStreamPuller {Ext : Type → Type}
    (runExt : ∀ {β : Type}, Ext β → IO β) (src : Effect.StreamSource Ext) :
    BaseIO (IO (Option ByteArray)) := do
  let stRef ← IO.mkRef (some src.init)
  return do
    let cur? ← stRef.modifyGet fun s => (s, none)
    match cur? with
    | none => return none
    | some st =>
      match ← evalPullStepIO runExt (src.step st) with
      | some (chunk, next) =>
        stRef.set (some next)
        return some chunk
      | none => return none

private structure EffectWsHandlers where
  onMsg : WebSocket.Message → BaseIO Unit
  onClose : BaseIO Unit

private inductive EffectStepResult where
  | response (resp : Response)
  | stream (status : Nat) (headers : List (String × String)) (pull : IO (Option ByteArray))
  | wsAccepted (handlers : EffectWsHandlers) (resp : Response)

private partial def execRouteEff {Q : Type → Type} {Cmd : Type → Type} {Ext : Type → Type}
    (exec : EffectExecutorEx Q Cmd Ext)
    (runWsActions : ReqId → List (Effect.WsAction Q Cmd) → BaseIO Unit)
    (sockId : ReqId) (now_ms : Nat) :
    Effect.RouteEffEx Q Cmd Ext Response → IO EffectStepResult
  | .pure resp => return .response resp
  | .query q k => do
    let seed ← Random.randomNat 8
    let r ← exec.runQuery { now_ms, seed := UInt64.ofNat seed } q
    execRouteEff exec runWsActions sockId now_ms (k r)
  | .liveQuery q topic k => do
    let seed ← Random.randomNat 8
    let (r, tok) ← exec.runLiveQuery { now_ms, seed := UInt64.ofNat seed } q topic
    execRouteEff exec runWsActions sockId now_ms (k r tok)
  | .txn c k => do
    let seed ← Random.randomNat 8
    let r ← exec.runTxn { now_ms, seed := UInt64.ofNat seed } c
    execRouteEff exec runWsActions sockId now_ms (k r)
  | .hashPassword pw k => do
    let h ← hashPasswordIO exec.password pw
    execRouteEff exec runWsActions sockId now_ms (k h)
  | .verifyPassword pw stored k => do
    let ok ← verifyPasswordIO exec.password pw stored
    execRouteEff exec runWsActions sockId now_ms (k ok)
  | .randomBytes n k => do
    let bs ← Random.randomBytes n.toUSize
    execRouteEff exec runWsActions sockId now_ms (k bs)
  | .httpCall req k => do
    let r ← defaultEffectHttpCall exec.httpConfig req
    execRouteEff exec runWsActions sockId now_ms (k r)
  | .stream status headers chunks _ => do
    let pull ← makeStreamPuller exec.runExt (Effect.StreamSource.ofList chunks)
    return .stream status headers pull
  | .streamPull status headers src _ => do
    let pull ← makeStreamPuller exec.runExt src
    return .stream status headers pull
  | .ws handler _ => do
    let seed ← Random.randomNat 8
    match ← exec.runQuery { now_ms, seed := UInt64.ofNat seed } handler.onConnect with
    | .ok (some initState) =>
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
            runWsActions sockId actions
        onClose := do
          let cur? ← stRef.modifyGet fun s => (s, none)
          match cur? with
          | none => pure ()
          | some st => runWsActions sockId (handler.onDisconnect st) }
      return .wsAccepted handlers (WebSocket.accept handler.subprotocol)
    | .ok none => return .response (Response.text "ws rejected\n" 403)
    | .error msg => return .response (Response.text msg 500)
  | .ext op k => do
    let r ← exec.runExt op
    execRouteEff exec runWsActions sockId now_ms (k r)

private def isWsUpgradeRequest (req : Request) : Bool :=
  req.method == .get && (req.header? "upgrade").any (·.toLower == "websocket")

/-- Serve an extensible `Effect.EffectRouterEx Q Cmd Ext` directly on per-core event loops:
- Pure `.pure` responses answer inline on the core loop with zero offload overhead.
- Single-pass `parseMultipart` + top-level and sub-router `RateLimit.Table` enforced per core.
- DB queries/txns, Argon2id password hashing/verification, CSPRNG, outbound HTTP, and custom `Ext`
  effects run via cancellable off-core jobs (`#323`).
- `.stream` and pull-based `.streamPull` responses stream in `O(1)` RAM via typed `onPull` pullers
  (zero colon headers).
- `.ws` endpoints upgrade via typed `Upgrade.Incoming`/`Upgrade.Push`, per-connection typed state
  `S` kept at `rc = 1`, `onDisconnect` cleanup, and sharded `Http.Hub`. -/
def App.effectRouterEx {Q : Type → Type} {Cmd : Type → Type} {Ext : Type → Type}
    (router : Effect.EffectRouterEx Q Cmd Ext) (exec : EffectExecutorEx Q Cmd Ext) : App where
  run config := do
    let hub ← match exec.hub with
      | some h => pure h
      | none => Hub.new exec.hubConfig
    let streamPullers ← IO.mkRef ({} : Std.HashMap ReqId (IO (Option ByteArray)))
    let prevOnPull := config.onPull
    let prevOnClose := config.onStreamClose
    let prevStreams := config.streams
    let upgradeOpt : Option Upgrade :=
      some ({ wants := isWsUpgradeRequest, config := exec.wsConfig : WebSocket.Server }.upgrade)
    let cfg : ServerConfig := { config with
      streams := some fun r =>
        (match router.findEndpoint r with
          | some (_, .stream ..) | some (_, .streamPull ..) => true
          | some (_, .query ..) | some (_, .liveQuery ..) | some (_, .txn ..)
          | some (_, .hashPassword ..) | some (_, .verifyPassword ..) | some (_, .randomBytes ..)
          | some (_, .httpCall ..) | some (_, .ext ..) => r.method == .get
          | some (_, .pure _) | some (_, .ws ..) | none => false)
        || match prevStreams with | some f => f r | none => false
      onPull := some fun head headId index after => do
        match (← streamPullers.get)[headId]? with
        | some pullOne =>
          match ← pullOne.toBaseIO with
          | .ok (some chunk) => return some (Response.part chunk)
          | .ok none | .error _ =>
            streamPullers.modify (·.erase headId)
            return some Response.finished
        | none =>
          match prevOnPull with
          | some f => f head headId index after
          | none => return none
      onStreamClose := some fun headId => do
        streamPullers.modify (·.erase headId)
        if let some cb := prevOnClose then cb headId }
    let dispatch : Cores.Dispatch (ReqId × Request) := {
      prepare := fun req => req.parseMultipart
      decode := fun id req =>
        if router.rateLimit.isNone then
          match router.decide req with
          | .pure resp => .error resp
          | .query .. | .liveQuery .. | .txn .. | .hashPassword .. | .verifyPassword ..
          | .randomBytes .. | .httpCall .. | .stream .. | .streamPull .. | .ws .. | .ext .. =>
            .ok (id, req)
        else .ok (id, req)
    }
    let running ← try
      serveDispatch dispatch (config := cfg) (upgrade := upgradeOpt) fun wakes => do
        let mailboxes ← wakes.mapM fun _ =>
          IO.mkRef (Hub.Mailboxes.empty : Hub.Mailboxes ReqId Upgrade.Push)
        let sendPush : ReqId → Upgrade.Push → BaseIO Hub.EnqueueResult := fun sockId payload => do
          let c := Cores.coreOf sockId
          let (some mb, some wake) := (mailboxes[c]?, wakes[c]?) | return .full
          let res ← mb.modifyGet fun m => m.push hub.config.mailbox_max sockId payload
          wake
          return res
        hub.attach wakes.size sendPush
        exec.onStart hub
        return fun place => do
          let topRl ← IO.mkRef ({} : RateLimit.Table String)
          let subRls ← IO.mkRef ({} : Std.HashMap String (RateLimit.Table String))
          let wsStates ← IO.mkRef ({} : Std.HashMap ReqId EffectWsHandlers)
          let cancels ← IO.mkRef ({} : Std.HashMap ReqId (BaseIO Unit))
          let mineMb := mailboxes[place.index]?
          let runWsActions (sockId : ReqId) (actions : List (Effect.WsAction Q Cmd)) : BaseIO Unit := do
            for a in actions do
              match a with
              | .send m => discard <| hub.send sockId m
              | .close code reason => discard <| hub.close sockId code reason
              | .subscribe topic => discard <| hub.subscribe topic sockId
              | .unsubscribe topic => hub.unsubscribe topic sockId
              | .publish topic m => discard <| hub.publish topic m
              | .query _ q onRes =>
                let now ← place.wall_ms
                let outRef ← IO.mkRef ([] : List WebSocket.Message)
                place.offload (do
                  let seed ← Random.randomNat 8
                  let res ← exec.runQuery { now_ms := now, seed := UInt64.ofNat seed } q
                  outRef.set (onRes res)) fun told => do
                  match told with
                  | .done () =>
                    for m in ← outRef.get do discard <| hub.send sockId m
                  | .failed | .expired | .stopped | .refused => pure ()
              | .txn _ c onRes =>
                let now ← place.wall_ms
                let outRef ← IO.mkRef ([] : List WebSocket.Message)
                place.offload (do
                  let seed ← Random.randomNat 8
                  let res ← exec.runTxn { now_ms := now, seed := UInt64.ofNat seed } c
                  outRef.set (onRes res)) fun told => do
                  match told with
                  | .done () =>
                    for m in ← outRef.get do discard <| hub.send sockId m
                  | .failed | .expired | .stopped | .refused => pure ()
          return {
            forward := fun (id, req) => do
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
              match eff with
              | .pure resp =>
                place.answer (id, resp)
                return true
              | .stream status headers chunks _ =>
                let pull ← makeStreamPuller exec.runExt (Effect.StreamSource.ofList chunks)
                streamPullers.modify (·.insert id pull)
                place.answer (id, Response.stream status headers)
                return true
              | .streamPull status headers src _ =>
                let pull ← makeStreamPuller exec.runExt src
                streamPullers.modify (·.insert id pull)
                place.answer (id, Response.stream status headers)
                return true
              | .query .. | .liveQuery .. | .txn .. | .hashPassword .. | .verifyPassword ..
              | .randomBytes .. | .httpCall .. | .ws .. | .ext .. =>
                let now ← place.wall_ms
                let resRef ← IO.mkRef (none : Option EffectStepResult)
                let cancelFn ← place.offloadCancellable (do
                  let r ← execRouteEff exec runWsActions id now eff
                  resRef.set (some r)) fun told => do
                  cancels.modify (·.erase id)
                  match told with
                  | .done () =>
                    match ← resRef.get with
                    | some (.response resp) => place.answer (id, resp)
                    | some (.stream status headers pull) =>
                      streamPullers.modify (·.insert id pull)
                      place.answer (id, Response.stream status headers)
                    | some (.wsAccepted handlers resp) =>
                      wsStates.modify (·.insert id handlers)
                      place.answer (id, resp)
                    | none => place.answer (id, Response.text "internal error\n" 500)
                  | .failed => place.answer (id, Response.text "internal error\n" 500)
                  | .expired => place.answer (id, timedOut)
                  | .stopped | .refused => place.answer (id, busy)
                cancels.modify (·.insert id cancelFn)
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
            ready := fun _ _ => pure ()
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
            tick := pure ()
            wakeAt := pure none
            stop := do
              let all ← cancels.modifyGet fun m => (m.toList, {})
              for (_, fn) in all do fn
              wsStates.set {}
            cancel := fun id => do
              if let some fn ← cancels.modifyGet fun m => (m[id]?, m.erase id) then fn
          }
    catch e =>
      hub.stop
      throw e
    return running.alsoStop hub.stop

/-- Serve a standard `Effect.EffectRouter Q Cmd` (`Ext = NoExt`) on per-core event loops. -/
def App.effectRouter {Q : Type → Type} {Cmd : Type → Type}
    (router : Effect.EffectRouter Q Cmd) (exec : EffectExecutor Q Cmd) : App :=
  App.effectRouterEx router exec.toEx

/-- Alias for `App.effectRouter`. -/
abbrev App.serveEffect {Q : Type → Type} {Cmd : Type → Type} :=
  @App.effectRouter Q Cmd

end Lanes.Http

namespace Lanes.OAuth.SignIn

open Lanes.Http

/-- Typed OAuth/OIDC sign-in routes (`GET /<prefix>/<provider>` and
`GET /<prefix>/<provider>/callback`) as `EdgeRoute`s. The verified `OAuth.Identity` is handed
directly to `onIdentity` as a typed Lean value — no header smuggling and no global `arrive`. -/
def routes {U Q A : Type} (signIn : SignIn)
    (onIdentity : Identity → Http.Ctx U → Except Response (Q × (A → Response)))
    (onRefused : Refusal → Response := refusedResponse) : List (EdgeRoute U Q A) :=
  let provider (name : String) := signIn.config.providers.find? (·.1.name == name)
  let clear := clearCookieResponse signIn.config.cookie signIn.config.secure
  let beginEdge : EdgeRoute U Q A := {
    policy := { auth := .any, csrf := false, securityHeaders := false }
    accepts := fun req =>
      match OAuth.route signIn.config.pathPrefix req with
      | .begin name => (provider name).isSome
      | .callback _ | .other => false
    run := fun ctx _ => do
      match OAuth.route signIn.config.pathPrefix ctx.request with
      | .begin name =>
        match provider name with
        | some (p, c) =>
          let (url, ticket) := begin signIn.config.settings signIn.key p c (← Clock.wallMs) (← randomBytes 32)
          return .respond (beginResponse signIn.config.cookie signIn.config.secure signIn.config.settings url ticket)
        | none => return .respond (Response.text "not found\n" 404)
      | .callback _ | .other => return .respond (Response.text "not found\n" 404)
  }
  let callbackEdge : EdgeRoute U Q A := {
    policy := { auth := .any, csrf := false, securityHeaders := true }
    accepts := fun req =>
      match OAuth.route signIn.config.pathPrefix req with
      | .callback name => (provider name).isSome
      | .begin _ | .other => false
    run := fun ctx _ => do
      match OAuth.route signIn.config.pathPrefix ctx.request with
      | .callback name =>
        match provider name with
        | some (p, c) =>
          match ← signIn.finish p c ctx.request with
          | .error why => return .respond (clear (onRefused why))
          | .ok id =>
            match onIdentity id ctx with
            | .error resp => return .respond (clear resp)
            | .ok (q, render) => return .txn q fun res => clear (defaultStoreError render res)
        | none => return .respond (Response.text "not found\n" 404)
      | .begin _ | .other => return .respond (Response.text "not found\n" 404)
  }
  [beginEdge, callbackEdge]

end Lanes.OAuth.SignIn
