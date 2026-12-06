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

/-! ## First-class unified `EffectRouter` on-loop serving engine (`App.effectRouterOnLoops` / `App.effectRouter` / `App.serveEffect`) -/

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
    let route := Live.Runner.route req
    let w : Live.Watch := { route, version := v, spans }
    let tok := w.tokenWithMax runner.keys (now_s + runner.opts.token_s) session runner.opts.token_max
    return { topic, version := v.xmax, token := tok, versionHeader := some (Live.version v) }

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
          | some (_, .query ..) | some (_, .liveQuery ..) | some (_, .txn ..)
          | some (_, .hashPassword ..) | some (_, .verifyPassword ..) | some (_, .randomBytes ..)
          | some (_, .httpCall ..) | some (_, .ext ..) => r.method == .get
          | some (_, .pure _) | some (_, .ws ..) | none => false)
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
        | some runner => some fun req => do
          if Live.isSubRequest req then
            return .error (Cors.applyOpt router.cors req (← runner.handleSub req))
          else match prevArrive with
            | some f => f req
            | none => return .ok req
        | none => prevArrive
      arrives := match liveRunner with
        | some _ => fun req => Live.isSubRequest req || (prevArrive.isSome && prevArrives req)
        | none => prevArrives
      ops := { config.ops with metrics := return (← prevMetrics) ++ (← opts.metrics) } }
    let dispatch : Cores.Dispatch (ReqId × Request) := {
      prepare := Effect.EffectRouter.prepareRequest
      decode := fun id req =>
        if hasLive && req.method == .get && req.path == Live.streamPath then
          .error (Response.events [])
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
