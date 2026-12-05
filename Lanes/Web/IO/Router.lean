/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router
public import Lanes.Web.IO.SignIn
public import Lanes.Web.IO.Store

/-!
Serving a typed `Http.Router` on per-core event loops (`Http.App.router`), with optional
per-route blocking IO edge steps (`Http.EdgeRoute`) and typed OAuth routes (`OAuth.SignIn.routes`).

Routes without an edge step run directly on the core loop with zero offload overhead and per-core
pending-render tables. Only requests matching an `EdgeRoute` enter the server's offload pool,
after enforcing the route's policy (`checkPolicy`).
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

/-- Fast-path static/SSE responses in `Dispatch.decode` without calling `router.decide` twice; all
other requests pass `(id, request)` to `forwardRouterRequest` where `router.decide` runs once. -/
def routerDispatch {U Q A : Type} (router : Router U Q A) (hasLive : Bool) :
    Cores.Dispatch (ReqId × Request) where
  decode id request :=
    if hasLive && request.method == .get && request.path == Live.streamPath
        && (Stream.msg? request).isNone then
      .error (Response.events [])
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

/-- Execute a pre-decided `Action` on a core's store driver. -/
def forwardRouterAction {Q A : Type} (place : Cores.Place) (driver : Cores.Driver Q)
    (pending : IO.Ref (Std.HashMap ReqId (Db.Result A → Response)))
    (id : ReqId) (action : Action Q A) : BaseIO Unit := do
  match action with
  | .respond resp => place.answer (id, resp)
  | .query q render =>
    pending.modify (·.insert id render)
    driver.call { id, request := q }
  | .txn q render =>
    pending.modify (·.insert id render)
    driver.call { id, request := q }
  | .liveQuery q render _ =>
    pending.modify (·.insert id fun res => render res none)
    driver.call { id, request := q }

/-- Evaluate `router.decide` once and dispatch the resulting `Action` on a core's store driver. -/
def forwardRouterRequest {U Q A : Type} (router : Router U Q A) (place : Cores.Place)
    (driver : Cores.Driver Q) (pending : IO.Ref (Std.HashMap ReqId (Db.Result A → Response)))
    (id : ReqId) (request : Request) : BaseIO Unit :=
  forwardRouterAction place driver pending id (router.decide request)

/-- Handle `/_lanes/live.js` and `Endpoint.isLive` routes on the core's read path, running
`router.decide` at most once and verifying `isLiveQuery q` before calling `driver.watch`. -/
def readRouterLive {U Q A : Type} (isLiveQuery : Q → Bool) (router : Router U Q A)
    (place : Cores.Place) (driver : Cores.Driver Q)
    (pending : IO.Ref (Std.HashMap ReqId (Db.Result A → Response)))
    (waits : IO.Ref (Std.HashMap ReqId (Db.Result (A × Db.Version × List Db.Span) → BaseIO Unit)))
    (live : Option Live.Runner) (request : Request) : Option (ReqId → BaseIO Bool) :=
  match live with
  | none => none
  | some runner =>
    match Live.scriptResponse? request with
    | some resp =>
      some fun id => do
        place.answer (id, resp)
        return true
    | none =>
      match router.findEndpoint request with
      | some (ep, _) =>
        if !ep.isLive then none
        else
          match router.decide request with
          | .liveQuery q render watchRoute =>
            if isLiveQuery q then
              match driver.watch with
              | some start =>
                some fun id => do
                  waits.modify (·.insert id fun result => do
                    place.answer (id, ← finishLive runner request render watchRoute result))
                  start { id, request := q }
                  return true
              | none =>
                some fun id => do
                  forwardRouterAction place driver pending id (.liveQuery q render watchRoute)
                  return true
            else
              some fun id => do
                forwardRouterAction place driver pending id (.liveQuery q render watchRoute)
                return true
          | .respond resp =>
            some fun id => do
              place.answer (id, resp)
              return true
          | .query q render =>
            some fun id => do
              forwardRouterAction place driver pending id (.query q render)
              return true
          | .txn q render =>
            some fun id => do
              forwardRouterAction place driver pending id (.txn q render)
              return true
      | none => none

private def routerSeat {A : Type} (place : Cores.Place)
    (pending : IO.Ref (Std.HashMap ReqId (Db.Result A → Response)))
    (waits : IO.Ref (Std.HashMap ReqId (Db.Result (A × Db.Version × List Db.Span) → BaseIO Unit))) :
    Cores.Seat A where
  index := place.index
  cores := place.cores
  watch := place.watch
  close := place.close
  reply r := do
    if let some render ← pending.modifyGet fun m => (m[r.id]?, m.erase r.id) then
      place.answer (r.id, render r.result)
  watched r := do
    if let some k ← waits.modifyGet fun m => (m[r.id]?, m.erase r.id) then
      k r.result
  now_ms := place.now_ms
  wall_ms := place.wall_ms
  offload := place.offload

private def behindRouter {U Q A : Type} (isLiveQuery : Q → Bool) (router : Router U Q A)
    (place : Cores.Place) (driver : Cores.Driver Q)
    (pending : IO.Ref (Std.HashMap ReqId (Db.Result A → Response)))
    (waits : IO.Ref (Std.HashMap ReqId (Db.Result (A × Db.Version × List Db.Span) → BaseIO Unit)))
    (live : Option Live.Runner) : Cores.Behind (ReqId × Request) where
  forward x := do
    forwardRouterRequest router place driver pending x.1 x.2
    return true
  ready := driver.ready
  turn := pure false
  tick := driver.tick
  wakeAt := driver.wakeAt
  stop := do
    pending.set {}
    waits.set {}
    driver.stop
  read := readRouterLive isLiveQuery router place driver pending waits live
  onExpire := fun id => do
    pending.modify (·.erase id)
    waits.modify (·.erase id)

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

/-- Start an optional `Live.Runner` and wire live streams, chained `EdgeRoute` offload, and store
metrics into `config`. Shared by `App.router` and `App.routerWebsocket`. -/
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
      let threads := if config.offloadThreads ≤ 1 then max 2 count else config.offloadThreads
      { config with
        offloadThreads := threads
        streams := some fun (r : Request) =>
          (r.method == Method.get && r.path == Live.streamPath)
            || match config.streams with | some f => f r | none => false
        pulled := some fun r => do
          match ← runner.pull r with
          | some response => return some response
          | none => match config.pulled with
            | some ask => ask r
            | none => return none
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
      let threads := if config.offloadThreads ≤ 1 then max 4 count else config.offloadThreads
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
    serveDispatch dispatch (fun _ => return fun place => do
      let pending ← IO.mkRef {}
      let waits ← IO.mkRef {}
      let driver ← backend (routerSeat place pending waits)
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
      let driver ← backend (routerSeat place pending waits)
      return behindRouter isLiveQuery router place driver pending waits none) config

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
