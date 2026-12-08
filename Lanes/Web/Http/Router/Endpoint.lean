/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router.Policy

/-! Typed endpoints, mounted `SubRouter`s, and the unified `Router` with `route` and `decide`. -/

@[expose] public section

namespace Lanes.Http.Effect

open Lanes.Http Lanes.Db

universe u v

/-! ## Typed endpoints, mounted sub-routers, and unified `Router` -/

/-- One typed route inside a `SubRouter Q Cmd U Ext E Env`. -/
structure Endpoint (Q : Type → Type u) (Cmd : Type → Type v) (U : Type)
    (Ext : Type → Type := NoExt) (E : Type := String) (Env : Type := Unit) : Type (max 1 u v) where
  name : String
  method : Method
  policy : RoutePolicy := {}
  /-- Authorization predicate enforced after authentication (and after `checkDb` when set). -/
  authz : U → Bool := fun _ => true
  matchPath : List String → Bool
  match? : Request → Option (Ctx U Env → Option (AuthenticatedAs U) → RouteProgram Q Cmd Ext E (RouteResult Q Cmd Ext E))

namespace Endpoint

/-- General effect route returning `RouteResult` (supports `.response`, `.stream`, `.streamPull`, `.ws`). -/
def effResult {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env α β : Type}
    (name : String) (route : TypedRoute α β) (policy : RoutePolicy := {})
    (handle : α → β → Ctx U Env → RouteProgram Q Cmd Ext E (RouteResult Q Cmd Ext E)) :
    Endpoint Q Cmd U Ext E Env where
  name := name
  method := route.method
  policy := policy
  matchPath segs := (route.matchPath? segs).isSome
  match? req := (route.match? req).map fun (a, eb) ctx _ =>
    match eb with
    | .ok b => handle a b ctx
    | .error msg => .done (.response (Http.formatError ctx.request 400 msg))

/-- Authenticated effect route returning `RouteResult`. -/
def effAuthResult {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env α β : Type}
    (name : String) (route : TypedRoute α β) (policy : RoutePolicy := { auth := .required })
    (handle : α → β → Ctx U Env → AuthenticatedAs U → RouteProgram Q Cmd Ext E (RouteResult Q Cmd Ext E)) :
    Endpoint Q Cmd U Ext E Env where
  name := name
  method := route.method
  policy := { policy with auth := .required }
  matchPath segs := (route.matchPath? segs).isSome
  match? req := (route.match? req).map fun (a, eb) ctx auth =>
    match auth, eb with
    | some me, .ok b => handle a b ctx me
    | some _, .error msg => .done (.response (Http.formatError ctx.request 400 msg))
    | none, _ => .done (.response (Http.formatError ctx.request 401 "unauthorized"))

/-- Role-narrowed authenticated effect route returning `RouteResult`. -/
def effRoleResult {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env Role α β : Type}
    (name : String) (route : TypedRoute α β) (narrow : U → Option Role)
    (policy : RoutePolicy := { auth := .required })
    (handle : α → β → Ctx U Env → AuthenticatedAs Role → RouteProgram Q Cmd Ext E (RouteResult Q Cmd Ext E)) :
    Endpoint Q Cmd U Ext E Env where
  name := name
  method := route.method
  policy := { policy with auth := .required }
  authz u := (narrow u).isSome
  matchPath segs := (route.matchPath? segs).isSome
  match? req := (route.match? req).map fun (a, eb) ctx auth =>
    match auth, eb with
    | some me, .ok b =>
      match me.narrow narrow with
      | some roleAuth => handle a b ctx roleAuth
      | none => .done (.response (Http.formatError ctx.request 403 "forbidden"))
    | some _, .error msg => .done (.response (Http.formatError ctx.request 400 msg))
    | none, _ => .done (.response (Http.formatError ctx.request 401 "unauthorized"))

/-- General effect route (optional auth). Malformed typed query parameters automatically return
`400` via `formatError`. -/
def eff {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env α β : Type}
    (name : String) (route : TypedRoute α β) (policy : RoutePolicy := {})
    (handle : α → β → Ctx U Env → RouteProgram Q Cmd Ext E Response) :
    Endpoint Q Cmd U Ext E Env where
  name := name
  method := route.method
  policy := policy
  matchPath segs := (route.matchPath? segs).isSome
  match? req := (route.match? req).map fun (a, eb) ctx _ =>
    match eb with
    | .ok b => (handle a b ctx).map .response
    | .error msg => .done (.response (Http.formatError ctx.request 400 msg))

/-- Authenticated effect route: `handle` receives `AuthenticatedAs U`. -/
def effAuth {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env α β : Type}
    (name : String) (route : TypedRoute α β) (policy : RoutePolicy := { auth := .required })
    (handle : α → β → Ctx U Env → AuthenticatedAs U → RouteProgram Q Cmd Ext E Response) :
    Endpoint Q Cmd U Ext E Env where
  name := name
  method := route.method
  policy := { policy with auth := .required }
  matchPath segs := (route.matchPath? segs).isSome
  match? req := (route.match? req).map fun (a, eb) ctx auth =>
    match auth, eb with
    | some me, .ok b => (handle a b ctx me).map .response
    | some _, .error msg => .done (.response (Http.formatError ctx.request 400 msg))
    | none, _ => .done (.response (Http.formatError ctx.request 401 "unauthorized"))

/-- Parameterless effect route (`TypedRoute Unit Unit`): `handle` takes `ctx` directly. -/
@[simp] def on {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env : Type}
    (name : String) (route : TypedRoute Unit Unit) (policy : RoutePolicy := {})
    (handle : Ctx U Env → RouteProgram Q Cmd Ext E Response) :
    Endpoint Q Cmd U Ext E Env :=
  eff name route policy fun () () ctx => handle ctx

/-- Parameterless authenticated effect route (`TypedRoute Unit Unit`): `handle` takes `ctx` and `me` directly. -/
@[simp] def onAuth {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env : Type}
    (name : String) (route : TypedRoute Unit Unit) (policy : RoutePolicy := { auth := .required })
    (handle : Ctx U Env → AuthenticatedAs U → RouteProgram Q Cmd Ext E Response) :
    Endpoint Q Cmd U Ext E Env :=
  effAuth name route policy fun () () ctx me => handle ctx me

/-- Role-narrowed authenticated effect route: narrows `U → Option Role` (enforcing `403` via
`guard` when `narrow u = none`) and passes `AuthenticatedAs Role` to `handle`. -/
def effRole {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env Role α β : Type}
    (name : String) (route : TypedRoute α β) (narrow : U → Option Role)
    (policy : RoutePolicy := { auth := .required })
    (handle : α → β → Ctx U Env → AuthenticatedAs Role → RouteProgram Q Cmd Ext E Response) :
    Endpoint Q Cmd U Ext E Env where
  name := name
  method := route.method
  policy := { policy with auth := .required }
  authz u := (narrow u).isSome
  matchPath segs := (route.matchPath? segs).isSome
  match? req := (route.match? req).map fun (a, eb) ctx auth =>
    match auth, eb with
    | some me, .ok b =>
      match me.narrow narrow with
      | some roleAuth => (handle a b ctx roleAuth).map .response
      | none => .done (.response (Http.formatError ctx.request 403 "forbidden"))
    | some _, .error msg => .done (.response (Http.formatError ctx.request 400 msg))
    | none, _ => .done (.response (Http.formatError ctx.request 401 "unauthorized"))

/-- First-class authenticated WebSocket route with typed per-connection state `S`: inherits the
owning `SubRouter`'s `AuthScheme`, DB `checkDb` revocation, and CSWSH `OriginPolicy` check before
emitting terminal `.ws`. -/
def wsAuth {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env S α β : Type}
    (name : String) (route : TypedRoute α β)
    (policy : RoutePolicy := { auth := .required, csrf := false })
    (handle : α → β → Ctx U Env → AuthenticatedAs U → WsEndpoint Q Cmd S E) :
    Endpoint Q Cmd U Ext E Env :=
  effAuthResult name route { policy with auth := .required, csrf := false } fun a b ctx me =>
    let wsEp := handle a b ctx me
    if wsEp.checkOrigin ctx.routerOrigin ctx.request then
      RouteProgram.wsUpgrade wsEp
    else
      .done (.response (Http.formatError ctx.request 403 "websocket origin forbidden"))

/-- First-class role-narrowed WebSocket route (`U → Option Role` AuthZ + CSWSH origin check). -/
def wsRole {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env Role S α β : Type}
    (name : String) (route : TypedRoute α β) (narrow : U → Option Role)
    (policy : RoutePolicy := { auth := .required, csrf := false })
    (handle : α → β → Ctx U Env → AuthenticatedAs Role → WsEndpoint Q Cmd S E) :
    Endpoint Q Cmd U Ext E Env :=
  effRoleResult name route narrow { policy with auth := .required, csrf := false } fun a b ctx roleAuth =>
    let wsEp := handle a b ctx roleAuth
    if wsEp.checkOrigin ctx.routerOrigin ctx.request then
      RouteProgram.wsUpgrade wsEp
    else
      .done (.response (Http.formatError ctx.request 403 "websocket origin forbidden"))

/-- Static assets route inside `Router` (supporting ETag, `Range`/`206`/`416`,
`Last-Modified`, and `Accept-Encoding`). -/
def static {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env : Type}
    (name : String) (assets : List Static.Asset) : Endpoint Q Cmd U Ext E Env where
  name := name
  method := .get
  policy := { auth := .any, csrf := false, securityHeaders := false, flash := false }
  matchPath _ := false
  match? req := (Static.serve assets req).map fun resp _ _ => .done (.response resp)

end Endpoint

/-- A mounted sub-router owning its path prefix, `AuthScheme` (including optional DB session
revocation), `Cors`, `RateLimit`, middleware, error formatter, typed user `U`, and optional
app-level environment `Env` (defaulting to `Unit`, exposed as `ctx.env`). -/
structure SubRouter (Q : Type → Type u) (Cmd : Type → Type v) (U : Type)
    (Ext : Type → Type := NoExt) (E : Type := String) (Env : Type := Unit) : Type (max 1 u v) where
  prefixSegs : List String := []
  prefixClean : ∀ s ∈ prefixSegs, Segment.Clean s := by decide
  auth : AuthScheme Q U := {}
  /-- Optional DB transaction run after pure `verify` (instead of read-only `auth.checkDb`) to
  support sliding-session updates alongside revocation checks. -/
  touchDb : Option (U → String → Cmd (Option U)) := none
  cors : Option Cors.Config := none
  rateLimit : Option RateLimitPolicy := none
  middleware : Request → Response → Response := fun _ r => r
  formatError : Request → Nat → String → Response := fun req st msg => Http.formatError req st msg
  env : Env := by exact ()
  endpoints : List (Endpoint Q Cmd U Ext E Env)

/-- Prefix a `TypedRoute` under `sub`'s mount path so `TypedRoute.link` carries the full prefix. -/
def SubRouter.under {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env α β : Type}
    (sub : SubRouter Q Cmd U Ext E Env) (r : TypedRoute α β) : TypedRoute α β :=
  r.under sub.prefixSegs sub.prefixClean

/-- User-type-erased mounted endpoint carrying its sub-router's `Cors`, `RateLimit`, middleware,
and proved policy theorems (`run_maxBody`, `run_requires_auth`, `run_enforces_csrf`,
`run_enforces_authz`), allowing one `Router` to mount sub-routers with distinct user types. -/
structure MountedEndpoint (Q : Type → Type u) (Cmd : Type → Type v)
    (Ext : Type → Type := NoExt) (E : Type := String) : Type (max 1 u v) where
  name : String
  prefixSegs : List String
  method : Method
  policy : RoutePolicy
  cors : Option Cors.Config
  rateLimit : Option RateLimitPolicy
  postProcess : Request → Response → Response
  matchPath : List String → Bool
  matchesReq : Request → Bool
  verifyOk : Request → Bool
  csrfOk : Request → Bool
  authzOk : Request → Bool
  hasCheckDb : Bool
  onUnauthenticated : Request → Response
  onForbidden : Request → Response
  onTooLarge : Request → Response
  run : TrustedProxyConfig → Request → Option (RouteProgram Q Cmd Ext E (RouteResult Q Cmd Ext E))
  run_some_iff : ∀ cfg req, (run cfg req).isSome = matchesReq req
  run_maxBody :
    ∀ cfg req limit, matchesReq req = true → policy.maxBodyBytes = some limit →
      limit < req.body.size →
      run cfg req = some (.done (.response (postProcess req (onTooLarge req))))
  run_requires_auth :
    ∀ cfg req, matchesReq req = true → policy.auth = .required → verifyOk req = false →
      (∀ limit, policy.maxBodyBytes = some limit → req.body.size ≤ limit) →
      run cfg req = some (.done (.response (postProcess req (onUnauthenticated req))))
  run_enforces_csrf :
    ∀ cfg req, matchesReq req = true → policy.csrf = true → req.method.isMutating = true →
      csrfOk req = false →
      (∀ limit, policy.maxBodyBytes = some limit → req.body.size ≤ limit) →
      (policy.auth = .required → verifyOk req = true) →
      run cfg req = some (.done (.response (postProcess req (onForbidden req))))
  run_enforces_authz :
    ∀ cfg req, matchesReq req = true → hasCheckDb = false → verifyOk req = true →
      authzOk req = false →
      (∀ limit, policy.maxBodyBytes = some limit → req.body.size ≤ limit) →
      (policy.csrf = true → req.method.isMutating = true → csrfOk req = true) →
      run cfg req = some (.done (.response (postProcess req (onForbidden req))))

/-- Erase `U` and `Env` from a `SubRouter`, proving body-limit, auth, CSRF, and AuthZ enforcement
once for every mounted endpoint. -/
def SubRouter.mount {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env : Type}
    (sub : SubRouter Q Cmd U Ext E Env) : List (MountedEndpoint Q Cmd Ext E) :=
  sub.endpoints.map fun ep =>
    let subReq (req : Request) : Option Request :=
      (Http.Endpoint.stripPrefix sub.prefixSegs req.path).map fun rest => { req with path := rest }
    let matchSub (req : Request) :=
      (subReq req).bind ep.match?
    let post (req : Request) (resp : Response) : Response :=
      Cors.applyOpt sub.cors req (sub.middleware req resp)
    { name := ep.name
      prefixSegs := sub.prefixSegs
      method := ep.method
      policy := ep.policy
      cors := sub.cors
      rateLimit := sub.rateLimit
      postProcess := post
      matchPath := fun segs =>
        match Http.Endpoint.stripPrefix sub.prefixSegs segs with
        | some rest => ep.matchPath rest
        | none => false
      matchesReq := fun req => (matchSub req).isSome
      verifyOk := fun req => (sub.auth.authenticate req).isSome
      csrfOk := fun req => sub.auth.checkCsrf req (sub.auth.authenticate req)
      authzOk := fun req =>
        match sub.auth.authenticate req with
        | some a => ep.authz a.user
        | none => false
      hasCheckDb := sub.auth.checkDb.isSome || sub.touchDb.isSome
      onUnauthenticated := sub.auth.onUnauthenticated
      onForbidden := sub.auth.onForbidden
      onTooLarge := fun req => sub.formatError req 413 "request body too large"
      run := fun cfg req =>
        (matchSub req).map fun fn =>
          let ctx := sub.auth.context cfg req sub.env
          (guard sub.auth ep.policy ep.authz sub.formatError ctx (fn ctx) sub.touchDb).mapResponse (post req)
      run_some_iff := fun cfg req => by
        cases h : matchSub req <;> simp
      run_maxBody := fun cfg req limit hm hlim hbig => by
        cases h : matchSub req with
        | none => simp [h] at hm
        | some fn =>
          simp only [Option.map_some, Option.some.injEq]
          rw [guard_maxBody sub.auth ep.policy ep.authz sub.formatError _ (fn _) sub.touchDb hlim hbig]
          rfl
      run_requires_auth := fun cfg req hm hauth hv hbody => by
        cases h : matchSub req with
        | none => simp [h] at hm
        | some fn =>
          have hnone : sub.auth.authenticate req = none := by
            cases ha : sub.auth.authenticate req with
            | none => rfl
            | some _ => simp [ha] at hv
          simp only [Option.map_some, Option.some.injEq]
          rw [guard_auth sub.auth ep.policy ep.authz sub.formatError _ (fn _) sub.touchDb hauth
            (by simp [AuthScheme.context, hnone]) hbody]
          rfl
      run_enforces_csrf := fun cfg req hm hcsrf hmut hfail hbody hauth => by
        cases h : matchSub req with
        | none => simp [h] at hm
        | some fn =>
          simp only [Option.map_some, Option.some.injEq]
          rw [guard_csrf sub.auth ep.policy ep.authz sub.formatError _ (fn _) sub.touchDb hcsrf hmut hfail hbody
            (fun hp => by simp [AuthScheme.context]; exact hauth hp)]
          rfl
      run_enforces_authz := fun cfg req hm hdb hv hdeny hbody hcsrf => by
        cases h : matchSub req with
        | none => simp [h] at hm
        | some fn =>
          have hdbNone : sub.auth.checkDb = none := by
            cases hc : sub.auth.checkDb with
            | none => rfl
            | some _ => simp [hc] at hdb
          have htouchNone : sub.touchDb = none := by
            cases ht : sub.touchDb with
            | none => rfl
            | some _ => simp [ht] at hdb
          cases ha : sub.auth.authenticate req with
          | none => simp [ha] at hv
          | some a =>
            have haDeny : ep.authz a.user = false := by simpa [ha] using hdeny
            simp only [Option.map_some, Option.some.injEq]
            rw [guard_authz sub.auth ep.policy ep.authz sub.formatError _ (fn _) sub.touchDb htouchNone hdbNone
              (by simp [AuthScheme.context, ha]) haDeny hbody
              (fun hcp hmp => by
                simp only [AuthScheme.context]
                exact hcsrf hcp hmp)]
            rfl }

/-- Unified application router composed from mounted `SubRouter`s, with trusted-proxy resolution,
trailing-slash policy (`strict | strip | redirect`), CORS, rate-limiting, `Accept`-negotiated
`404`, and automatic `405 Method Not Allowed` (`Allow`). -/
structure Router (Q : Type → Type u) (Cmd : Type → Type v)
    (Ext : Type → Type := NoExt) (E : Type := String) : Type (max 1 u v) where
  endpoints : List (MountedEndpoint Q Cmd Ext E)
  proxy : TrustedProxyConfig := {}
  trailingSlash : TrailingSlashPolicy := .strict
  cors : Option Cors.Config := none
  rateLimit : Option RateLimitPolicy := none
  notFound : Request → Response := fun req => Http.formatError req 404 "not found"
  onMethodNotAllowed : List Method → Request → Response := defaultMethodNotAllowed

namespace Router

/-- Shared request normalization run once at the boundary by BOTH `Loopback` and production
`Cores.Dispatch.prepare`: lowercases header names, runs single-pass `parseMultipart`, and resolves
plain HTML form `_method` overrides (`PUT`/`PATCH`/`DELETE` on `POST`). -/
def prepareRequest (req : Request) : Request :=
  let req : Request := { req with headers := req.headers.map fun (k, v) => (k.toLower, v) }
  let req := req.parseMultipart
  { req with method := Form.overrideMethod req }

def empty {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type}
    (proxy : TrustedProxyConfig := {})
    (trailingSlash : TrailingSlashPolicy := .strict)
    (cors : Option Cors.Config := none)
    (rateLimit : Option RateLimitPolicy := none) : Router Q Cmd Ext E :=
  { endpoints := [], proxy, trailingSlash, cors, rateLimit }

/-- Build a `Router` directly from a list of mounted endpoints (or `SubRouter.mount` lists). -/
def of {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type}
    (endpoints : List (MountedEndpoint Q Cmd Ext E))
    (proxy : TrustedProxyConfig := {})
    (trailingSlash : TrailingSlashPolicy := .strict)
    (cors : Option Cors.Config := none)
    (rateLimit : Option RateLimitPolicy := none) : Router Q Cmd Ext E :=
  { endpoints, proxy, trailingSlash, cors, rateLimit }

def mount {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env : Type}
    (router : Router Q Cmd Ext E) (sub : SubRouter Q Cmd U Ext E Env) :
    Router Q Cmd Ext E :=
  { router with endpoints := router.endpoints ++ sub.mount }

/-- Duplicate endpoint names in `router`, if any. Checked at server startup so ambiguous metric
or route names fail closed. -/
def duplicateNames {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type}
    (router : Router Q Cmd Ext E) : List String :=
  let (_, dups) := router.endpoints.foldl (init := (([] : List String), ([] : List String)))
    fun (seen, dups) ep =>
      if seen.contains ep.name then
        (seen, if dups.contains ep.name then dups else dups ++ [ep.name])
      else
        (ep.name :: seen, dups)
  dups

/-- Normalize a request's path according to `router.trailingSlash`. -/
def normalizeReq {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type}
    (router : Router Q Cmd Ext E) (req : Request) : Request :=
  { req with path := router.trailingSlash.normalize req.path }

/-- First mounted endpoint matching `req` (after trailing-slash normalization, with `HEAD` → `GET`
fallback). -/
def findEndpoint {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type}
    (router : Router Q Cmd Ext E) (req : Request) :
    Option (MountedEndpoint Q Cmd Ext E × RouteProgram Q Cmd Ext E (RouteResult Q Cmd Ext E)) :=
  let normReq := router.normalizeReq req
  match router.endpoints.findSome? fun ep => (ep.run router.proxy normReq).map (ep, ·) with
  | some hit => some hit
  | none =>
    if normReq.method == .head then
      let asGet := { normReq with method := .get }
      router.endpoints.findSome? fun ep => (ep.run router.proxy asGet).map (ep, ·)
    else none

/-- Deduplicated HTTP methods allowed on `segs` across all mounted sub-routers. -/
def allowedMethods {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type}
    (router : Router Q Cmd Ext E) (segs : List String) : List Method :=
  let normSegs := router.trailingSlash.normalize segs
  dedupMethods ((router.endpoints.filter (·.matchPath normSegs)).map (·.method))

/-- Find a sub-router CORS preflight response for a path matching some mounted endpoint. -/
def subPreflight? {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type}
    (router : Router Q Cmd Ext E) (req : Request) : Option Response :=
  let normSegs := router.trailingSlash.normalize req.path
  router.endpoints.findSome? fun ep =>
    if ep.matchPath normSegs then ep.cors.bind (·.preflight? req) else none

/-- What the router makes of a request: the endpoint that matched it, if one did, and the effect. -/
structure Routed (Q : Type → Type u) (Cmd : Type → Type v) (Ext : Type → Type) (E : Type) :
    Type (max 1 u v) where
  endpoint : Option (MountedEndpoint Q Cmd Ext E)
  eff : RouteProgram Q Cmd Ext E (RouteResult Q Cmd Ext E)

/-- Match `req` once and decide its `RouteProgram`: enforces top-level/sub-router CORS preflight,
trailing-slash redirect (`308`), mounted endpoint policies, `405 Method Not Allowed` (`Allow`),
and `404`. -/
def route {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type}
    (router : Router Q Cmd Ext E) (req : Request) : Routed Q Cmd Ext E :=
  let hit := router.findEndpoint req
  { endpoint := hit.map (·.1)
    eff :=
      match router.cors.bind (·.preflight? req) with
      | some resp => .done (.response resp)
      | none =>
        match router.trailingSlash.redirectTarget? req with
        | some target =>
          .done (.response (Cors.applyOpt router.cors req (Response.redirect target 308)))
        | none =>
          match router.subPreflight? req with
          | some resp => .done (.response resp)
          | none =>
            let eff :=
              match hit with
              | some (_, e) => e
              | none =>
                let allowed := router.allowedMethods req.path
                if allowed.isEmpty then .done (.response (router.notFound req))
                else .done (.response (router.onMethodNotAllowed allowed req))
            match router.cors with
            | none => eff
            | some cfg => eff.mapResponse (cfg.apply req) }

/-- The `RouteProgram` for `req`. -/
def decide {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type}
    (router : Router Q Cmd Ext E) (req : Request) : RouteProgram Q Cmd Ext E (RouteResult Q Cmd Ext E) :=
  (router.route req).eff

/-- Whether the request is governed by a top-level or mounted sub-router `RateLimitPolicy`. -/
def Routed.rateLimited {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type}
    (routed : Routed Q Cmd Ext E) (router : Router Q Cmd Ext E) : Bool :=
  router.rateLimit.isSome || routed.endpoint.any (·.rateLimit.isSome)

end Router

/-- `Router` specialized to typed `QueryM S E` queries over schema `S`. -/
abbrev DbRouter (S : Type) [Tables S] (Cmd : Type → Type v)
    (Ext : Type → Type := NoExt) (E : Type := String) :=
  Router (QueryM S E) Cmd Ext E

/-- `SubRouter` specialized to typed `QueryM S E` queries over schema `S`. -/
abbrev DbSubRouter (S : Type) [Tables S] (Cmd : Type → Type v) (U : Type := Unit)
    (Ext : Type → Type := NoExt) (E : Type := String) (Env : Type := Unit) :=
  SubRouter (QueryM S E) Cmd U Ext E Env

end Lanes.Http.Effect
