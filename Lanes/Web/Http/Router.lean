/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Footprint
public import Lanes.Db.Memory
public import Lanes.Db.Program
public import Lanes.Lib.RateLimit.Table
public import Lanes.Web.Auth.Token
public import Lanes.Web.Html.Basic
public import Lanes.Web.Html.Htmx
public import Lanes.Web.Http.Cookie
public import Lanes.Web.Http.Cors
public import Lanes.Web.Http.Flash
public import Lanes.Web.Http.Gate
public import Lanes.Web.Http.LiveWire
public import Lanes.Web.Http.Negotiate
public import Lanes.Web.Http.Ops
public import Lanes.Web.Http.Route
public import Lanes.Web.Http.Static
public import Lanes.Web.Http.TrustedProxy

/-!
Route-centric typed web layer (issue #698): pure request context (`Ctx`), capability-typed
authentication (`AuthenticatedAs`), router-enforced auth/CSRF/body-limit/CORS policies, typed
`Endpoint` builders (`pure`, `query`, `liveQuery`, `txn`, `static` and their authenticated
variants), and pure in-memory `RouterLoopback` testing.

Every route keeps its typed parameter, `decode` and `render` together with access to `Ctx U`,
eliminating header smuggling and domain-response `json : Bool` flags. `Lanes/Web/Http/RouterSound.lean`
proves auth, CSRF, and body-limit enforcement; `Lanes/Web/IO/Router.lean` serves a `Router` (with
optional per-route IO edge steps) on core loops.
-/

@[expose] public section

namespace Lanes.Http

open Lanes.Db

/-- Verified authentication capability minted by `AuthScheme.authenticate` when a request's
credentials verify. Handlers taking `AuthenticatedAs U` are invoked only after `AuthMode.required`
succeeds (`Router.decide_requires_auth`). -/
structure AuthenticatedAs (U : Type) where
  user : U
  /-- Session identifier that CSRF form tokens are bound to. -/
  sessionKey : String
  /-- Pre-computed CSRF form token for views rendered during this request. -/
  csrfToken : String
  /-- `true` when authenticated via browser cookie (so mutating routes require CSRF);
  `false` for non-cookie credentials such as `Authorization: Bearer`. -/
  viaCookie : Bool := true
  deriving DecidableEq, Repr

/-- Typed metadata attached to a request by the router before route handlers run. -/
structure Ctx (U : Type) where
  request : Request
  arrived_ms : Nat
  auth : Option (AuthenticatedAs U)
  flash : Option String := none

namespace Ctx

def arrived_s {U : Type} (c : Ctx U) : Nat := c.arrived_ms / 1000
def user? {U : Type} (c : Ctx U) : Option U := c.auth.map (·.user)
def csrf? {U : Type} (c : Ctx U) : Option String := c.auth.map (·.csrfToken)
def isHtmx {U : Type} (c : Ctx U) : Bool := c.request.isHtmx

/-- Validated `X-Request-Id` carried by the incoming request, if present and well formed. -/
def requestId? {U : Type} (c : Ctx U) (max : Nat := 64) : Option String :=
  (c.request.header? "x-request-id").bind (Ops.RequestId.accept? max)

/-- Validated W3C `traceparent` carried by the incoming request, if present and well formed. -/
def traceparent? {U : Type} (c : Ctx U) : Option String :=
  (c.request.header? "traceparent").bind Ops.TraceParent.accept?

end Ctx

/-! Pre-login / anonymous CSRF protection using a signed `HttpOnly` cookie bound to a hidden form
token (`Auth.formToken`). Protects unauthenticated browser forms (`POST /login`, `POST /signup`)
against login CSRF in addition to strict fail-closed same-origin checks. -/
namespace AnonCsrf

def purpose : Auth.Purpose := ⟨"lanes-anon-csrf", by decide⟩

structure Config where
  cookie : String := "csrf"
  ttl_s : Nat := 3600
  secure : Bool := true
  deriving DecidableEq, Repr

def cookieName (cfg : Config) : String :=
  hostCookie cfg.cookie cfg.secure

/-- Issue a signed anonymous CSRF cookie and its matching form token. Pass a fresh random `nonce`
(for example `Bytes.hex (← Random.randomBytes 16)`). -/
def issue (keys : Auth.Keys) (cfg : Config) (now_s : Nat) (nonce : String)
    (response : Response) : String × Response :=
  let cookieVal := Auth.sign keys purpose (now_s + cfg.ttl_s) nonce
  let c : Cookie := {
    name := cookieName cfg
    value := cookieVal
    maxAge_s := some cfg.ttl_s
    httpOnly := true
    secure := cfg.secure
    sameSite := .lax
  }
  (Auth.formToken keys nonce, response.setCookie c)

/-- Verify that `request` carries a valid, non-expired anonymous CSRF cookie matching `token`. -/
def verify (keys : Auth.Keys) (cfg : Config) (now_s : Nat) (request : Request)
    (token : String) : Bool :=
  match request.cookie? (cookieName cfg) with
  | none => false
  | some cookieVal =>
    match Auth.verify keys purpose now_s cookieVal with
    | none => false
    | some nonce => Auth.checkForm keys nonce token

end AnonCsrf

/-- How a router verifies sessions/tokens, checks CSRF, reads flash cookies, and answers
unauthenticated or forbidden requests. All pure. -/
structure AuthScheme (U : Type) where
  /-- Verify cookies or headers on `request` at `now_s`. Returns `(user, sessionKey, viaCookie)`. -/
  verify : (now_s : Nat) → Request → Option (U × String × Bool) := fun _ _ => none
  /-- Keys used to sign/verify CSRF form tokens and flash cookies. -/
  keys : Option Auth.Keys := none
  /-- Public origin for same-origin checks on mutating browser requests. -/
  origin : Option String := none
  /-- Optional signed-cookie flash configuration (uses `keys`). -/
  flash : Option Flash.Config := none
  /-- Optional pre-login/anonymous CSRF cookie configuration (uses `keys`). When set,
  unauthenticated mutating browser requests must carry both a valid same-origin header and a
  matching signed anonymous CSRF cookie + form/header token. -/
  anonCsrf : Option AnonCsrf.Config := none
  /-- Response when an `.required` route receives an unauthenticated request. -/
  onUnauthenticated : Request → Response := fun _ => Response.text "unauthorized\n" 401
  /-- Response when a same-origin or CSRF token check fails. -/
  onForbidden : Request → Response := fun _ => Response.text "forbidden\n" 403
  /-- Form field name holding the CSRF token. -/
  csrfField : String := "csrf"
  /-- Header name that may carry the CSRF token instead of a form field (e.g. htmx). -/
  csrfHeader : String := "x-csrf-token"

namespace AuthScheme

/-- Mint an `AuthenticatedAs U` iff `scheme.verify` accepts the request at `now_s`. -/
def authenticate {U : Type} (scheme : AuthScheme U) (now_s : Nat) (request : Request) :
    Option (AuthenticatedAs U) :=
  (scheme.verify now_s request).map fun (user, sessionKey, viaCookie) =>
    let csrfToken := match scheme.keys with
      | some keys => Auth.formToken keys sessionKey
      | none => ""
    ⟨user, sessionKey, csrfToken, viaCookie⟩

/-- Build the typed `Ctx U` for `request`. -/
def context {U : Type} (scheme : AuthScheme U) (request : Request) : Ctx U :=
  let now_s := request.arrived_ms / 1000
  let auth := scheme.authenticate now_s request
  let flash := match scheme.keys, scheme.flash with
    | some keys, some cfg => Flash.read keys cfg now_s request
    | _, _ => none
  { request, arrived_ms := request.arrived_ms, auth, flash }

/-- Check same-origin and (for cookie-authenticated requests, or anonymous requests with `anonCsrf`)
the CSRF token. Non-cookie credentials (such as `Authorization: Bearer`, `viaCookie = false`) are
not ambient browser credentials and bypass browser CSRF checks; cookie-authenticated and anonymous
requests fail closed when `origin` is unset, when both `Origin` and `Sec-Fetch-Site` are absent, or
when signing `keys` are missing. -/
def checkCsrf {U : Type} (scheme : AuthScheme U) (ctx : Ctx U) : Bool :=
  match ctx.auth with
  | some a =>
    if !a.viaCookie then
      true
    else
      let originOk := match scheme.origin with
        | some origin => ctx.request.sameOrigin origin
        | none => false
      let tokenOk := match scheme.keys with
        | some keys =>
          let supplied :=
            (ctx.request.header? scheme.csrfHeader.toLower).orElse (fun _ => ctx.request.field? scheme.csrfField)
          match supplied with
          | some tok => Auth.checkForm keys a.sessionKey tok
          | none => false
        | none => false
      originOk && tokenOk
  | none =>
    let originOk := match scheme.origin with
      | some origin => ctx.request.sameOrigin origin
      | none => false
    let anonOk := match scheme.anonCsrf with
      | none => true
      | some cfg =>
        match scheme.keys with
        | some keys =>
          let supplied :=
            (ctx.request.header? scheme.csrfHeader.toLower).orElse (fun _ => ctx.request.field? scheme.csrfField)
          match supplied with
          | some tok => AnonCsrf.verify keys cfg ctx.arrived_s ctx.request tok
          | none => false
        | none => false
    originOk && anonOk

end AuthScheme

/-- Whether a route requires an authenticated user. -/
inductive AuthMode where
  | any
  | required
  deriving DecidableEq, Repr

/-- Per-route security and limit policy enforced by the router before invoking the handler. -/
structure RoutePolicy where
  auth : AuthMode := .any
  /-- Enforce same-origin + CSRF token checks on non-GET requests (opt out with `false` for
  external webhooks or stateless Bearer APIs). -/
  csrf : Bool := true
  /-- Optional per-route body byte limit (refuses larger bodies with `413`). -/
  maxBodyBytes : Option Nat := none
  /-- Attach default browser security headers (`noSniff`, `sameOriginReferrer`, `noFraming`)
  to HTML responses. -/
  securityHeaders : Bool := true
  /-- Clear a consumed flash cookie on rendered 2xx HTML responses when no new flash was set. -/
  flash : Bool := true
  deriving DecidableEq, Repr

/-- Policy preset for JSON/Bearer APIs and webhooks (no browser CSRF, no HTML framing headers). -/
def RoutePolicy.api (auth : AuthMode := .any) (maxBodyBytes : Option Nat := none) : RoutePolicy :=
  { auth, csrf := false, maxBodyBytes, securityHeaders := false, flash := false }

/-- Whether a method may mutate state and is subject to CSRF protection. -/
def Method.isMutating : Method → Bool
  | .get | .head | .options => false
  | .post | .put | .patch | .delete => true

/-- What a matched route asks the server (or loopback) to perform. -/
inductive Action (Q A : Type) where
  /-- Answer directly without touching the store. -/
  | respond (response : Response)
  /-- Run a read-only query `q` on the store and render the result. -/
  | query (q : Q) (render : Db.Result A → Response)
  /-- Run a live query `q` on the store (subscribable via `Db.Live`). `render` receives
  `some (token, version)` when served live, enabling both live fragments and full-SSR hydration.
  When `watchRoute` is `some url`, the emitted watch token records `url` instead of the request's
  own path, avoiding a rewatch on initial SSR hydration. -/
  | liveQuery (q : Q) (render : Db.Result A → Option (String × String) → Response)
      (watchRoute : Option String := none)
  /-- Run a read-write transaction `q` on the store and render the result. -/
  | txn (q : Q) (render : Db.Result A → Response)

namespace Action

def isReadOnly {Q A : Type} : Action Q A → Bool
  | .respond _ | .query .. | .liveQuery .. => true
  | .txn .. => false

def isLive {Q A : Type} : Action Q A → Bool
  | .liveQuery .. => true
  | _ => false

/-- Transform the final `Response` produced by an `Action`. -/
def mapResponse {Q A : Type} (f : Response → Response) : Action Q A → Action Q A
  | .respond r => .respond (f r)
  | .query q render => .query q fun res => f (render res)
  | .liveQuery q render w => .liveQuery q (fun res live => f (render res live)) w
  | .txn q render => .txn q fun res => f (render res)

def liftResult {A₁ A₂ : Type} (fromA : A₂ → Option A₁)
    (render : Db.Result A₁ → Response) : Db.Result A₂ → Response
  | .committed a =>
    match fromA a with
    | some a₁ => render (.committed a₁)
    | none => Response.text "internal server error\n" 500
  | .failed e => render (.failed e)
  | .unknown => render .unknown

/-- Lift an `Action` across store types `(Q₁, A₁) → (Q₂, A₂)`. -/
def map {Q₁ A₁ Q₂ A₂ : Type} (toQ : Q₁ → Q₂) (fromA : A₂ → Option A₁) :
    Action Q₁ A₁ → Action Q₂ A₂
  | .respond r => .respond r
  | .query q render => .query (toQ q) (liftResult fromA render)
  | .liveQuery q render w =>
    .liveQuery (toQ q) (fun res live => liftResult fromA (fun r => render r live) res) w
  | .txn q render => .txn (toQ q) (liftResult fromA render)

/-- Embed an action into the left branch of a composed store (`Handler.sum` / `Program.combine`). -/
def mapLeft {Q₁ A₁ Q₂ A₂ : Type} : Action Q₁ A₁ → Action (Q₁ ⊕ Q₂) (A₁ ⊕ A₂) :=
  map Sum.inl fun | .inl a => some a | .inr _ => none

/-- Embed an action into the right branch of a composed store (`Handler.sum` / `Program.combine`). -/
def mapRight {Q₁ A₁ Q₂ A₂ : Type} : Action Q₂ A₂ → Action (Q₁ ⊕ Q₂) (A₁ ⊕ A₂) :=
  map Sum.inr fun | .inr a => some a | .inl _ => none

end Action

/-- Default response for a failed or unknown store call. -/
def defaultStoreError {A : Type} (onCommitted : A → Response) : Db.Result A → Response
  | .committed a => onCommitted a
  | .failed _ => Response.text "temporary error, please try again\n" 503
  | .unknown => Response.text "request outcome unknown\n" 504

/-- Whether `response` already emits a `Set-Cookie` header for `cookieName`. -/
def Response.setsCookie (response : Response) (cookieName : String) : Bool :=
  let pref := cookieName ++ "="
  response.headers.any fun (k, v) => k.toLower == "set-cookie" && v.startsWith pref

/-- Apply default HTML security headers and clear consumed flash cookies on rendered 2xx HTML
responses that did not set a new flash cookie. -/
def finalizeResponse {U : Type} (scheme : AuthScheme U) (policy : RoutePolicy)
    (ctx : Ctx U) (response : Response) : Response :=
  let isHtml := (response.header? "content-type").any (·.toLower.startsWith "text/html")
  let response :=
    if policy.securityHeaders && isHtml then
      let r := if (response.header? "x-content-type-options").isNone then response.noSniff else response
      let r := if (r.header? "referrer-policy").isNone then r.sameOriginReferrer else r
      if (r.header? "content-security-policy").isNone then r.noFraming else r
    else response
  match ctx.flash, scheme.flash with
  | some _, some cfg =>
    if policy.flash && isHtml && 200 ≤ response.status && response.status < 300
        && !response.setsCookie (Flash.cookieName cfg) then
      Flash.clear cfg response
    else response
  | _, _ => response

/-- Check `policy` (body limit, authentication, CSRF) before running a route; returns `.error resp`
when refused, or `.ok auth` when allowed. -/
def checkPolicy {U : Type} (scheme : AuthScheme U) (policy : RoutePolicy) (ctx : Ctx U) :
    Except Response (Option (AuthenticatedAs U)) :=
  match policy.maxBodyBytes with
  | some limit =>
    if limit < ctx.request.body.size then .error (Response.text "request body too large\n" 413)
    else checkAuth
  | none => checkAuth
where
  checkAuth : Except Response (Option (AuthenticatedAs U)) :=
    match policy.auth, ctx.auth with
    | .required, none => .error (scheme.onUnauthenticated ctx.request)
    | _, auth =>
      if policy.csrf && ctx.request.method.isMutating && !scheme.checkCsrf ctx then
        .error (scheme.onForbidden ctx.request)
      else .ok auth

/-- Enforce `policy` (body size, authentication, CSRF) before invoking `run`. -/
def guard {U Q A : Type} (scheme : AuthScheme U) (policy : RoutePolicy) (ctx : Ctx U)
    (run : Option (AuthenticatedAs U) → Action Q A) : Action Q A :=
  match checkPolicy scheme policy ctx with
  | .error resp => .respond resp
  | .ok auth => (run auth).mapResponse (finalizeResponse scheme policy ctx)

/-- One route in a `Router`: a pure matcher, its enforced policy, and its handler. -/
structure Endpoint (U Q A : Type) where
  policy : RoutePolicy := {}
  /-- Skip `AuthScheme.context` and `finalizeResponse` (used by `Endpoint.static`). -/
  bypassContext : Bool := false
  /-- Whether this endpoint may return `.liveQuery`, allowing the runtime to skip live dispatch on
  non-live routes without re-evaluating `router.decide`. -/
  isLive : Bool := false
  /-- If `segs` matches this endpoint's path regardless of HTTP method, return its method (used
  for `405 Method Not Allowed` + `Allow`). -/
  allowedMethod? : List String → Option Method := fun _ => none
  /-- Match `request` and return a handler receiving the verified `Ctx` and (when authenticated)
  the `AuthenticatedAs U` capability. -/
  match? : Request → Option (Ctx U → Option (AuthenticatedAs U) → Action Q A)

namespace Endpoint

/-- Pure route (no DB call): static pages, redirects, health checks. -/
def pure {α U Q A : Type} (route : Route α) (handle : α → Ctx U → Response)
    (policy : RoutePolicy := {}) : Endpoint U Q A where
  policy
  allowedMethod? segs := if (route.matchPath? segs).isSome then some route.method else none
  match? req := (route.match? req).map fun a ctx _ => .respond (handle a ctx)

/-- Authenticated pure route: `handle` receives `AuthenticatedAs U`. -/
def pureAuth {α U Q A : Type} (route : Route α)
    (handle : α → Ctx U → AuthenticatedAs U → Response)
    (policy : RoutePolicy := {}) : Endpoint U Q A where
  policy := { policy with auth := .required }
  allowedMethod? segs := if (route.matchPath? segs).isSome then some route.method else none
  match? req := (route.match? req).map fun a ctx auth =>
    match auth with
    | some me => .respond (handle a ctx me)
    | none => .respond (Response.text "unauthorized\n" 401)

/-- Read-only query route (`Db.Query`), with default `503`/`504` store error handling. -/
def query {α U Q A : Type} (route : Route α)
    (handle : α → Ctx U → Except Response (Q × (A → Response)))
    (policy : RoutePolicy := {}) : Endpoint U Q A where
  policy
  allowedMethod? segs := if (route.matchPath? segs).isSome then some route.method else none
  match? req := (route.match? req).map fun a ctx _ =>
    match handle a ctx with
    | .error resp => .respond resp
    | .ok (q, render) => .query q (defaultStoreError render)

/-- Read-only query route with full control over `Db.Result A`. -/
def queryRaw {α U Q A : Type} (route : Route α)
    (handle : α → Ctx U → Except Response (Q × (Db.Result A → Response)))
    (policy : RoutePolicy := {}) : Endpoint U Q A where
  policy
  allowedMethod? segs := if (route.matchPath? segs).isSome then some route.method else none
  match? req := (route.match? req).map fun a ctx _ =>
    match handle a ctx with
    | .error resp => .respond resp
    | .ok (q, render) => .query q render

/-- Authenticated read-only query route. -/
def queryAuth {α U Q A : Type} (route : Route α)
    (handle : α → Ctx U → AuthenticatedAs U → Except Response (Q × (A → Response)))
    (policy : RoutePolicy := {}) : Endpoint U Q A where
  policy := { policy with auth := .required }
  allowedMethod? segs := if (route.matchPath? segs).isSome then some route.method else none
  match? req := (route.match? req).map fun a ctx auth =>
    match auth with
    | none => .respond (Response.text "unauthorized\n" 401)
    | some me =>
      match handle a ctx me with
      | .error resp => .respond resp
      | .ok (q, render) => .query q (defaultStoreError render)

/-- Live-updating read-only query route (`Db.Live`). `render` receives the committed answer and
`some (token, version)` when served live (or `none` in pure loopback), allowing full-SSR initial
hydration as well as live fragment refreshes. Pass `watchRoute` on full-SSR pages whose
`data-lanes-live` attribute refreshes a different fragment URL. -/
def liveQuery {α U Q A : Type} (route : Route α)
    (handle : α → Ctx U → Except Response (Q × (A → Option (String × String) → Response)))
    (policy : RoutePolicy := {}) (watchRoute : Option (α → String) := none) : Endpoint U Q A where
  policy
  isLive := true
  allowedMethod? segs := if (route.matchPath? segs).isSome then some route.method else none
  match? req := (route.match? req).map fun a ctx _ =>
    match handle a ctx with
    | .error resp => .respond resp
    | .ok (q, render) =>
      .liveQuery q (fun res live => defaultStoreError (fun v => render v live) res)
        (watchRoute.map (· a))

/-- Authenticated live-updating read-only query route. -/
def liveQueryAuth {α U Q A : Type} (route : Route α)
    (handle : α → Ctx U → AuthenticatedAs U →
      Except Response (Q × (A → Option (String × String) → Response)))
    (policy : RoutePolicy := {}) (watchRoute : Option (α → String) := none) : Endpoint U Q A where
  policy := { policy with auth := .required }
  isLive := true
  allowedMethod? segs := if (route.matchPath? segs).isSome then some route.method else none
  match? req := (route.match? req).map fun a ctx auth =>
    match auth with
    | none => .respond (Response.text "unauthorized\n" 401)
    | some me =>
      match handle a ctx me with
      | .error resp => .respond resp
      | .ok (q, render) =>
        .liveQuery q (fun res live => defaultStoreError (fun v => render v live) res)
          (watchRoute.map (· a))

/-- Read-write transaction route (`Db.Txn`), with default `503`/`504` store error handling. -/
def txn {α U Q A : Type} (route : Route α)
    (handle : α → Ctx U → Except Response (Q × (A → Response)))
    (policy : RoutePolicy := {}) : Endpoint U Q A where
  policy
  allowedMethod? segs := if (route.matchPath? segs).isSome then some route.method else none
  match? req := (route.match? req).map fun a ctx _ =>
    match handle a ctx with
    | .error resp => .respond resp
    | .ok (q, render) => .txn q (defaultStoreError render)

/-- Read-write transaction route with full control over `Db.Result A`. -/
def txnRaw {α U Q A : Type} (route : Route α)
    (handle : α → Ctx U → Except Response (Q × (Db.Result A → Response)))
    (policy : RoutePolicy := {}) : Endpoint U Q A where
  policy
  allowedMethod? segs := if (route.matchPath? segs).isSome then some route.method else none
  match? req := (route.match? req).map fun a ctx _ =>
    match handle a ctx with
    | .error resp => .respond resp
    | .ok (q, render) => .txn q render

/-- Authenticated read-write transaction route. -/
def txnAuth {α U Q A : Type} (route : Route α)
    (handle : α → Ctx U → AuthenticatedAs U → Except Response (Q × (A → Response)))
    (policy : RoutePolicy := {}) : Endpoint U Q A where
  policy := { policy with auth := .required }
  allowedMethod? segs := if (route.matchPath? segs).isSome then some route.method else none
  match? req := (route.match? req).map fun a ctx auth =>
    match auth with
    | none => .respond (Response.text "unauthorized\n" 401)
    | some me =>
      match handle a ctx me with
      | .error resp => .respond resp
      | .ok (q, render) => .txn q (defaultStoreError render)

/-- Authenticated read-write transaction route with full control over `Db.Result A`. -/
def txnAuthRaw {α U Q A : Type} (route : Route α)
    (handle : α → Ctx U → AuthenticatedAs U → Except Response (Q × (Db.Result A → Response)))
    (policy : RoutePolicy := {}) : Endpoint U Q A where
  policy := { policy with auth := .required }
  allowedMethod? segs := if (route.matchPath? segs).isSome then some route.method else none
  match? req := (route.match? req).map fun a ctx auth =>
    match auth with
    | none => .respond (Response.text "unauthorized\n" 401)
    | some me =>
      match handle a ctx me with
      | .error resp => .respond resp
      | .ok (q, render) => .txn q render

/-- Static assets route (`GET` only, with SHA-256 ETag, `304`, `Cache-Control`, `nosniff`). -/
def static {U Q A : Type} (assets : List Static.Asset) : Endpoint U Q A where
  policy := { auth := .any, csrf := false, securityHeaders := false, flash := false }
  bypassContext := true
  match? req := (Static.serve assets req).map fun resp _ _ => .respond resp

/-- Strip fixed leading path segments `segs`, returning the remaining path if `segs` is a prefix. -/
def stripPrefix : List String → List String → Option (List String)
  | [], path => some path
  | s :: segs, p :: rest => if s == p then stripPrefix segs rest else none
  | _ :: _, [] => none

/-- Require `segs` at the start of `request.path` before matching `ep` against the remaining
segments. Preserves `policy`, `bypassContext`, `isLive`, `allowedMethod?`, and the full `Ctx`
passed to `ep`. -/
def prefixPath {U Q A : Type} (segs : List String) (ep : Endpoint U Q A) : Endpoint U Q A where
  policy := ep.policy
  bypassContext := ep.bypassContext
  isLive := ep.isLive
  allowedMethod? path := (stripPrefix segs path).bind ep.allowedMethod?
  match? req := (stripPrefix segs req.path).bind fun rest => ep.match? { req with path := rest }

/-- Require one fixed leading path segment `seg` before matching `ep`. -/
def pre {U Q A : Type} (seg : String) (ep : Endpoint U Q A) : Endpoint U Q A :=
  ep.prefixPath [seg]

/-- Lift an endpoint across store types `(Q₁, A₁) → (Q₂, A₂)`, preserving `policy`,
`bypassContext`, `isLive`, and `allowedMethod?`. -/
def map {U Q₁ A₁ Q₂ A₂ : Type} (toQ : Q₁ → Q₂) (fromA : A₂ → Option A₁)
    (ep : Endpoint U Q₁ A₁) : Endpoint U Q₂ A₂ where
  policy := ep.policy
  bypassContext := ep.bypassContext
  isLive := ep.isLive
  allowedMethod? := ep.allowedMethod?
  match? req := (ep.match? req).map fun fn ctx auth => (fn ctx auth).map toQ fromA

/-- Embed an endpoint into the left branch of a composed store (`Handler.sum` / `Program.combine`). -/
def mapLeft {U Q₁ A₁ Q₂ A₂ : Type} (ep : Endpoint U Q₁ A₁) : Endpoint U (Q₁ ⊕ Q₂) (A₁ ⊕ A₂) :=
  ep.map Sum.inl fun | .inl a => some a | .inr _ => none

/-- Embed an endpoint into the right branch of a composed store (`Handler.sum` / `Program.combine`). -/
def mapRight {U Q₁ A₁ Q₂ A₂ : Type} (ep : Endpoint U Q₂ A₂) : Endpoint U (Q₁ ⊕ Q₂) (A₁ ⊕ A₂) :=
  ep.map Sum.inr fun | .inr a => some a | .inl _ => none

end Endpoint

/-- Pure per-router or per-sub-router rate-limit policy wired to `Lanes.RateLimit.Table`. -/
structure RateLimitPolicy where
  config : RateLimit.Table.Config
  /-- Key extractor over resolved `ClientInfo` and `Request`. Returning `none` exempts the request. -/
  keyOf : ClientInfo → Request → Option String := fun client _ => client.clientIp.map Ip.print
  /-- Token cost per request. -/
  cost : Nat := 1
  /-- Response when the bucket refuses the request (`429 Too Many Requests`). -/
  onLimited : Request → Response := fun req =>
    formatError req 429 "too many requests" [("retry-after", "1")]

/-- Evaluate `rl` against `tab` at `req.arrived_ms`, resolving client IP via `proxy`. Returns
`some resp` (`429`) when refused and `none` when allowed, along with the updated table. -/
def RateLimitPolicy.check (rl : RateLimitPolicy) (proxy : TrustedProxyConfig)
    (tab : RateLimit.Table String) (req : Request) : Option Response × RateLimit.Table String :=
  let client := req.resolveClient proxy
  match rl.keyOf client req with
  | none => (none, tab)
  | some key =>
    let (ok, tab') := RateLimit.Table.allow rl.config tab key req.arrived_ms rl.cost
    if ok then (none, tab') else (some (rl.onLimited req), tab')

/-- Default `405 Method Not Allowed` response with `Allow` header and `Accept` negotiation. -/
def defaultMethodNotAllowed (allowed : List Method) (req : Request) : Response :=
  let allow := ", ".intercalate (allowed.map Method.wireName)
  formatError req 405 "method not allowed" [("allow", allow)]

/-- Deduplicate a list of methods preserving first-seen order. -/
def dedupMethods (ms : List Method) : List Method :=
  ms.foldl (init := []) fun acc m => if acc.contains m then acc else acc ++ [m]

/-- A complete typed web router over authentication user `U` and store calls `Q → A`. -/
structure Router (U Q A : Type) where
  auth : AuthScheme U := {}
  endpoints : List (Endpoint U Q A)
  notFound : Request → Response := fun req => formatError req 404 "not found"
  /-- Response when the path matches at least one endpoint with another HTTP method (`405`). -/
  onMethodNotAllowed : List Method → Request → Response := defaultMethodNotAllowed
  /-- Optional CORS policy applied to preflight requests and all responses. -/
  cors : Option Cors.Config := none
  /-- Trusted reverse-proxy CIDRs used when resolving client IPs (e.g. for rate limiting). -/
  proxy : TrustedProxyConfig := {}
  /-- Optional rate-limit policy wired to `RateLimit.Table`. -/
  rateLimit : Option RateLimitPolicy := none

namespace Router

/-- Append additional endpoints (matched after existing ones). -/
def addEndpoints {U Q A : Type} (router : Router U Q A) (eps : List (Endpoint U Q A)) :
    Router U Q A :=
  { router with endpoints := router.endpoints ++ eps }

/-- Mount endpoints under fixed leading path segments `segs` (matched after existing ones). -/
def mount {U Q A : Type} (router : Router U Q A) (segs : List String)
    (eps : List (Endpoint U Q A)) : Router U Q A :=
  router.addEndpoints (eps.map (Endpoint.prefixPath segs))

/-- Check `router.rateLimit` (if configured) against `tab`, returning `some 429` when refused. -/
def checkRateLimit {U Q A : Type} (router : Router U Q A) (tab : RateLimit.Table String)
    (req : Request) : Option Response × RateLimit.Table String :=
  match router.rateLimit with
  | none => (none, tab)
  | some rl => rl.check router.proxy tab req

/-- Deduplicated HTTP methods allowed on `segs` across `router.endpoints`. -/
def allowedMethods {U Q A : Type} (router : Router U Q A) (segs : List String) : List Method :=
  dedupMethods (router.endpoints.filterMap (·.allowedMethod? segs))

/-- Response for a request whose method+path matched no endpoint: `405` with `Allow` if another
method matches the path, otherwise `router.notFound`. -/
def unmatchedResponse {U Q A : Type} (router : Router U Q A) (request : Request) : Response :=
  let allowed := router.allowedMethods request.path
  if allowed.isEmpty then router.notFound request
  else router.onMethodNotAllowed allowed request

/-- First endpoint matching `request`, if any. A `HEAD` request matches an explicit `HEAD` route
first, falling back to a `GET` route so `GET` endpoints answer `HEAD` with identical headers. -/
def findEndpoint {U Q A : Type} (router : Router U Q A) (request : Request) :
    Option (Endpoint U Q A × (Ctx U → Option (AuthenticatedAs U) → Action Q A)) :=
  match router.endpoints.findSome? fun ep => (ep.match? request).map (ep, ·) with
  | some hit => some hit
  | none =>
    if request.method == .head then
      let asGet := { request with method := .get }
      router.endpoints.findSome? fun ep => (ep.match? asGet).map (ep, ·)
    else none

/-- Decide the `Action` for `request`, enforcing CORS preflight, `405 Method Not Allowed`, and
the matched route's `RoutePolicy`. -/
def decide {U Q A : Type} (router : Router U Q A) (request : Request) : Action Q A :=
  match router.cors.bind (·.preflight? request) with
  | some resp => .respond resp
  | none =>
    let action := match router.findEndpoint request with
      | none => .respond (router.unmatchedResponse request)
      | some (ep, run) =>
        if ep.bypassContext && ep.policy.auth == .any && !ep.policy.csrf && ep.policy.maxBodyBytes.isNone then
          run { request, arrived_ms := request.arrived_ms, auth := none } none
        else
          let ctx := router.auth.context request
          guard router.auth ep.policy ctx (run ctx)
    match router.cors with
    | none => action
    | some cfg => action.mapResponse (cfg.apply request)

end Router

/-! ## Pure in-memory loopback for testing a `Router` without sockets -/

/-- Pure loopback test harness for a `Router` backed by an in-memory `Db.Handler`.
When constructed with `RouterLoopback.program`, enforces `p.queries` on `.query` actions and
`p.live` + `p.queries` + `p.liveTables` on `.liveQuery` actions, as well as `router.rateLimit`. -/
structure RouterLoopback (U Q A : Type) where
  router : Router U Q A
  handler : Db.Handler Q A
  db : Db.Db
  ordered : Q → Bool := fun _ => false
  nextId : ReqId := 0
  now_ms : Nat := 0
  /-- When set (via `RouterLoopback.program`), runs `.query` strictly through `Program.queries`. -/
  runDeclaredQuery : Option (Q → Db.Db → Except String A) := none
  /-- When set (via `RouterLoopback.program`), enforces `Program.live`, `Program.queries`, and
  `Program.liveTables` on `.liveQuery`. -/
  runDeclaredLive : Option (Q → Db.Db → Except String (A × List Db.Span)) := none
  /-- Per-key token-bucket state for `router.rateLimit`. -/
  rateLimitTable : RateLimit.Table String := {}

namespace RouterLoopback

variable {U Q A : Type}

def start (router : Router U Q A) (handler : Db.Handler Q A) (db : Db.Db)
    (now_ms : Nat := 0) (ordered : Q → Bool := fun _ => false) : RouterLoopback U Q A :=
  { router, handler, db, ordered, now_ms }

def spanTable : Db.Span → String
  | .key t _ => t
  | .range t _ => t
  | .wholeTable t => t

/-- Start a loopback directly from a `Db.Program`, wiring its handler, empty schema, `ordered`,
and strict enforcement of `p.queries`, `p.live`, and `p.liveTables`. -/
def program (router : Router U Q A) (p : Db.Program Q A) (now_ms : Nat := 0) :
    RouterLoopback U Q A :=
  { router
    handler := p.handler
    db := Db.empty p.schema
    ordered := p.ordered
    now_ms
    runDeclaredQuery := some fun q db =>
      match p.queries q with
      | some rq => rq.val.run db
      | none => .error "query not declared read-only in Program.queries"
    runDeclaredLive := some fun q db =>
      if !p.live q then
        .error "liveQuery not declared in Program.live"
      else
        match p.queries q with
        | none => .error "liveQuery not declared in Program.queries"
        | some rq =>
          let spans := rq.val.reads db
          match spans.find? fun s => !p.liveTables.contains (spanTable s) with
          | some bad => .error s!"liveQuery reads table `{spanTable bad}` not in Program.liveTables"
          | none => (rq.val.run db).map (·, spans) }

/-- Advance the loopback's deterministic clock to `now_ms`. -/
def atTime (lb : RouterLoopback U Q A) (now_ms : Nat) : RouterLoopback U Q A :=
  { lb with now_ms := max lb.now_ms now_ms }

def callCtx (lb : RouterLoopback U Q A) (q : Q) (now_ms : Nat) :
    Handler.Ctx lb.handler.ids :=
  let call : Call Q := { id := lb.nextId, request := q }
  let c := Db.ownCtx lb.handler call { now_ms }
  { c with order := if lb.ordered q then lb.nextId + 1 else 0 }

/-- Run one `Request` purely through `rateLimit`, single-pass `parseMultipart`, `router.decide`,
and (when needed) `Program.queries` / `Program.live` / `handler.call`. -/
def send (lb : RouterLoopback U Q A) (request : Request) : RouterLoopback U Q A × Response :=
  let baseReq : Request := { request with
    headers := request.headers.map fun (k, v) => (k.toLower, v)
    arrived_ms := if request.arrived_ms == 0 then lb.now_ms else request.arrived_ms }
  let req := baseReq.parseMultipart
  let (limited?, rlTab) := lb.router.checkRateLimit lb.rateLimitTable req
  let lb := { lb with rateLimitTable := rlTab }
  match limited? with
  | some resp => (lb, Cors.applyOpt lb.router.cors req resp)
  | none =>
    match lb.router.decide req with
    | .respond resp => (lb, resp)
    | .query q render =>
      match lb.runDeclaredQuery with
      | some runQ =>
        let res : Db.Result A := match runQ q lb.db with
          | .ok a => .committed a
          | .error e => .failed (.aborted e)
        ({ lb with nextId := lb.nextId + 1 }, render res)
      | none =>
        let (res, db) := lb.handler.call (lb.callCtx q req.arrived_ms) q lb.db
        ({ lb with db, nextId := lb.nextId + 1 }, render res)
    | .liveQuery q render _ =>
      match lb.runDeclaredLive with
      | some runL =>
        match runL q lb.db with
        | .ok (a, _) =>
          let tok := (s!"live-{lb.nextId}", toString lb.nextId)
          ({ lb with nextId := lb.nextId + 1 }, render (.committed a) (some tok))
        | .error e =>
          ({ lb with nextId := lb.nextId + 1 }, render (.failed (.aborted e)) none)
      | none =>
        let (res, db) := lb.handler.call (lb.callCtx q req.arrived_ms) q lb.db
        ({ lb with db, nextId := lb.nextId + 1 }, render res none)
    | .txn q render =>
      let (res, db) := lb.handler.call (lb.callCtx q req.arrived_ms) q lb.db
      ({ lb with db, nextId := lb.nextId + 1 }, render res)

/-- Send a `GET` request to a typed route. -/
def get {α : Type} (lb : RouterLoopback U Q A) (route : Route α) (a : α)
    (headers : List (String × String) := []) (query : List (String × String) := []) :
    RouterLoopback U Q A × Response :=
  lb.send { method := route.method, path := route.path.print a, query, headers }

/-- Send a URL-encoded form `POST` (or other method) to a typed route. -/
def postForm {α : Type} (lb : RouterLoopback U Q A) (route : Route α) (a : α)
    (fields : List (String × String)) (headers : List (String × String) := []) :
    RouterLoopback U Q A × Response :=
  lb.send {
    method := route.method
    path := route.path.print a
    headers := ("content-type", "application/x-www-form-urlencoded") :: headers
    body := (encodeForm fields).toUTF8 }

def postParts {α : Type} (lb : RouterLoopback U Q A) (route : Route α) (a : α)
    (parts : List Multipart.Part) (headers : List (String × String) := [])
    (boundary : String := "lanes-loopback") :
    RouterLoopback U Q A × Response :=
  lb.send {
    method := route.method
    path := route.path.print a
    headers := ("content-type", s!"multipart/form-data; boundary=\"{boundary}\"") :: headers
    body := Multipart.write boundary parts }

end RouterLoopback

end Lanes.Http
