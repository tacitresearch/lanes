/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router.Program

/-! Route policy: authentication capabilities (`AuthenticatedAs`, `Access`), `AnonCsrf`, fail-closed `RoutePolicy`, `RateLimitPolicy`, `Ctx` (carrying no auth field), `AuthScheme`, and `guard` with its theorems. -/

@[expose] public section

namespace Lanes.Http

/-- Verified authentication capability minted by `AuthScheme.authenticate` when a request's
credentials verify. Handlers receive `AuthenticatedAs` exclusively through `Access` (`Ctx` carries
no authentication capability). -/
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
(for example `Bytes.hex (← RouteProgram.randomBytes 16).val`). -/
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

/-- Whether a route requires an authenticated user. -/
inductive AuthMode where
  | any
  | required
  deriving DecidableEq, Repr

/-- Narrow an `AuthenticatedAs U` capability into `AuthenticatedAs Role` via `narrow : U → Option Role`. -/
def AuthenticatedAs.narrow {U Role : Type} (a : AuthenticatedAs U) (f : U → Option Role) :
    Option (AuthenticatedAs Role) :=
  (f a.user).map fun role => { a with user := role }

/-- Compile-time access policy for an `Endpoint`, computing the capability type `access.Cap`
delivered to the handler. Defaults to `.required` (fail-closed). -/
inductive Access (U : Type) : Type 1 where
  /-- Authenticated route (default): handler receives `AuthenticatedAs U`. -/
  | required : Access U
  /-- Role-narrowed authenticated route: `narrow u = none` answers `403`, handler receives
  `AuthenticatedAs Role`. -/
  | role {Role : Type} (narrow : U → Option Role) : Access U
  /-- Optional-auth public route (e.g. home or profile page): handler receives
  `Option (AuthenticatedAs U)`. -/
  | optional : Access U
  /-- Anonymous public route: handler receives `Unit` (`()`), so it cannot access credentials. -/
  | anon : Access U

namespace Access

@[reducible] def Cap {U : Type} : Access U → Type
  | .required => AuthenticatedAs U
  | @Access.role _ Role _ => AuthenticatedAs Role
  | .optional => Option (AuthenticatedAs U)
  | .anon => Unit

def authMode {U : Type} : Access U → AuthMode
  | .required | .role _ => .required
  | .optional | .anon => .any

def authz {U : Type} : Access U → U → Bool
  | .role narrow => fun u => (narrow u).isSome
  | .required | .optional | .anon => fun _ => true

def resolve {U : Type} (acc : Access U) (auth : Option (AuthenticatedAs U)) :
    Except (Nat × String) acc.Cap :=
  match acc, auth with
  | .required, some me => .ok me
  | .required, none => .error (401, "unauthorized")
  | .role narrow, some me =>
    match me.narrow narrow with
    | some roleMe => .ok roleMe
    | none => .error (403, "forbidden")
  | .role _, none => .error (401, "unauthorized")
  | .optional, auth => .ok auth
  | .anon, _ => .ok ()

end Access

/-- Per-route security and limit policy enforced by the router before invoking the handler.
`auth` defaults to `.required` (fail-closed) and is synchronized with the endpoint's `Access`. -/
structure RoutePolicy where
  auth : AuthMode := .required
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

/-- Policy preset for JSON/Bearer APIs and webhooks (no browser CSRF, no HTML framing headers;
`auth` defaults to `.required`). -/
def RoutePolicy.api (auth : AuthMode := .required) (maxBodyBytes : Option Nat := none) : RoutePolicy :=
  { auth, csrf := false, maxBodyBytes, securityHeaders := false, flash := false }

/-- Whether a method may mutate state and is subject to CSRF protection. -/
def Method.isMutating : Method → Bool
  | .get | .head | .options => false
  | .post | .put | .patch | .delete => true

/-- Whether `response` already emits a `Set-Cookie` header for `cookieName`. -/
def Response.setsCookie (response : Response) (cookieName : String) : Bool :=
  let pref := cookieName ++ "="
  response.headers.any fun (k, v) => k.toLower == "set-cookie" && v.startsWith pref

/-- Strip fixed leading path segments `segs`, returning the remaining path if `segs` is a prefix. -/
def Endpoint.stripPrefix : List String → List String → Option (List String)
  | [], path => some path
  | s :: segs, p :: rest => if s == p then Endpoint.stripPrefix segs rest else none
  | _ :: _, [] => none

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

/-- Divide `rl` across `cores` independent per-core tables (`1/N` refill rate via `period_ms * n`,
`1/N` burst and `maxKeys` clamped to `max 1` when non-zero) so multi-core servers keep the
configured total rate without cross-core locking. -/
def RateLimitPolicy.forCore (rl : RateLimitPolicy) (cores : Nat) : RateLimitPolicy :=
  let n := max 1 cores
  let b := rl.config.bucket
  let burst := if b.burst == 0 then 0 else max 1 (b.burst / n)
  let maxKeys := if rl.config.maxKeys == 0 then 0 else max 1 (rl.config.maxKeys / n)
  { rl with
    config := { rl.config with
      bucket := { b with burst, period_ms := b.period_ms * n }
      maxKeys } }

/-- Default `405 Method Not Allowed` response with `Allow` header and `Accept` negotiation. -/
def defaultMethodNotAllowed (allowed : List Method) (req : Request) : Response :=
  let allow := ", ".intercalate (allowed.map Method.wireName)
  formatError req 405 "method not allowed" [("allow", allow)]

/-- Deduplicate a list of methods preserving first-seen order. -/
def dedupMethods (ms : List Method) : List Method :=
  ms.foldl (init := []) fun acc m => if acc.contains m then acc else acc ++ [m]

open Lanes.Db

universe v

/-! ## Request context, DB-backed `AuthScheme`, and finalizer -/

/-- Typed metadata attached to a request before a route runs inside `Router`. Carries no `auth`
field: authentication capabilities arrive exclusively via `Access`. -/
structure Ctx (Env : Type := Unit) where
  request : Request
  client : ClientInfo
  arrived_ms : Nat
  flash : Option String := none
  routerOrigin : Option String := none
  env : Env := by exact ()

namespace Ctx

def arrived_s {Env : Type} (c : Ctx Env) : Nat := c.arrived_ms / 1000
def now_s {Env : Type} (c : Ctx Env) : Int64 := Int64.ofNat (c.arrived_ms / 1000)
def isHtmx {Env : Type} (c : Ctx Env) : Bool := c.request.isHtmx

/-- Validated `X-Request-Id` carried by the incoming request, if present and well formed. -/
def requestId? {Env : Type} (c : Ctx Env) (max : Nat := 64) : Option String :=
  (c.request.header? "x-request-id").bind (Ops.RequestId.accept? max)

/-- Validated W3C `traceparent` carried by the incoming request, if present and well formed. -/
def traceparent? {Env : Type} (c : Ctx Env) (max : Unit := ()) : Option String :=
  let _ := max
  (c.request.header? "traceparent").bind Ops.TraceParent.accept?

end Ctx

/-- Default fail-closed CSRF verification using signing `keys`, `origin`, and optional `anonCsrf`. -/
def defaultCheckCsrf {U : Type} (keys : Option Auth.Keys) (origin : Option String)
    (anonCsrf : Option AnonCsrf.Config) (csrfField csrfHeader : String)
    (req : Request) (auth : Option (AuthenticatedAs U)) : Bool :=
  let arrived_s := req.arrived_ms / 1000
  match auth with
  | some a =>
    if !a.viaCookie then true
    else
      let originOk := match origin with
        | some o => req.sameOrigin o
        | none => false
      let tokenOk := match keys with
        | some k =>
          let supplied := (req.header? csrfHeader.toLower).orElse (fun _ => req.field? csrfField)
          match supplied with
          | some tok => Auth.checkForm k a.sessionKey tok
          | none => false
        | none => false
      originOk && tokenOk
  | none =>
    let originOk := match origin with
      | some o => req.sameOrigin o
      | none => false
    let anonOk := match anonCsrf with
      | none => true
      | some cfg =>
        match keys with
        | some k =>
          let supplied := (req.header? csrfHeader.toLower).orElse (fun _ => req.field? csrfField)
          match supplied with
          | some tok => AnonCsrf.verify k cfg arrived_s req tok
          | none => false
        | none => false
    originOk && anonOk

/-- Per-sub-router authentication scheme supporting both fast pure verification and optional
DB-backed session revocation (`checkDb`). -/
structure AuthScheme (S : Type) [Tables S] (U : Type) (E : Type := String) : Type 1 where
  verify : (now_s : Nat) → Request → Option (U × String × Bool) := fun _ _ => none
  /-- Optional read-only DB query run after pure `verify` to reject revoked sessions or refresh user roles. -/
  checkDb : Option (U → String → QueryM S E (Option U)) := none
  keys : Option Auth.Keys := none
  origin : Option String := none
  flash : Option Flash.Config := none
  anonCsrf : Option AnonCsrf.Config := none
  csrfField : String := "csrf"
  csrfHeader : String := "x-csrf-token"
  /-- Optional custom CSRF predicate; when `none`, `AuthScheme.checkCsrf` runs `defaultCheckCsrf`
  using the current `keys`, `origin`, `anonCsrf`, `csrfField`, and `csrfHeader` fields. -/
  customCheckCsrf : Option (Request → Option (AuthenticatedAs U) → Bool) := none
  onUnauthenticated : Request → Response := fun req => Http.formatError req 401 "unauthorized"
  onForbidden : Request → Response := fun req => Http.formatError req 403 "forbidden"

namespace AuthScheme

def checkCsrf {S : Type} [Tables S] {U E : Type} (scheme : AuthScheme S U E)
    (req : Request) (auth : Option (AuthenticatedAs U)) : Bool :=
  match scheme.customCheckCsrf with
  | some f => f req auth
  | none => defaultCheckCsrf scheme.keys scheme.origin scheme.anonCsrf scheme.csrfField scheme.csrfHeader req auth

@[simp] theorem checkCsrf_default {S : Type} [Tables S] {U E : Type}
    {verify : Nat → Request → Option (U × String × Bool)}
    {checkDb : Option (U → String → QueryM S E (Option U))}
    {keys : Option Auth.Keys} {origin : Option String} {flash : Option Flash.Config}
    {anonCsrf : Option AnonCsrf.Config} {csrfField csrfHeader : String}
    {onUnauthenticated onForbidden : Request → Response}
    (req : Request) (auth : Option (AuthenticatedAs U)) :
    ({ verify, checkDb, keys, origin, flash, anonCsrf, csrfField, csrfHeader,
       customCheckCsrf := none, onUnauthenticated, onForbidden : AuthScheme S U E }).checkCsrf req auth =
      defaultCheckCsrf keys origin anonCsrf csrfField csrfHeader req auth := rfl

def authenticate {S : Type} [Tables S] {U E : Type} (scheme : AuthScheme S U E) (req : Request) :
    Option (AuthenticatedAs U) :=
  (scheme.verify (req.arrived_ms / 1000) req).map fun (user, sessionKey, viaCookie) =>
    let csrfToken := match scheme.keys with
      | some keys => Auth.formToken keys sessionKey
      | none => ""
    ⟨user, sessionKey, csrfToken, viaCookie⟩

def context {S : Type} [Tables S] {U E Env : Type} (scheme : AuthScheme S U E)
    (proxy : TrustedProxyConfig) (req : Request) (env : Env) : Ctx Env :=
  let now_s := req.arrived_ms / 1000
  let flash := match scheme.keys, scheme.flash with
    | some keys, some cfg => Flash.read keys cfg now_s req
    | _, _ => none
  { request := req
    client := req.resolveClient proxy
    arrived_ms := req.arrived_ms
    flash
    routerOrigin := scheme.origin
    env }

end AuthScheme

/-- Shared pure response finalizer applied identically in `Loopback` and production: attaches
default HTML security headers (`noSniff`, `sameOriginReferrer`, `noFraming`) and clears consumed
flash cookies on 2xx HTML responses. -/
def finalizeResponse {S : Type} [Tables S] {U E Env : Type} (scheme : AuthScheme S U E)
    (policy : RoutePolicy) (ctx : Ctx Env) (response : Response) : Response :=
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

/-- Enforce `maxBodyBytes`, pure `AuthScheme.verify`, CSRF, optional read-only DB-backed `checkDb`
session verification, and composable AuthZ predicate `authz : U → Bool` before invoking `run`
(whose response is finalized via `finalizeResponse`). -/
def guard {S : Type} [Tables S] {Cmd : Type → Type v} {E U Env C A : Type}
    (scheme : AuthScheme S U E) (policy : RoutePolicy) (authz : U → Bool)
    (formatErr : Request → Nat → String → Response) (ctx : Ctx Env)
    (auth : Option (AuthenticatedAs U))
    (run : Option (AuthenticatedAs U) → RouteProgram.Of S Cmd E C A (RouteResult C A)) :
    RouteProgram.Of S Cmd E C A (RouteResult C A) :=
  match policy.maxBodyBytes with
  | some limit =>
    if limit < ctx.request.body.size then
      .done (.response (formatErr ctx.request 413 "request body too large"))
    else checkAuth
  | none => checkAuth
where
  finalize (e : RouteProgram.Of S Cmd E C A (RouteResult C A)) :
      RouteProgram.Of S Cmd E C A (RouteResult C A) :=
    e.mapResponse (finalizeResponse scheme policy ctx)
  afterDbCheck (a : AuthenticatedAs U) : Db.Outcome E (Option U) →
      RouteProgram.Of S Cmd E C A (RouteResult C A)
    | .ok (some verifiedUser) =>
      if authz verifiedUser then finalize (run (some { a with user := verifiedUser }))
      else .done (.response (scheme.onForbidden ctx.request))
    | .ok none | .aborted _ =>
      match policy.auth with
      | .required => .done (.response (scheme.onUnauthenticated ctx.request))
      | .any => finalize (run none)
    | .failed _ => .done (.response (formatErr ctx.request 503 "temporary error, please try again"))
    | .unknown _ => .done (.response (formatErr ctx.request 504 "request outcome unknown"))
  checkAuth : RouteProgram.Of S Cmd E C A (RouteResult C A) :=
    match policy.auth, auth with
    | .required, none => .done (.response (scheme.onUnauthenticated ctx.request))
    | _, auth' =>
      if policy.csrf && ctx.request.method.isMutating && !scheme.checkCsrf ctx.request auth' then
        .done (.response (scheme.onForbidden ctx.request))
      else
        match scheme.checkDb, auth' with
        | some q, some a => .query (q a.user a.sessionKey) (afterDbCheck a)
        | none, some a =>
          if authz a.user then finalize (run (some a))
          else .done (.response (scheme.onForbidden ctx.request))
        | _, none => finalize (run none)

/-! ### Guard lemmas needed for `SubRouter.mount` -/

/-- When `policy.maxBodyBytes = some limit` is exceeded, `guard` immediately returns `413`
without invoking DB, crypto, HTTP, or outside calls. -/
theorem guard_maxBody {S : Type} [Tables S] {Cmd : Type → Type v} {E U Env C A : Type}
    (scheme : AuthScheme S U E) (policy : RoutePolicy) (authz : U → Bool)
    (formatErr : Request → Nat → String → Response) (ctx : Ctx Env)
    (auth : Option (AuthenticatedAs U))
    (run : Option (AuthenticatedAs U) → RouteProgram.Of S Cmd E C A (RouteResult C A))
    {limit : Nat} (hlim : policy.maxBodyBytes = some limit) (hbig : limit < ctx.request.body.size) :
    guard scheme policy authz formatErr ctx auth run =
      .done (.response (formatErr ctx.request 413 "request body too large")) := by
  simp [guard, hlim, hbig]

/-- When `policy.auth = .required` and `auth = none` (within body limit), `guard` immediately
returns `scheme.onUnauthenticated` without touching DB, crypto, HTTP, or outside calls. -/
theorem guard_auth {S : Type} [Tables S] {Cmd : Type → Type v} {E U Env C A : Type}
    (scheme : AuthScheme S U E) (policy : RoutePolicy) (authz : U → Bool)
    (formatErr : Request → Nat → String → Response) (ctx : Ctx Env)
    (auth : Option (AuthenticatedAs U))
    (run : Option (AuthenticatedAs U) → RouteProgram.Of S Cmd E C A (RouteResult C A))
    (hauth : policy.auth = .required) (hnone : auth = none)
    (hbody : ∀ limit, policy.maxBodyBytes = some limit → ctx.request.body.size ≤ limit) :
    guard scheme policy authz formatErr ctx auth run = .done (.response (scheme.onUnauthenticated ctx.request)) := by
  unfold guard
  cases hm : policy.maxBodyBytes with
  | none => simp [guard.checkAuth, hauth, hnone]
  | some limit =>
    have hnot : ¬ (limit < ctx.request.body.size) := Nat.not_lt.mpr (hbody limit hm)
    simp [hnot, guard.checkAuth, hauth, hnone]

/-- When `policy.csrf = true` on a mutating request and `checkCsrf` fails (within body limit and
after auth check), `guard` immediately returns `scheme.onForbidden`. -/
theorem guard_csrf {S : Type} [Tables S] {Cmd : Type → Type v} {E U Env C A : Type}
    (scheme : AuthScheme S U E) (policy : RoutePolicy) (authz : U → Bool)
    (formatErr : Request → Nat → String → Response) (ctx : Ctx Env)
    (auth : Option (AuthenticatedAs U))
    (run : Option (AuthenticatedAs U) → RouteProgram.Of S Cmd E C A (RouteResult C A))
    (hcsrf : policy.csrf = true) (hmut : ctx.request.method.isMutating = true)
    (hfail : scheme.checkCsrf ctx.request auth = false)
    (hbody : ∀ limit, policy.maxBodyBytes = some limit → ctx.request.body.size ≤ limit)
    (hauth : policy.auth = .required → auth.isSome = true) :
    guard scheme policy authz formatErr ctx auth run = .done (.response (scheme.onForbidden ctx.request)) := by
  have hc : guard.checkAuth scheme policy authz formatErr ctx auth run = .done (.response (scheme.onForbidden ctx.request)) := by
    unfold guard.checkAuth
    cases hp : policy.auth with
    | any => simp [hcsrf, hmut, hfail]
    | required =>
      have hs := hauth hp
      cases ha : auth with
      | none => simp [ha] at hs
      | some a => simp [ha] at hfail ⊢; simp [hcsrf, hmut, hfail]
  unfold guard
  cases hm : policy.maxBodyBytes with
  | none => exact hc
  | some limit =>
    have hnot : ¬ (limit < ctx.request.body.size) := Nat.not_lt.mpr (hbody limit hm)
    simp [hnot, hc]

/-- When `authz` rejects the authenticated user (with pure `checkDb = none`, passing body and CSRF
checks), `guard` immediately returns `scheme.onForbidden` without invoking the handler. -/
theorem guard_authz {S : Type} [Tables S] {Cmd : Type → Type v} {E U Env C A : Type}
    (scheme : AuthScheme S U E) (policy : RoutePolicy) (authz : U → Bool)
    (formatErr : Request → Nat → String → Response) (ctx : Ctx Env)
    (auth : Option (AuthenticatedAs U))
    (run : Option (AuthenticatedAs U) → RouteProgram.Of S Cmd E C A (RouteResult C A))
    {a : AuthenticatedAs U} (hdb : scheme.checkDb = none) (ha : auth = some a)
    (hdeny : authz a.user = false)
    (hbody : ∀ limit, policy.maxBodyBytes = some limit → ctx.request.body.size ≤ limit)
    (hcsrf : policy.csrf = true → ctx.request.method.isMutating = true →
      scheme.checkCsrf ctx.request auth = true) :
    guard scheme policy authz formatErr ctx auth run = .done (.response (scheme.onForbidden ctx.request)) := by
  have hc : guard.checkAuth scheme policy authz formatErr ctx auth run = .done (.response (scheme.onForbidden ctx.request)) := by
    unfold guard.checkAuth
    have hcond : (policy.csrf && ctx.request.method.isMutating && !scheme.checkCsrf ctx.request (some a)) = false := by
      cases hcp : policy.csrf with
      | false => simp
      | true =>
        cases hmp : ctx.request.method.isMutating with
        | false => simp
        | true =>
          have hok := hcsrf hcp hmp
          rw [ha] at hok
          simp [hok]
    cases hp : policy.auth <;> simp [ha, hcond, hdb, hdeny]
  unfold guard
  cases hm : policy.maxBodyBytes with
  | none => exact hc
  | some limit =>
    have hnot : ¬ (limit < ctx.request.body.size) := Nat.not_lt.mpr (hbody limit hm)
    simp [hnot, hc]

end Lanes.Http
