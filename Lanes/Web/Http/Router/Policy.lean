/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router.Effect

/-! Route policy: authentication capabilities, `AnonCsrf`, `RoutePolicy`, `RateLimitPolicy`, `Ctx`, `AuthScheme`, and `guard` with its theorems. -/

@[expose] public section

namespace Lanes.Http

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

end Lanes.Http

namespace Lanes.Http.Effect

open Lanes.Http Lanes.Db

universe u v

/-! ## Request context, DB-backed `AuthScheme`, finalizer, and AuthZ narrowing -/

/-- Typed metadata attached to a request before a route runs inside `Router`. -/
structure Ctx (U : Type) (Env : Type := Unit) where
  request : Request
  client : ClientInfo
  arrived_ms : Nat
  auth : Option (AuthenticatedAs U)
  flash : Option String := none
  routerOrigin : Option String := none
  env : Env

namespace Ctx

def arrived_s {U Env : Type} (c : Ctx U Env) : Nat := c.arrived_ms / 1000
def now_s {U Env : Type} (c : Ctx U Env) : Int64 := Int64.ofNat (c.arrived_ms / 1000)
def user? {U Env : Type} (c : Ctx U Env) : Option U := c.auth.map (·.user)
def csrf? {U Env : Type} (c : Ctx U Env) : Option String := c.auth.map (·.csrfToken)
def isHtmx {U Env : Type} (c : Ctx U Env) : Bool := c.request.isHtmx

/-- Validated `X-Request-Id` carried by the incoming request, if present and well formed. -/
def requestId? {U Env : Type} (c : Ctx U Env) (max : Nat := 64) : Option String :=
  (c.request.header? "x-request-id").bind (Ops.RequestId.accept? max)

/-- Validated W3C `traceparent` carried by the incoming request, if present and well formed. -/
def traceparent? {U Env : Type} (c : Ctx U Env) : Option String :=
  (c.request.header? "traceparent").bind Ops.TraceParent.accept?

end Ctx

/-- Narrow an `AuthenticatedAs U` capability into `AuthenticatedAs Role` via `narrow : U → Option Role`. -/
def _root_.Lanes.Http.AuthenticatedAs.narrow {U Role : Type} (a : AuthenticatedAs U) (f : U → Option Role) :
    Option (AuthenticatedAs Role) :=
  (f a.user).map fun role => { a with user := role }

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
structure AuthScheme (Q : Type → Type u) (U : Type) : Type u where
  verify : (now_s : Nat) → Request → Option (U × String × Bool) := fun _ _ => none
  /-- Optional DB query run after pure `verify` to reject revoked sessions or refresh user roles. -/
  checkDb : Option (U → String → Q (Option U)) := none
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

def checkCsrf {Q : Type → Type u} {U : Type} (scheme : AuthScheme Q U)
    (req : Request) (auth : Option (AuthenticatedAs U)) : Bool :=
  match scheme.customCheckCsrf with
  | some f => f req auth
  | none => defaultCheckCsrf scheme.keys scheme.origin scheme.anonCsrf scheme.csrfField scheme.csrfHeader req auth

@[simp] theorem checkCsrf_default {Q : Type → Type u} {U : Type}
    {verify : Nat → Request → Option (U × String × Bool)}
    {checkDb : Option (U → String → Q (Option U))}
    {keys : Option Auth.Keys} {origin : Option String} {flash : Option Flash.Config}
    {anonCsrf : Option AnonCsrf.Config} {csrfField csrfHeader : String}
    {onUnauthenticated onForbidden : Request → Response}
    (req : Request) (auth : Option (AuthenticatedAs U)) :
    ({ verify, checkDb, keys, origin, flash, anonCsrf, csrfField, csrfHeader,
       customCheckCsrf := none, onUnauthenticated, onForbidden : AuthScheme Q U }).checkCsrf req auth =
      defaultCheckCsrf keys origin anonCsrf csrfField csrfHeader req auth := rfl

def authenticate {Q : Type → Type u} {U : Type} (scheme : AuthScheme Q U) (req : Request) :
    Option (AuthenticatedAs U) :=
  (scheme.verify (req.arrived_ms / 1000) req).map fun (user, sessionKey, viaCookie) =>
    let csrfToken := match scheme.keys with
      | some keys => Auth.formToken keys sessionKey
      | none => ""
    ⟨user, sessionKey, csrfToken, viaCookie⟩

def context {Q : Type → Type u} {U Env : Type} (scheme : AuthScheme Q U)
    (proxy : TrustedProxyConfig) (req : Request) (env : Env) : Ctx U Env :=
  let now_s := req.arrived_ms / 1000
  let auth := scheme.authenticate req
  let flash := match scheme.keys, scheme.flash with
    | some keys, some cfg => Flash.read keys cfg now_s req
    | _, _ => none
  { request := req
    client := req.resolveClient proxy
    arrived_ms := req.arrived_ms
    auth
    flash
    routerOrigin := scheme.origin
    env }

end AuthScheme

/-- Shared pure response finalizer applied identically in `Loopback` and production: attaches
default HTML security headers (`noSniff`, `sameOriginReferrer`, `noFraming`) and clears consumed
flash cookies on 2xx HTML responses. -/
def finalizeResponse {Q : Type → Type u} {U Env : Type} (scheme : AuthScheme Q U)
    (policy : RoutePolicy) (ctx : Ctx U Env) (response : Response) : Response :=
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

/-- Enforce `maxBodyBytes`, pure `AuthScheme.verify`, CSRF, optional DB-backed `touchDb`/`checkDb`
session verification (read-only query or sliding-session transaction), and composable AuthZ
predicate `authz : U → Bool` before invoking `run` (whose response is finalized via
`finalizeResponse`). -/
def guard {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env : Type}
    (scheme : AuthScheme Q U) (policy : RoutePolicy) (authz : U → Bool)
    (formatErr : Request → Nat → String → Response) (ctx : Ctx U Env)
    (run : Option (AuthenticatedAs U) → RouteProgram Q Cmd Ext E (RouteResult Q Cmd Ext E))
    (touchDb : Option (U → String → Cmd (Option U)) := none) :
    RouteProgram Q Cmd Ext E (RouteResult Q Cmd Ext E) :=
  match policy.maxBodyBytes with
  | some limit =>
    if limit < ctx.request.body.size then
      .done (.response (formatErr ctx.request 413 "request body too large"))
    else checkAuth
  | none => checkAuth
where
  finalize (e : RouteProgram Q Cmd Ext E (RouteResult Q Cmd Ext E)) :
      RouteProgram Q Cmd Ext E (RouteResult Q Cmd Ext E) :=
    e.mapResponse (finalizeResponse scheme policy ctx)
  afterDbCheck (a : AuthenticatedAs U) : Db.Outcome E (Option U) →
      RouteProgram Q Cmd Ext E (RouteResult Q Cmd Ext E)
    | .ok (some verifiedUser) =>
      if authz verifiedUser then finalize (run (some { a with user := verifiedUser }))
      else .done (.response (scheme.onForbidden ctx.request))
    | .ok none | .aborted _ =>
      match policy.auth with
      | .required => .done (.response (scheme.onUnauthenticated ctx.request))
      | .any => finalize (run none)
    | .failed _ => .done (.response (formatErr ctx.request 503 "temporary error, please try again"))
    | .unknown _ => .done (.response (formatErr ctx.request 504 "request outcome unknown"))
  checkAuth : RouteProgram Q Cmd Ext E (RouteResult Q Cmd Ext E) :=
    match policy.auth, ctx.auth with
    | .required, none => .done (.response (scheme.onUnauthenticated ctx.request))
    | _, auth =>
      if policy.csrf && ctx.request.method.isMutating && !scheme.checkCsrf ctx.request auth then
        .done (.response (scheme.onForbidden ctx.request))
      else
        match touchDb, scheme.checkDb, auth with
        | some t, _, some a => .txn (t a.user a.sessionKey) (afterDbCheck a)
        | none, some q, some a => .query (q a.user a.sessionKey) (afterDbCheck a)
        | none, none, some a =>
          if authz a.user then finalize (run (some a))
          else .done (.response (scheme.onForbidden ctx.request))
        | _, _, none => finalize (run none)

/-! ### Guard lemmas needed for `SubRouter.mount` -/

/-- When `policy.maxBodyBytes = some limit` is exceeded, `guard` immediately returns `413`
without invoking DB, crypto, HTTP, WebSockets, or extension effects. -/
theorem guard_maxBody {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env : Type}
    (scheme : AuthScheme Q U) (policy : RoutePolicy) (authz : U → Bool)
    (formatErr : Request → Nat → String → Response) (ctx : Ctx U Env)
    (run : Option (AuthenticatedAs U) → RouteProgram Q Cmd Ext E (RouteResult Q Cmd Ext E))
    (touchDb : Option (U → String → Cmd (Option U)) := none)
    {limit : Nat} (hlim : policy.maxBodyBytes = some limit) (hbig : limit < ctx.request.body.size) :
    guard scheme policy authz formatErr ctx run touchDb =
      .done (.response (formatErr ctx.request 413 "request body too large")) := by
  simp [guard, hlim, hbig]

/-- When `policy.auth = .required` and `ctx.auth = none` (within body limit), `guard` immediately
returns `scheme.onUnauthenticated` without touching DB, crypto, HTTP, WebSockets, or extensions. -/
theorem guard_auth {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env : Type}
    (scheme : AuthScheme Q U) (policy : RoutePolicy) (authz : U → Bool)
    (formatErr : Request → Nat → String → Response) (ctx : Ctx U Env)
    (run : Option (AuthenticatedAs U) → RouteProgram Q Cmd Ext E (RouteResult Q Cmd Ext E))
    (touchDb : Option (U → String → Cmd (Option U)) := none)
    (hauth : policy.auth = .required) (hnone : ctx.auth = none)
    (hbody : ∀ limit, policy.maxBodyBytes = some limit → ctx.request.body.size ≤ limit) :
    guard scheme policy authz formatErr ctx run touchDb = .done (.response (scheme.onUnauthenticated ctx.request)) := by
  unfold guard
  cases hm : policy.maxBodyBytes with
  | none => simp [guard.checkAuth, hauth, hnone]
  | some limit =>
    have hnot : ¬ (limit < ctx.request.body.size) := Nat.not_lt.mpr (hbody limit hm)
    simp [hnot, guard.checkAuth, hauth, hnone]

/-- When `policy.csrf = true` on a mutating request and `checkCsrf` fails (within body limit and
after auth check), `guard` immediately returns `scheme.onForbidden`. -/
theorem guard_csrf {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env : Type}
    (scheme : AuthScheme Q U) (policy : RoutePolicy) (authz : U → Bool)
    (formatErr : Request → Nat → String → Response) (ctx : Ctx U Env)
    (run : Option (AuthenticatedAs U) → RouteProgram Q Cmd Ext E (RouteResult Q Cmd Ext E))
    (touchDb : Option (U → String → Cmd (Option U)) := none)
    (hcsrf : policy.csrf = true) (hmut : ctx.request.method.isMutating = true)
    (hfail : scheme.checkCsrf ctx.request ctx.auth = false)
    (hbody : ∀ limit, policy.maxBodyBytes = some limit → ctx.request.body.size ≤ limit)
    (hauth : policy.auth = .required → ctx.auth.isSome = true) :
    guard scheme policy authz formatErr ctx run touchDb = .done (.response (scheme.onForbidden ctx.request)) := by
  have hc : guard.checkAuth scheme policy authz formatErr ctx run touchDb = .done (.response (scheme.onForbidden ctx.request)) := by
    unfold guard.checkAuth
    cases hp : policy.auth with
    | any => simp [hcsrf, hmut, hfail]
    | required =>
      have hs := hauth hp
      cases ha : ctx.auth with
      | none => simp [ha] at hs
      | some a => simp [ha] at hfail ⊢; simp [hcsrf, hmut, hfail]
  unfold guard
  cases hm : policy.maxBodyBytes with
  | none => exact hc
  | some limit =>
    have hnot : ¬ (limit < ctx.request.body.size) := Nat.not_lt.mpr (hbody limit hm)
    simp [hnot, hc]

/-- When `authz` rejects the authenticated user (with pure `checkDb = none` and `touchDb = none`,
passing body and CSRF checks), `guard` immediately returns `scheme.onForbidden` without invoking
the handler. -/
theorem guard_authz {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env : Type}
    (scheme : AuthScheme Q U) (policy : RoutePolicy) (authz : U → Bool)
    (formatErr : Request → Nat → String → Response) (ctx : Ctx U Env)
    (run : Option (AuthenticatedAs U) → RouteProgram Q Cmd Ext E (RouteResult Q Cmd Ext E))
    (touchDb : Option (U → String → Cmd (Option U)) := none)
    {a : AuthenticatedAs U} (htouch : touchDb = none) (hdb : scheme.checkDb = none) (ha : ctx.auth = some a)
    (hdeny : authz a.user = false)
    (hbody : ∀ limit, policy.maxBodyBytes = some limit → ctx.request.body.size ≤ limit)
    (hcsrf : policy.csrf = true → ctx.request.method.isMutating = true →
      scheme.checkCsrf ctx.request ctx.auth = true) :
    guard scheme policy authz formatErr ctx run touchDb = .done (.response (scheme.onForbidden ctx.request)) := by
  have hc : guard.checkAuth scheme policy authz formatErr ctx run touchDb = .done (.response (scheme.onForbidden ctx.request)) := by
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
    cases hp : policy.auth <;> simp [ha, hcond, htouch, hdb, hdeny]
  unfold guard
  cases hm : policy.maxBodyBytes with
  | none => exact hc
  | some limit =>
    have hnot : ¬ (limit < ctx.request.body.size) := Nat.not_lt.mpr (hbody limit hm)
    simp [hnot, hc]

end Lanes.Http.Effect
