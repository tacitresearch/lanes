/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router.RouteM
public import Lanes.Web.Http.Cache

/-!
Route policy: authentication capabilities (`AuthenticatedAs`, `Access`), `AnonCsrf`, fail-closed `RoutePolicy`, `RateLimitPolicy`, `Ctx` (carrying no auth field), `AuthScheme`, and `guard` with its theorems.

Use it for who may call an endpoint and how a write is checked: an `AuthScheme` on the sub-router
(how a credential is read and verified, `resolve` to the user, `keys` and `origin` for the CSRF
check), an `Access` on each endpoint (`.anon`, `.required`, `.optional`, or narrowed to a role) and
a `RoutePolicy` or `RateLimitPolicy` where an endpoint needs one. `guard` applies them before any
handler runs. Instead of: a session, role or origin checked inside a handler.
-/

@[expose] public section

namespace Lanes.Auth

/-- Where an authenticated credential came from on the incoming HTTP request:
`.cookie sessionKey` binds browser CSRF tokens to `sessionKey`; `.header` (e.g.
`Authorization: Bearer`) carries no cookie session key and is exempt from browser CSRF. -/
inductive Source where
  | cookie (sessionKey : String)
  | header
  deriving DecidableEq, Repr

namespace Source

/-- Cookie session identifier when `source = .cookie sessionKey`, or `none` for `.header`. -/
def sessionKey? : Source → Option String
  | .cookie k => some k
  | .header => none

/-- `true` when authenticated via browser cookie (`source = .cookie _`). -/
def isCookie : Source → Bool
  | .cookie _ => true
  | .header => false

end Source

/-- Verified credential extracted purely from an HTTP request by `Http.AuthScheme.verify`. -/
structure Verified (Cred : Type) where
  cred : Cred
  source : Source
  deriving DecidableEq, Repr

end Lanes.Auth

namespace Lanes.Http

/-- Verified authentication capability minted by `AuthScheme.authenticate` when a request's
credentials verify. Handlers receive `AuthenticatedAs` exclusively through `Access` (`Ctx` carries
no authentication capability). -/
structure AuthenticatedAs (U : Type) where
  user : U
  /-- Where the verified credential came from (`.cookie sessionKey` vs `.header`). -/
  source : Auth.Source
  /-- Pre-computed CSRF form token for views rendered during this request (`""` for `.header` or
  keyless schemes). -/
  csrfToken : String := ""
  deriving DecidableEq, Repr

/-- Cookie session identifier when `a.source = .cookie sessionKey`, or `none` for `.header`. -/
def AuthenticatedAs.sessionKey? {U : Type} (a : AuthenticatedAs U) : Option String :=
  a.source.sessionKey?

/-- `true` when authenticated via browser cookie (`a.source = .cookie _`). -/
def AuthenticatedAs.viaCookie {U : Type} (a : AuthenticatedAs U) : Bool :=
  a.source.isCookie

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
(for example `Bytes.hex (← RouteM.randomBytes 16).val`). -/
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
  /-- Anyone: the route is run as whoever the scheme resolves, or as no one. The route may write
  (`Endpoint.write`, `Endpoint.writeGet`, `Endpoint.ws`), so a session a scheme resolved against the
  database cannot read (the store fails or does not answer) is answered `503`/`504`: a write is never
  committed as no one for a member whose session could not be read. -/
  | any
  | required
  /-- The route reads no credential (`Access.anon`, static assets): a scheme resolved against the
  database is not asked, and the route is run as no one, so a store that fails costs it nothing. A
  pure scheme's resolution, which reads nothing, is still run; an `Access.anon` handler is given
  `()` whoever it names. -/
  | anon
  /-- As `any`, on a route that writes nothing (`Endpoint.read`, `Access.optional`): a session a
  scheme resolved against the database cannot read runs it as no one, so a page that needs no login
  is served while the store fails. -/
  | anyRead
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
  | .optional => .any
  | .anon => .anon

/-- The `AuthMode` of a route that writes nothing (`Endpoint.read`): `anyRead` where a login is
optional, else `authMode`. -/
def readMode {U : Type} : Access U → AuthMode
  | .optional => .anyRead
  | acc => acc.authMode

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

@[simp] theorem resolve_required {U : Type} (auth : Option (AuthenticatedAs U)) (me : AuthenticatedAs U) :
    (Access.required).resolve auth = .ok me ↔ auth = some me := by
  cases auth <;> simp [resolve, eq_comm]

@[simp] theorem resolve_optional {U : Type} (auth : Option (AuthenticatedAs U)) :
    (Access.optional).resolve auth = .ok auth := rfl

@[simp] theorem resolve_anon {U : Type} (auth : Option (AuthenticatedAs U)) :
    (Access.anon : Access U).resolve auth = .ok () := rfl

end Access

/-- Per-route security and limit policy enforced by the router before invoking the handler. -/
structure RoutePolicy where
  /-- Enforce same-origin + CSRF token checks on non-GET requests (opt out with `false` for
  external webhooks or stateless Bearer APIs). -/
  csrf : Bool := true
  /-- Optional per-route body byte limit (refuses larger bodies with `413`). -/
  body_max : Option Nat := none
  /-- Attach default browser security headers (`noSniff`, `sameOriginReferrer`, `noFraming`)
  to HTML responses. -/
  securityHeaders : Bool := true
  /-- Clear a consumed flash cookie on rendered 2xx HTML responses when no new flash was set. -/
  flash : Bool := true
  /-- What a cache may keep of the route's answers (`Cache.answer`): `none` leaves `Cache-Control`
  and `ETag` to the handler. Declared, a `200` gets `Cache-Control` from it and, when a cache may keep
  it, a strong ETag and `304` on a matching `If-None-Match`; a public freshness is sent as private
  from an endpoint that is not anonymous or to a request with a cookie or authorization, and any
  answer that sets a cookie or is not `200` is sent `no-store` (`Cache.effective`). -/
  cache : Option Freshness := none
  deriving DecidableEq, Repr

/-- Policy preset for JSON/Bearer APIs and webhooks (no browser CSRF, no HTML framing headers). -/
def RoutePolicy.api (body_max : Option Nat := none) : RoutePolicy :=
  { csrf := false, body_max, securityHeaders := false, flash := false }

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
  /-- Key extractor over resolved `ClientInfo` and `Request`. Returning `none` exempts the request.
  By default the client's address as `Ip.Addr.clientKey` counts it: an IPv4 address, also one
  IPv4-mapped, as it is, and an IPv6 address by its `/64`, so that one client cannot escape the
  limit by the addresses of its own network. -/
  keyOf : ClientInfo → Request → Option String := fun client _ =>
    client.clientIp.map fun ip => Ip.print ip.clientKey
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
  /-- The CSRF field and header of the sub-router serving the request (`AuthScheme.csrf`), for
  the forms of the page its handler renders: `csrf={.token t r.csrf}`. -/
  csrf : CsrfNames := {}
  env : Env := by exact ()

namespace Ctx

def arrived_s {Env : Type} (c : Ctx Env) : Nat := c.arrived_ms / 1000
def now_s {Env : Type} (c : Ctx Env) : Int64 := Int64.ofNat (c.arrived_ms / 1000)
def isHtmx {Env : Type} (c : Ctx Env) : Bool := c.request.isHtmx

/-- Validated `X-Request-Id` carried by the incoming request, if present and well formed. -/
def requestId? {Env : Type} (c : Ctx Env) (max : Nat := 64) : Option String :=
  (c.request.header? "x-request-id").bind (Ops.RequestId.accept? max)

/-- Validated W3C `traceparent` carried by the incoming request, if present and well formed. -/
def traceparent? {Env : Type} (c : Ctx Env) : Option String :=
  (c.request.header? "traceparent").bind Ops.TraceParent.accept?

end Ctx

/-- What a handler is given, as one record: the request's `Ctx`, the values its route's path
captured (`captures`), its typed query parameters (`params`), and what its `Access` grants
(`me`: the authenticated user under `.required`, an `Option` of one under `.optional`, `()` under
`.anon`). A handler is `fun r => …`, and reads `r.request`, `r.env`, `r.now_s` as of a `Ctx`. -/
structure In (U Env α β : Type) (access : Access U) extends Ctx Env where
  captures : α
  params : β
  me : access.Cap

instance {U Env α β : Type} {access : Access U} : CoeOut (In U Env α β access) (Ctx Env) :=
  ⟨In.toCtx⟩

/-- The form token a request supplies under `csrf`'s names: its header, else its form field. Use it
instead of reading the token from the header or the field by hand, in a check or a proof. -/
def CsrfNames.supplied? (csrf : CsrfNames) (req : Request) : Option String :=
  (req.header? csrf.header.toLower).orElse fun _ => req.field? csrf.field

/-- Default fail-closed CSRF verification using signing `keys`, `origin`, and optional `anonCsrf`. -/
def defaultCheckCsrf {U : Type} (keys : Option Auth.Keys) (origin : Option String)
    (anonCsrf : Option AnonCsrf.Config) (csrf : CsrfNames)
    (req : Request) (auth : Option (AuthenticatedAs U)) : Bool :=
  let arrived_s := req.arrived_ms / 1000
  match auth with
  | some a =>
    match a.source with
    | .header => true
    | .cookie sessionKey =>
      let originOk := match origin with
        | some o => req.sameOrigin o
        | none => false
      let tokenOk := match keys with
        | some k =>
          match csrf.supplied? req with
          | some tok => Auth.checkForm k sessionKey tok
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
          match csrf.supplied? req with
          | some tok => AnonCsrf.verify k cfg arrived_s req tok
          | none => false
        | none => false
    originOk && anonOk

/-- Whom a scheme resolved against the database lets in for the raw credential `raw` when its query
answered `o`: the user answered, with `raw`'s source and form token; no one on any other answer.
`guard` admits the same user (`guard.afterDbCheck`). -/
def AuthenticatedAs.resolved {E Cred U : Type} (raw : AuthenticatedAs Cred) :
    Db.Outcome E (Option U) → Option (AuthenticatedAs U)
  | .ok (some u) => some { user := u, source := raw.source, csrfToken := raw.csrfToken }
  | _ => none

/-- Whom an answer admits: the user it names, with `raw`'s source and form token, on `.ok (some u)`
alone. -/
theorem AuthenticatedAs.resolved_eq_some {E Cred U : Type} (raw : AuthenticatedAs Cred)
    (o : Db.Outcome E (Option U)) (me : AuthenticatedAs U) :
    raw.resolved o = some me ↔
      ∃ u, o = .ok (some u) ∧ me = { user := u, source := raw.source, csrfToken := raw.csrfToken } := by
  unfold AuthenticatedAs.resolved
  split <;> simp_all [eq_comm]

/-- Credential-to-user resolution step run by `AuthScheme`: either pure (`Cred → Option U`)
or a read-only database query (`Cred → Auth.Source → QueryM S E (Option U)`). -/
inductive AuthResolver (S E Cred U : Type) [DbState S] where
  | pure (toUser : Cred → Option U)
  | db (query : Cred → Auth.Source → QueryM S E (Option U))

def AuthResolver.isDb {S E Cred U : Type} [DbState S] : AuthResolver S E Cred U → Bool
  | .pure _ => false
  | .db _ => true

/-- Per-sub-router authentication scheme supporting both fast pure verification and DB-backed
session resolution/revocation (`AuthResolver`). -/
structure AuthScheme (S : Type) [DbState S] (U : Type) (E : Type := String) (Cred : Type := U) :
    Type 1 where
  verify : (now_s : Nat) → Request → Option (Auth.Verified Cred) := fun _ _ => none
  /-- Pure or read-only DB resolution from extracted `Cred` and `Auth.Source` to `Option U`. -/
  resolve : AuthResolver S E Cred U := by exact .pure some
  keys : Option Auth.Keys := none
  origin : Option String := none
  flash : Option Flash.Config := none
  anonCsrf : Option AnonCsrf.Config := none
  /-- The form field and header the token is read from, which the scheme hands its handlers
  (`Ctx.csrf`) for their forms. -/
  csrf : CsrfNames := {}
  /-- Optional custom CSRF predicate over extracted `Option (AuthenticatedAs Cred)`; when `none`,
  `AuthScheme.checkCsrf` runs `defaultCheckCsrf` using `keys`, `origin`, `anonCsrf` and `csrf`. -/
  customCheckCsrf : Option (Request → Option (AuthenticatedAs Cred) → Bool) := none
  onUnauthenticated : Request → Response := fun req => Http.formatError req 401 "unauthorized"
  onForbidden : Request → Response := fun req => Http.formatError req 403 "forbidden"

namespace AuthScheme

def checkCsrf {S : Type} [DbState S] {U E Cred : Type} (scheme : AuthScheme S U E Cred)
    (req : Request) (auth : Option (AuthenticatedAs Cred)) : Bool :=
  match scheme.customCheckCsrf with
  | some f => f req auth
  | none => defaultCheckCsrf scheme.keys scheme.origin scheme.anonCsrf scheme.csrf req auth

@[simp] theorem checkCsrf_default {S : Type} [DbState S] {U E Cred : Type}
    {verify : Nat → Request → Option (Auth.Verified Cred)}
    {resolve : AuthResolver S E Cred U}
    {keys : Option Auth.Keys} {origin : Option String} {flash : Option Flash.Config}
    {anonCsrf : Option AnonCsrf.Config} {csrf : CsrfNames}
    {onUnauthenticated onForbidden : Request → Response}
    (req : Request) (auth : Option (AuthenticatedAs Cred)) :
    ({ verify, resolve, keys, origin, flash, anonCsrf, csrf,
       customCheckCsrf := none, onUnauthenticated, onForbidden : AuthScheme S U E Cred }).checkCsrf req auth =
      defaultCheckCsrf keys origin anonCsrf csrf req auth := rfl

/-- Extract the raw verified `AuthenticatedAs Cred` capability from `req` prior to `resolve`. -/
def extract {S : Type} [DbState S] {U E Cred : Type} (scheme : AuthScheme S U E Cred)
    (req : Request) : Option (AuthenticatedAs Cred) :=
  (scheme.verify (req.arrived_ms / 1000) req).map fun v =>
    let csrfToken := match v.source, scheme.keys with
      | .cookie sessionKey, some keys => Auth.formToken keys sessionKey
      | _, _ => ""
    ⟨v.cred, v.source, csrfToken⟩

/-- Purely resolve an extracted `Option (AuthenticatedAs Cred)` when `scheme.resolve = .pure toUser`
(`none` when `scheme.resolve = .db _`). -/
def resolvePure {S : Type} [DbState S] {U E Cred : Type} (scheme : AuthScheme S U E Cred)
    (extracted : Option (AuthenticatedAs Cred)) : Option (AuthenticatedAs U) :=
  match scheme.resolve with
  | .pure toUser => extracted.bind (·.narrow toUser)
  | .db _ => none

/-- Purely authenticate `req` when `scheme.resolve = .pure toUser` (`none` when `.db _`). -/
def authenticate {S : Type} [DbState S] {U E Cred : Type} (scheme : AuthScheme S U E Cred)
    (req : Request) : Option (AuthenticatedAs U) :=
  scheme.resolvePure (scheme.extract req)

/-- Whom `scheme` lets in on `req` when the store answers its read-only queries by `answer`: as
`authenticate` for a scheme that resolves without the database; for one resolved against it, the
user its query answers for the credential `req` carries (`AuthenticatedAs.resolved`). -/
def admittedBy {S : Type} [DbState S] {U E Cred : Type} (scheme : AuthScheme S U E Cred)
    (answer : ∀ {β : Type}, QueryM S E β → Db.Outcome E β) (req : Request) :
    Option (AuthenticatedAs U) :=
  match scheme.resolve with
  | .pure _ => scheme.authenticate req
  | .db q => (scheme.extract req).bind fun raw => raw.resolved (answer (q raw.user raw.source))

/-- Whether pre-DB credential verification succeeds on `extracted`: for `.pure toUser`,
`extracted.bind (·.narrow toUser)` is `some`; for `.db _`, `extracted` is `some`. -/
def verifyExtracted {S : Type} [DbState S] {U E Cred : Type} (scheme : AuthScheme S U E Cred)
    (extracted : Option (AuthenticatedAs Cred)) : Bool :=
  match scheme.resolve with
  | .pure toUser => (extracted.bind (·.narrow toUser)).isSome
  | .db _ => extracted.isSome

/-- Whether pre-DB credential verification succeeds on `req`. -/
def verifyOk {S : Type} [DbState S] {U E Cred : Type} (scheme : AuthScheme S U E Cred)
    (req : Request) : Bool :=
  scheme.verifyExtracted (scheme.extract req)

def context {S : Type} [DbState S] {U E Cred Env : Type} (scheme : AuthScheme S U E Cred)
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
    csrf := scheme.csrf
    env }

end AuthScheme

/-- Shared pure response finalizer applied identically in `Loopback` and production: attaches
default HTML security headers (`noSniff`, `sameOriginReferrer`, `noFraming`) and clears consumed
flash cookies on 2xx HTML responses. -/
def finalizeResponse {S : Type} [DbState S] {U E Cred Env : Type} (scheme : AuthScheme S U E Cred)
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

/-- `finalizeResponse` adds headers only: the status and body are the handler's. -/
theorem finalizeResponse_status_body {S : Type} [DbState S] {U E Cred Env : Type}
    (scheme : AuthScheme S U E Cred) (policy : RoutePolicy) (ctx : Ctx Env) (r : Response) :
    (finalizeResponse scheme policy ctx r).status = r.status ∧
      (finalizeResponse scheme policy ctx r).body = r.body := by
  let Pres (r' : Response) : Prop := r'.status = r.status ∧ r'.body = r.body
  have hif : ∀ {c : Bool} {a b : Response}, Pres a → Pres b → Pres (if c then a else b) := by
    intro c _ _ ha hb; cases c <;> assumption
  have hclr : ∀ (cfg : Flash.Config) {r₀ : Response}, Pres r₀ → Pres (Flash.clear cfg r₀) := by
    intro cfg r₀ h
    unfold Flash.clear Response.setCookie
    exact hif h h
  have h0 : Pres r := ⟨rfl, rfl⟩
  let r1 := if (r.header? "x-content-type-options").isNone then r.noSniff else r
  have hr1 : Pres r1 := hif h0 h0
  let r2 := if (r1.header? "referrer-policy").isNone then r1.sameOriginReferrer else r1
  have hr2 : Pres r2 := hif hr1 hr1
  let r3 := if (r2.header? "content-security-policy").isNone then r2.noFraming else r2
  have hr3 : Pres r3 := hif hr2 hr2
  have hresp :
      Pres (if policy.securityHeaders &&
          (r.header? "content-type").any (·.toLower.startsWith "text/html") then r3 else r) :=
    hif hr3 h0
  unfold finalizeResponse
  dsimp only
  cases ctx.flash <;> cases scheme.flash <;> dsimp only
  · exact hresp
  · exact hresp
  · exact hresp
  · exact hif (hclr _ hresp) hresp

@[simp] theorem finalizeResponse_status {S : Type} [DbState S] {U E Cred Env : Type}
    (scheme : AuthScheme S U E Cred) (policy : RoutePolicy) (ctx : Ctx Env) (r : Response) :
    (finalizeResponse scheme policy ctx r).status = r.status :=
  (finalizeResponse_status_body scheme policy ctx r).1

@[simp] theorem finalizeResponse_body {S : Type} [DbState S] {U E Cred Env : Type}
    (scheme : AuthScheme S U E Cred) (policy : RoutePolicy) (ctx : Ctx Env) (r : Response) :
    (finalizeResponse scheme policy ctx r).body = r.body :=
  (finalizeResponse_status_body scheme policy ctx r).2

/-- Enforce `body_max`, pure `AuthScheme.verify`, CSRF, pure or read-only DB-backed `AuthResolver`
session verification, and composable AuthZ predicate `authz : U → Bool` before invoking `run`
(whose response is finalized via `finalizeResponse`). -/
def guard {S E : Type} [DbState S] {Cmd : Type → Type v} {U Cred Env C A : Type} {L : Type → Type}
    (scheme : AuthScheme S U E Cred) (authMode : AuthMode) (policy : RoutePolicy) (authz : U → Bool)
    (formatErr : Request → Nat → String → Response) (ctx : Ctx Env)
    (extracted : Option (AuthenticatedAs Cred))
    (run : Option (AuthenticatedAs U) → RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)) :
    RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L) :=
  match policy.body_max with
  | some limit =>
    if limit < ctx.request.body.size then
      .done (.response (formatErr ctx.request 413 "request body too large"))
    else checkAuth
  | none => checkAuth
where
  finalize (e : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)) :
      RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L) :=
    e.mapResponse (fun _ => finalizeResponse scheme policy ctx)
  afterDbCheck (raw : AuthenticatedAs Cred) : Db.Outcome E (Option U) →
      RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)
    | .ok (some verifiedUser) =>
      if authz verifiedUser then
        finalize (run (some {
          user := verifiedUser
          source := raw.source
          csrfToken := raw.csrfToken }))
      else .done (.response (scheme.onForbidden ctx.request))
    | .ok none | .aborted _ =>
      match authMode with
      | .required => .done (.response (scheme.onUnauthenticated ctx.request))
      | .any | .anon | .anyRead => finalize (run none)
    | .failed _ =>
      match authMode with
      | .anyRead | .anon => finalize (run none)
      | .any | .required => .done (.response (StoreFault.failed.response formatErr ctx.request))
    | .unknown _ =>
      match authMode with
      | .anyRead | .anon => finalize (run none)
      | .any | .required => .done (.response (StoreFault.unknown.response formatErr ctx.request))
  checkAuth : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L) :=
    if authMode == .required && !scheme.verifyExtracted extracted then
      .done (.response (scheme.onUnauthenticated ctx.request))
    else if policy.csrf && ctx.request.method.isMutating && !scheme.checkCsrf ctx.request extracted then
      .done (.response (scheme.onForbidden ctx.request))
    else
      match scheme.resolve with
      | .pure toUser =>
        match extracted.bind (·.narrow toUser) with
        | some a =>
          if authz a.user then finalize (run (some a))
          else .done (.response (scheme.onForbidden ctx.request))
        | none => finalize (run none)
      | .db q =>
        if authMode == .anon then finalize (run none)
        else
          match extracted with
          | some raw => .query (q raw.user raw.source) (afterDbCheck raw)
          | none => finalize (run none)

/-! ### Guard lemmas needed for `SubRouter.mount` -/

/-- When `policy.body_max = some limit` is exceeded, `guard` immediately returns `413`
without invoking DB, crypto, HTTP, or outside calls. -/
theorem guard_maxBody {S E : Type} [DbState S] {Cmd : Type → Type v} {U Cred Env C A : Type} {L : Type → Type}
    (scheme : AuthScheme S U E Cred) (authMode : AuthMode) (policy : RoutePolicy) (authz : U → Bool)
    (formatErr : Request → Nat → String → Response) (ctx : Ctx Env)
    (extracted : Option (AuthenticatedAs Cred))
    (run : Option (AuthenticatedAs U) → RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L))
    {limit : Nat} (hlim : policy.body_max = some limit) (hbig : limit < ctx.request.body.size) :
    guard scheme authMode policy authz formatErr ctx extracted run =
      .done (.response (formatErr ctx.request 413 "request body too large")) := by
  simp [guard, hlim, hbig]

/-- When `authMode = .required` and `scheme.verifyExtracted extracted = false` (within body limit),
`guard` immediately returns `scheme.onUnauthenticated` without touching DB, crypto, HTTP, or
outside calls. -/
theorem guard_auth {S E : Type} [DbState S] {Cmd : Type → Type v} {U Cred Env C A : Type} {L : Type → Type}
    (scheme : AuthScheme S U E Cred) (authMode : AuthMode) (policy : RoutePolicy) (authz : U → Bool)
    (formatErr : Request → Nat → String → Response) (ctx : Ctx Env)
    (extracted : Option (AuthenticatedAs Cred))
    (run : Option (AuthenticatedAs U) → RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L))
    (hauth : authMode = .required) (hv : scheme.verifyExtracted extracted = false)
    (hbody : ∀ limit, policy.body_max = some limit → ctx.request.body.size ≤ limit) :
    guard scheme authMode policy authz formatErr ctx extracted run =
      .done (.response (scheme.onUnauthenticated ctx.request)) := by
  unfold guard
  cases hm : policy.body_max with
  | none => simp [guard.checkAuth, hauth, hv]
  | some limit =>
    have hnot : ¬ (limit < ctx.request.body.size) := Nat.not_lt.mpr (hbody limit hm)
    simp [hnot, guard.checkAuth, hauth, hv]

/-- When `policy.csrf = true` on a mutating request and `checkCsrf` fails (within body limit and
after auth check), `guard` immediately returns `scheme.onForbidden`. -/
theorem guard_csrf {S E : Type} [DbState S] {Cmd : Type → Type v} {U Cred Env C A : Type} {L : Type → Type}
    (scheme : AuthScheme S U E Cred) (authMode : AuthMode) (policy : RoutePolicy) (authz : U → Bool)
    (formatErr : Request → Nat → String → Response) (ctx : Ctx Env)
    (extracted : Option (AuthenticatedAs Cred))
    (run : Option (AuthenticatedAs U) → RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L))
    (hcsrf : policy.csrf = true) (hmut : ctx.request.method.isMutating = true)
    (hfail : scheme.checkCsrf ctx.request extracted = false)
    (hbody : ∀ limit, policy.body_max = some limit → ctx.request.body.size ≤ limit)
    (hauth : authMode = .required → scheme.verifyExtracted extracted = true) :
    guard scheme authMode policy authz formatErr ctx extracted run =
      .done (.response (scheme.onForbidden ctx.request)) := by
  have hc : guard.checkAuth scheme authMode policy authz formatErr ctx extracted run =
      .done (.response (scheme.onForbidden ctx.request)) := by
    unfold guard.checkAuth
    cases hp : authMode with
    | any => simp [hcsrf, hmut, hfail]
    | required => simp [hauth hp, hcsrf, hmut, hfail]
    | anon => simp [hcsrf, hmut, hfail]
    | anyRead => simp [hcsrf, hmut, hfail]
  unfold guard
  cases hm : policy.body_max with
  | none => exact hc
  | some limit =>
    have hnot : ¬ (limit < ctx.request.body.size) := Nat.not_lt.mpr (hbody limit hm)
    simp [hnot, hc]

/-- When `authz` rejects the authenticated user (with pure `scheme.resolve = .pure toUser`, passing
body and CSRF checks), `guard` immediately returns `scheme.onForbidden` without invoking the handler. -/
theorem guard_authz {S E : Type} [DbState S] {Cmd : Type → Type v} {U Cred Env C A : Type} {L : Type → Type}
    (scheme : AuthScheme S U E Cred) (authMode : AuthMode) (policy : RoutePolicy) (authz : U → Bool)
    (formatErr : Request → Nat → String → Response) (ctx : Ctx Env)
    (extracted : Option (AuthenticatedAs Cred))
    (run : Option (AuthenticatedAs U) → RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L))
    {toUser : Cred → Option U} {a : AuthenticatedAs U}
    (hres : scheme.resolve = .pure toUser)
    (ha : extracted.bind (·.narrow toUser) = some a)
    (hdeny : authz a.user = false)
    (hbody : ∀ limit, policy.body_max = some limit → ctx.request.body.size ≤ limit)
    (hcsrf : policy.csrf = true → ctx.request.method.isMutating = true →
      scheme.checkCsrf ctx.request extracted = true) :
    guard scheme authMode policy authz formatErr ctx extracted run =
      .done (.response (scheme.onForbidden ctx.request)) := by
  have hc : guard.checkAuth scheme authMode policy authz formatErr ctx extracted run =
      .done (.response (scheme.onForbidden ctx.request)) := by
    unfold guard.checkAuth
    have hv : scheme.verifyExtracted extracted = true := by
      simp [AuthScheme.verifyExtracted, hres, ha]
    have hcond : (policy.csrf && ctx.request.method.isMutating && !scheme.checkCsrf ctx.request extracted) = false := by
      cases hcp : policy.csrf with
      | false => simp
      | true =>
        cases hmp : ctx.request.method.isMutating with
        | false => simp
        | true => simp [hcsrf hcp hmp]
    simp [hv, hcond, hres, ha, hdeny]
  unfold guard
  cases hm : policy.body_max with
  | none => exact hc
  | some limit =>
    have hnot : ¬ (limit < ctx.request.body.size) := Nat.not_lt.mpr (hbody limit hm)
    simp [hnot, hc]

/-- Verdict of evaluating `AuthScheme.resolve` on `(db, m)` for a request: `.allowed` (active session
passing `authz`), `.forbidden` (active session failing `authz`), or `.revoked` (revoked/expired/aborted
session). -/
inductive CheckDbVerdict where
  | allowed
  | forbidden
  | revoked
  deriving DecidableEq, Repr

/-- **DB-backed AuthZ & session-revocation guard theorem (`guard_authz_checkDb`).**
When `scheme.resolve = .db q` and `extracted = some a` (passing body-size and CSRF checks), `guard`
issues only the read-only query `q a.user a.source`, and its continuation immediately returns
`onForbidden` (`403`) whenever `q` yields `some u` with `authz u = false`, `onUnauthenticated` (`401`)
whenever `q` yields `none` or `.aborted _` under `authMode = .required`, and `503`/`504` on
`.failed`/`.unknown` but on a route that writes nothing (`authMode = .anyRead`), never invoking
`run` or any write transaction.
A route that reads no credential (`authMode = .anon`) asks no query. -/
theorem guard_authz_checkDb {S E : Type} [DbState S] {Cmd : Type → Type v} {U Cred Env C A : Type} {L : Type → Type}
    (scheme : AuthScheme S U E Cred) (authMode : AuthMode) (policy : RoutePolicy) (authz : U → Bool)
    (formatErr : Request → Nat → String → Response) (ctx : Ctx Env)
    (run : Option (AuthenticatedAs U) → RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L))
    {q : Cred → Auth.Source → QueryM S E (Option U)} {a : AuthenticatedAs Cred}
    (hdb : scheme.resolve = .db q) (hnotAnon : authMode ≠ .anon)
    (hbody : ∀ limit, policy.body_max = some limit → ctx.request.body.size ≤ limit)
    (hcsrf : policy.csrf = true → ctx.request.method.isMutating = true →
      scheme.checkCsrf ctx.request (some a) = true) :
    guard scheme authMode policy authz formatErr ctx (some a) run =
      .query (q a.user a.source) (guard.afterDbCheck scheme authMode policy authz formatErr ctx run a) ∧
    (∀ u, authz u = false →
      guard.afterDbCheck scheme authMode policy authz formatErr ctx run a (.ok (some u)) =
        .done (.response (scheme.onForbidden ctx.request))) ∧
    (authMode = .required →
      guard.afterDbCheck scheme authMode policy authz formatErr ctx run a (.ok none) =
        .done (.response (scheme.onUnauthenticated ctx.request)) ∧
      ∀ e, guard.afterDbCheck scheme authMode policy authz formatErr ctx run a (.aborted e) =
        .done (.response (scheme.onUnauthenticated ctx.request))) ∧
    (authMode ≠ .anyRead → ∀ why,
      guard.afterDbCheck scheme authMode policy authz formatErr ctx run a (.failed why) =
        .done (.response (StoreFault.failed.response formatErr ctx.request))) ∧
    (authMode ≠ .anyRead → ∀ why,
      guard.afterDbCheck scheme authMode policy authz formatErr ctx run a (.unknown why) =
        .done (.response (StoreFault.unknown.response formatErr ctx.request))) := by
  have hc : guard.checkAuth scheme authMode policy authz formatErr ctx (some a) run =
      .query (q a.user a.source) (guard.afterDbCheck scheme authMode policy authz formatErr ctx run a) := by
    unfold guard.checkAuth
    have hv : scheme.verifyExtracted (some a) = true := by
      simp [AuthScheme.verifyExtracted, hdb]
    have hcond : (policy.csrf && ctx.request.method.isMutating && !scheme.checkCsrf ctx.request (some a)) = false := by
      cases hcp : policy.csrf with
      | false => simp
      | true =>
        cases hmp : ctx.request.method.isMutating with
        | false => simp
        | true => simp [hcsrf hcp hmp]
    have hna : (authMode == .anon) = false := by simpa using hnotAnon
    simp [hv, hcond, hdb, hna]
  have hg : guard scheme authMode policy authz formatErr ctx (some a) run =
      .query (q a.user a.source) (guard.afterDbCheck scheme authMode policy authz formatErr ctx run a) := by
    unfold guard
    cases hm : policy.body_max with
    | none => exact hc
    | some limit =>
      have hnot : ¬ (limit < ctx.request.body.size) := Nat.not_lt.mpr (hbody limit hm)
      simp [hnot, hc]
  refine ⟨hg, ?_, ?_, fun hnr _ => by cases authMode <;> simp_all [guard.afterDbCheck],
    fun hnr _ => by cases authMode <;> simp_all [guard.afterDbCheck]⟩
  · intro u hdeny
    simp [guard.afterDbCheck, hdeny]
  · intro hreq
    simp [guard.afterDbCheck, hreq]

/-- Whom `scheme.admittedBy` names, for a scheme resolved against the database: whom its query,
asked of the credential the request carries, admits (`AuthenticatedAs.resolved`). -/
theorem AuthScheme.admittedBy_db {S E : Type} [DbState S] {U Cred : Type}
    {scheme : AuthScheme S U E Cred} {q : Cred → Auth.Source → QueryM S E (Option U)}
    (hdb : scheme.resolve = .db q) (answer : ∀ {β : Type}, QueryM S E β → Db.Outcome E β)
    (req : Request) :
    scheme.admittedBy answer req =
      (scheme.extract req).bind fun raw => raw.resolved (answer (q raw.user raw.source)) := by
  unfold AuthScheme.admittedBy
  rw [hdb]

/-- **The guard runs a route only as whom a scheme resolved against the database admits
(`guard_db_admits`).** For a scheme with `resolve = .db q`, on any request, `guard` answers itself,
runs the route as no one, or — on a route that reads a credential (`authMode ≠ .anon`) and a request
that carries one, `raw` — asks `q` of it and then, for each answer `o`, answers itself or runs the
route as `auth`, where `auth`, if it is anyone, is whom `o` admits (`raw.resolved o`): the member
`AuthScheme.admittedBy` names for that answer (`AuthScheme.admittedBy_db`). -/
theorem guard_db_admits {S E : Type} [DbState S] {Cmd : Type → Type v} {U Cred Env C A : Type} {L : Type → Type}
    (scheme : AuthScheme S U E Cred) (authMode : AuthMode) (policy : RoutePolicy) (authz : U → Bool)
    (formatErr : Request → Nat → String → Response) (ctx : Ctx Env)
    (extracted : Option (AuthenticatedAs Cred))
    (run : Option (AuthenticatedAs U) → RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L))
    {q : Cred → Auth.Source → QueryM S E (Option U)} (hdb : scheme.resolve = .db q) :
    (∃ resp, guard scheme authMode policy authz formatErr ctx extracted run = .done (.response resp)) ∨
    guard scheme authMode policy authz formatErr ctx extracted run =
      guard.finalize scheme policy ctx (run none) ∨
    (∃ raw k, authMode ≠ .anon ∧ extracted = some raw ∧
      guard scheme authMode policy authz formatErr ctx extracted run =
        .query (q raw.user raw.source) k ∧
      ∀ o, (∃ resp, k o = .done (.response resp)) ∨
        (∃ auth, (∀ u, auth = some u → raw.resolved o = some u) ∧
          k o = guard.finalize scheme policy ctx (run auth))) := by
  have hafter : ∀ raw o,
      (∃ resp, guard.afterDbCheck scheme authMode policy authz formatErr ctx run raw o =
        .done (.response resp)) ∨
      (∃ auth, (∀ u, auth = some u → raw.resolved o = some u) ∧
        guard.afterDbCheck scheme authMode policy authz formatErr ctx run raw o =
          guard.finalize scheme policy ctx (run auth)) := by
    intro raw o
    unfold guard.afterDbCheck
    rcases o with (_ | u) | _ | _ | _
    · cases authMode <;>
        first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨none, (fun _ h => nomatch h), rfl⟩
    · dsimp only
      by_cases hz : authz u = true
      · exact .inr ⟨some _, fun _ h => by cases h; rfl, by simp only [hz, ↓reduceIte]⟩
      · exact .inl ⟨_, by simp only [Bool.not_eq_true] at hz; simp only [hz]; rfl⟩
    all_goals (cases authMode <;> dsimp only <;> (try split) <;>
      first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨none, (fun _ h => nomatch h), rfl⟩)
  have hcheck : (∃ resp, guard.checkAuth scheme authMode policy authz formatErr ctx extracted run =
        .done (.response resp)) ∨
      guard.checkAuth scheme authMode policy authz formatErr ctx extracted run =
        guard.finalize scheme policy ctx (run none) ∨
      (∃ raw k, authMode ≠ .anon ∧ extracted = some raw ∧
        guard.checkAuth scheme authMode policy authz formatErr ctx extracted run =
          .query (q raw.user raw.source) k ∧
        ∀ o, (∃ resp, k o = .done (.response resp)) ∨
          (∃ auth, (∀ u, auth = some u → raw.resolved o = some u) ∧
            k o = guard.finalize scheme policy ctx (run auth))) := by
    unfold guard.checkAuth
    split
    · exact .inl ⟨_, rfl⟩
    · split
      · exact .inl ⟨_, rfl⟩
      · simp only [hdb]
        by_cases hanon : authMode = .anon
        · subst hanon
          exact .inr (.inl (by simp))
        · have hna : (authMode == .anon) = false := by simpa using hanon
          simp only [hna, Bool.false_eq_true, ↓reduceIte]
          cases extracted with
          | none => exact .inr (.inl rfl)
          | some raw => exact .inr (.inr ⟨raw, _, hanon, rfl, rfl, hafter raw⟩)
  unfold guard
  split
  · split
    · exact .inl ⟨_, rfl⟩
    · exact hcheck
  · exact hcheck

/-! ### Principal → command write authorization (`RouteM.CommandsHold`) -/

namespace RouteM

universe w

/-- An answer a store may give the read `q`: what `q` reads at some moment from some state, or a
fault. `CommandsHold` follows a route past a read only on these: an answer no state gives is not
one a store answering by `q`'s semantics gives. No `DbState.Stores` is assumed, so it is never
vacuous (`commandsHold_past_read_refuses` in `LanesTests/Router.lean`). -/
def Answers {S E β : Type} [DbState S] (q : QueryM S E β) : Db.Outcome E β → Prop
  | .ok a => ∃ m db, q.runQuery m db = .ok a
  | .aborted e => ∃ m db, q.runQuery m db = .error e
  | .failed _ | .unknown _ => True

@[simp] theorem answers_ok {S E β : Type} [DbState S] (q : QueryM S E β) (a : β) :
    Answers q (.ok a) ↔ ∃ m db, q.runQuery m db = .ok a := Iff.rfl

@[simp] theorem answers_aborted {S E β : Type} [DbState S] (q : QueryM S E β) (e : E) :
    Answers q (.aborted e) ↔ ∃ m db, q.runQuery m db = .error e := Iff.rfl

/-- An answer a store may give the watch of `q`: `Answers` of its value, at any version. -/
def WatchAnswers {S E β : Type} [DbState S] (q : QueryM S E β) :
    Db.Outcome E (β × Version × List Span) → Prop
  | .ok (a, _, _) => Answers q (.ok a)
  | .aborted e => Answers q (.aborted e)
  | .failed _ | .unknown _ => True

@[simp] theorem answers_failed {S E β : Type} [DbState S] (q : QueryM S E β) (why : Db.Failure) :
    Answers q (.failed why) := trivial

@[simp] theorem answers_unknown {S E β : Type} [DbState S] (q : QueryM S E β) (why : String) :
    Answers q (.unknown why) := trivial

@[simp] theorem watchAnswers_ok {S E β : Type} [DbState S] (q : QueryM S E β) (a : β) (v : Version)
    (spans : List Span) : WatchAnswers q (.ok (a, v, spans)) ↔ Answers q (.ok a) := Iff.rfl

@[simp] theorem watchAnswers_aborted {S E β : Type} [DbState S] (q : QueryM S E β) (e : E) :
    WatchAnswers q (.aborted e) ↔ Answers q (.aborted e) := Iff.rfl

@[simp] theorem watchAnswers_failed {S E β : Type} [DbState S] (q : QueryM S E β) (why : Db.Failure) :
    WatchAnswers q (.failed why) := trivial

@[simp] theorem watchAnswers_unknown {S E β : Type} [DbState S] (q : QueryM S E β) (why : String) :
    WatchAnswers q (.unknown why) := trivial

/-- Every write command `.txn c` reachable in `p` satisfies `Allowed c`: past every answer a store
may give a read or watch (`Answers`, `WatchAnswers`), and every transaction, outside call and
offload outcome. -/
def CommandsHold {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (Allowed : ∀ {β : Type}, Cmd β → Prop) {α : Type w} :
    RouteM.Of S E Cmd C A L α → Prop
  | .done _ => True
  | .query q k => ∀ o, Answers q o → CommandsHold Allowed (k o)
  | .watch q k => ∀ o, WatchAnswers q o → CommandsHold Allowed (k o)
  | .txn c k => Allowed c ∧ ∀ o, CommandsHold Allowed (k o)
  | .call _ _ k => ∀ r, CommandsHold Allowed (k r)
  | .offload _ k => ∀ b, CommandsHold Allowed (k b)

theorem CommandsHold.map.{w'} {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    {Allowed : ∀ {β : Type}, Cmd β → Prop} {α : Type w} {α' : Type w'} (f : α → α') :
    ∀ {p : RouteM.Of S E Cmd C A L α}, CommandsHold Allowed p → CommandsHold Allowed (p.map f)
  | .done _, _ => trivial
  | .query _ _, h => fun o ho => CommandsHold.map f (h o ho)
  | .watch _ _, h => fun o ho => CommandsHold.map f (h o ho)
  | .txn _ _, h => ⟨h.1, fun o => CommandsHold.map f (h.2 o)⟩
  | .call _ _ _, h => fun r => CommandsHold.map f (h r)
  | .offload _ _, h => fun b => CommandsHold.map f (h b)

theorem CommandsHold.mapResponse {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    {Allowed : ∀ {β : Type}, Cmd β → Prop} (f : Cache.Part → Response → Response)
    {p : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)}
    (h : CommandsHold Allowed p) : CommandsHold Allowed (p.mapResponse f) :=
  CommandsHold.map (RouteResult.mapResponse f) h

/-- Every write command issued by a terminal `RouteResult` (vacuous for HTTP responses and streams;
for `.ws prog`, every command in `prog.onMessage s msg` for every cursor `s` and message `msg`)
satisfies `Allowed`. -/
def ResultCommandsHold.atResult {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (Allowed : ∀ {β : Type}, Cmd β → Prop) : RouteResult S E Cmd C A L → Prop
  | .response _ | .stream _ _ _ | .streamPull _ _ _ => True
  | .ws prog => ∀ s msg, CommandsHold Allowed (prog.onMessage s msg)

/-- Every write command `.txn c` reachable anywhere in `p` — both during route execution, past every
answer a store may give a read (`Answers`), and inside any returned `WsProgram.onMessage` —
satisfies `Allowed c`. -/
def ResultCommandsHold {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (Allowed : ∀ {β : Type}, Cmd β → Prop) :
    RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L) → Prop
  | .done r => ResultCommandsHold.atResult Allowed r
  | .query q k => ∀ o, Answers q o → ResultCommandsHold Allowed (k o)
  | .watch q k => ∀ o, WatchAnswers q o → ResultCommandsHold Allowed (k o)
  | .txn c k => Allowed c ∧ ∀ o, ResultCommandsHold Allowed (k o)
  | .call _ _ k => ∀ r, ResultCommandsHold Allowed (k r)
  | .offload _ k => ∀ b, ResultCommandsHold Allowed (k b)

theorem ResultCommandsHold.toCommandsHold {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    {Allowed : ∀ {β : Type}, Cmd β → Prop} :
    ∀ {p : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)},
      ResultCommandsHold Allowed p → CommandsHold Allowed p
  | .done _, _ => trivial
  | .query _ _, h => fun o ho => ResultCommandsHold.toCommandsHold (h o ho)
  | .watch _ _, h => fun o ho => ResultCommandsHold.toCommandsHold (h o ho)
  | .txn _ _, h => ⟨h.1, fun o => ResultCommandsHold.toCommandsHold (h.2 o)⟩
  | .call _ _ _, h => fun r => ResultCommandsHold.toCommandsHold (h r)
  | .offload _ _, h => fun b => ResultCommandsHold.toCommandsHold (h b)

theorem ResultCommandsHold.mapResponse {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    {Allowed : ∀ {β : Type}, Cmd β → Prop} (f : Cache.Part → Response → Response) :
    ∀ {p : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)},
      ResultCommandsHold Allowed p → ResultCommandsHold Allowed (p.mapResponse f)
  | .done r, h => by
    cases r with
    | ws _ => exact h
    | _ => simp [RouteM.mapResponse, Db.Workflow.Of.map, RouteResult.mapResponse, ResultCommandsHold, atResult]
  | .query _ _, h => fun o ho => ResultCommandsHold.mapResponse f (h o ho)
  | .watch _ _, h => fun o ho => ResultCommandsHold.mapResponse f (h o ho)
  | .txn _ _, h => ⟨h.1, fun o => ResultCommandsHold.mapResponse f (h.2 o)⟩
  | .call _ _ _, h => fun r => ResultCommandsHold.mapResponse f (h r)
  | .offload _ _, h => fun b => ResultCommandsHold.mapResponse f (h b)

theorem CommandsHold.bind.{w'} {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    {Allowed : ∀ {β : Type}, Cmd β → Prop} {α : Type w} {α' : Type w'}
    {p : RouteM.Of S E Cmd C A L α} {k : α → RouteM.Of S E Cmd C A L α'}
    (hp : CommandsHold Allowed p) (hk : ∀ a, CommandsHold Allowed (k a)) :
    CommandsHold Allowed (p.bind k) := by
  induction p with
  | done a => exact hk a
  | query _ _ ih => exact fun o ho => ih o (hp o ho)
  | watch _ _ ih => exact fun o ho => ih o (hp o ho)
  | txn _ _ ih => exact ⟨hp.1, fun o => ih o (hp.2 o)⟩
  | call _ _ _ ih => exact fun r => ih r (hp r)
  | offload _ _ ih => exact fun b => ih b (hp b)

theorem CommandsHold.bindFrom.{w'} {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    {Allowed : ∀ {β : Type}, Cmd β → Prop} {α : Type w} {α' : Type w'} {e : Effects}
    {p : RouteM.Of S E Cmd C A L α} {k : Effects → α → RouteM.Of S E Cmd C A L α'}
    (hp : CommandsHold Allowed p) (hk : ∀ e a, CommandsHold Allowed (k e a)) :
    CommandsHold Allowed (HandlerM.bindFrom e p k) := by
  induction p generalizing e with
  | done a => exact hk e a
  | query _ _ ih => exact fun o ho => ih o (hp o ho)
  | watch _ _ ih => exact fun o ho => ih o (hp o ho)
  | txn _ _ ih => exact ⟨hp.1, fun o => ih o (hp.2 o)⟩
  | call _ _ _ ih => exact fun r => ih r (hp r)
  | offload _ _ ih => exact fun b => ih b (hp b)

theorem ResultCommandsHold.bind {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    {Allowed : ∀ {β : Type}, Cmd β → Prop} {α : Type w}
    {p : RouteM.Of S E Cmd C A L α} {k : α → RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)}
    (hp : CommandsHold Allowed p) (hk : ∀ a, ResultCommandsHold Allowed (k a)) :
    ResultCommandsHold Allowed (p.bind k) := by
  induction p with
  | done a => exact hk a
  | query _ _ ih => exact fun o ho => ih o (hp o ho)
  | watch _ _ ih => exact fun o ho => ih o (hp o ho)
  | txn _ _ ih => exact ⟨hp.1, fun o => ih o (hp.2 o)⟩
  | call _ _ _ ih => exact fun r => ih r (hp r)
  | offload _ _ ih => exact fun b => ih b (hp b)

/-- Every read-only `ReadRouteM.Of` (`Cmd = Db.NoCmd`) lifted to `Cmd` vacuously satisfies
`CommandsHold Allowed` for every predicate `Allowed`. -/
theorem CommandsHold.ofRead {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type}
    (Allowed : ∀ {β : Type}, Cmd β → Prop) {α : Type w}
    (f : ∀ {β : Type}, Db.NoCmd β → Cmd β := fun c => nomatch c) :
    ∀ p : ReadRouteM.Of S E C A L α, CommandsHold Allowed (p.mapCmd f)
  | .done _ => trivial
  | .query _ k => fun o _ => CommandsHold.ofRead Allowed f (k o)
  | .watch _ k => fun o _ => CommandsHold.ofRead Allowed f (k o)
  | .txn c _ => nomatch c
  | .call _ _ k => fun r => CommandsHold.ofRead Allowed f (k r)
  | .offload _ k => fun b => CommandsHold.ofRead Allowed f (k b)

end RouteM

/-! ### `CommandsHold` of a handler's program -/

namespace HandlerM

variable {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
  {Allowed : ∀ {β : Type}, Cmd β → Prop}

theorem commandsHold_pure {α : Type w} (a : α) :
    RouteM.CommandsHold Allowed (run (pure a : HandlerM.Of S E Cmd C A L α)) := trivial

theorem commandsHold_fail {α : Type w} (fault : StoreFault) :
    RouteM.CommandsHold Allowed (run (fail fault : HandlerM.Of S E Cmd C A L α)) := trivial

theorem commandsHold_andThen.{w'} {α : Type w} {β : Type w'} {m : HandlerM.Of S E Cmd C A L α}
    {f : α → HandlerM.Of S E Cmd C A L β}
    (hm : RouteM.CommandsHold Allowed (run m))
    (hf : ∀ a, RouteM.CommandsHold Allowed (run (f a))) :
    RouteM.CommandsHold Allowed (run (andThen m f)) :=
  RouteM.CommandsHold.bind hm fun
    | .ok a => hf a
    | .error _ => trivial

theorem commandsHold_bind {α β : Type w} {m : HandlerM.Of S E Cmd C A L α}
    {f : α → HandlerM.Of S E Cmd C A L β}
    (hm : RouteM.CommandsHold Allowed (run m))
    (hf : ∀ a, RouteM.CommandsHold Allowed (run (f a))) :
    RouteM.CommandsHold Allowed (run (m >>= f)) :=
  commandsHold_andThen hm hf

theorem commandsHold_streamResponse (status : Nat) (headers : List (String × String))
    (chunks : List ByteArray) :
    RouteM.CommandsHold Allowed (run (streamResponse status headers chunks : HandlerM.Of S E Cmd C A L _)) :=
  trivial

theorem commandsHold_streamPullResponse (status : Nat) (headers : List (String × String))
    (source : StreamSource C A) :
    RouteM.CommandsHold Allowed
      (run (streamPullResponse status headers source : HandlerM.Of S E Cmd C A L _)) :=
  trivial

theorem commandsHold_monadLift {α : Type w} {p : RouteM.Of S E Cmd C A L α}
    (h : RouteM.CommandsHold Allowed p) :
    RouteM.CommandsHold Allowed (run (monadLift p : HandlerM.Of S E Cmd C A L α)) :=
  RouteM.CommandsHold.map _ h

theorem commandsHold_query {β : Type} (q : QueryM S E β) :
    RouteM.CommandsHold Allowed (run (query q : HandlerM.Of S E Cmd C A L _)) := fun _ _ => trivial

theorem commandsHold_total {β : Type} (q : QueryM S Empty β) :
    RouteM.CommandsHold Allowed (run (total q : HandlerM.Of S E Cmd C A L _)) :=
  fun o _ => by cases o <;> trivial

/-- A handler's command holds when it is allowed: the one place a write enters a handler. -/
theorem commandsHold_cmd {R : Type} {c : Cmd R} (h : Allowed c) :
    RouteM.CommandsHold Allowed (run (cmd c : HandlerM.Of S E Cmd C A L _)) := ⟨h, fun _ => trivial⟩

theorem commandsHold_randomBytes (n : Nat) :
    RouteM.CommandsHold Allowed (run (randomBytes n : HandlerM.Of S E Cmd C A L _)) :=
  fun _ => trivial

theorem commandsHold_compute {β : Type} (f : Unit → β) :
    RouteM.CommandsHold Allowed (run (compute f : HandlerM.Of S E Cmd C A L β)) := fun _ => trivial

theorem commandsHold_mem {β : Type} (op : L β) :
    RouteM.CommandsHold Allowed (run (mem op : HandlerM.Of S E Cmd C A L β)) := fun _ => trivial

theorem commandsHold_call (request : C) (deadline_ms : Nat) :
    RouteM.CommandsHold Allowed (run (call request deadline_ms : HandlerM.Of S E Cmd C A L _)) :=
  fun _ => trivial

theorem commandsHold_live {β : Type} (request : Request) (q : QueryM S E β)
    {Allowed : ∀ {R : Type}, Db.NoCmd R → Prop}
    {k : Except E (β × LiveToken) → HandlerM.Of S E Db.NoCmd C A L Response}
    (hk : ∀ r, RouteM.CommandsHold Allowed (run (k r))) :
    RouteM.CommandsHold Allowed (run (live request q k)) := fun o _ => by
  cases o with
  | ok a => exact fun tok => RouteM.CommandsHold.map _ (hk _)
  | aborted e => exact hk _
  | failed _ | unknown _ => trivial

theorem commandsHold_liveTotal {β : Type} (request : Request) (q : QueryM S Empty β)
    {Allowed : ∀ {R : Type}, Db.NoCmd R → Prop}
    {k : β → LiveToken → HandlerM.Of S E Db.NoCmd C A L Response}
    (hk : ∀ a tok, RouteM.CommandsHold Allowed (run (k a tok))) :
    RouteM.CommandsHold Allowed (run (liveTotal request q k)) :=
  commandsHold_live request _ fun
    | .ok (a, tok) => hk a tok
    | .error _ => trivial

/-- The program an endpoint runs for a handler issues the handler's commands and no other. -/
theorem commandsHold_answer {R : Type r} [RouteEnd S E Cmd C A L R]
    (formatError : Request → Nat → String → Response) (request : Request)
    {m : HandlerM.Of S E Cmd C A L R} (h : RouteM.CommandsHold Allowed (run m)) :
    RouteM.CommandsHold Allowed (answer (Cmd := Cmd) formatError request m) :=
  RouteM.CommandsHold.bindFrom h fun _ _ => trivial

end HandlerM

/-- What `run` is called on by `guard` against a scheme resolved by the database query `q`: a user
`q` answers, asked of the credential the request carries (`RouteM.Answers`), with that
credential's source and form token. -/
def AuthScheme.Resolves {S E : Type} [DbState S] {U Cred : Type}
    (q : Cred → Auth.Source → QueryM S E (Option U)) (extracted : Option (AuthenticatedAs Cred))
    (a : AuthenticatedAs U) : Prop :=
  ∃ raw, extracted = some raw ∧ a.source = raw.source ∧ a.csrfToken = raw.csrfToken ∧
    RouteM.Answers (q raw.user raw.source) (.ok (some a.user))

/-- **Whom a query-resolved scheme admits is whom its credential names**, when the query answers,
on every state, only a user the credential names (`Names`): the one obligation an application
proves of its resolve query, for a theorem that commands run as the caller. A query that looks the
credential up by key checks the row it reads is the credential's. -/
theorem AuthScheme.Resolves.names {S E : Type} [DbState S] {U Cred : Type}
    {q : Cred → Auth.Source → QueryM S E (Option U)} {extracted : Option (AuthenticatedAs Cred)}
    {a : AuthenticatedAs U} (h : AuthScheme.Resolves q extracted a) {Names : Cred → U → Prop}
    (hq : ∀ c src m (db : S) u, (q c src).runQuery m db = .ok (some u) → Names c u) :
    ∃ raw, extracted = some raw ∧ Names raw.user a.user := by
  obtain ⟨raw, hex, -, -, m, db, hrun⟩ := h
  exact ⟨raw, hex, hq _ _ m db _ hrun⟩

/-- **Whom `AuthScheme.admittedBy` names, by answers a store may give, the scheme `Resolves`**: the
two say one thing, one by a store's answers and one by what `guard` runs a route as. -/
theorem AuthScheme.resolves_of_admittedBy {S E : Type} [DbState S] {U Cred : Type}
    {scheme : AuthScheme S U E Cred} {q : Cred → Auth.Source → QueryM S E (Option U)}
    (hdb : scheme.resolve = .db q) {answer : ∀ {β : Type}, QueryM S E β → Db.Outcome E β}
    (hans : ∀ {β : Type} (q' : QueryM S E β), RouteM.Answers q' (answer q')) {req : Request}
    {a : AuthenticatedAs U} (h : scheme.admittedBy answer req = some a) :
    AuthScheme.Resolves q (scheme.extract req) a := by
  rw [AuthScheme.admittedBy_db hdb] at h
  obtain ⟨raw, hex, hres⟩ := Option.bind_eq_some_iff.mp h
  have hq := hans (q raw.user raw.source)
  unfold AuthenticatedAs.resolved at hres
  split at hres
  · rename_i u hu
    cases hres
    exact ⟨raw, hex, rfl, rfl, hu ▸ hq⟩
  · cases hres

/-- `guard` preserves `RouteM.CommandsHold`: when `scheme.resolve.isDb = false`, `run` is only
called on `scheme.resolvePure extracted` passing `authz` (or `none` when `authMode = .any`); when
`scheme.resolve = .db q`, `run` is called on `some a'` with `authz a'.user = true` and `a'.user`
what `q` answers for the extracted credential (`AuthScheme.Resolves`), or on
`none`. A theorem that commands run as the caller then needs of `q` only that it answers the user
the credential names. -/
theorem guard_commandsHold {S E : Type} [DbState S] {Cmd : Type → Type v} {U Cred Env C A : Type} {L : Type → Type}
    (scheme : AuthScheme S U E Cred) (authMode : AuthMode) (policy : RoutePolicy) (authz : U → Bool)
    (formatErr : Request → Nat → String → Response) (ctx : Ctx Env)
    (extracted : Option (AuthenticatedAs Cred))
    (run : Option (AuthenticatedAs U) → RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L))
    (Allowed : ∀ {β : Type}, Cmd β → Prop)
    (hrun : ∀ auth',
      (scheme.resolve.isDb = false → auth' = scheme.resolvePure extracted) →
      (authMode = .required → ∃ a, auth' = some a ∧ authz a.user = true) →
      (∀ a, auth' = some a → authz a.user = true) →
      (∀ q a, scheme.resolve = .db q → auth' = some a → AuthScheme.Resolves q extracted a) →
      RouteM.CommandsHold Allowed (run auth')) :
    RouteM.CommandsHold Allowed (guard scheme authMode policy authz formatErr ctx extracted run) := by
  have hcheck : RouteM.CommandsHold Allowed
      (guard.checkAuth scheme authMode policy authz formatErr ctx extracted run) := by
    unfold guard.checkAuth
    split
    · trivial
    · rename_i hnotReqFail
      split
      · trivial
      · cases hres : scheme.resolve with
        | pure toUser =>
          dsimp only
          cases ha : extracted.bind (fun x => x.narrow toUser) with
          | none =>
            have hnotReq : authMode ≠ .required := by
              intro hr
              apply hnotReqFail
              unfold AuthScheme.verifyExtracted
              rw [hres]; dsimp only; rw [ha, hr]; simp
            dsimp only [guard.finalize]
            exact RouteM.CommandsHold.mapResponse _
              (hrun none (fun _ => by unfold AuthScheme.resolvePure; rw [hres]; dsimp only; exact ha.symm)
                (fun hr => absurd hr hnotReq) (fun _ h => by cases h) (fun _ _ h => by simp [hres] at h))
          | some a =>
            dsimp only
            by_cases hz : authz a.user = true
            · simp only [hz, ↓reduceIte, guard.finalize]
              exact RouteM.CommandsHold.mapResponse _
                (hrun (some a) (fun _ => by unfold AuthScheme.resolvePure; rw [hres]; dsimp only; exact ha.symm)
                  (fun _ => ⟨a, rfl, hz⟩) (fun _ h => by cases h; exact hz) (fun _ _ h => by simp [hres] at h))
            · have hzf : authz a.user = false := Bool.eq_false_iff.mpr hz
              simp only [hzf]; trivial
        | db q =>
          dsimp only
          have hnone : authMode ≠ .required → RouteM.CommandsHold Allowed
              (guard.finalize scheme policy ctx (run none)) := fun hnotReq =>
            RouteM.CommandsHold.mapResponse _
              (hrun none (fun h => by simp [AuthResolver.isDb, hres] at h)
                (fun hr => absurd hr hnotReq) (fun _ h => by cases h) (fun _ _ _ h => by cases h))
          by_cases hanon : authMode = .anon
          · simp only [hanon, beq_self_eq_true, ↓reduceIte]
            exact hnone (by rw [hanon]; nofun)
          have hna : (authMode == .anon) = false := by simpa using hanon
          simp only [hna, Bool.false_eq_true, ↓reduceIte]
          cases hex : extracted with
          | none =>
            have hnotReq : authMode ≠ .required := by
              intro hr
              apply hnotReqFail
              unfold AuthScheme.verifyExtracted
              rw [hres]; dsimp only; rw [hex, hr]; simp
            exact hnone hnotReq
          | some raw =>
            dsimp only [RouteM.CommandsHold]
            intro o ho
            have hrest : ∀ o', o' = Db.Outcome.ok none ∨ (∃ e, o' = Db.Outcome.aborted e) →
                RouteM.CommandsHold Allowed
                  (guard.afterDbCheck scheme authMode policy authz formatErr ctx run raw o') := by
              rintro o' (rfl | ⟨e, rfl⟩) <;> simp only [guard.afterDbCheck] <;>
                cases hm : authMode <;> first | trivial | exact hnone (by rw [hm]; nofun)
            cases o with
            | ok val =>
              cases val with
              | none => exact hrest _ (.inl rfl)
              | some u =>
                simp only [guard.afterDbCheck]
                by_cases hz : authz u = true
                · simp only [hz, ↓reduceIte, guard.finalize]
                  exact RouteM.CommandsHold.mapResponse _
                    (hrun (some { user := u, source := raw.source, csrfToken := raw.csrfToken })
                      (fun h => by simp [AuthResolver.isDb, hres] at h)
                      (fun _ => ⟨_, rfl, hz⟩) (fun _ h => by cases h; exact hz)
                      (fun q' _ hq' h => by
                        rw [hres, AuthResolver.db.injEq] at hq'
                        subst hq'; cases h
                        exact ⟨raw, hex, rfl, rfl, ho⟩))
                · have hzf : authz u = false := Bool.eq_false_iff.mpr hz
                  simp only [hzf]; trivial
            | aborted e => exact hrest _ (.inr ⟨e, rfl⟩)
            | failed _ | unknown _ =>
              simp only [guard.afterDbCheck]
              cases hm : authMode with
              | any | required => trivial
              | anon | anyRead => exact hnone (by rw [hm]; nofun)
  unfold guard
  cases hmb : policy.body_max with
  | none => exact hcheck
  | some limit =>
    dsimp only
    by_cases hsz : limit < ctx.request.body.size
    · simp only [hsz, ↓reduceIte]; trivial
    · simp only [hsz, ↓reduceIte]; exact hcheck

end Lanes.Http
