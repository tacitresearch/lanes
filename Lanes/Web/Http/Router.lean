/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Moment
public import Lanes.Db.LiveCodec
public import Lanes.Db.Program
public import Lanes.Db.Retry
public import Lanes.Lib.RateLimit.Table
public import Lanes.Web.Auth.Token
public import Lanes.Web.Html.Basic
public import Lanes.Web.Html.Form
public import Lanes.Web.Html.Htmx
public import Lanes.Web.Http.Cookie
public import Lanes.Web.Http.Cors
public import Lanes.Web.Http.Flash
public import Lanes.Web.Http.Gate
public import Lanes.Web.Http.Negotiate
public import Lanes.Web.Http.Ops
public import Lanes.Web.Http.Route
public import Lanes.Web.Http.Static
public import Lanes.Web.Http.TrustedProxy
public import Lanes.Web.Http.WebSocketOrigin
public import Lanes.Web.Http.WebSocketSession

/-!
Unified effect-algebra HTTP & WebSocket router (`Lanes.Http.Effect`):
- Capability-typed authentication (`AuthenticatedAs`), `AnonCsrf`, `RoutePolicy`, `RateLimitPolicy`,
  request context (`Ctx`), `AuthScheme`, `guard`, and `finalizeResponse`,
- `RouteEff Q Cmd Ext E α` (`pure`, `query`, `liveQuery`, `txn`, `hashPassword`, `verifyPassword`,
  `randomBytes`, `httpCall`, terminal `stream`/`streamPull`/`ws`, and optional `ext`),
  universe-polymorphic over `Q : Type → Type u` and `Cmd : Type → Type v` (so `QueryM Db : Type → Type 1`
  and `TxnM Db : Type → Type 1` pass directly with zero boxing) and preserving all 4 `Db.Outcome E β`
  outcomes (`.ok`, `.aborted e`, `.failed why` [503], `.unknown why` [504]),
- Mounted `SubRouter`s each owning their own `AuthScheme` (with optional DB-backed session
  revocation `checkDb` and composable AuthZ narrowing `U → Option Role`), `Cors`, `RateLimit`,
  security headers + flash clearing (`finalizeResponse`), middleware, and error formatter, while
  preserving typed `TypedRoute.link` prefixes,
- First-class typed WebSocket endpoints inheriting `AuthScheme`, CSWSH origin checks, DB
  pre-upgrade authorization, and per-socket correlated DB calls admitted, completed and expired by
  the one pure `WsCalls` machine that `Loopback` and production both run,
- Automatic `405 Method Not Allowed` (`Allow`), `TrailingSlashPolicy` (`strict | strip | redirect`),
  `Accept` negotiation, trusted-proxy client resolution, single-pass multipart parsing, plain HTML
  `Form.overrideMethod`, and
- Pure deterministic `Loopback` executing the entire effect algebra and WebSocket sessions with
  zero sockets and 100% header/finalizer parity with production `Web/IO/Router.lean`.

Soundness theorems are proved in `Lanes/Web/Http/RouterSound.lean`.
-/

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

/-! ## `Db.Outcome` HTTP response helpers -/

/-- Map a 4-way `Db.Outcome E α` to an HTTP `Response`:
- `.ok a` → `onOk a`
- `.aborted e` → `onAborted e` (typically `4xx` domain error; transaction rolled back)
- `.failed _` → `503` (retryable infrastructure failure; did not commit)
- `.unknown _` → `504` (outcome unknown; may have committed) -/
def _root_.Lanes.Db.Outcome.toResponse {E α : Type} (res : Db.Outcome E α)
    (onOk : α → Response) (onAborted : E → Response)
    (onFailed : Db.Failure → Response := fun _ => Response.text "temporary error, please try again\n" 503)
    (onUnknown : String → Response := fun _ => Response.text "request outcome unknown\n" 504) :
    Response :=
  match res with
  | .ok a => onOk a
  | .aborted e => onAborted e
  | .failed why => onFailed why
  | .unknown why => onUnknown why

/-! ## Live tokens, outbound HTTP, pull streams, and first-class WebSockets -/

/-- Live subscription token minted for `.liveQuery` routes. -/
structure LiveToken where
  topic : String
  version : Nat
  token : Option String := none
  versionHeader : Option String := none
  rewatch : Bool := true
  deriving DecidableEq, Repr

/-- Attach `lanes-live` (`Http.Live.tokenHeader`), `lanes-version`, and `lanes-rewatch` headers
from a minted `LiveToken` when not already present on `resp`. -/
def LiveToken.applyHeaders (tok : LiveToken) (resp : Response) : Response :=
  let r := match tok.token with
    | some t =>
      let r1 := if (resp.header? "lanes-live").isSome then resp else resp.withHeader "lanes-live" t
      if (r1.header? "lanes-rewatch").isSome then r1
      else r1.withHeader "lanes-rewatch" (if tok.rewatch then "1" else "0")
    | none => resp
  match tok.versionHeader with
  | some v => if (r.header? "lanes-version").isSome then r else r.withHeader "lanes-version" v
  | none => r

/-- Allows `<div id="counter" live={(Routes.count, tok?)}>` in HTML templates. -/
instance {β : Type} : ToAttr (TypedRoute Unit β × Option LiveToken) where
  toAttr _ pair :=
    Hx.liveRegion pair.1 () (pair.2.bind (·.token)) (pair.2.bind (·.versionHeader))

/-- Allows `<div id="room" live={(Routes.room, roomId, tok?)}>` in HTML templates. -/
instance {α β : Type} : ToAttr (TypedRoute α β × α × Option LiveToken) where
  toAttr _ triple :=
    Hx.liveRegion triple.1 triple.2.1 (triple.2.2.bind (·.token)) (triple.2.2.bind (·.versionHeader))

/-- Outbound HTTP request performed by `.httpCall` inside `RouteEff`. -/
structure OutboundHttpReq where
  method : Method := .get
  url : String
  headers : List (String × String) := []
  body : ByteArray := .empty
  deriving DecidableEq, Repr

/-- Outbound HTTP response returned to `.httpCall` continuations. -/
structure OutboundHttpResp where
  status : Nat
  headers : List (String × String) := []
  body : ByteArray := .empty
  deriving DecidableEq, Repr

/-- Empty extension functor (`fun _ => Empty`) used by default in `RouteEff` / `Router`. -/
abbrev NoExt : Type → Type := fun _ => Empty

/-- One step of a pull-based stream producer (`O(1)` RAM streaming). Supports both pure generators
and effectful pulls via `Ext` (e.g. S3 chunks, LLM tokens, progress feeds). -/
inductive PullStep (Ext : Type → Type) (S : Type) : Type 1 where
  | done
  | yield (chunk : ByteArray) (next : S)
  | ext {β : Type} (op : Ext β) (k : β → PullStep Ext S)

/-- Pull-based chunk producer (`O(1)` RAM): keeps only its state `State` and produces one chunk at
a time when pulled by `Cores` or `Loopback`. -/
structure StreamSource (Ext : Type → Type := NoExt) : Type 1 where
  State : Type
  init : State
  step : State → PullStep Ext State

namespace StreamSource

/-- Build a pure `O(1)`-RAM pull-based stream source from an initial state and step function. -/
def pure {Ext : Type → Type} (S : Type) (init : S) (next : S → Option (ByteArray × S)) :
    StreamSource Ext where
  State := S
  init := init
  step s := match next s with | some (chunk, s') => .yield chunk s' | none => .done

/-- Wrap a pre-materialized `List ByteArray` as a pull-based `StreamSource`. -/
def ofList {Ext : Type → Type} (chunks : List ByteArray) : StreamSource Ext :=
  StreamSource.pure (List ByteArray) chunks fun
    | [] => none
    | c :: rest => some (c, rest)

/-- Interpret one `PullStep` purely using `runExt`. -/
def evalStep {Ext : Type → Type} {S : Type} (runExt : ∀ {β : Type}, Ext β → β) :
    PullStep Ext S → Option (ByteArray × S)
  | .done => none
  | .yield chunk next => some (chunk, next)
  | .ext op k => evalStep runExt (k (runExt op))

def drainGo {Ext : Type → Type} {S : Type} (runExt : ∀ {β : Type}, Ext β → β)
    (step : S → PullStep Ext S) : Nat → S → ByteArray → ByteArray
  | 0, _, acc => acc
  | n + 1, s, acc =>
    match evalStep runExt (step s) with
    | none => acc
    | some (chunk, s') => drainGo runExt step n s' (acc ++ chunk)

/-- Drain a `StreamSource` purely up to `maxChunks` chunks (used by `Loopback`). -/
def drain {Ext : Type → Type} (runExt : ∀ {β : Type}, Ext β → β) (src : StreamSource Ext)
    (maxChunks : Nat := 100000) : ByteArray :=
  drainGo runExt src.step maxChunks src.init ByteArray.empty

end StreamSource

/-- An effect produced by a first-class WebSocket endpoint on open, on a message, or on disconnect.
Every DB call carries an explicit correlation id (`corrId : ReqId`) admitted through `WsCalls`
and preserves all 4 `Db.Outcome E` outcomes. -/
inductive WsAction (Q : Type → Type u) (Cmd : Type → Type v) (E : Type := String) :
    Type (max 1 u v) where
  | send (msg : WebSocket.Message)
  | close (code : Nat := 1000) (reason : String := "")
  | query {β : Type} (corrId : ReqId) (q : Q β) (onResult : Db.Outcome E β → List WebSocket.Message)
  | txn {R : Type} (corrId : ReqId) (c : Cmd R) (onResult : Db.Outcome E R → List WebSocket.Message)

/-- A socket's correlated DB calls in flight, each with its deadline. `Loopback` and production
(`Lanes/Web/IO/Router.lean`) both decide admission, completion and expiry here. -/
structure WsCalls where
  /-- `(corrId, deadline_ms)` of each call in flight. -/
  inFlight : List (ReqId × Nat) := []

def WsCalls.has (calls : WsCalls) (corrId : ReqId) : Bool := calls.inFlight.any (·.1 == corrId)

/-- Admit the call `corrId` at `now_ms`. `false`: `gate.maxPending` calls are in flight, or one
under `corrId` is; the socket is told `wsBusy corrId`. -/
def WsCalls.admit (gate : GateConfig) (now_ms : Nat) (calls : WsCalls) (corrId : ReqId) :
    Bool × WsCalls :=
  if calls.has corrId || gate.maxPending ≤ calls.inFlight.length then (false, calls)
  else (true, { inFlight := (corrId, now_ms + gate.requestTimeout_ms) :: calls.inFlight })

/-- The call `corrId` has its result. `false`: it is no longer in flight (it expired), and its
result is dropped. -/
def WsCalls.complete (calls : WsCalls) (corrId : ReqId) : Bool × WsCalls :=
  if calls.has corrId then (true, { inFlight := calls.inFlight.filter (·.1 != corrId) })
  else (false, calls)

/-- The calls whose deadline has passed at `now_ms`, which are in flight no more. -/
def WsCalls.expire (now_ms : Nat) (calls : WsCalls) : List ReqId × WsCalls :=
  let (due, keep) := calls.inFlight.partition (·.2 ≤ now_ms)
  (due.map (·.1), { inFlight := keep })

/-- What a socket is sent when its call `corrId` is not admitted. -/
def wsBusy (corrId : ReqId) : WebSocket.Message := .text s!"ws-busy:{corrId}"

/-- First-class typed WebSocket endpoint with per-connection typed state `S` executed inside
`Router`, inheriting the owning `SubRouter`'s `AuthScheme`, CSWSH `OriginPolicy`, and DB
pre-upgrade authorization (`onConnect`). Session limits are the server's
(`EffectOptions.wsConfig`). -/
structure WsEndpoint (Q : Type → Type u) (Cmd : Type → Type v) (S : Type := String)
    (E : Type := String) : Type (max 1 u v) where
  subprotocol : Option String := none
  /-- Origin policy for browser WebSocket upgrades; `.inherit` uses the owning `SubRouter`'s
  `auth.origin` and fails closed when unset. -/
  origin : WebSocket.OriginPolicy := .inherit
  /-- How many correlated DB calls this socket may have in flight, and how long each may take
  (`WsCalls`). -/
  gate : GateConfig := {}
  /-- DB pre-upgrade authorization hook: `some initState` accepts the upgrade (`101`), `none`
  refuses with `403`. -/
  onConnect : Q (Option S)
  /-- What the socket does once accepted, before any message: subscribe, greet. -/
  onOpen : S → List (WsAction Q Cmd E) := fun _ => []
  /-- Pure per-message state transition receiving current state `S` and decoded WS message,
  returning updated state `S` and emitted `WsAction`s. -/
  onMessage : S → WebSocket.Message → S × List (WsAction Q Cmd E) := fun s _ => (s, [])
  /-- Pure disconnect hook invoked when the socket closes, receiving its final state `S`. -/
  onDisconnect : S → List (WsAction Q Cmd E) := fun _ => []

/-- Convenience constructor for stateless `String`-tagged WebSocket endpoints. -/
def WsEndpoint.stateless {Q : Type → Type u} {Cmd : Type → Type v} {E : Type}
    (onConnect : Q (Option String))
    (onMessage : String → WebSocket.Message → List (WsAction Q Cmd E))
    (onDisconnect : String → List (WsAction Q Cmd E) := fun _ => [])
    (subprotocol : Option String := none)
    (origin : WebSocket.OriginPolicy := .inherit)
    (gate : GateConfig := {}) : WsEndpoint Q Cmd String E where
  subprotocol := subprotocol
  origin := origin
  gate := gate
  onConnect := onConnect
  onMessage s m := (s, onMessage s m)
  onDisconnect := onDisconnect

/-- Check CSWSH origin policy against the owning sub-router's origin (failing closed when
`.inherit` resolves with `routerOrigin = none`). -/
def WsEndpoint.checkOrigin {Q : Type → Type u} {Cmd : Type → Type v} {S E : Type}
    (ep : WsEndpoint Q Cmd S E) (routerOrigin : Option String) (req : Request) : Bool :=
  match ep.origin.resolve routerOrigin with
  | .allowAny => true
  | .exact orig => req.sameOrigin orig
  | .inherit => false

/-- Whether `req` asks to switch to WebSocket. Only such a request may be answered `101`. -/
def isWsUpgrade (req : Request) : Bool :=
  req.method == .get && (req.header? "upgrade").any (·.toLower == "websocket")

/-- The answer to a request for a WebSocket route that does not ask to switch, in `Loopback` and
production alike: `onConnect` does not run and no socket is opened. -/
def wsUpgradeRequired (post : Response → Response) : Response :=
  post ((Response.text "upgrade required\n" 426).withHeader "upgrade" "websocket")

/-- Shared pure WS `onConnect` outcome classifier used by BOTH `Loopback` and production
`Web/IO/Router.lean`, guaranteeing identical status/CORS/security/middleware headers. -/
def wsConnectOutcome {E S : Type} (post : Response → Response) :
    Db.Outcome E (Option S) → Except Response S
  | .ok (some st) => .ok st
  | .ok none | .aborted _ => .error (post (Response.text "ws rejected\n" 403))
  | .failed _ => .error (post (Response.text "temporary error, please try again\n" 503))
  | .unknown _ => .error (post (Response.text "request outcome unknown\n" 504))

/-- Shared pure WS `101` accept response builder used by BOTH `Loopback` and production
`Web/IO/Router.lean`, applying CORS/middleware/finalizer headers uniformly. -/
def wsAcceptResponse {Q : Type → Type u} {Cmd : Type → Type v} {S E : Type}
    (handler : WsEndpoint Q Cmd S E) (post : Response → Response) : Response :=
  post (WebSocket.accept handler.subprotocol)

/-! ## Offload operations, terminal `RouteResult`, and lawful `RouteEff` effect algebra -/

/-- Operations executed off the core event loop (CPU-bound crypto, CSPRNG, outbound HTTP, or
application-defined `Ext` effects). -/
inductive OffloadOp (Ext : Type → Type := NoExt) : Type → Type 1 where
  | hashPassword (password : String) : OffloadOp Ext String
  | verifyPassword (password storedHash : String) : OffloadOp Ext Bool
  | randomBytes (n : Nat) : OffloadOp Ext ByteArray
  | httpCall (req : OutboundHttpReq) : OffloadOp Ext (Except String OutboundHttpResp)
  | ext {β : Type} (op : Ext β) : OffloadOp Ext β

/-- Terminal result of an HTTP or WebSocket route handler. Separated from `RouteEff` so
`RouteEff.bind` is a lawful monad that never silently drops continuations. -/
inductive RouteResult (Q : Type → Type u) (Cmd : Type → Type v)
    (Ext : Type → Type := NoExt) (E : Type := String) : Type (max 1 u v) where
  | response (resp : Response)
  | stream (status : Nat) (headers : List (String × String)) (chunks : List ByteArray)
  | streamPull (status : Nat) (headers : List (String × String)) (source : StreamSource Ext)
  | ws {S : Type} (handler : WsEndpoint Q Cmd S E) (post : Response → Response := id)

instance {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type} :
    Coe Response (RouteResult Q Cmd Ext E) where
  coe := .response

/-- Apply response post-processing `f` (security headers, flash clearing, middleware, CORS)
uniformly across `.response`, `.stream`, `.streamPull`, and `.ws`. -/
def RouteResult.mapResponse {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type}
    (f : Response → Response) :
    RouteResult Q Cmd Ext E → RouteResult Q Cmd Ext E
  | .response r => .response (f r)
  | .stream s hs cs =>
    let r := f { status := s, headers := hs, body := ByteArray.empty }
    .stream r.status r.headers cs
  | .streamPull s hs src =>
    let r := f { status := s, headers := hs, body := ByteArray.empty }
    .streamPull r.status r.headers src
  | .ws h post => .ws h (fun r => f (post r))

/-- Unified universe-polymorphic effect algebra for all HTTP and WebSocket routes:
- `.pure`, `.query`, `.liveQuery`, `.txn`, and `.offload` (all composable; lawful `Monad`),
- Terminal leaves (`Response`, streaming, WebSockets) live in `RouteResult`. -/
inductive RouteEff (Q : Type → Type u) (Cmd : Type → Type v)
    (Ext : Type → Type := NoExt) (E : Type := String) :
    Type w → Type (max 1 u v w) where
  | pure {α : Type w} (a : α) : RouteEff Q Cmd Ext E α
  | query {α : Type w} {β : Type} (q : Q β) (k : Db.Outcome E β → RouteEff Q Cmd Ext E α) :
      RouteEff Q Cmd Ext E α
  | liveQuery {α : Type w} {β : Type} (q : Q β) (topic : String)
      (k : Db.Outcome E β → Option LiveToken → RouteEff Q Cmd Ext E α) :
      RouteEff Q Cmd Ext E α
  | txn {α : Type w} {R : Type} (c : Cmd R) (k : Db.Outcome E R → RouteEff Q Cmd Ext E α) :
      RouteEff Q Cmd Ext E α
  | offload {α : Type w} {β : Type} (op : OffloadOp Ext β) (k : β → RouteEff Q Cmd Ext E α) :
      RouteEff Q Cmd Ext E α

namespace RouteEff

def bind {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type}
    {α : Type w₁} {β : Type w₂} :
    RouteEff Q Cmd Ext E α → (α → RouteEff Q Cmd Ext E β) → RouteEff Q Cmd Ext E β
  | .pure a, f => f a
  | .query q k, f => .query q fun r => bind (k r) f
  | .liveQuery q t k, f => .liveQuery q t fun r tok => bind (k r tok) f
  | .txn c k, f => .txn c fun r => bind (k r) f
  | .offload op k, f => .offload op fun r => bind (k r) f

def map {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type}
    {α : Type w₁} {β : Type w₂} (f : α → β) :
    RouteEff Q Cmd Ext E α → RouteEff Q Cmd Ext E β
  | .pure a => .pure (f a)
  | .query q k => .query q fun r => map f (k r)
  | .liveQuery q t k => .liveQuery q t fun r tok => map f (k r tok)
  | .txn c k => .txn c fun r => map f (k r)
  | .offload op k => .offload op fun r => map f (k r)

instance {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type} :
    Monad (RouteEff.{u, v, w} Q Cmd Ext E) where
  pure := RouteEff.pure
  bind := RouteEff.bind

/-- Apply response post-processing `f` to every terminal `RouteResult` produced by the effect. -/
def mapResponse {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type}
    (f : Response → Response) :
    RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E) →
      RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E)
  | .pure r => .pure (r.mapResponse f)
  | .query q k => .query q fun r => mapResponse f (k r)
  | .liveQuery q t k => .liveQuery q t fun r tok => mapResponse f (k r tok)
  | .txn c k => .txn c fun r => mapResponse f (k r)
  | .offload op k => .offload op fun r => mapResponse f (k r)

def respond {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type}
    (resp : Response) : RouteEff Q Cmd Ext E Response :=
  .pure resp

def runQuery {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E β : Type}
    (q : Q β) : RouteEff Q Cmd Ext E (Db.Outcome E β) :=
  .query q .pure

def runLiveQuery {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E β : Type}
    (q : Q β) (topic : String) : RouteEff Q Cmd Ext E (Db.Outcome E β × Option LiveToken) :=
  .liveQuery q topic fun r tok => .pure (r, tok)

def runTxn {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E R : Type}
    (c : Cmd R) : RouteEff Q Cmd Ext E (Db.Outcome E R) :=
  .txn c .pure

def hashPw {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type}
    (password : String) : RouteEff Q Cmd Ext E String :=
  .offload (.hashPassword password) .pure

def verifyPw {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type}
    (password storedHash : String) : RouteEff Q Cmd Ext E Bool :=
  .offload (.verifyPassword password storedHash) .pure

def randBytes {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type}
    (n : Nat) : RouteEff Q Cmd Ext E ByteArray :=
  .offload (.randomBytes n) .pure

def fetch {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type}
    (req : OutboundHttpReq) : RouteEff Q Cmd Ext E (Except String OutboundHttpResp) :=
  .offload (.httpCall req) .pure

def streamResp {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type}
    (status : Nat) (headers : List (String × String)) (chunks : List ByteArray) :
    RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E) :=
  .pure (.stream status headers chunks)

def streamPullResp {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type}
    (status : Nat) (headers : List (String × String)) (source : StreamSource Ext) :
    RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E) :=
  .pure (.streamPull status headers source)

def wsUpgrade {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E S : Type}
    (handler : WsEndpoint Q Cmd S E) : RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E) :=
  .pure (.ws handler)

def runExt {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E β : Type}
    (op : Ext β) : RouteEff Q Cmd Ext E β :=
  .offload (.ext op) .pure

/-- Default `503` / `504` response for infrastructure failures. -/
def defaultFailedResponse : Response := Response.text "temporary error, please try again\n" 503
def defaultUnknownResponse : Response := Response.text "request outcome unknown\n" 504

/-- Run a query, answering `503` on `.failed` and `504` on `.unknown` automatically, passing
only `Except E β` (`.ok` or `.aborted`) to `k`. -/
def withQuery {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E β : Type}
    (q : Q β) (k : Except E β → RouteEff Q Cmd Ext E Response) :
    RouteEff Q Cmd Ext E Response :=
  .query q fun
    | .ok a => k (.ok a)
    | .aborted e => k (.error e)
    | .failed _ => .pure defaultFailedResponse
    | .unknown _ => .pure defaultUnknownResponse

/-- Run a live query, answering `503` on `.failed` and `504` on `.unknown` automatically. -/
def withLiveQuery {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E β : Type}
    (q : Q β) (topic : String)
    (k : Except E β → Option LiveToken → RouteEff Q Cmd Ext E Response) :
    RouteEff Q Cmd Ext E Response :=
  .liveQuery q topic fun res tok =>
    match res with
    | .ok a => k (.ok a) tok
    | .aborted e => k (.error e) tok
    | .failed _ => .pure defaultFailedResponse
    | .unknown _ => .pure defaultUnknownResponse

/-- Run a transaction, answering `503` on `.failed` and `504` on `.unknown` automatically,
passing only `Except E R` (`.ok` or `.aborted`) to `k`. -/
def withTxn {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E R : Type}
    (c : Cmd R) (k : Except E R → RouteEff Q Cmd Ext E Response) :
    RouteEff Q Cmd Ext E Response :=
  .txn c fun
    | .ok a => k (.ok a)
    | .aborted e => k (.error e)
    | .failed _ => .pure defaultFailedResponse
    | .unknown _ => .pure defaultUnknownResponse

/-- Run an abort-free query (`E = Empty`), answering `503`/`504` automatically and passing `β`
directly to `k`. -/
def withRead {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {β : Type}
    (q : Q β) (k : β → RouteEff Q Cmd Ext Empty Response) :
    RouteEff Q Cmd Ext Empty Response :=
  .query q fun
    | .ok a => k a
    | .aborted e => Empty.elim e
    | .failed _ => .pure defaultFailedResponse
    | .unknown _ => .pure defaultUnknownResponse

/-- `true` iff the effect produces an immediate value without touching DB, crypto, HTTP,
or extension effects. -/
def isPure {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type} {α : Type w} :
    RouteEff Q Cmd Ext E α → Bool
  | .pure _ => true
  | _ => false

/-- Shared deterministic mock password hash used by both `Loopback` and `Check.Service.Routes`. -/
def defaultMockHash (pw : String) : String := "argon2id$mock$" ++ pw

/-- Shared deterministic mock password verifier used by both `Loopback` and `Check.Service.Routes`. -/
def defaultMockVerify (pw stored : String) : Bool := stored == defaultMockHash pw

/-- Shared deterministic mock byte generator used by `Check.Service.Routes` and `Loopback`. -/
def defaultMockRandom (seed n : Nat) : ByteArray :=
  ByteArray.mk (Array.ofFn fun (i : Fin n) => UInt8.ofNat ((seed + i.val) % 256))

/-- Lower a `RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E)` to a pure `Db.Program S E OQ OA R`.
Shared by `Check.Service.Routes` and pure verification harnesses so there is one canonical
lowering of route effects into `Db.Program`. -/
def lower {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type}
    {S : Type} [Tables S] {E OQ OA R : Type}
    (toQuery : ∀ {β : Type}, Q β → QueryM S E β)
    (toTxn : ∀ {β : Type}, Cmd β → TxnM S E β)
    (toExt : ∀ {β : Type}, Ext β → β)
    (hash : String → String) (verify : String → String → Bool)
    (random : Nat → ByteArray)
    (toHttp : OutboundHttpReq → Option (OQ × Nat))
    (ofReply : Rpc.Reply OA → Except String OutboundHttpResp)
    (mint : String → Version → List Span → LiveToken)
    (streamMaxChunks : Nat)
    (observe : Response → R) :
    RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E) → Db.Program S E OQ OA R
  | .pure (.response resp) => .done (observe resp)
  | .pure (.stream status headers chunks) =>
    .done (observe { status, headers, body := chunks.foldl (· ++ ·) ByteArray.empty })
  | .pure (.streamPull status headers src) =>
    .done (observe { status, headers, body := src.drain toExt streamMaxChunks })
  | .pure (.ws handler post) =>
    .query (toQuery handler.onConnect) fun o =>
      match wsConnectOutcome post o with
      | .ok _ => .done (observe (wsAcceptResponse handler post))
      | .error resp => .done (observe resp)
  | .query q k => .query (toQuery q) fun o =>
      lower toQuery toTxn toExt hash verify random toHttp ofReply mint streamMaxChunks observe (k o)
  | .liveQuery q topic k =>
    .watch (toQuery q) fun o =>
      let (res, tok?) : Db.Outcome E _ × Option LiveToken := match o with
        | .ok (a, v, spans) => (.ok a, some (mint topic v spans))
        | .aborted e => (.aborted e, none)
        | .failed why => (.failed why, none)
        | .unknown why => (.unknown why, none)
      let observe' := match tok? with
        | some tok => fun resp => observe (tok.applyHeaders resp)
        | none => observe
      lower toQuery toTxn toExt hash verify random toHttp ofReply mint streamMaxChunks observe' (k res tok?)
  | .txn c k => .txn (toTxn c) fun o =>
      lower toQuery toTxn toExt hash verify random toHttp ofReply mint streamMaxChunks observe (k o)
  | .offload (.hashPassword pw) k =>
      lower toQuery toTxn toExt hash verify random toHttp ofReply mint streamMaxChunks observe (k (hash pw))
  | .offload (.verifyPassword pw stored) k =>
      lower toQuery toTxn toExt hash verify random toHttp ofReply mint streamMaxChunks observe (k (verify pw stored))
  | .offload (.randomBytes n) k =>
      lower toQuery toTxn toExt hash verify random toHttp ofReply mint streamMaxChunks observe (k (random n))
  | .offload (.httpCall req) k =>
      match toHttp req with
      | some (outReq, deadline_ms) =>
        .call outReq deadline_ms fun reply =>
          lower toQuery toTxn toExt hash verify random toHttp ofReply mint streamMaxChunks observe (k (ofReply reply))
      | none =>
        lower toQuery toTxn toExt hash verify random toHttp ofReply mint streamMaxChunks observe
          (k (.error "no outbound http in this model"))
  | .offload (.ext op) k =>
      lower toQuery toTxn toExt hash verify random toHttp ofReply mint streamMaxChunks observe (k (toExt op))

end RouteEff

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
    (run : Option (AuthenticatedAs U) → RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E))
    (touchDb : Option (U → String → Cmd (Option U)) := none) :
    RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E) :=
  match policy.maxBodyBytes with
  | some limit =>
    if limit < ctx.request.body.size then
      .pure (.response (formatErr ctx.request 413 "request body too large"))
    else checkAuth
  | none => checkAuth
where
  finalize (e : RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E)) :
      RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E) :=
    e.mapResponse (finalizeResponse scheme policy ctx)
  afterDbCheck (a : AuthenticatedAs U) : Db.Outcome E (Option U) →
      RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E)
    | .ok (some verifiedUser) =>
      if authz verifiedUser then finalize (run (some { a with user := verifiedUser }))
      else .pure (.response (scheme.onForbidden ctx.request))
    | .ok none | .aborted _ =>
      match policy.auth with
      | .required => .pure (.response (scheme.onUnauthenticated ctx.request))
      | .any => finalize (run none)
    | .failed _ => .pure (.response (formatErr ctx.request 503 "temporary error, please try again"))
    | .unknown _ => .pure (.response (formatErr ctx.request 504 "request outcome unknown"))
  checkAuth : RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E) :=
    match policy.auth, ctx.auth with
    | .required, none => .pure (.response (scheme.onUnauthenticated ctx.request))
    | _, auth =>
      if policy.csrf && ctx.request.method.isMutating && !scheme.checkCsrf ctx.request auth then
        .pure (.response (scheme.onForbidden ctx.request))
      else
        match touchDb, scheme.checkDb, auth with
        | some t, _, some a => .txn (t a.user a.sessionKey) (afterDbCheck a)
        | none, some q, some a => .query (q a.user a.sessionKey) (afterDbCheck a)
        | none, none, some a =>
          if authz a.user then finalize (run (some a))
          else .pure (.response (scheme.onForbidden ctx.request))
        | _, _, none => finalize (run none)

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
  match? : Request → Option (Ctx U Env → Option (AuthenticatedAs U) → RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E))

namespace Endpoint

/-- General effect route returning `RouteResult` (supports `.response`, `.stream`, `.streamPull`, `.ws`). -/
def effResult {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env α β : Type}
    (name : String) (route : TypedRoute α β) (policy : RoutePolicy := {})
    (handle : α → β → Ctx U Env → RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E)) :
    Endpoint Q Cmd U Ext E Env where
  name := name
  method := route.method
  policy := policy
  matchPath segs := (route.matchPath? segs).isSome
  match? req := (route.match? req).map fun (a, eb) ctx _ =>
    match eb with
    | .ok b => handle a b ctx
    | .error msg => .pure (.response (Http.formatError ctx.request 400 msg))

/-- Authenticated effect route returning `RouteResult`. -/
def effAuthResult {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env α β : Type}
    (name : String) (route : TypedRoute α β) (policy : RoutePolicy := { auth := .required })
    (handle : α → β → Ctx U Env → AuthenticatedAs U → RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E)) :
    Endpoint Q Cmd U Ext E Env where
  name := name
  method := route.method
  policy := { policy with auth := .required }
  matchPath segs := (route.matchPath? segs).isSome
  match? req := (route.match? req).map fun (a, eb) ctx auth =>
    match auth, eb with
    | some me, .ok b => handle a b ctx me
    | some _, .error msg => .pure (.response (Http.formatError ctx.request 400 msg))
    | none, _ => .pure (.response (Http.formatError ctx.request 401 "unauthorized"))

/-- Role-narrowed authenticated effect route returning `RouteResult`. -/
def effRoleResult {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env Role α β : Type}
    (name : String) (route : TypedRoute α β) (narrow : U → Option Role)
    (policy : RoutePolicy := { auth := .required })
    (handle : α → β → Ctx U Env → AuthenticatedAs Role → RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E)) :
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
      | none => .pure (.response (Http.formatError ctx.request 403 "forbidden"))
    | some _, .error msg => .pure (.response (Http.formatError ctx.request 400 msg))
    | none, _ => .pure (.response (Http.formatError ctx.request 401 "unauthorized"))

/-- General effect route (optional auth). Malformed typed query parameters automatically return
`400` via `formatError`. -/
def eff {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env α β : Type}
    (name : String) (route : TypedRoute α β) (policy : RoutePolicy := {})
    (handle : α → β → Ctx U Env → RouteEff Q Cmd Ext E Response) :
    Endpoint Q Cmd U Ext E Env where
  name := name
  method := route.method
  policy := policy
  matchPath segs := (route.matchPath? segs).isSome
  match? req := (route.match? req).map fun (a, eb) ctx _ =>
    match eb with
    | .ok b => RouteEff.map .response (handle a b ctx)
    | .error msg => .pure (.response (Http.formatError ctx.request 400 msg))

/-- Authenticated effect route: `handle` receives `AuthenticatedAs U`. -/
def effAuth {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env α β : Type}
    (name : String) (route : TypedRoute α β) (policy : RoutePolicy := { auth := .required })
    (handle : α → β → Ctx U Env → AuthenticatedAs U → RouteEff Q Cmd Ext E Response) :
    Endpoint Q Cmd U Ext E Env where
  name := name
  method := route.method
  policy := { policy with auth := .required }
  matchPath segs := (route.matchPath? segs).isSome
  match? req := (route.match? req).map fun (a, eb) ctx auth =>
    match auth, eb with
    | some me, .ok b => RouteEff.map .response (handle a b ctx me)
    | some _, .error msg => .pure (.response (Http.formatError ctx.request 400 msg))
    | none, _ => .pure (.response (Http.formatError ctx.request 401 "unauthorized"))

/-- Parameterless effect route (`TypedRoute Unit Unit`): `handle` takes `ctx` directly. -/
@[simp] def on {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env : Type}
    (name : String) (route : TypedRoute Unit Unit) (policy : RoutePolicy := {})
    (handle : Ctx U Env → RouteEff Q Cmd Ext E Response) :
    Endpoint Q Cmd U Ext E Env :=
  eff name route policy fun () () ctx => handle ctx

/-- Parameterless authenticated effect route (`TypedRoute Unit Unit`): `handle` takes `ctx` and `me` directly. -/
@[simp] def onAuth {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env : Type}
    (name : String) (route : TypedRoute Unit Unit) (policy : RoutePolicy := { auth := .required })
    (handle : Ctx U Env → AuthenticatedAs U → RouteEff Q Cmd Ext E Response) :
    Endpoint Q Cmd U Ext E Env :=
  effAuth name route policy fun () () ctx me => handle ctx me

/-- Role-narrowed authenticated effect route: narrows `U → Option Role` (enforcing `403` via
`guard` when `narrow u = none`) and passes `AuthenticatedAs Role` to `handle`. -/
def effRole {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env Role α β : Type}
    (name : String) (route : TypedRoute α β) (narrow : U → Option Role)
    (policy : RoutePolicy := { auth := .required })
    (handle : α → β → Ctx U Env → AuthenticatedAs Role → RouteEff Q Cmd Ext E Response) :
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
      | some roleAuth => RouteEff.map .response (handle a b ctx roleAuth)
      | none => .pure (.response (Http.formatError ctx.request 403 "forbidden"))
    | some _, .error msg => .pure (.response (Http.formatError ctx.request 400 msg))
    | none, _ => .pure (.response (Http.formatError ctx.request 401 "unauthorized"))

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
      RouteEff.wsUpgrade wsEp
    else
      .pure (.response (Http.formatError ctx.request 403 "websocket origin forbidden"))

/-- First-class role-narrowed WebSocket route (`U → Option Role` AuthZ + CSWSH origin check). -/
def wsRole {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env Role S α β : Type}
    (name : String) (route : TypedRoute α β) (narrow : U → Option Role)
    (policy : RoutePolicy := { auth := .required, csrf := false })
    (handle : α → β → Ctx U Env → AuthenticatedAs Role → WsEndpoint Q Cmd S E) :
    Endpoint Q Cmd U Ext E Env :=
  effRoleResult name route narrow { policy with auth := .required, csrf := false } fun a b ctx roleAuth =>
    let wsEp := handle a b ctx roleAuth
    if wsEp.checkOrigin ctx.routerOrigin ctx.request then
      RouteEff.wsUpgrade wsEp
    else
      .pure (.response (Http.formatError ctx.request 403 "websocket origin forbidden"))

/-- Static assets route inside `Router` (supporting ETag, `Range`/`206`/`416`,
`Last-Modified`, and `Accept-Encoding`). -/
def static {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env : Type}
    (name : String) (assets : List Static.Asset) : Endpoint Q Cmd U Ext E Env where
  name := name
  method := .get
  policy := { auth := .any, csrf := false, securityHeaders := false, flash := false }
  matchPath _ := false
  match? req := (Static.serve assets req).map fun resp _ _ => .pure (.response resp)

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
  run : TrustedProxyConfig → Request → Option (RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E))
  run_some_iff : ∀ cfg req, (run cfg req).isSome = matchesReq req
  run_maxBody :
    ∀ cfg req limit, matchesReq req = true → policy.maxBodyBytes = some limit →
      limit < req.body.size →
      run cfg req = some (.pure (.response (postProcess req (onTooLarge req))))
  run_requires_auth :
    ∀ cfg req, matchesReq req = true → policy.auth = .required → verifyOk req = false →
      (∀ limit, policy.maxBodyBytes = some limit → req.body.size ≤ limit) →
      run cfg req = some (.pure (.response (postProcess req (onUnauthenticated req))))
  run_enforces_csrf :
    ∀ cfg req, matchesReq req = true → policy.csrf = true → req.method.isMutating = true →
      csrfOk req = false →
      (∀ limit, policy.maxBodyBytes = some limit → req.body.size ≤ limit) →
      (policy.auth = .required → verifyOk req = true) →
      run cfg req = some (.pure (.response (postProcess req (onForbidden req))))
  run_enforces_authz :
    ∀ cfg req, matchesReq req = true → hasCheckDb = false → verifyOk req = true →
      authzOk req = false →
      (∀ limit, policy.maxBodyBytes = some limit → req.body.size ≤ limit) →
      (policy.csrf = true → req.method.isMutating = true → csrfOk req = true) →
      run cfg req = some (.pure (.response (postProcess req (onForbidden req))))

/-! ### Guard lemmas needed for `SubRouter.mount` -/

/-- When `policy.maxBodyBytes = some limit` is exceeded, `guard` immediately returns `413`
without invoking DB, crypto, HTTP, WebSockets, or extension effects. -/
theorem guard_maxBody {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env : Type}
    (scheme : AuthScheme Q U) (policy : RoutePolicy) (authz : U → Bool)
    (formatErr : Request → Nat → String → Response) (ctx : Ctx U Env)
    (run : Option (AuthenticatedAs U) → RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E))
    (touchDb : Option (U → String → Cmd (Option U)) := none)
    {limit : Nat} (hlim : policy.maxBodyBytes = some limit) (hbig : limit < ctx.request.body.size) :
    guard scheme policy authz formatErr ctx run touchDb =
      .pure (.response (formatErr ctx.request 413 "request body too large")) := by
  simp [guard, hlim, hbig]

/-- When `policy.auth = .required` and `ctx.auth = none` (within body limit), `guard` immediately
returns `scheme.onUnauthenticated` without touching DB, crypto, HTTP, WebSockets, or extensions. -/
theorem guard_auth {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E U Env : Type}
    (scheme : AuthScheme Q U) (policy : RoutePolicy) (authz : U → Bool)
    (formatErr : Request → Nat → String → Response) (ctx : Ctx U Env)
    (run : Option (AuthenticatedAs U) → RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E))
    (touchDb : Option (U → String → Cmd (Option U)) := none)
    (hauth : policy.auth = .required) (hnone : ctx.auth = none)
    (hbody : ∀ limit, policy.maxBodyBytes = some limit → ctx.request.body.size ≤ limit) :
    guard scheme policy authz formatErr ctx run touchDb = .pure (.response (scheme.onUnauthenticated ctx.request)) := by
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
    (run : Option (AuthenticatedAs U) → RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E))
    (touchDb : Option (U → String → Cmd (Option U)) := none)
    (hcsrf : policy.csrf = true) (hmut : ctx.request.method.isMutating = true)
    (hfail : scheme.checkCsrf ctx.request ctx.auth = false)
    (hbody : ∀ limit, policy.maxBodyBytes = some limit → ctx.request.body.size ≤ limit)
    (hauth : policy.auth = .required → ctx.auth.isSome = true) :
    guard scheme policy authz formatErr ctx run touchDb = .pure (.response (scheme.onForbidden ctx.request)) := by
  have hc : guard.checkAuth scheme policy authz formatErr ctx run touchDb = .pure (.response (scheme.onForbidden ctx.request)) := by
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
    (run : Option (AuthenticatedAs U) → RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E))
    (touchDb : Option (U → String → Cmd (Option U)) := none)
    {a : AuthenticatedAs U} (htouch : touchDb = none) (hdb : scheme.checkDb = none) (ha : ctx.auth = some a)
    (hdeny : authz a.user = false)
    (hbody : ∀ limit, policy.maxBodyBytes = some limit → ctx.request.body.size ≤ limit)
    (hcsrf : policy.csrf = true → ctx.request.method.isMutating = true →
      scheme.checkCsrf ctx.request ctx.auth = true) :
    guard scheme policy authz formatErr ctx run touchDb = .pure (.response (scheme.onForbidden ctx.request)) := by
  have hc : guard.checkAuth scheme policy authz formatErr ctx run touchDb = .pure (.response (scheme.onForbidden ctx.request)) := by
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
    Option (MountedEndpoint Q Cmd Ext E × RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E)) :=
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
  eff : RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E)

/-- Match `req` once and decide its `RouteEff`: enforces top-level/sub-router CORS preflight,
trailing-slash redirect (`308`), mounted endpoint policies, `405 Method Not Allowed` (`Allow`),
and `404`. -/
def route {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type}
    (router : Router Q Cmd Ext E) (req : Request) : Routed Q Cmd Ext E :=
  let hit := router.findEndpoint req
  { endpoint := hit.map (·.1)
    eff :=
      match router.cors.bind (·.preflight? req) with
      | some resp => .pure (.response resp)
      | none =>
        match router.trailingSlash.redirectTarget? req with
        | some target =>
          .pure (.response (Cors.applyOpt router.cors req (Response.redirect target 308)))
        | none =>
          match router.subPreflight? req with
          | some resp => .pure (.response resp)
          | none =>
            let eff :=
              match hit with
              | some (_, e) => e
              | none =>
                let allowed := router.allowedMethods req.path
                if allowed.isEmpty then .pure (.response (router.notFound req))
                else .pure (.response (router.onMethodNotAllowed allowed req))
            match router.cors with
            | none => eff
            | some cfg => eff.mapResponse (cfg.apply req) }

/-- The `RouteEff` for `req`. -/
def decide {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type}
    (router : Router Q Cmd Ext E) (req : Request) : RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E) :=
  (router.route req).eff

/-- Whether the request is governed by a top-level or mounted sub-router `RateLimitPolicy`. -/
def Routed.rateLimited {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type}
    (routed : Routed Q Cmd Ext E) (router : Router Q Cmd Ext E) : Bool :=
  router.rateLimit.isSome || routed.endpoint.any (·.rateLimit.isSome)

end Router

/-! ## Pure deterministic `Loopback` executing `RouteEff` and stateful WS sessions -/

/-- Pure deterministic WebSocket session state with existential per-connection typed state `State`
and the socket's correlated DB calls (`WsCalls`). -/
structure WsSession (Q : Type → Type u) (Cmd : Type → Type v) (E : Type := String) :
    Type (max 1 u v) where
  State : Type
  state : State
  endpoint : WsEndpoint Q Cmd State E
  calls : WsCalls := {}
  sent : List WebSocket.Message := []
  closed : Option (Nat × String) := none

/-- Unified pure deterministic interpreter for `Router Q Cmd Ext E`, running DB queries and
transactions (preserving all 4 `Db.Outcome E` outcomes), live queries, password hashing/verification,
CSPRNG bytes, outbound HTTP mocks, chunked & pull-based streaming, rate-limit buckets, optional
extension effects `Ext` (defaulting to `Empty.elim` when `Ext = NoExt`), and stateful WebSockets
with zero sockets. -/
structure Loopback (Q : Type → Type u) (Cmd : Type → Type v) (Db : Type)
    (Ext : Type → Type := NoExt) (E : Type := String) : Type (max 1 u v) where
  router : Router Q Cmd Ext E
  runQuery : ∀ {β : Type}, Moment → Db → Q β → Lanes.Db.Outcome E β
  runCmd : ∀ {R : Type}, Moment → (Nat → Int64) → Db → Cmd R → Lanes.Db.Outcome E (R × Db × Nat)
  runExt : ∀ {β : Type}, Ext β → β := by intro β op; exact Empty.elim op
  db : Db
  now_ms : Nat := 1_700_000_000_000
  nextId : Int64 := 1
  rngCounter : Nat := 1
  liveVersion : Nat := 1
  streamMaxChunks : Nat := 100000
  hashFn : String → String := RouteEff.defaultMockHash
  verifyFn : String → String → Bool := RouteEff.defaultMockVerify
  httpMock : OutboundHttpReq → Except String OutboundHttpResp :=
    fun _ => .error "no outbound http mock configured"
  /-- Top-level rate-limit token-bucket table. -/
  rateLimitTable : RateLimit.Table String := {}
  /-- Per-mounted-prefix rate-limit token-bucket tables. -/
  subRateLimitTables : Std.HashMap String (RateLimit.Table String) := ∅

namespace Loopback

def moment {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E Db : Type}
    (lb : Loopback Q Cmd Db Ext E) : Moment :=
  { now_ms := lb.now_ms, seed := UInt64.ofNat lb.rngCounter }

def atTime {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E Db : Type}
    (lb : Loopback Q Cmd Db Ext E) (now_ms : Nat) : Loopback Q Cmd Db Ext E :=
  { lb with now_ms := max lb.now_ms now_ms }

/-- Execute one `OffloadOp Ext β` deterministically in `Loopback`. -/
def evalOffload {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E Db β : Type}
    (lb : Loopback Q Cmd Db Ext E) : OffloadOp Ext β → Loopback Q Cmd Db Ext E × β
  | .hashPassword pw => (lb, lb.hashFn pw)
  | .verifyPassword pw stored => (lb, lb.verifyFn pw stored)
  | .randomBytes n =>
    ( { lb with rngCounter := lb.rngCounter + n + 1 },
      RouteEff.defaultMockRandom lb.rngCounter n )
  | .httpCall req => (lb, lb.httpMock req)
  | .ext op => (lb, lb.runExt op)

/-- Single pure interpreter for all 5 `RouteEff` constructors in `Loopback`, accumulating
`LiveToken.applyHeaders` from any `.liveQuery` steps. -/
def evalEff {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E Db : Type} {α : Type w}
    (lb : Loopback Q Cmd Db Ext E) (eff : RouteEff Q Cmd Ext E α)
    (post : Response → Response := id) : Loopback Q Cmd Db Ext E × α × (Response → Response) :=
  match eff with
  | .pure a => (lb, a, post)
  | .query q k =>
    let res := lb.runQuery lb.moment lb.db q
    evalEff lb (k res) post
  | .liveQuery q topic k =>
    let res := lb.runQuery lb.moment lb.db q
    let tok : LiveToken := { topic, version := lb.liveVersion }
    evalEff { lb with liveVersion := lb.liveVersion + 1 } (k res (some tok))
      (fun r => post (tok.applyHeaders r))
  | .txn c k =>
    let ids : Nat → Int64 := fun n => lb.nextId + Int64.ofNat n
    match lb.runCmd lb.moment ids lb.db c with
    | .ok (r, db', used) =>
      evalEff { lb with db := db', nextId := lb.nextId + Int64.ofNat used } (k (.ok r)) post
    | .aborted e => evalEff lb (k (.aborted e)) post
    | .failed why => evalEff lb (k (.failed why)) post
    | .unknown why => evalEff lb (k (.unknown why)) post
  | .offload op k =>
    let (lb', res) := lb.evalOffload op
    evalEff lb' (k res) post

def execResult {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E Db : Type}
    (request : Request) (lb : Loopback Q Cmd Db Ext E) :
    RouteResult Q Cmd Ext E → Loopback Q Cmd Db Ext E × Response
  | .response resp => (lb, resp)
  | .stream status headers chunks =>
    let body := chunks.foldl (· ++ ·) ByteArray.empty
    (lb, { status, headers, body })
  | .streamPull status headers src =>
    let body := src.drain lb.runExt lb.streamMaxChunks
    (lb, { status, headers, body })
  | .ws handler post =>
    if !isWsUpgrade request then (lb, wsUpgradeRequired post)
    else match wsConnectOutcome post (lb.runQuery lb.moment lb.db handler.onConnect) with
      | .ok _ => (lb, wsAcceptResponse handler post)
      | .error resp => (lb, resp)

def execEff {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E Db : Type}
    (request : Request) (lb : Loopback Q Cmd Db Ext E)
    (eff : RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E)) : Loopback Q Cmd Db Ext E × Response :=
  let (lb', res, post) := lb.evalEff eff
  let (lb'', resp) := lb'.execResult request res
  (lb'', post resp)

def checkSubRateLimit {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E Db : Type}
    (lb : Loopback Q Cmd Db Ext E) (endpoint : Option (MountedEndpoint Q Cmd Ext E))
    (req : Request) : Option Response × Loopback Q Cmd Db Ext E :=
  match endpoint with
  | none => (none, lb)
  | some ep =>
    match ep.rateLimit with
    | none => (none, lb)
    | some rl =>
      let bucketKey := "/" ++ "/".intercalate ep.prefixSegs
      let tab := lb.subRateLimitTables[bucketKey]?.getD {}
      let (lim?, tab') := rl.check lb.router.proxy tab req
      (lim?, { lb with subRateLimitTables := lb.subRateLimitTables.insert bucketKey tab' })

/-- Send one `Request` through shared `Router.prepareRequest` (lowercase headers, single-pass
`parseMultipart`, `Form.overrideMethod`), top-level and sub-router `RateLimitPolicy` checks,
`router.route`, and `execEff`. -/
def send {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E Db : Type}
    (lb : Loopback Q Cmd Db Ext E) (request : Request) : Loopback Q Cmd Db Ext E × Response :=
  let baseReq : Request := { request with
    arrived_ms := if request.arrived_ms == 0 then lb.now_ms else request.arrived_ms }
  let req := Router.prepareRequest baseReq
  let (topLim?, topTab) := match lb.router.rateLimit with
    | none => (none, lb.rateLimitTable)
    | some rl => rl.check lb.router.proxy lb.rateLimitTable req
  let lb := { lb with rateLimitTable := topTab }
  match topLim? with
  | some resp => (lb, Cors.applyOpt lb.router.cors req resp)
  | none =>
    let routed := lb.router.route req
    let (subLim?, lb) := lb.checkSubRateLimit routed.endpoint req
    match subLim? with
    | some resp => (lb, Cors.applyOpt lb.router.cors req resp)
    | none => lb.execEff req routed.eff

/-- Run a socket's actions: each correlated `.query`/`.txn` is admitted and completed through
`WsCalls`, and one not admitted is answered `wsBusy`. -/
def execWsActions {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E Db : Type}
    (lb : Loopback Q Cmd Db Ext E) (ws : WsSession Q Cmd E) (actions : List (WsAction Q Cmd E)) :
    Loopback Q Cmd Db Ext E × WsSession Q Cmd E :=
  actions.foldl (init := (lb, ws)) fun (lb, ws) act =>
    let deliver (ws : WsSession Q Cmd E) (calls : WsCalls) (corrId : ReqId)
        (msgs : List WebSocket.Message) : WsSession Q Cmd E :=
      let (delivered, calls) := calls.complete corrId
      { ws with calls, sent := if delivered then ws.sent ++ msgs else ws.sent }
    match act with
    | .send m => (lb, { ws with sent := ws.sent ++ [m] })
    | .close code reason => (lb, { ws with closed := some (code, reason) })
    | .query corrId q onRes =>
      match WsCalls.admit ws.endpoint.gate lb.now_ms ws.calls corrId with
      | (false, _) => (lb, { ws with sent := ws.sent ++ [wsBusy corrId] })
      | (true, calls) => (lb, deliver ws calls corrId (onRes (lb.runQuery lb.moment lb.db q)))
    | .txn corrId c onRes =>
      match WsCalls.admit ws.endpoint.gate lb.now_ms ws.calls corrId with
      | (false, _) => (lb, { ws with sent := ws.sent ++ [wsBusy corrId] })
      | (true, calls) =>
        let ids : Nat → Int64 := fun n => lb.nextId + Int64.ofNat n
        match lb.runCmd lb.moment ids lb.db c with
        | .ok (r, db', used) =>
          ({ lb with db := db', nextId := lb.nextId + Int64.ofNat used },
            deliver ws calls corrId (onRes (.ok r)))
        | .aborted e => (lb, deliver ws calls corrId (onRes (.aborted e)))
        | .failed why => (lb, deliver ws calls corrId (onRes (.failed why)))
        | .unknown why => (lb, deliver ws calls corrId (onRes (.unknown why)))

/-- Extract a `WsSession` by evaluating `RouteEff` up to its terminal `.ws` leaf (running `checkDb`
queries first), returning `.ok (lb, session)` on accepted `101` upgrade or `.error (lb, resp)`
on rejection (`401`/`403`/`404`/`405`/`503`/`504`). -/
def openWsEff {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E Db : Type}
    (lb : Loopback Q Cmd Db Ext E) (eff : RouteEff Q Cmd Ext E (RouteResult Q Cmd Ext E)) :
    Except (Loopback Q Cmd Db Ext E × Response) (Loopback Q Cmd Db Ext E × WsSession Q Cmd E) :=
  let (lb', res, livePost) := lb.evalEff eff
  match res with
  | .response resp => .error (lb', livePost resp)
  | .stream status headers chunks =>
    let body := chunks.foldl (· ++ ·) ByteArray.empty
    .error (lb', livePost { status, headers, body })
  | .streamPull status headers src =>
    let body := src.drain lb'.runExt lb'.streamMaxChunks
    .error (lb', livePost { status, headers, body })
  | .ws (S := S) handler post =>
    match wsConnectOutcome post (lb'.runQuery lb'.moment lb'.db handler.onConnect) with
    | .ok st => .ok (lb'.execWsActions { State := S, state := st, endpoint := handler } (handler.onOpen st))
    | .error resp => .error (lb', livePost resp)

/-- Open a first-class WebSocket session through `router.decide` (enforcing auth, `checkDb`,
AuthZ, CSWSH origin, and `onConnect`), and run its `onOpen`: `request` is taken to ask to switch
(`isWsUpgrade`), whatever its headers. -/
def openWs {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E Db : Type}
    (lb : Loopback Q Cmd Db Ext E) (request : Request) :
    Except (Loopback Q Cmd Db Ext E × Response) (Loopback Q Cmd Db Ext E × WsSession Q Cmd E) :=
  let req := Router.prepareRequest { request with
    arrived_ms := if request.arrived_ms == 0 then lb.now_ms else request.arrived_ms }
  lb.openWsEff (lb.router.decide req)

/-- Deliver one `WebSocket.Message` to `ws`, updating its typed state `ws.state` and executing
every resulting `WsAction`. -/
def sendWsMessage {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E Db : Type}
    (lb : Loopback Q Cmd Db Ext E) (ws : WsSession Q Cmd E) (msg : WebSocket.Message) :
    Loopback Q Cmd Db Ext E × WsSession Q Cmd E :=
  if ws.closed.isSome then (lb, ws)
  else
    let (nextState, actions) := ws.endpoint.onMessage ws.state msg
    let ws' : WsSession Q Cmd E := { ws with state := nextState }
    execWsActions lb ws' actions

/-- Close a WebSocket session, invoking `ws.endpoint.onDisconnect` with its final state and
executing any cleanup actions. -/
def closeWs {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E Db : Type}
    (lb : Loopback Q Cmd Db Ext E) (ws : WsSession Q Cmd E) (code : Nat := 1000)
    (reason : String := "") : Loopback Q Cmd Db Ext E × WsSession Q Cmd E :=
  if ws.closed.isSome then (lb, ws)
  else
    let actions := ws.endpoint.onDisconnect ws.state
    let (lb', ws') := execWsActions lb { ws with closed := some (code, reason) } actions
    (lb', ws')

/-- Construct a pure `Loopback` directly over a typed `Tables S` schema (`QueryM S E`, `Cmd`),
eliminating per-app `makeLoopback` boilerplate. -/
def ofSchema {S E : Type} [Tables S] {Cmd : Type → Type v} {Ext : Type → Type}
    (router : Router (QueryM S E) Cmd Ext E)
    (runCmd : ∀ {β : Type}, Cmd β → TxnM S E β) (init : S)
    (runExt : ∀ {β : Type}, Ext β → β := by intro β op; exact Empty.elim op) :
    Loopback (QueryM S E) Cmd S Ext E where
  router := router
  runQuery m db q :=
    match q.runQuery m db with
    | .ok a => .ok a
    | .error e => .aborted e
  runCmd m ids db c :=
    match (runCmd c).run m ids 0 db with
    | .ok r => .ok r
    | .error e => .aborted e
  runExt := runExt
  db := init

end Loopback

/-- `Router` specialized to typed `QueryM S E` queries over schema `S`. -/
abbrev DbRouter (S : Type) [Tables S] (Cmd : Type → Type v)
    (Ext : Type → Type := NoExt) (E : Type := String) :=
  Router (QueryM S E) Cmd Ext E

/-- `SubRouter` specialized to typed `QueryM S E` queries over schema `S`. -/
abbrev DbSubRouter (S : Type) [Tables S] (Cmd : Type → Type v) (U : Type := Unit)
    (Ext : Type → Type := NoExt) (E : Type := String) (Env : Type := Unit) :=
  SubRouter (QueryM S E) Cmd U Ext E Env

end Lanes.Http.Effect

namespace Lanes.Http

export Effect (Router SubRouter DbRouter DbSubRouter Endpoint MountedEndpoint
  RouteEff RouteResult OffloadOp Ctx AuthScheme LiveToken Loopback
  WsEndpoint WsAction WsSession
  OutboundHttpReq OutboundHttpResp NoExt PullStep StreamSource)

namespace RouteEff
export Effect.RouteEff (pure query liveQuery txn offload bind map mapResponse respond
  runQuery runLiveQuery runTxn hashPw verifyPw randBytes fetch streamResp streamPullResp
  wsUpgrade runExt withQuery withLiveQuery withTxn withRead isPure)
end RouteEff

namespace Router
export Effect.Router (empty of mount route decide duplicateNames)
end Router

namespace Loopback
export Effect.Loopback (ofSchema send openWs sendWsMessage closeWs atTime)
end Loopback

namespace Endpoint
export Effect.Endpoint (eff effAuth effRole effResult effAuthResult effRoleResult wsAuth wsRole static)
end Endpoint

end Lanes.Http
