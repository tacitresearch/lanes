/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Moment
public import Lanes.Web.Http.Router
public import Lanes.Web.Http.WebSocketHandler

/-!
Unified effect-algebra HTTP & WebSocket router (`Lanes.Http.Effect`):
- `RouteEff Q Cmd α` (`pure`, `query`, `liveQuery`, `txn`, `hashPassword`, `verifyPassword`,
  `randomBytes`, `httpCall`, `stream`, `ws`) parameterized over any query functor `Q : Type → Type u`
  and indexed write command GADT `Cmd : Type → Type`,
- Mounted `SubRouter`s each owning their own `AuthScheme` (with optional DB-backed session
  revocation `checkDb` and composable AuthZ narrowing `U → Option Role`), `Cors`, `RateLimit`,
  middleware, and error formatter, while preserving typed `Route.link` prefixes,
- First-class typed WebSocket endpoints inheriting `AuthScheme`, CSWSH origin checks, DB
  pre-upgrade authorization, `Gate.Pending` caps/timeouts, and call correlation IDs,
- Automatic `405 Method Not Allowed` (`Allow`), `TrailingSlashPolicy` (`strict | strip | redirect`),
  `Accept` negotiation, trusted-proxy client resolution, single-pass multipart parsing, and
- Pure deterministic `Loopback` executing the entire effect algebra and WebSocket sessions with
  zero sockets.

Soundness theorems are proved in `Lanes/Web/Http/EffectRouterSound.lean`.
-/

@[expose] public section

namespace Lanes.Http.Effect

open Lanes.Http

universe u

/-! ## Live tokens, outbound HTTP, and first-class WebSockets -/

/-- Live subscription token minted for `.liveQuery` routes. -/
structure LiveToken where
  topic : String
  version : Nat
  deriving DecidableEq, Repr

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

/-- Empty extension functor (`fun _ => Empty`) used by default in `RouteEff` / `EffectRouter`. -/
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

/-- An effect produced by a first-class WebSocket endpoint on an incoming message or disconnect.
Every DB call carries an explicit correlation id (`corrId : ReqId`) admitted through
`Gate.Pending`. -/
inductive WsAction (Q : Type → Type u) (Cmd : Type → Type) : Type (max 1 u) where
  | send (msg : WebSocket.Message)
  | close (code : Nat := 1000) (reason : String := "")
  | subscribe (topic : String)
  | unsubscribe (topic : String)
  | publish (topic : String) (msg : WebSocket.Message)
  | query {β : Type} (corrId : ReqId) (q : Q β) (onResult : Except String β → List WebSocket.Message)
  | txn {R : Type} (corrId : ReqId) (c : Cmd R) (onResult : Except String R → List WebSocket.Message)

/-- First-class typed WebSocket endpoint with per-connection typed state `S` executed inside
`EffectRouter`, inheriting the owning `SubRouter`'s `AuthScheme`, CSWSH `OriginPolicy`,
`GateConfig` caps/timeouts, and DB pre-upgrade authorization (`onConnect`). -/
structure WsEndpoint (Q : Type → Type u) (Cmd : Type → Type) (S : Type := String) : Type (max 1 u) where
  subprotocol : Option String := none
  config : WebSocket.Session.Config := {}
  /-- Origin policy for browser WebSocket upgrades; `.inherit` uses the owning `SubRouter`'s
  `auth.origin` and fails closed when unset. -/
  origin : WebSocket.OriginPolicy := .inherit
  /-- Admission gate caps and timeouts for correlated DB calls issued over this socket. -/
  gate : GateConfig := {}
  /-- DB pre-upgrade authorization hook: `some initState` accepts the upgrade (`101`), `none`
  refuses with `403`. -/
  onConnect : Q (Option S)
  /-- Pure per-message state transition receiving current state `S` and decoded WS message,
  returning updated state `S` and emitted `WsAction`s. -/
  onMessage : S → WebSocket.Message → S × List (WsAction Q Cmd) := fun s _ => (s, [])
  /-- Pure disconnect hook invoked when the socket closes, receiving its final state `S`. -/
  onDisconnect : S → List (WsAction Q Cmd) := fun _ => []

/-- Convenience constructor for stateless `String`-tagged WebSocket endpoints. -/
def WsEndpoint.stateless {Q : Type → Type u} {Cmd : Type → Type}
    (onConnect : Q (Option String))
    (onMessage : String → WebSocket.Message → List (WsAction Q Cmd))
    (onDisconnect : String → List (WsAction Q Cmd) := fun _ => [])
    (subprotocol : Option String := none)
    (config : WebSocket.Session.Config := {})
    (origin : WebSocket.OriginPolicy := .inherit)
    (gate : GateConfig := {}) : WsEndpoint Q Cmd String where
  subprotocol := subprotocol
  config := config
  origin := origin
  gate := gate
  onConnect := onConnect
  onMessage s m := (s, onMessage s m)
  onDisconnect := onDisconnect

/-- Check CSWSH origin policy against the owning sub-router's origin (failing closed when
`.inherit` resolves with `routerOrigin = none`). -/
def WsEndpoint.checkOrigin {Q : Type → Type u} {Cmd : Type → Type} {S : Type}
    (ep : WsEndpoint Q Cmd S) (routerOrigin : Option String) (req : Request) : Bool :=
  match ep.origin.resolve routerOrigin with
  | .allowAny => true
  | .exact orig => req.sameOrigin orig
  | .inherit => false

/-! ## Unified `RouteEffEx Q Cmd Ext α` / `RouteEff Q Cmd α` effect algebra -/

/-- Extensible unified effect algebra for all HTTP and WebSocket routes: reads, live queries, typed
write commands, password hashing/verification, CSPRNG bytes, outbound HTTP, chunked and pull-based
`O(1)`-RAM streaming, first-class stateful WebSockets, and optional user-defined extension effects
`Ext : Type → Type`. -/
inductive RouteEffEx (Q : Type → Type u) (Cmd : Type → Type) (Ext : Type → Type) :
    Type → Type (max 1 u) where
  | pure {α : Type} (a : α) : RouteEffEx Q Cmd Ext α
  | query {α β : Type} (q : Q β) (k : Except String β → RouteEffEx Q Cmd Ext α) :
      RouteEffEx Q Cmd Ext α
  | liveQuery {α β : Type} (q : Q β) (topic : String)
      (k : Except String β → Option LiveToken → RouteEffEx Q Cmd Ext α) : RouteEffEx Q Cmd Ext α
  | txn {α R : Type} (c : Cmd R) (k : Except String R → RouteEffEx Q Cmd Ext α) :
      RouteEffEx Q Cmd Ext α
  | hashPassword {α : Type} (password : String) (k : String → RouteEffEx Q Cmd Ext α) :
      RouteEffEx Q Cmd Ext α
  | verifyPassword {α : Type} (password storedHash : String) (k : Bool → RouteEffEx Q Cmd Ext α) :
      RouteEffEx Q Cmd Ext α
  | randomBytes {α : Type} (n : Nat) (k : ByteArray → RouteEffEx Q Cmd Ext α) :
      RouteEffEx Q Cmd Ext α
  | httpCall {α : Type} (req : OutboundHttpReq)
      (k : Except String OutboundHttpResp → RouteEffEx Q Cmd Ext α) : RouteEffEx Q Cmd Ext α
  | stream {α : Type} (status : Nat) (headers : List (String × String)) (chunks : List ByteArray)
      (k : Response → RouteEffEx Q Cmd Ext α) : RouteEffEx Q Cmd Ext α
  | streamPull {α : Type} (status : Nat) (headers : List (String × String))
      (source : StreamSource Ext) (k : Response → RouteEffEx Q Cmd Ext α) : RouteEffEx Q Cmd Ext α
  | ws {α S : Type} (handler : WsEndpoint Q Cmd S) (k : Response → RouteEffEx Q Cmd Ext α) :
      RouteEffEx Q Cmd Ext α
  | ext {α β : Type} (op : Ext β) (k : β → RouteEffEx Q Cmd Ext α) : RouteEffEx Q Cmd Ext α

/-- Default `RouteEff` with no extension effects (`Ext = NoExt`), zero boilerplate for standard apps. -/
abbrev RouteEff (Q : Type → Type u) (Cmd : Type → Type) := RouteEffEx Q Cmd NoExt

namespace RouteEffEx

def bind {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {α β : Type} :
    RouteEffEx Q Cmd Ext α → (α → RouteEffEx Q Cmd Ext β) → RouteEffEx Q Cmd Ext β
  | .pure a, f => f a
  | .query q k, f => .query q fun r => bind (k r) f
  | .liveQuery q t k, f => .liveQuery q t fun r tok => bind (k r tok) f
  | .txn c k, f => .txn c fun r => bind (k r) f
  | .hashPassword pw k, f => .hashPassword pw fun h => bind (k h) f
  | .verifyPassword pw h k, f => .verifyPassword pw h fun ok => bind (k ok) f
  | .randomBytes n k, f => .randomBytes n fun b => bind (k b) f
  | .httpCall req k, f => .httpCall req fun r => bind (k r) f
  | .stream s hs cs k, f => .stream s hs cs fun r => bind (k r) f
  | .streamPull s hs src k, f => .streamPull s hs src fun r => bind (k r) f
  | .ws h k, f => .ws h fun r => bind (k r) f
  | .ext op k, f => .ext op fun r => bind (k r) f

instance {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} :
    Monad (RouteEffEx Q Cmd Ext) where
  pure := RouteEffEx.pure
  bind := RouteEffEx.bind

/-- Map the final `Response` produced by a `RouteEffEx` without altering its effect structure. -/
def mapResponse {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} (f : Response → Response) :
    RouteEffEx Q Cmd Ext Response → RouteEffEx Q Cmd Ext Response
  | .pure r => .pure (f r)
  | .query q k => .query q fun r => mapResponse f (k r)
  | .liveQuery q t k => .liveQuery q t fun r tok => mapResponse f (k r tok)
  | .txn c k => .txn c fun r => mapResponse f (k r)
  | .hashPassword pw k => .hashPassword pw fun h => mapResponse f (k h)
  | .verifyPassword pw h k => .verifyPassword pw h fun ok => mapResponse f (k ok)
  | .randomBytes n k => .randomBytes n fun b => mapResponse f (k b)
  | .httpCall req k => .httpCall req fun r => mapResponse f (k r)
  | .stream s hs cs k => .stream s hs cs fun r => mapResponse f (k r)
  | .streamPull s hs src k => .streamPull s hs src fun r => mapResponse f (k r)
  | .ws h k => .ws h fun r => mapResponse f (k r)
  | .ext op k => .ext op fun r => mapResponse f (k r)

def respond {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} (resp : Response) :
    RouteEffEx Q Cmd Ext Response :=
  .pure resp

def runQuery {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {β : Type} (q : Q β) :
    RouteEffEx Q Cmd Ext (Except String β) :=
  .query q .pure

def runLiveQuery {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {β : Type}
    (q : Q β) (topic : String) : RouteEffEx Q Cmd Ext (Except String β × Option LiveToken) :=
  .liveQuery q topic fun r tok => .pure (r, tok)

def runTxn {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {R : Type} (c : Cmd R) :
    RouteEffEx Q Cmd Ext (Except String R) :=
  .txn c .pure

def hashPw {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} (password : String) :
    RouteEffEx Q Cmd Ext String :=
  .hashPassword password .pure

def verifyPw {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type}
    (password storedHash : String) : RouteEffEx Q Cmd Ext Bool :=
  .verifyPassword password storedHash .pure

def randBytes {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} (n : Nat) :
    RouteEffEx Q Cmd Ext ByteArray :=
  .randomBytes n .pure

def fetch {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} (req : OutboundHttpReq) :
    RouteEffEx Q Cmd Ext (Except String OutboundHttpResp) :=
  .httpCall req .pure

def streamResp {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} (status : Nat)
    (headers : List (String × String)) (chunks : List ByteArray) : RouteEffEx Q Cmd Ext Response :=
  .stream status headers chunks .pure

def streamPullResp {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} (status : Nat)
    (headers : List (String × String)) (source : StreamSource Ext) : RouteEffEx Q Cmd Ext Response :=
  .streamPull status headers source .pure

def wsUpgrade {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {S : Type}
    (handler : WsEndpoint Q Cmd S) : RouteEffEx Q Cmd Ext Response :=
  .ws handler .pure

def runExt {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {β : Type} (op : Ext β) :
    RouteEffEx Q Cmd Ext β :=
  .ext op .pure

/-- `true` iff the effect produces an immediate response without touching DB, crypto, HTTP,
streaming, WebSockets, or extension effects. -/
def isPure {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {α : Type} :
    RouteEffEx Q Cmd Ext α → Bool
  | .pure _ => true
  | _ => false

end RouteEffEx

namespace RouteEff

abbrev bind := @RouteEffEx.bind
abbrev mapResponse := @RouteEffEx.mapResponse
abbrev respond := @RouteEffEx.respond
abbrev runQuery := @RouteEffEx.runQuery
abbrev runLiveQuery := @RouteEffEx.runLiveQuery
abbrev runTxn := @RouteEffEx.runTxn
abbrev hashPw := @RouteEffEx.hashPw
abbrev verifyPw := @RouteEffEx.verifyPw
abbrev randBytes := @RouteEffEx.randBytes
abbrev fetch := @RouteEffEx.fetch
abbrev streamResp := @RouteEffEx.streamResp
abbrev streamPullResp := @RouteEffEx.streamPullResp
abbrev wsUpgrade := @RouteEffEx.wsUpgrade
abbrev runExt := @RouteEffEx.runExt
abbrev isPure := @RouteEffEx.isPure

end RouteEff

/-! ## Request context, DB-backed `AuthScheme`, and AuthZ narrowing -/

/-- Typed metadata attached to a request before a route runs inside `EffectRouter`. -/
structure Ctx (U : Type) where
  request : Request
  client : ClientInfo
  arrived_ms : Nat
  auth : Option (AuthenticatedAs U)
  flash : Option String := none
  routerOrigin : Option String := none

namespace Ctx

def arrived_s {U : Type} (c : Ctx U) : Nat := c.arrived_ms / 1000
def user? {U : Type} (c : Ctx U) : Option U := c.auth.map (·.user)
def csrf? {U : Type} (c : Ctx U) : Option String := c.auth.map (·.csrfToken)
def isHtmx {U : Type} (c : Ctx U) : Bool := c.request.isHtmx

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
  checkCsrf : Request → Option (AuthenticatedAs U) → Bool :=
    defaultCheckCsrf keys origin anonCsrf csrfField csrfHeader
  onUnauthenticated : Request → Response := fun req => Http.formatError req 401 "unauthorized"
  onForbidden : Request → Response := fun req => Http.formatError req 403 "forbidden"

namespace AuthScheme

def authenticate {Q : Type → Type u} {U : Type} (scheme : AuthScheme Q U) (req : Request) :
    Option (AuthenticatedAs U) :=
  (scheme.verify (req.arrived_ms / 1000) req).map fun (user, sessionKey, viaCookie) =>
    let csrfToken := match scheme.keys with
      | some keys => Auth.formToken keys sessionKey
      | none => ""
    ⟨user, sessionKey, csrfToken, viaCookie⟩

def context {Q : Type → Type u} {U : Type} (scheme : AuthScheme Q U)
    (proxy : TrustedProxyConfig) (req : Request) : Ctx U :=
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
    routerOrigin := scheme.origin }

end AuthScheme

/-- Enforce `maxBodyBytes`, pure `AuthScheme.verify`, CSRF, optional DB-backed `checkDb` session
revocation, and composable AuthZ predicate `authz : U → Bool` before invoking `run`. -/
def guard {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {U : Type}
    (scheme : AuthScheme Q U) (policy : RoutePolicy) (authz : U → Bool)
    (formatErr : Request → Nat → String → Response) (ctx : Ctx U)
    (run : Option (AuthenticatedAs U) → RouteEffEx Q Cmd Ext Response) :
    RouteEffEx Q Cmd Ext Response :=
  match policy.maxBodyBytes with
  | some limit =>
    if limit < ctx.request.body.size then
      .pure (formatErr ctx.request 413 "request body too large")
    else checkAuth
  | none => checkAuth
where
  checkAuth : RouteEffEx Q Cmd Ext Response :=
    match policy.auth, ctx.auth with
    | .required, none => .pure (scheme.onUnauthenticated ctx.request)
    | _, auth =>
      if policy.csrf && ctx.request.method.isMutating && !scheme.checkCsrf ctx.request auth then
        .pure (scheme.onForbidden ctx.request)
      else
        match scheme.checkDb, auth with
        | some q, some a =>
          .query (q a.user a.sessionKey) fun
            | .ok (some verifiedUser) =>
              if authz verifiedUser then run (some { a with user := verifiedUser })
              else .pure (scheme.onForbidden ctx.request)
            | _ =>
              match policy.auth with
              | .required => .pure (scheme.onUnauthenticated ctx.request)
              | .any => run none
        | none, some a =>
          if authz a.user then run (some a)
          else .pure (scheme.onForbidden ctx.request)
        | _, none => run none

/-! ## Typed endpoints, mounted sub-routers, and unified `EffectRouterEx` / `EffectRouter` -/

/-- One typed route inside a `SubRouterEx Q Cmd Ext U`. -/
structure EndpointEx (Q : Type → Type u) (Cmd : Type → Type) (Ext : Type → Type) (U : Type) :
    Type (max 1 u) where
  name : String
  method : Method
  policy : RoutePolicy := {}
  /-- Authorization predicate enforced after authentication (and after `checkDb` when set). -/
  authz : U → Bool := fun _ => true
  matchPath : List String → Bool
  match? : Request → Option (Ctx U → Option (AuthenticatedAs U) → RouteEffEx Q Cmd Ext Response)

/-- Default `Endpoint` with `Ext = NoExt`. -/
abbrev Endpoint (Q : Type → Type u) (Cmd : Type → Type) (U : Type) := EndpointEx Q Cmd NoExt U

namespace EndpointEx

/-- General effect route (optional auth). Malformed typed query parameters automatically return
`400` via `formatError`. -/
def eff {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {U α β : Type}
    (name : String) (route : TypedRoute α β) (policy : RoutePolicy := {})
    (handle : α → β → Ctx U → RouteEffEx Q Cmd Ext Response) : EndpointEx Q Cmd Ext U where
  name := name
  method := route.method
  policy := policy
  matchPath segs := (route.matchPath? segs).isSome
  match? req := (route.match? req).map fun (a, eb) ctx _ =>
    match eb with
    | .ok b => handle a b ctx
    | .error msg => .pure (Http.formatError ctx.request 400 msg)

/-- Authenticated effect route: `handle` receives `AuthenticatedAs U`. -/
def effAuth {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {U α β : Type}
    (name : String) (route : TypedRoute α β) (policy : RoutePolicy := { auth := .required })
    (handle : α → β → Ctx U → AuthenticatedAs U → RouteEffEx Q Cmd Ext Response) :
    EndpointEx Q Cmd Ext U where
  name := name
  method := route.method
  policy := { policy with auth := .required }
  matchPath segs := (route.matchPath? segs).isSome
  match? req := (route.match? req).map fun (a, eb) ctx auth =>
    match auth, eb with
    | some me, .ok b => handle a b ctx me
    | some _, .error msg => .pure (Http.formatError ctx.request 400 msg)
    | none, _ => .pure (Http.formatError ctx.request 401 "unauthorized")

/-- Role-narrowed authenticated effect route: narrows `U → Option Role` (enforcing `403` via
`guard` when `narrow u = none`) and passes `AuthenticatedAs Role` to `handle`. -/
def effRole {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {U Role α β : Type}
    (name : String) (route : TypedRoute α β) (narrow : U → Option Role)
    (policy : RoutePolicy := { auth := .required })
    (handle : α → β → Ctx U → AuthenticatedAs Role → RouteEffEx Q Cmd Ext Response) :
    EndpointEx Q Cmd Ext U where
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
      | none => .pure (Http.formatError ctx.request 403 "forbidden")
    | some _, .error msg => .pure (Http.formatError ctx.request 400 msg)
    | none, _ => .pure (Http.formatError ctx.request 401 "unauthorized")

/-- First-class authenticated WebSocket route with typed per-connection state `S`: inherits the
owning `SubRouter`'s `AuthScheme`, DB `checkDb` revocation, and CSWSH `OriginPolicy` check before
emitting `.ws`. -/
def wsAuth {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {U S α β : Type}
    (name : String) (route : TypedRoute α β)
    (policy : RoutePolicy := { auth := .required, csrf := false })
    (handle : α → β → Ctx U → AuthenticatedAs U → WsEndpoint Q Cmd S) : EndpointEx Q Cmd Ext U :=
  effAuth name route { policy with auth := .required, csrf := false } fun a b ctx me =>
    let wsEp := handle a b ctx me
    if wsEp.checkOrigin ctx.routerOrigin ctx.request then
      RouteEffEx.wsUpgrade wsEp
    else
      .pure (Http.formatError ctx.request 403 "websocket origin forbidden")

/-- First-class role-narrowed WebSocket route (`U → Option Role` AuthZ + CSWSH origin check). -/
def wsRole {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {U Role S α β : Type}
    (name : String) (route : TypedRoute α β) (narrow : U → Option Role)
    (policy : RoutePolicy := { auth := .required, csrf := false })
    (handle : α → β → Ctx U → AuthenticatedAs Role → WsEndpoint Q Cmd S) : EndpointEx Q Cmd Ext U :=
  effRole name route narrow { policy with auth := .required, csrf := false } fun a b ctx roleAuth =>
    let wsEp := handle a b ctx roleAuth
    if wsEp.checkOrigin ctx.routerOrigin ctx.request then
      RouteEffEx.wsUpgrade wsEp
    else
      .pure (Http.formatError ctx.request 403 "websocket origin forbidden")

/-- Static assets route inside `EffectRouterEx` (supporting ETag, `Range`/`206`/`416`,
`Last-Modified`, and `Accept-Encoding`). -/
def static {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {U : Type}
    (name : String) (assets : List Static.Asset) : EndpointEx Q Cmd Ext U where
  name := name
  method := .get
  policy := { auth := .any, csrf := false, securityHeaders := false, flash := false }
  matchPath _ := false
  match? req := (Static.serve assets req).map fun resp _ _ => .pure resp

end EndpointEx

namespace Endpoint

abbrev eff := @EndpointEx.eff
abbrev effAuth := @EndpointEx.effAuth
abbrev effRole := @EndpointEx.effRole
abbrev wsAuth := @EndpointEx.wsAuth
abbrev wsRole := @EndpointEx.wsRole
abbrev static := @EndpointEx.static

end Endpoint

/-- A mounted sub-router owning its path prefix, `AuthScheme` (including optional DB session
revocation), `Cors`, `RateLimit`, middleware, error formatter, and typed user `U`. -/
structure SubRouterEx (Q : Type → Type u) (Cmd : Type → Type) (Ext : Type → Type) (U : Type) :
    Type (max 1 u) where
  prefixSegs : List String := []
  prefixClean : ∀ s ∈ prefixSegs, Segment.Clean s := by decide
  auth : AuthScheme Q U := {}
  cors : Option Cors.Config := none
  rateLimit : Option RateLimitPolicy := none
  middleware : Request → Response → Response := fun _ r => r
  formatError : Request → Nat → String → Response := fun req st msg => Http.formatError req st msg
  endpoints : List (EndpointEx Q Cmd Ext U)

/-- Default `SubRouter` with `Ext = NoExt`. -/
abbrev SubRouter (Q : Type → Type u) (Cmd : Type → Type) (U : Type) := SubRouterEx Q Cmd NoExt U

/-- Prefix a `TypedRoute` under `sub`'s mount path so `TypedRoute.link` carries the full prefix. -/
def SubRouterEx.under {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {U α β : Type}
    (sub : SubRouterEx Q Cmd Ext U) (r : TypedRoute α β) : TypedRoute α β :=
  r.under sub.prefixSegs sub.prefixClean

/-- User-type-erased mounted endpoint carrying its sub-router's `Cors`, `RateLimit`, middleware,
and proved policy theorems (`run_maxBody`, `run_requires_auth`, `run_enforces_csrf`,
`run_enforces_authz`), allowing one `EffectRouterEx` to mount sub-routers with distinct user types. -/
structure MountedEndpointEx (Q : Type → Type u) (Cmd : Type → Type) (Ext : Type → Type) :
    Type (max 1 u) where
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
  run : TrustedProxyConfig → Request → Option (RouteEffEx Q Cmd Ext Response)
  run_some_iff : ∀ cfg req, (run cfg req).isSome = matchesReq req
  run_maxBody :
    ∀ cfg req limit, matchesReq req = true → policy.maxBodyBytes = some limit →
      limit < req.body.size →
      run cfg req = some (.pure (postProcess req (onTooLarge req)))
  run_requires_auth :
    ∀ cfg req, matchesReq req = true → policy.auth = .required → verifyOk req = false →
      (∀ limit, policy.maxBodyBytes = some limit → req.body.size ≤ limit) →
      run cfg req = some (.pure (postProcess req (onUnauthenticated req)))
  run_enforces_csrf :
    ∀ cfg req, matchesReq req = true → policy.csrf = true → req.method.isMutating = true →
      csrfOk req = false →
      (∀ limit, policy.maxBodyBytes = some limit → req.body.size ≤ limit) →
      (policy.auth = .required → verifyOk req = true) →
      run cfg req = some (.pure (postProcess req (onForbidden req)))
  run_enforces_authz :
    ∀ cfg req, matchesReq req = true → hasCheckDb = false → verifyOk req = true →
      authzOk req = false →
      (∀ limit, policy.maxBodyBytes = some limit → req.body.size ≤ limit) →
      (policy.csrf = true → req.method.isMutating = true → csrfOk req = true) →
      run cfg req = some (.pure (postProcess req (onForbidden req)))

/-- Default `MountedEndpoint` with `Ext = NoExt`. -/
abbrev MountedEndpoint (Q : Type → Type u) (Cmd : Type → Type) := MountedEndpointEx Q Cmd NoExt

/-! ### Guard lemmas needed for `SubRouterEx.mount` -/

/-- When `policy.maxBodyBytes = some limit` is exceeded, `guard` immediately returns `413`
without invoking DB, crypto, HTTP, WebSockets, or extension effects. -/
theorem guard_maxBody {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {U : Type}
    (scheme : AuthScheme Q U) (policy : RoutePolicy) (authz : U → Bool)
    (formatErr : Request → Nat → String → Response) (ctx : Ctx U)
    (run : Option (AuthenticatedAs U) → RouteEffEx Q Cmd Ext Response)
    {limit : Nat} (hlim : policy.maxBodyBytes = some limit) (hbig : limit < ctx.request.body.size) :
    guard scheme policy authz formatErr ctx run =
      .pure (formatErr ctx.request 413 "request body too large") := by
  simp [guard, hlim, hbig]

/-- When `policy.auth = .required` and `ctx.auth = none` (within body limit), `guard` immediately
returns `scheme.onUnauthenticated` without touching DB, crypto, HTTP, WebSockets, or extensions. -/
theorem guard_auth {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {U : Type}
    (scheme : AuthScheme Q U) (policy : RoutePolicy) (authz : U → Bool)
    (formatErr : Request → Nat → String → Response) (ctx : Ctx U)
    (run : Option (AuthenticatedAs U) → RouteEffEx Q Cmd Ext Response)
    (hauth : policy.auth = .required) (hnone : ctx.auth = none)
    (hbody : ∀ limit, policy.maxBodyBytes = some limit → ctx.request.body.size ≤ limit) :
    guard scheme policy authz formatErr ctx run = .pure (scheme.onUnauthenticated ctx.request) := by
  unfold guard
  cases hm : policy.maxBodyBytes with
  | none => simp [guard.checkAuth, hauth, hnone]
  | some limit =>
    have hnot : ¬ (limit < ctx.request.body.size) := Nat.not_lt.mpr (hbody limit hm)
    simp [hnot, guard.checkAuth, hauth, hnone]

/-- When `policy.csrf = true` on a mutating request and `checkCsrf` fails (within body limit and
after auth check), `guard` immediately returns `scheme.onForbidden`. -/
theorem guard_csrf {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {U : Type}
    (scheme : AuthScheme Q U) (policy : RoutePolicy) (authz : U → Bool)
    (formatErr : Request → Nat → String → Response) (ctx : Ctx U)
    (run : Option (AuthenticatedAs U) → RouteEffEx Q Cmd Ext Response)
    (hcsrf : policy.csrf = true) (hmut : ctx.request.method.isMutating = true)
    (hfail : scheme.checkCsrf ctx.request ctx.auth = false)
    (hbody : ∀ limit, policy.maxBodyBytes = some limit → ctx.request.body.size ≤ limit)
    (hauth : policy.auth = .required → ctx.auth.isSome = true) :
    guard scheme policy authz formatErr ctx run = .pure (scheme.onForbidden ctx.request) := by
  have hc : guard.checkAuth scheme policy authz ctx run = .pure (scheme.onForbidden ctx.request) := by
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

/-- When `authz` rejects the authenticated user (with pure `checkDb = none`, passing body and CSRF
checks), `guard` immediately returns `scheme.onForbidden` without invoking the handler. -/
theorem guard_authz {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {U : Type}
    (scheme : AuthScheme Q U) (policy : RoutePolicy) (authz : U → Bool)
    (formatErr : Request → Nat → String → Response) (ctx : Ctx U)
    (run : Option (AuthenticatedAs U) → RouteEffEx Q Cmd Ext Response)
    {a : AuthenticatedAs U} (hdb : scheme.checkDb = none) (ha : ctx.auth = some a)
    (hdeny : authz a.user = false)
    (hbody : ∀ limit, policy.maxBodyBytes = some limit → ctx.request.body.size ≤ limit)
    (hcsrf : policy.csrf = true → ctx.request.method.isMutating = true →
      scheme.checkCsrf ctx.request ctx.auth = true) :
    guard scheme policy authz formatErr ctx run = .pure (scheme.onForbidden ctx.request) := by
  have hc : guard.checkAuth scheme policy authz ctx run = .pure (scheme.onForbidden ctx.request) := by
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

/-- Erase `U` from a `SubRouterEx`, proving body-limit, auth, CSRF, and AuthZ enforcement once for
every mounted endpoint. -/
def SubRouterEx.mount {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {U : Type}
    (sub : SubRouterEx Q Cmd Ext U) : List (MountedEndpointEx Q Cmd Ext) :=
  sub.endpoints.map fun ep =>
    let subReq (req : Request) : Option Request :=
      (Endpoint.stripPrefix sub.prefixSegs req.path).map fun rest => { req with path := rest }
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
        match Endpoint.stripPrefix sub.prefixSegs segs with
        | some rest => ep.matchPath rest
        | none => false
      matchesReq := fun req => (matchSub req).isSome
      verifyOk := fun req => (sub.auth.authenticate req).isSome
      csrfOk := fun req => sub.auth.checkCsrf req (sub.auth.authenticate req)
      authzOk := fun req =>
        match sub.auth.authenticate req with
        | some a => ep.authz a.user
        | none => false
      hasCheckDb := sub.auth.checkDb.isSome
      onUnauthenticated := sub.auth.onUnauthenticated
      onForbidden := sub.auth.onForbidden
      onTooLarge := fun req => sub.formatError req 413 "request body too large"
      run := fun cfg req =>
        (matchSub req).map fun fn =>
          let ctx := sub.auth.context cfg req
          (guard sub.auth ep.policy ep.authz sub.formatError ctx (fn ctx)).mapResponse (post req)
      run_some_iff := fun cfg req => by
        cases h : matchSub req <;> simp
      run_maxBody := fun cfg req limit hm hlim hbig => by
        cases h : matchSub req with
        | none => simp [h] at hm
        | some fn =>
          simp only [Option.map_some, Option.some.injEq]
          rw [guard_maxBody sub.auth ep.policy ep.authz sub.formatError _ (fn _) hlim hbig]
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
          rw [guard_auth sub.auth ep.policy ep.authz sub.formatError _ (fn _) hauth
            (by simp [AuthScheme.context, hnone]) hbody]
          rfl
      run_enforces_csrf := fun cfg req hm hcsrf hmut hfail hbody hauth => by
        cases h : matchSub req with
        | none => simp [h] at hm
        | some fn =>
          simp only [Option.map_some, Option.some.injEq]
          rw [guard_csrf sub.auth ep.policy ep.authz sub.formatError _ (fn _) hcsrf hmut hfail hbody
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
          cases ha : sub.auth.authenticate req with
          | none => simp [ha] at hv
          | some a =>
            have haDeny : ep.authz a.user = false := by simpa [ha] using hdeny
            simp only [Option.map_some, Option.some.injEq]
            rw [guard_authz sub.auth ep.policy ep.authz sub.formatError _ (fn _) hdbNone
              (by simp [AuthScheme.context, ha]) haDeny hbody
              (fun hcp hmp => by
                simp only [AuthScheme.context]
                exact hcsrf hcp hmp)]
            rfl }

/-- Unified application router composed from mounted `SubRouterEx`s, with trusted-proxy resolution,
trailing-slash policy (`strict | strip | redirect`), CORS, rate-limiting, `Accept`-negotiated
`404`, and automatic `405 Method Not Allowed` (`Allow`). -/
structure EffectRouterEx (Q : Type → Type u) (Cmd : Type → Type) (Ext : Type → Type) :
    Type (max 1 u) where
  endpoints : List (MountedEndpointEx Q Cmd Ext)
  proxy : TrustedProxyConfig := {}
  trailingSlash : TrailingSlashPolicy := .strict
  cors : Option Cors.Config := none
  rateLimit : Option RateLimitPolicy := none
  notFound : Request → Response := fun req => Http.formatError req 404 "not found"
  onMethodNotAllowed : List Method → Request → Response := defaultMethodNotAllowed

/-- Default `EffectRouter` with `Ext = NoExt`. -/
abbrev EffectRouter (Q : Type → Type u) (Cmd : Type → Type) := EffectRouterEx Q Cmd NoExt

namespace EffectRouterEx

def empty {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type}
    (proxy : TrustedProxyConfig := {})
    (trailingSlash : TrailingSlashPolicy := .strict)
    (cors : Option Cors.Config := none)
    (rateLimit : Option RateLimitPolicy := none) : EffectRouterEx Q Cmd Ext :=
  { endpoints := [], proxy, trailingSlash, cors, rateLimit }

def mount {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {U : Type}
    (router : EffectRouterEx Q Cmd Ext) (sub : SubRouterEx Q Cmd Ext U) : EffectRouterEx Q Cmd Ext :=
  { router with endpoints := router.endpoints ++ sub.mount }

/-- Normalize a request's path according to `router.trailingSlash`. -/
def normalizeReq {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type}
    (router : EffectRouterEx Q Cmd Ext) (req : Request) : Request :=
  { req with path := router.trailingSlash.normalize req.path }

/-- First mounted endpoint matching `req` (after trailing-slash normalization, with `HEAD` → `GET`
fallback). -/
def findEndpoint {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type}
    (router : EffectRouterEx Q Cmd Ext) (req : Request) :
    Option (MountedEndpointEx Q Cmd Ext × RouteEffEx Q Cmd Ext Response) :=
  let normReq := router.normalizeReq req
  match router.endpoints.findSome? fun ep => (ep.run router.proxy normReq).map (ep, ·) with
  | some hit => some hit
  | none =>
    if normReq.method == .head then
      let asGet := { normReq with method := .get }
      router.endpoints.findSome? fun ep => (ep.run router.proxy asGet).map (ep, ·)
    else none

/-- Deduplicated HTTP methods allowed on `segs` across all mounted sub-routers. -/
def allowedMethods {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type}
    (router : EffectRouterEx Q Cmd Ext) (segs : List String) : List Method :=
  let normSegs := router.trailingSlash.normalize segs
  dedupMethods ((router.endpoints.filter (·.matchPath normSegs)).map (·.method))

/-- Find a sub-router CORS preflight response for a path matching some mounted endpoint. -/
def subPreflight? {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type}
    (router : EffectRouterEx Q Cmd Ext) (req : Request) : Option Response :=
  let normSegs := router.trailingSlash.normalize req.path
  router.endpoints.findSome? fun ep =>
    if ep.matchPath normSegs then ep.cors.bind (·.preflight? req) else none

/-- Decide the `RouteEffEx` for `req`: enforces top-level/sub-router CORS preflight, trailing-slash
redirect (`308`), mounted endpoint policies, `405 Method Not Allowed` (`Allow`), and `404`. -/
def decide {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type}
    (router : EffectRouterEx Q Cmd Ext) (req : Request) : RouteEffEx Q Cmd Ext Response :=
  match router.cors.bind (·.preflight? req) with
  | some resp => .pure resp
  | none =>
    match router.trailingSlash.redirectTarget? req with
    | some target =>
      .pure (Cors.applyOpt router.cors req (Response.redirect target 308))
    | none =>
      match router.subPreflight? req with
      | some resp => .pure resp
      | none =>
        let eff :=
          match router.findEndpoint req with
          | some (_, e) => e
          | none =>
            let allowed := router.allowedMethods req.path
            if allowed.isEmpty then .pure (router.notFound req)
            else .pure (router.onMethodNotAllowed allowed req)
        match router.cors with
        | none => eff
        | some cfg => eff.mapResponse (cfg.apply req)

end EffectRouterEx

namespace EffectRouter

abbrev empty := @EffectRouterEx.empty
abbrev mount := @EffectRouterEx.mount
abbrev normalizeReq := @EffectRouterEx.normalizeReq
abbrev findEndpoint := @EffectRouterEx.findEndpoint
abbrev allowedMethods := @EffectRouterEx.allowedMethods
abbrev subPreflight? := @EffectRouterEx.subPreflight?
abbrev decide := @EffectRouterEx.decide

end EffectRouter

/-! ## Pure deterministic `LoopbackEx` / `Loopback` executing `RouteEffEx` and stateful WS sessions -/

/-- Pure deterministic WebSocket session state with existential per-connection typed state `State`,
real `Gate.Pending` caps/timeouts, and correlated DB call tracking. -/
structure WsSession (Q : Type → Type u) (Cmd : Type → Type) : Type (max 1 u) where
  State : Type
  state : State
  endpoint : WsEndpoint Q Cmd State
  pending : Gate.Pending := {}
  /-- Armed `(corrId, deadline_ms)` entries for in-flight correlated DB calls. -/
  deadlines : List (ReqId × Nat) := []
  subscriptions : List String := []
  sent : List WebSocket.Message := []
  published : List (String × WebSocket.Message) := []
  closed : Option (Nat × String) := none

/-- Pure deterministic interpreter for `EffectRouterEx Q Cmd Ext`, running DB queries/transactions,
live queries, password hashing/verification, CSPRNG bytes, outbound HTTP mocks, chunked & pull-based
streaming, rate-limit buckets, extension effects `Ext`, and stateful WebSockets with zero sockets. -/
structure LoopbackEx (Q : Type → Type u) (Cmd : Type → Type) (Ext : Type → Type) (Db : Type) :
    Type (max 1 u) where
  router : EffectRouterEx Q Cmd Ext
  runQuery : ∀ {β : Type}, Moment → Db → Q β → Except String β
  runCmd : ∀ {R : Type}, Moment → (Nat → Int64) → Db → Cmd R → Except String (R × Db × Nat)
  runExt : ∀ {β : Type}, Ext β → β
  db : Db
  now_ms : Nat := 1_700_000_000_000
  nextId : Int64 := 1
  rngCounter : Nat := 1
  liveVersion : Nat := 1
  streamMaxChunks : Nat := 100000
  hashFn : String → String := fun pw => "argon2id$mock$" ++ pw
  verifyFn : String → String → Bool := fun pw stored => stored == "argon2id$mock$" ++ pw
  httpMock : OutboundHttpReq → Except String OutboundHttpResp :=
    fun _ => .error "no outbound http mock configured"
  /-- Top-level rate-limit token-bucket table. -/
  rateLimitTable : RateLimit.Table String := {}
  /-- Per-mounted-prefix rate-limit token-bucket tables. -/
  subRateLimitTables : Std.HashMap String (RateLimit.Table String) := ∅

namespace LoopbackEx

def moment {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {Db : Type}
    (lb : LoopbackEx Q Cmd Ext Db) : Moment :=
  { now_ms := lb.now_ms, seed := UInt64.ofNat lb.rngCounter }

def atTime {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {Db : Type}
    (lb : LoopbackEx Q Cmd Ext Db) (now_ms : Nat) : LoopbackEx Q Cmd Ext Db :=
  { lb with now_ms := max lb.now_ms now_ms }

def execEff {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {Db : Type} :
    LoopbackEx Q Cmd Ext Db → RouteEffEx Q Cmd Ext Response → LoopbackEx Q Cmd Ext Db × Response
  | lb, .pure resp => (lb, resp)
  | lb, .query q k =>
    let res := lb.runQuery lb.moment lb.db q
    execEff lb (k res)
  | lb, .liveQuery q topic k =>
    let res := lb.runQuery lb.moment lb.db q
    let tok : LiveToken := { topic, version := lb.liveVersion }
    execEff { lb with liveVersion := lb.liveVersion + 1 } (k res (some tok))
  | lb, .txn c k =>
    let ids : Nat → Int64 := fun n => lb.nextId + Int64.ofNat n
    match lb.runCmd lb.moment ids lb.db c with
    | .ok (r, db', used) =>
      execEff { lb with db := db', nextId := lb.nextId + Int64.ofNat used } (k (.ok r))
    | .error e =>
      execEff lb (k (.error e))
  | lb, .hashPassword pw k =>
    execEff lb (k (lb.hashFn pw))
  | lb, .verifyPassword pw stored k =>
    execEff lb (k (lb.verifyFn pw stored))
  | lb, .randomBytes n k =>
    let bytes := ByteArray.mk (Array.ofFn fun (i : Fin n) =>
      UInt8.ofNat ((lb.rngCounter + i.val) % 256))
    execEff { lb with rngCounter := lb.rngCounter + n + 1 } (k bytes)
  | lb, .httpCall req k =>
    execEff lb (k (lb.httpMock req))
  | lb, .stream status headers chunks k =>
    let body := chunks.foldl (· ++ ·) ByteArray.empty
    execEff lb (k { status, headers, body })
  | lb, .streamPull status headers src k =>
    let body := src.drain lb.runExt lb.streamMaxChunks
    execEff lb (k { status, headers, body })
  | lb, .ws handler k =>
    match lb.runQuery lb.moment lb.db handler.onConnect with
    | .ok (some _) =>
      let protoHdr := match handler.subprotocol with
        | some p => [("sec-websocket-protocol", p)]
        | none => []
      execEff lb (k {
        status := 101
        headers := ("upgrade", "websocket") :: ("connection", "Upgrade") :: protoHdr
        body := ByteArray.empty })
    | .ok none => execEff lb (k (Response.text "ws rejected\n" 403))
    | .error e => execEff lb (k (Response.text e 500))
  | lb, .ext op k =>
    execEff lb (k (lb.runExt op))

def checkSubRateLimit {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {Db : Type}
    (lb : LoopbackEx Q Cmd Ext Db) (req : Request) : Option Response × LoopbackEx Q Cmd Ext Db :=
  match lb.router.findEndpoint req with
  | none => (none, lb)
  | some (ep, _) =>
    match ep.rateLimit with
    | none => (none, lb)
    | some rl =>
      let bucketKey := "/" ++ "/".intercalate ep.prefixSegs
      let tab := lb.subRateLimitTables[bucketKey]?.getD {}
      let (lim?, tab') := rl.check lb.router.proxy tab req
      (lim?, { lb with subRateLimitTables := lb.subRateLimitTables.insert bucketKey tab' })

/-- Send one `Request` through single-pass `parseMultipart`, top-level and sub-router
`RateLimitPolicy` checks, `router.decide`, and `execEff`. -/
def send {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {Db : Type}
    (lb : LoopbackEx Q Cmd Ext Db) (request : Request) : LoopbackEx Q Cmd Ext Db × Response :=
  let baseReq : Request := { request with
    headers := request.headers.map fun (k, v) => (k.toLower, v)
    arrived_ms := if request.arrived_ms == 0 then lb.now_ms else request.arrived_ms }
  let req := baseReq.parseMultipart
  let (topLim?, topTab) := match lb.router.rateLimit with
    | none => (none, lb.rateLimitTable)
    | some rl => rl.check lb.router.proxy lb.rateLimitTable req
  let lb := { lb with rateLimitTable := topTab }
  match topLim? with
  | some resp => (lb, Cors.applyOpt lb.router.cors req resp)
  | none =>
    let (subLim?, lb) := lb.checkSubRateLimit req
    match subLim? with
    | some resp => (lb, Cors.applyOpt lb.router.cors req resp)
    | none => lb.execEff (lb.router.decide req)

/-- Extract a `WsSession` by evaluating `RouteEffEx` up to its `.ws` step (running `checkDb`
queries first), returning `.ok (lb, session)` on accepted `101` upgrade or `.error (lb, resp)`
on rejection (`401`/`403`/`404`/`405`/`500`). -/
def openWsEff {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {Db : Type} :
    LoopbackEx Q Cmd Ext Db → RouteEffEx Q Cmd Ext Response →
    Except (LoopbackEx Q Cmd Ext Db × Response) (LoopbackEx Q Cmd Ext Db × WsSession Q Cmd)
  | lb, .pure resp => .error (lb, resp)
  | lb, .query q k =>
    let res := lb.runQuery lb.moment lb.db q
    openWsEff lb (k res)
  | lb, .liveQuery q topic k =>
    let res := lb.runQuery lb.moment lb.db q
    let tok : LiveToken := { topic, version := lb.liveVersion }
    openWsEff { lb with liveVersion := lb.liveVersion + 1 } (k res (some tok))
  | lb, .txn c k =>
    let ids : Nat → Int64 := fun n => lb.nextId + Int64.ofNat n
    match lb.runCmd lb.moment ids lb.db c with
    | .ok (r, db', used) =>
      openWsEff { lb with db := db', nextId := lb.nextId + Int64.ofNat used } (k (.ok r))
    | .error e => openWsEff lb (k (.error e))
  | lb, .hashPassword pw k => openWsEff lb (k (lb.hashFn pw))
  | lb, .verifyPassword pw stored k => openWsEff lb (k (lb.verifyFn pw stored))
  | lb, .randomBytes n k =>
    let bytes := ByteArray.mk (Array.ofFn fun (i : Fin n) =>
      UInt8.ofNat ((lb.rngCounter + i.val) % 256))
    openWsEff { lb with rngCounter := lb.rngCounter + n + 1 } (k bytes)
  | lb, .httpCall req k => openWsEff lb (k (lb.httpMock req))
  | lb, .stream status headers chunks k =>
    let body := chunks.foldl (· ++ ·) ByteArray.empty
    openWsEff lb (k { status, headers, body })
  | lb, .streamPull status headers src k =>
    let body := src.drain lb.runExt lb.streamMaxChunks
    openWsEff lb (k { status, headers, body })
  | lb, .ws (S := S) handler _ =>
    match lb.runQuery lb.moment lb.db handler.onConnect with
    | .ok (some st) => .ok (lb, { State := S, state := st, endpoint := handler })
    | .ok none => .error (lb, Response.text "ws rejected\n" 403)
    | .error e => .error (lb, Response.text e 500)
  | lb, .ext op k => openWsEff lb (k (lb.runExt op))

/-- Open a first-class WebSocket session through `router.decide` (enforcing auth, `checkDb`,
AuthZ, CSWSH origin, and `onConnect`). -/
def openWs {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {Db : Type}
    (lb : LoopbackEx Q Cmd Ext Db) (request : Request) :
    Except (LoopbackEx Q Cmd Ext Db × Response) (LoopbackEx Q Cmd Ext Db × WsSession Q Cmd) :=
  let req := { request with
    headers := request.headers.map fun (k, v) => (k.toLower, v)
    arrived_ms := if request.arrived_ms == 0 then lb.now_ms else request.arrived_ms }
  lb.openWsEff (lb.router.decide req)

/-- Admit a correlated DB call id `corrId` into `ws.pending` through `Gate.Pending.admit`
(enforcing `maxPending` and deduplication) and arm its timeout deadline. Returns `true` iff
admitted. -/
def admitWsCall {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {Db : Type}
    (lb : LoopbackEx Q Cmd Ext Db) (ws : WsSession Q Cmd) (corrId : ReqId) :
    Bool × WsSession Q Cmd :=
  let (pending', acts) := Gate.Pending.admit ws.endpoint.gate Gate.acts ws.pending corrId (.ok ())
  let admitted := acts.any fun | .forward () => true | _ => false
  if admitted then
    let deadline := lb.now_ms + ws.endpoint.gate.requestTimeout_ms
    (true, { ws with pending := pending', deadlines := (corrId, deadline) :: ws.deadlines })
  else
    (false, { ws with pending := pending' })

/-- Complete an admitted correlated WS call `corrId` through `Gate.Pending.receive`, delivering
`msgs` only if `corrId` is still pending (late replies after timeout are dropped). -/
def completeWsCall {Q : Type → Type u} {Cmd : Type → Type}
    (ws : WsSession Q Cmd) (corrId : ReqId) (msgs : List WebSocket.Message) :
    Bool × WsSession Q Cmd :=
  let (pending', acts) :=
    Gate.Pending.receive (α := Unit) Gate.acts ws.pending (corrId, Response.empty 200)
  let delivered := acts.any fun | .respond _ _ => true | _ => false
  if delivered then
    (true, { ws with
      pending := pending'
      deadlines := ws.deadlines.filter (·.1 != corrId)
      sent := ws.sent ++ msgs })
  else
    (false, ws)

/-- Expire all pending correlated WS calls whose armed deadline has elapsed at `lb.now_ms` using
`Gate.Pending.expire`, returning the expired correlation IDs. -/
def expireWsCalls {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {Db : Type}
    (lb : LoopbackEx Q Cmd Ext Db) (ws : WsSession Q Cmd) : List ReqId × WsSession Q Cmd :=
  let (due, keep) := ws.deadlines.partition fun (_, dl) => dl ≤ lb.now_ms
  let (pending', expiredIds) := due.foldl (init := (ws.pending, ([] : List ReqId)))
    fun (p, ids) (cid, _) =>
      let (p', acts) := Gate.Pending.expire (α := Unit) Gate.acts p cid
      let timedOut := acts.any fun | .respond _ _ => true | _ => false
      (p', if timedOut then ids ++ [cid] else ids)
  (expiredIds, { ws with pending := pending', deadlines := keep })

def execWsActions {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {Db : Type}
    (lb : LoopbackEx Q Cmd Ext Db) (ws : WsSession Q Cmd) (actions : List (WsAction Q Cmd)) :
    LoopbackEx Q Cmd Ext Db × WsSession Q Cmd :=
  actions.foldl (init := (lb, ws)) fun (lb, ws) act =>
    match act with
    | .send m => (lb, { ws with sent := ws.sent ++ [m] })
    | .close code reason => (lb, { ws with closed := some (code, reason) })
    | .subscribe topic =>
      let subs := if ws.subscriptions.contains topic then ws.subscriptions else ws.subscriptions ++ [topic]
      (lb, { ws with subscriptions := subs })
    | .unsubscribe topic =>
      (lb, { ws with subscriptions := ws.subscriptions.filter (· != topic) })
    | .publish topic m =>
      (lb, { ws with published := ws.published ++ [(topic, m)] })
    | .query corrId q onRes =>
      let (admitted, ws) := lb.admitWsCall ws corrId
      if !admitted then
        (lb, { ws with sent := ws.sent ++ [.text s!"ws-busy:{corrId}"] })
      else
        let res := lb.runQuery lb.moment lb.db q
        let (_, ws) := completeWsCall ws corrId (onRes res)
        (lb, ws)
    | .txn corrId c onRes =>
      let (admitted, ws) := lb.admitWsCall ws corrId
      if !admitted then
        (lb, { ws with sent := ws.sent ++ [.text s!"ws-busy:{corrId}"] })
      else
        let ids : Nat → Int64 := fun n => lb.nextId + Int64.ofNat n
        match lb.runCmd lb.moment ids lb.db c with
        | .ok (r, db', used) =>
          let lb' := { lb with db := db', nextId := lb.nextId + Int64.ofNat used }
          let (_, ws) := completeWsCall ws corrId (onRes (.ok r))
          (lb', ws)
        | .error e =>
          let (_, ws) := completeWsCall ws corrId (onRes (.error e))
          (lb, ws)

/-- Deliver one `WebSocket.Message` to `ws`, updating its typed state `ws.state` and executing
every resulting `WsAction` (including correlated `.query` and `.txn` calls gated by
`Gate.Pending`). -/
def sendWsMessage {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {Db : Type}
    (lb : LoopbackEx Q Cmd Ext Db) (ws : WsSession Q Cmd) (msg : WebSocket.Message) :
    LoopbackEx Q Cmd Ext Db × WsSession Q Cmd :=
  if ws.closed.isSome then (lb, ws)
  else
    let (nextState, actions) := ws.endpoint.onMessage ws.state msg
    let ws' : WsSession Q Cmd := { ws with state := nextState }
    execWsActions lb ws' actions

/-- Close a WebSocket session, invoking `ws.endpoint.onDisconnect` with its final state and
executing any cleanup actions. -/
def closeWs {Q : Type → Type u} {Cmd : Type → Type} {Ext : Type → Type} {Db : Type}
    (lb : LoopbackEx Q Cmd Ext Db) (ws : WsSession Q Cmd) (code : Nat := 1000)
    (reason : String := "") : LoopbackEx Q Cmd Ext Db × WsSession Q Cmd :=
  if ws.closed.isSome then (lb, ws)
  else
    let actions := ws.endpoint.onDisconnect ws.state
    let (lb', ws') := execWsActions lb { ws with closed := some (code, reason) } actions
    (lb', ws')

end LoopbackEx

/-- Zero-boilerplate deterministic interpreter for `EffectRouter Q Cmd` (`Ext = NoExt`, defaulting
`runExt` to `Empty.elim`). -/
structure Loopback (Q : Type → Type u) (Cmd : Type → Type) (Db : Type) : Type (max 1 u) where
  router : EffectRouter Q Cmd
  runQuery : ∀ {β : Type}, Moment → Db → Q β → Except String β
  runCmd : ∀ {R : Type}, Moment → (Nat → Int64) → Db → Cmd R → Except String (R × Db × Nat)
  db : Db
  now_ms : Nat := 1_700_000_000_000
  nextId : Int64 := 1
  rngCounter : Nat := 1
  liveVersion : Nat := 1
  streamMaxChunks : Nat := 100000
  hashFn : String → String := fun pw => "argon2id$mock$" ++ pw
  verifyFn : String → String → Bool := fun pw stored => stored == "argon2id$mock$" ++ pw
  httpMock : OutboundHttpReq → Except String OutboundHttpResp :=
    fun _ => .error "no outbound http mock configured"
  rateLimitTable : RateLimit.Table String := {}
  subRateLimitTables : Std.HashMap String (RateLimit.Table String) := ∅

namespace Loopback

def toEx {Q : Type → Type u} {Cmd : Type → Type} {Db : Type}
    (lb : Loopback Q Cmd Db) : LoopbackEx Q Cmd NoExt Db where
  router := lb.router
  runQuery := lb.runQuery
  runCmd := lb.runCmd
  runExt := fun e => Empty.elim e
  db := lb.db
  now_ms := lb.now_ms
  nextId := lb.nextId
  rngCounter := lb.rngCounter
  liveVersion := lb.liveVersion
  streamMaxChunks := lb.streamMaxChunks
  hashFn := lb.hashFn
  verifyFn := lb.verifyFn
  httpMock := lb.httpMock
  rateLimitTable := lb.rateLimitTable
  subRateLimitTables := lb.subRateLimitTables

def ofEx {Q : Type → Type u} {Cmd : Type → Type} {Db : Type}
    (lb : LoopbackEx Q Cmd NoExt Db) : Loopback Q Cmd Db where
  router := lb.router
  runQuery := lb.runQuery
  runCmd := lb.runCmd
  db := lb.db
  now_ms := lb.now_ms
  nextId := lb.nextId
  rngCounter := lb.rngCounter
  liveVersion := lb.liveVersion
  streamMaxChunks := lb.streamMaxChunks
  hashFn := lb.hashFn
  verifyFn := lb.verifyFn
  httpMock := lb.httpMock
  rateLimitTable := lb.rateLimitTable
  subRateLimitTables := lb.subRateLimitTables

def moment {Q : Type → Type u} {Cmd : Type → Type} {Db : Type}
    (lb : Loopback Q Cmd Db) : Moment := lb.toEx.moment

def atTime {Q : Type → Type u} {Cmd : Type → Type} {Db : Type}
    (lb : Loopback Q Cmd Db) (now_ms : Nat) : Loopback Q Cmd Db :=
  { lb with now_ms := max lb.now_ms now_ms }

def send {Q : Type → Type u} {Cmd : Type → Type} {Db : Type}
    (lb : Loopback Q Cmd Db) (request : Request) : Loopback Q Cmd Db × Response :=
  let (lb', resp) := lb.toEx.send request
  (ofEx lb', resp)

def openWs {Q : Type → Type u} {Cmd : Type → Type} {Db : Type}
    (lb : Loopback Q Cmd Db) (request : Request) :
    Except (Loopback Q Cmd Db × Response) (Loopback Q Cmd Db × WsSession Q Cmd) :=
  match lb.toEx.openWs request with
  | .ok (lb', ws) => .ok (ofEx lb', ws)
  | .error (lb', resp) => .error (ofEx lb', resp)

def admitWsCall {Q : Type → Type u} {Cmd : Type → Type} {Db : Type}
    (lb : Loopback Q Cmd Db) (ws : WsSession Q Cmd) (corrId : ReqId) :
    Bool × WsSession Q Cmd :=
  lb.toEx.admitWsCall ws corrId

def completeWsCall {Q : Type → Type u} {Cmd : Type → Type}
    (ws : WsSession Q Cmd) (corrId : ReqId) (msgs : List WebSocket.Message) :
    Bool × WsSession Q Cmd :=
  LoopbackEx.completeWsCall ws corrId msgs

def expireWsCalls {Q : Type → Type u} {Cmd : Type → Type} {Db : Type}
    (lb : Loopback Q Cmd Db) (ws : WsSession Q Cmd) : List ReqId × WsSession Q Cmd :=
  lb.toEx.expireWsCalls ws

def sendWsMessage {Q : Type → Type u} {Cmd : Type → Type} {Db : Type}
    (lb : Loopback Q Cmd Db) (ws : WsSession Q Cmd) (msg : WebSocket.Message) :
    Loopback Q Cmd Db × WsSession Q Cmd :=
  let (lb', ws') := lb.toEx.sendWsMessage ws msg
  (ofEx lb', ws')

def closeWs {Q : Type → Type u} {Cmd : Type → Type} {Db : Type}
    (lb : Loopback Q Cmd Db) (ws : WsSession Q Cmd) (code : Nat := 1000)
    (reason : String := "") : Loopback Q Cmd Db × WsSession Q Cmd :=
  let (lb', ws') := lb.toEx.closeWs ws code reason
  (ofEx lb', ws')

end Loopback

end Lanes.Http.Effect
