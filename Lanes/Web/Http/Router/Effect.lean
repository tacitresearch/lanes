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

/-! Route programs (`RouteProgram`), their terminal results, offload operations, live tokens, and WebSocket endpoints. -/

@[expose] public section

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

/-- Live subscription token minted for a route's live query (`OffloadOp.liveToken`). -/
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

/-- Outbound HTTP request performed by `OffloadOp.httpCall`. -/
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

/-- Empty extension functor (`fun _ => Empty`) used by default in `RouteProgram` / `Router`. -/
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
(`Lanes/Web/IO/Router/Serve.lean`) both decide admission, completion and expiry here. -/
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
`Lanes/Web/IO/Router/Serve.lean`, guaranteeing identical status/CORS/security/middleware headers. -/
def wsConnectOutcome {E S : Type} (post : Response → Response) :
    Db.Outcome E (Option S) → Except Response S
  | .ok (some st) => .ok st
  | .ok none | .aborted _ => .error (post (Response.text "ws rejected\n" 403))
  | .failed _ => .error (post (Response.text "temporary error, please try again\n" 503))
  | .unknown _ => .error (post (Response.text "request outcome unknown\n" 504))

/-- Shared pure WS `101` accept response builder used by BOTH `Loopback` and production
`Lanes/Web/IO/Router/Serve.lean`, applying CORS/middleware/finalizer headers uniformly. -/
def wsAcceptResponse {Q : Type → Type u} {Cmd : Type → Type v} {S E : Type}
    (handler : WsEndpoint Q Cmd S E) (post : Response → Response) : Response :=
  post (WebSocket.accept handler.subprotocol)

/-! ## Offload operations, terminal `RouteResult`, and route programs -/

/-- Operations a route hands to the world beside its database: CPU-bound crypto, CSPRNG, outbound
HTTP, live tokens, or application-defined `Ext` effects. -/
inductive OffloadOp (Ext : Type → Type := NoExt) : Type → Type 1 where
  | hashPassword (password : String) : OffloadOp Ext String
  | verifyPassword (password storedHash : String) : OffloadOp Ext Bool
  | randomBytes (n : Nat) : OffloadOp Ext ByteArray
  | httpCall (req : OutboundHttpReq) : OffloadOp Ext (Except String OutboundHttpResp)
  /-- The token of a live query that read `version` and `spans`: minted by the server's live keys
  and clock, on the core's own thread. -/
  | liveToken (topic : String) (version : Version) (spans : List Span) : OffloadOp Ext LiveToken
  | ext {β : Type} (op : Ext β) : OffloadOp Ext β

/-- Terminal result of an HTTP or WebSocket route handler. -/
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

/-- What a route handler does: a `Db.Program.Of` over the router's queries `Q` and commands `Cmd`,
whose offloaded operations are `OffloadOp Ext`, and which calls nothing outside. -/
abbrev RouteProgram (Q : Type → Type u) (Cmd : Type → Type v) (Ext : Type → Type := NoExt)
    (E : Type := String) :=
  Db.Program.Of Q Cmd (OffloadOp Ext) E Empty Empty

namespace RouteProgram

variable {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type}

/-- Apply response post-processing `f` to every terminal `RouteResult` the program produces. -/
def mapResponse (f : Response → Response) (p : RouteProgram Q Cmd Ext E (RouteResult Q Cmd Ext E)) :
    RouteProgram Q Cmd Ext E (RouteResult Q Cmd Ext E) :=
  p.map (·.mapResponse f)

def runQuery {β : Type} (q : Q β) : RouteProgram Q Cmd Ext E (Db.Outcome E β) :=
  .query q .done

/-- Run `q` as a live query: its outcome, with the token minted from the version and spans it
read (`OffloadOp.liveToken`) when it ran. -/
def runLiveQuery {β : Type} (q : Q β) (topic : String) :
    RouteProgram Q Cmd Ext E (Db.Outcome E β × Option LiveToken) :=
  .watch q fun
    | .ok (a, v, spans) => .offload (.liveToken topic v spans) fun tok => .done (.ok a, some tok)
    | .aborted e => .done (.aborted e, none)
    | .failed why => .done (.failed why, none)
    | .unknown why => .done (.unknown why, none)

def runTxn {R : Type} (c : Cmd R) : RouteProgram Q Cmd Ext E (Db.Outcome E R) :=
  .txn c .done

def hashPw (password : String) : RouteProgram Q Cmd Ext E String :=
  .offload (.hashPassword password) .done

def verifyPw (password storedHash : String) : RouteProgram Q Cmd Ext E Bool :=
  .offload (.verifyPassword password storedHash) .done

def randBytes (n : Nat) : RouteProgram Q Cmd Ext E ByteArray :=
  .offload (.randomBytes n) .done

def fetch (req : OutboundHttpReq) : RouteProgram Q Cmd Ext E (Except String OutboundHttpResp) :=
  .offload (.httpCall req) .done

def runExt {β : Type} (op : Ext β) : RouteProgram Q Cmd Ext E β :=
  .offload (.ext op) .done

def streamResp (status : Nat) (headers : List (String × String)) (chunks : List ByteArray) :
    RouteProgram Q Cmd Ext E (RouteResult Q Cmd Ext E) :=
  .done (.stream status headers chunks)

def streamPullResp (status : Nat) (headers : List (String × String)) (source : StreamSource Ext) :
    RouteProgram Q Cmd Ext E (RouteResult Q Cmd Ext E) :=
  .done (.streamPull status headers source)

def wsUpgrade {S : Type} (handler : WsEndpoint Q Cmd S E) :
    RouteProgram Q Cmd Ext E (RouteResult Q Cmd Ext E) :=
  .done (.ws handler)

/-- Default `503` / `504` response for infrastructure failures. -/
def defaultFailedResponse : Response := Response.text "temporary error, please try again\n" 503
def defaultUnknownResponse : Response := Response.text "request outcome unknown\n" 504

/-- Run a query, answering `503` on `.failed` and `504` on `.unknown` automatically, passing
only `Except E β` (`.ok` or `.aborted`) to `k`. -/
def withQuery {β : Type} (q : Q β) (k : Except E β → RouteProgram Q Cmd Ext E Response) :
    RouteProgram Q Cmd Ext E Response :=
  .query q fun
    | .ok a => k (.ok a)
    | .aborted e => k (.error e)
    | .failed _ => .done defaultFailedResponse
    | .unknown _ => .done defaultUnknownResponse

/-- Run a live query, answering `503` on `.failed` and `504` on `.unknown` automatically; the
response carries the minted token's headers (`LiveToken.applyHeaders`). -/
def withLiveQuery {β : Type} (q : Q β) (topic : String)
    (k : Except E β → Option LiveToken → RouteProgram Q Cmd Ext E Response) :
    RouteProgram Q Cmd Ext E Response :=
  .watch q fun
    | .ok (a, v, spans) =>
      .offload (.liveToken topic v spans) fun tok => (k (.ok a) (some tok)).map tok.applyHeaders
    | .aborted e => k (.error e) none
    | .failed _ => .done defaultFailedResponse
    | .unknown _ => .done defaultUnknownResponse

/-- Run a transaction, answering `503` on `.failed` and `504` on `.unknown` automatically,
passing only `Except E R` (`.ok` or `.aborted`) to `k`. -/
def withTxn {R : Type} (c : Cmd R) (k : Except E R → RouteProgram Q Cmd Ext E Response) :
    RouteProgram Q Cmd Ext E Response :=
  .txn c fun
    | .ok a => k (.ok a)
    | .aborted e => k (.error e)
    | .failed _ => .done defaultFailedResponse
    | .unknown _ => .done defaultUnknownResponse

/-- Run an abort-free query (`E = Empty`), answering `503`/`504` automatically and passing `β`
directly to `k`. -/
def withRead {β : Type} (q : Q β) (k : β → RouteProgram Q Cmd Ext Empty Response) :
    RouteProgram Q Cmd Ext Empty Response :=
  .query q fun
    | .ok a => k a
    | .aborted e => Empty.elim e
    | .failed _ => .done defaultFailedResponse
    | .unknown _ => .done defaultUnknownResponse

end RouteProgram

end Lanes.Http.Effect
