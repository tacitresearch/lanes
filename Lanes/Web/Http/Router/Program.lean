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

/-! Route programs (`RouteProgram`), their terminal results, offload operations, and live tokens. -/

@[expose] public section

namespace Lanes.Http

open Lanes.Db

universe u v r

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

/-! ## Live tokens, outbound HTTP, and pull streams -/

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

/-- Terminal result of an HTTP route handler. -/
inductive RouteResult (Ext : Type → Type := NoExt) : Type 1 where
  | response (resp : Response)
  | stream (status : Nat) (headers : List (String × String)) (chunks : List ByteArray)
  | streamPull (status : Nat) (headers : List (String × String)) (source : StreamSource Ext)

instance {Ext : Type → Type} : Coe Response (RouteResult Ext) where
  coe := .response

/-- What a route handler may finish with: a `Response` or a `RouteResult`. A class rather than the
coercion because `RouteResult` lives in `Type 1`, and a `do` block binding `Type` results cannot
end in it. -/
class RouteEnd (Ext : Type → Type) (R : Type r) where
  toResult : R → RouteResult Ext

@[default_instance]
instance {Ext : Type → Type} : RouteEnd Ext Response where
  toResult := .response

instance {Ext : Type → Type} : RouteEnd Ext (RouteResult Ext) where
  toResult r := r

/-- Apply response post-processing `f` (security headers, flash clearing, middleware, CORS)
uniformly across `.response`, `.stream`, and `.streamPull`. -/
def RouteResult.mapResponse {Ext : Type → Type} (f : Response → Response) :
    RouteResult Ext → RouteResult Ext
  | .response r => .response (f r)
  | .stream s hs cs =>
    let r := f { status := s, headers := hs, body := ByteArray.empty }
    .stream r.status r.headers cs
  | .streamPull s hs src =>
    let r := f { status := s, headers := hs, body := ByteArray.empty }
    .streamPull r.status r.headers src

/-- What a route handler does: a `Db.Program.Of` over the router's queries `Q` and commands `Cmd`,
whose offloaded operations are `OffloadOp Ext`, and which calls nothing outside. -/
abbrev RouteProgram (Q : Type → Type u) (Cmd : Type → Type v) (Ext : Type → Type := NoExt)
    (E : Type := String) :=
  Db.Program.Of Q Cmd (OffloadOp Ext) E Empty Empty

namespace RouteProgram

variable {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type}

/-- Apply response post-processing `f` to every terminal `RouteResult` the program produces. -/
def mapResponse (f : Response → Response) (p : RouteProgram Q Cmd Ext E (RouteResult Ext)) :
    RouteProgram Q Cmd Ext E (RouteResult Ext) :=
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
    RouteProgram Q Cmd Ext E (RouteResult Ext) :=
  .done (.stream status headers chunks)

def streamPullResp (status : Nat) (headers : List (String × String)) (source : StreamSource Ext) :
    RouteProgram Q Cmd Ext E (RouteResult Ext) :=
  .done (.streamPull status headers source)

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

end Lanes.Http
