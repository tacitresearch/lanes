/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Moment
public import Lanes.Db.LiveCodec
public import Lanes.Db.Workflow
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
public import Lanes.Web.Http.WebSocketSession

/-! Route programs (`RouteM`, `ReadRouteM`), their terminal results, parameterless offload operations (`liveToken`, `randomBytes`, `compute`), pull streams, store faults (`StoreFault`), and the handler's program (`HandlerM`, `ReadHandlerM`), whose store faults the endpoint answers. -/

@[expose] public section

namespace Lanes.Http

open Lanes.Db

universe v w r

/-! ## Store faults -/

/-- Whether a request's steps so far may have taken effect outside it: none has (`clean`), or a
command committed or may have, or an outside call was made (`taken`). -/
inductive Effects where
  | clean
  | taken
  deriving DecidableEq, Repr

namespace Effects

/-- The effects of two runs of steps, one after the other. -/
def join : Effects → Effects → Effects
  | .clean, e => e
  | .taken, _ => .taken

/-- What a command's outcome took: a commit, or an outcome that may have been one. -/
def ofOutcome {E β : Type} : Db.Outcome E β → Effects
  | .ok _ | .unknown _ => .taken
  | .aborted _ | .failed _ => .clean

@[simp] theorem clean_join (e : Effects) : clean.join e = e := rfl
@[simp] theorem taken_join (e : Effects) : taken.join e = taken := rfl
@[simp] theorem join_clean (e : Effects) : e.join clean = e := by cases e <;> rfl
@[simp] theorem join_taken (e : Effects) : e.join taken = taken := by cases e <;> rfl

theorem join_assoc (a b c : Effects) : (a.join b).join c = a.join (b.join c) := by
  cases a <;> rfl

end Effects

/-- What a request's store did not do, as the endpoint answers it: the step that failed changed
nothing and no step before it took effect (`failed`), or the request may have taken effect
(`unknown`): a step's outcome is unknown, or a step failed after an earlier one committed or made
an outside call (`HandlerM.andThen`, `StoreFault.after`). A handler in `HandlerM` does not answer
these: the endpoint does, with its sub-router's error formatter (`StoreFault.response`), as the
guard answers a fault of a database-backed authentication. `status` and `message` are the one
source of the `503` and `504` texts. -/
inductive StoreFault where
  | failed
  | unknown
  deriving DecidableEq, Repr

namespace StoreFault

def status : StoreFault → Nat
  | .failed => 503
  | .unknown => 504

/-- What a client is told. A `503` says the request changed nothing, so it is safe to repeat; a
`504` says it may have taken effect. -/
def message : StoreFault → String
  | .failed => "temporary error: the request changed nothing; try again"
  | .unknown => "outcome unknown: the request may have taken effect; check before retrying"

/-- A fault of a step after steps whose effects are `e`: once one may have taken effect, the
request's outcome is unknown, whatever the later step did. -/
def after (fault : StoreFault) : Effects → StoreFault
  | .clean => fault
  | .taken => .unknown

@[simp] theorem after_clean (fault : StoreFault) : fault.after .clean = fault := rfl
@[simp] theorem after_taken (fault : StoreFault) : fault.after .taken = .unknown := rfl

theorem after_after (fault : StoreFault) (e e' : Effects) :
    (fault.after e).after e' = fault.after (e'.join e) := by
  cases e <;> cases e' <;> rfl

/-- The answer to a fault, as the sub-router's `formatError` writes it. -/
def response (fault : StoreFault) (formatError : Request → Nat → String → Response)
    (request : Request) : Response :=
  formatError request fault.status fault.message

end StoreFault

/-! ## Live tokens and pull streams -/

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
instance {β : Type} : ToAttr (Route Unit β × Option LiveToken) where
  toAttr _ pair :=
    Hx.liveRegion pair.1 () (pair.2.bind (·.token)) (pair.2.bind (·.versionHeader))

/-- Allows `<div id="room" live={(Routes.room, roomId, tok?)}>` in HTML templates. -/
instance {α β : Type} : ToAttr (Route α β × α × Option LiveToken) where
  toAttr _ triple :=
    Hx.liveRegion triple.1 triple.2.1 (triple.2.2.bind (·.token)) (triple.2.2.bind (·.versionHeader))

/-- One step of a pull-based stream producer (`O(1)` RAM streaming). Supports pure chunk
generators, CPU-bound `compute` steps off the core, and modelled outside `call`s (e.g. S3 chunks,
LLM tokens). -/
inductive PullStep (C : Type := Empty) (A : Type := Empty) (S : Type) : Type 1 where
  | done
  | yield (chunk : ByteArray) (next : S)
  | call (request : C) (deadline_ms : Nat) (k : Rpc.Reply A → PullStep C A S)
  | compute {β : Type} (f : Unit → β) (k : β → PullStep C A S)

def PullStep.mapCall {C A C' A' S : Type} (toCall : C → C')
    (fromReply : Rpc.Reply A' → Rpc.Reply A) : PullStep C A S → PullStep C' A' S
  | .done => .done
  | .yield chunk next => .yield chunk next
  | .call request deadline_ms k =>
    .call (toCall request) deadline_ms fun reply => (k (fromReply reply)).mapCall toCall fromReply
  | .compute f k => .compute f fun b => (k b).mapCall toCall fromReply

/-- Pull-based chunk producer (`O(1)` RAM): keeps only its state `State` and produces one chunk at
a time when pulled by `Cores` or `Loopback`. -/
structure StreamSource (C : Type := Empty) (A : Type := Empty) : Type 1 where
  State : Type
  init : State
  step : State → PullStep C A State

namespace StreamSource

/-- Build a pure `O(1)`-RAM pull-based stream source from an initial state and step function. -/
def pure {C A : Type} (S : Type) (init : S) (next : S → Option (ByteArray × S)) :
    StreamSource C A where
  State := S
  init := init
  step s := match next s with | some (chunk, s') => .yield chunk s' | none => .done

/-- Wrap a pre-materialized `List ByteArray` as a pull-based `StreamSource`. -/
def ofList {C A : Type} (chunks : List ByteArray) : StreamSource C A :=
  StreamSource.pure (List ByteArray) chunks fun
    | [] => none
    | c :: rest => some (c, rest)

def mapCall {C A C' A' : Type} (toCall : C → C') (fromReply : Rpc.Reply A' → Rpc.Reply A)
    (src : StreamSource C A) : StreamSource C' A' where
  State := src.State
  init := src.init
  step s := (src.step s).mapCall toCall fromReply

/-- Interpret one `PullStep` purely using `evalCall`. -/
def evalStep {C A S : Type} (evalCall : C → Nat → Rpc.Reply A) :
    PullStep C A S → Option (ByteArray × S)
  | .done => none
  | .yield chunk next => some (chunk, next)
  | .call req deadline_ms k => evalStep evalCall (k (evalCall req deadline_ms))
  | .compute f k => evalStep evalCall (k (f ()))

def drainGo {C A S : Type} (evalCall : C → Nat → Rpc.Reply A)
    (step : S → PullStep C A S) : Nat → S → ByteArray → ByteArray
  | 0, _, acc => acc
  | n + 1, s, acc =>
    match evalStep evalCall (step s) with
    | none => acc
    | some (chunk, s') => drainGo evalCall step n s' (acc ++ chunk)

/-- Drain a `StreamSource` purely up to `streamChunks_max` chunks (used by `Loopback`). -/
def drain {C A : Type} (evalCall : C → Nat → Rpc.Reply A) (src : StreamSource C A)
    (streamChunks_max : Nat := 100000) : ByteArray :=
  drainGo evalCall src.step streamChunks_max src.init ByteArray.empty

end StreamSource

/-! ## Parameterless offload operations, terminal `RouteResult`, and route programs -/

/-- Parameterless non-DB local operations a route program may run:
- `liveToken`: mints a live subscription token on the core's thread,
- `randomBytes n`: draws `n` cryptographic random bytes (`{ b : ByteArray // b.size = n }`),
- `compute f`: evaluates a pure CPU-bound function `f ()` off the core on the bounded offload pool
  (answering `500`/`503`/`504` at the gate via `Serving.Lost` if refused, timed out, or failed). -/
inductive OffloadOp : Type → Type 1 where
  | liveToken (topic : String) (version : Version) (spans : List Span) : OffloadOp LiveToken
  | randomBytes (n : Nat) : OffloadOp { b : ByteArray // b.size = n }
  | compute {β : Type} (f : Unit → β) : OffloadOp β

namespace OffloadOp

/-- Zero-filled `n`-byte array. -/
def zeroBytes (n : Nat) : { b : ByteArray // b.size = n } :=
  let arr := Array.replicate n (0 : UInt8)
  ⟨ByteArray.mk arr, by change arr.size = n; simp [arr]⟩

/-- Deterministic `n`-byte array derived from `seed` (used by `Loopback`). -/
def seededBytes (seed : Nat) (n : Nat) : { b : ByteArray // b.size = n } :=
  let arr := (Array.range n).map fun i =>
    UInt8.ofNat (((seed * 6364136223846793005 + 1442695040888963407 + i * 131) / 256) % 256)
  ⟨ByteArray.mk arr, by change arr.size = n; simp [arr]⟩

/-- Resize `raw` to exact length `n` (truncating or zero-padding). -/
def sliceOrPad (raw : ByteArray) (n : Nat) : { b : ByteArray // b.size = n } :=
  let arr := (Array.range n).map fun i => if h : i < raw.size then raw[i] else 0
  ⟨ByteArray.mk arr, by change arr.size = n; simp [arr]⟩

end OffloadOp

/-- What a route handler with modelled outside calls `(C, A)` does: a `Db.Workflow.Of` over typed
`QueryM S E` queries, commands `Cmd`, parameterless `OffloadOp`s (`liveToken`, `randomBytes`,
`compute`), and outside calls `(C, A)`. -/
abbrev RouteM.Of (S : Type) [DbState S] (E : Type) (Cmd : Type → Type v)
    (C : Type := Empty) (A : Type := Empty) (α : Type w) :=
  Db.Workflow.Of (QueryM S E) Cmd OffloadOp E C A α

/-- What a route handler does when it makes no outside calls (`C = Empty, A = Empty`). -/
abbrev RouteM (S : Type) [DbState S] (E : Type) (Cmd : Type → Type v) (α : Type w) :=
  RouteM.Of S E Cmd Empty Empty α

/-- Read-only route program (`Cmd = Db.NoCmd`) with modelled outside calls `(C, A)`. -/
abbrev ReadRouteM.Of (S : Type) [DbState S] (E : Type)
    (C : Type := Empty) (A : Type := Empty) (α : Type w) :=
  RouteM.Of S E Db.NoCmd C A α

/-- Read-only route program (`Cmd = Db.NoCmd`) required by `Endpoint.read`: can query, watch, and
offload, and cannot issue any database write transaction by type. -/
abbrev ReadRouteM (S : Type) [DbState S] (E : Type := String) (α : Type w) :=
  ReadRouteM.Of S E Empty Empty α

/-- Outcome of `onConnect` when a WebSocket upgrade passes auth, origin, and RFC 6455 checks. -/
inductive WsConnect (σ : Type) where
  /-- Accept the upgrade (`101 Switching Protocols`) with initial cursor `state`, optional initial
  frames sent immediately after `101`, and optional negotiated subprotocol. -/
  | accept (state : σ) (send : List WebSocket.Message := []) (protocol : Option String := none)
  /-- Reject the upgrade with an ordinary HTTP response (e.g. `403`, `404`, `503`). -/
  | reject (response : Response)

/-- Outcome of handling one incoming WebSocket frame (`onMessage`). -/
inductive WsStep (σ : Type) where
  /-- Keep the connection open with updated cursor `state` and zero or more frames to send. -/
  | reply (state : σ) (send : List WebSocket.Message := [])
  /-- Close the connection with RFC 6455 `code` and `reason` (after sending any final frames). -/
  | close (code : Nat := 1000) (reason : String := "")
      (send : List WebSocket.Message := [])
  deriving Repr

/-- Type-erased stateless WebSocket session program returned once an upgrade is accepted. -/
structure WsProgram (S : Type) [DbState S] (E : Type) (Cmd : Type → Type v)
    (C : Type := Empty) (A : Type := Empty) : Type (max 1 v) where
  State : Type
  init : State
  initialSend : List WebSocket.Message := []
  protocol : Option String := none
  config : WebSocket.Session.Config := {}
  onMessage : State → WebSocket.Message → RouteM.Of S E Cmd C A (WsStep State)
  watch : Option (State → QueryM S E (State × List WebSocket.Message)) := none

namespace WsProgram

/-- Map every command issued by `onMessage` through `f`. -/
def mapCmd {S E : Type} [DbState S] {Cmd : Type → Type v} {Cmd' : Type → Type v'}
    {C A : Type} (f : ∀ {β : Type}, Cmd β → Cmd' β)
    (p : WsProgram S E Cmd C A) : WsProgram S E Cmd' C A where
  State := p.State
  init := p.init
  initialSend := p.initialSend
  protocol := p.protocol
  config := p.config
  onMessage s msg := (p.onMessage s msg).mapCmd f
  watch := p.watch

/-- Map every outside call and reply in `onMessage` through `toCall` and `fromReply`. -/
def mapCall {S E : Type} [DbState S] {Cmd : Type → Type v} {C A C' A' : Type}
    (toCall : C → C') (fromReply : Rpc.Reply A' → Rpc.Reply A)
    (p : WsProgram S E Cmd C A) : WsProgram S E Cmd C' A' where
  State := p.State
  init := p.init
  initialSend := p.initialSend
  protocol := p.protocol
  config := p.config
  onMessage s msg := (p.onMessage s msg).mapCall toCall fromReply
  watch := p.watch

end WsProgram

/-- Terminal result of an HTTP route handler. -/
inductive RouteResult (S : Type) [DbState S] (E : Type) (Cmd : Type → Type v)
    (C : Type := Empty) (A : Type := Empty) : Type (max 1 v) where
  | response (resp : Response)
  | stream (status : Nat) (headers : List (String × String)) (chunks : List ByteArray)
  | streamPull (status : Nat) (headers : List (String × String)) (source : StreamSource C A)
  | ws (prog : WsProgram S E Cmd C A)

instance {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} :
    Coe Response (RouteResult S E Cmd C A) where
  coe := .response

/-- What a route handler may finish with: a `Response` or a `RouteResult`. -/
class RouteEnd (S : Type) [DbState S] (E : Type) (Cmd : Type → Type v)
    (C : Type) (A : Type) (R : Type r) where
  toResult : R → RouteResult S E Cmd C A

@[default_instance]
instance {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} :
    RouteEnd S E Cmd C A Response where
  toResult := .response

instance {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} :
    RouteEnd S E Cmd C A (RouteResult S E Cmd C A) where
  toResult r := r

instance {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} :
    RouteEnd S E Cmd C A (RouteResult S E Db.NoCmd C A) where
  toResult r := match r with
    | .response resp => .response resp
    | .stream s hs cs => .stream s hs cs
    | .streamPull s hs src => .streamPull s hs src
    | .ws prog => .ws (prog.mapCmd fun c => nomatch c)

/-- Apply response post-processing `f` (security headers, flash clearing, middleware, CORS)
uniformly across `.response`, `.stream`, and `.streamPull` (leaving `.ws` upgrades intact). -/
def RouteResult.mapResponse {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type}
    (f : Response → Response) :
    RouteResult S E Cmd C A → RouteResult S E Cmd C A
  | .response r => .response (f r)
  | .stream s hs cs =>
    let r := f { status := s, headers := hs, body := ByteArray.empty }
    .stream r.status r.headers cs
  | .streamPull s hs src =>
    let r := f { status := s, headers := hs, body := ByteArray.empty }
    .streamPull r.status r.headers src
  | .ws prog => .ws prog

def RouteResult.mapCmd {S E : Type} [DbState S] {Cmd : Type → Type v} {Cmd' : Type → Type v'}
    {C A : Type} (f : ∀ {β : Type}, Cmd β → Cmd' β) :
    RouteResult S E Cmd C A → RouteResult S E Cmd' C A
  | .response r => .response r
  | .stream s hs cs => .stream s hs cs
  | .streamPull s hs src => .streamPull s hs src
  | .ws prog => .ws (prog.mapCmd f)

def RouteResult.mapCall {S E : Type} [DbState S] {Cmd : Type → Type v} {C A C' A' : Type}
    (toCall : C → C') (fromReply : Rpc.Reply A' → Rpc.Reply A) :
    RouteResult S E Cmd C A → RouteResult S E Cmd C' A'
  | .response r => .response r
  | .stream s hs cs => .stream s hs cs
  | .streamPull s hs src => .streamPull s hs (src.mapCall toCall fromReply)
  | .ws prog => .ws (prog.mapCall toCall fromReply)

namespace StreamSource

/-- Interpret one `PullStep` inside `RouteM.Of S E Cmd C A ByteArray`. -/
def evalPullRouteM {S E : Type} [DbState S] {Cmd : Type → Type v} {C A St : Type}
    (onYield : ByteArray → St → RouteM.Of S E Cmd C A ByteArray) (acc : ByteArray) :
    PullStep C A St → RouteM.Of S E Cmd C A ByteArray
  | .done => .done acc
  | .yield chunk next => onYield chunk next
  | .call req deadline_ms k =>
    .call req deadline_ms fun reply => evalPullRouteM onYield acc (k reply)
  | .compute f k =>
    .offload (.compute f) fun b => evalPullRouteM onYield acc (k b)

def drainRouteMGo {S E : Type} [DbState S] {Cmd : Type → Type v} {C A St : Type}
    (step : St → PullStep C A St) :
    Nat → St → ByteArray → RouteM.Of S E Cmd C A ByteArray
  | 0, _, acc => .done acc
  | fuel + 1, st, acc =>
    evalPullRouteM (fun chunk next => drainRouteMGo step fuel next (acc ++ chunk)) acc (step st)

/-- Drain `src` up to `streamChunks_max` chunks inside `RouteM.Of`, executing stream `.call`
and `.compute` steps through the handler's interpreter (`Loopback` and `Check.Service`). -/
def drainRouteM {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type}
    (src : StreamSource C A) (streamChunks_max : Nat := 100000) :
    RouteM.Of S E Cmd C A ByteArray :=
  drainRouteMGo src.step streamChunks_max src.init .empty

end StreamSource

/-- What a terminal `RouteResult` answers as a `RouteM.Of`: a stream drained whole up to
`streamChunks_max` chunks, executing stream `.call` and `.compute` steps inside the handler. -/
def RouteResult.answer {S E : Type} [DbState S] {Cmd : Type → Type v}
    {C A : Type} (streamChunks_max : Nat) :
    RouteResult S E Cmd C A → RouteM.Of S E Cmd C A Response
  | .response resp => .done resp
  | .stream status headers chunks => .done { status, headers, body := chunks.foldl (· ++ ·) .empty }
  | .streamPull status headers src =>
    (src.drainRouteM streamChunks_max).map fun body => { status, headers, body }
  | .ws _ => .done { status := 101 }

namespace RouteM

variable {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type}

/-- Apply response post-processing `f` to every terminal `RouteResult` the program produces. -/
def mapResponse (f : Response → Response) (p : RouteM.Of S E Cmd C A (RouteResult S E Cmd C A)) :
    RouteM.Of S E Cmd C A (RouteResult S E Cmd C A) :=
  p.map (·.mapResponse f)

abbrev Of.mapResponse (f : Response → Response) (p : RouteM.Of S E Cmd C A (RouteResult S E Cmd C A)) :
    RouteM.Of S E Cmd C A (RouteResult S E Cmd C A) :=
  RouteM.mapResponse f p

def runQuery {β : Type} (q : QueryM S E β) : RouteM.Of S E Cmd C A (Db.Outcome E β) :=
  .query q .done

/-- Run `q` as a live query: its outcome, with the token minted from the version and spans it
read (`OffloadOp.liveToken`) when it ran. -/
def runLiveQuery {β : Type} (q : QueryM S E β) (topic : String) :
    RouteM.Of S E Cmd C A (Db.Outcome E β × Option LiveToken) :=
  .watch q fun
    | .ok (a, v, spans) => .offload (.liveToken topic v spans) fun tok => .done (.ok a, some tok)
    | .aborted e => .done (.aborted e, none)
    | .failed why => .done (.failed why, none)
    | .unknown why => .done (.unknown why, none)

def runCmd {R : Type} (c : Cmd R) : RouteM.Of S E Cmd C A (Db.Outcome E R) :=
  .txn c .done

/-- Make a single-attempt modelled outside call `request` with explicit `deadline_ms`. In a
handler, `HandlerM.call` is this step. -/
def runCall (request : C) (deadline_ms : Nat) : RouteM.Of S E Cmd C A (Rpc.Reply A) :=
  .call request deadline_ms .done

/-- Draw `n` cryptographic random bytes (`{ b : ByteArray // b.size = n }`). In a handler,
`HandlerM.randomBytes` is this step. -/
def randomBytes (n : Nat) : RouteM.Of S E Cmd C A { b : ByteArray // b.size = n } :=
  .offload (.randomBytes n) .done

/-- Evaluate a pure CPU-bound computation `f ()` off the core on the bounded offload pool. In a
handler, `HandlerM.compute` is this step. -/
def compute {β : Type} (f : Unit → β) : RouteM.Of S E Cmd C A β :=
  .offload (.compute f) .done

end RouteM

/-! ## Handlers whose store faults the endpoint answers -/

/-- A handler's program: a `RouteM.Of` that may end in a `StoreFault`, which the endpoint answers.
Its helpers hand back values, so a handler is `let rows ← HandlerM.total q; return page rows`,
and `HandlerM.randomBytes`, `compute` and `call` are the `RouteM` steps of those names in a
handler. Any other `RouteM` step lifts into it with no fault (`monadLift`): `RouteM.runQuery`,
`runCmd` or `runLiveQuery` where a route answers a store fault itself. `return` in its `do` block ends the handler early with a response. It is `ExceptT StoreFault`
over `RouteM.Of`, written out because a handler may end in a `RouteResult`, which is of a higher
universe than `StoreFault`. -/
def HandlerM.Of (S : Type) [DbState S] (E : Type) (Cmd : Type → Type v)
    (C A : Type) (α : Type w) :=
  RouteM.Of S E Cmd C A (Except StoreFault α)

/-- A handler's program in an application with no outside calls. -/
abbrev HandlerM (S : Type) [DbState S] (E : Type) (Cmd : Type → Type v) (α : Type w) :=
  HandlerM.Of S E Cmd Empty Empty α

/-- A read handler's program: it cannot write, by type. -/
abbrev ReadHandlerM.Of (S : Type) [DbState S] (E : Type) (C A : Type) (α : Type w) :=
  HandlerM.Of S E Db.NoCmd C A α

/-- A read handler's program in an application with no outside calls. -/
abbrev ReadHandlerM (S : Type) [DbState S] (E : Type) (α : Type w) :=
  ReadHandlerM.Of S E Empty Empty α

namespace HandlerM

variable {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type}

/-- The program of a handler: each step, and the value or the fault it ends in. -/
def run {α : Type w} (m : HandlerM.Of S E Cmd C A α) : RouteM.Of S E Cmd C A (Except StoreFault α) := m

/-- The handler of a program that ends in a value or a fault. -/
def mk {α : Type w} (p : RouteM.Of S E Cmd C A (Except StoreFault α)) : HandlerM.Of S E Cmd C A α := p

/-- Go on from the result of `p` with `k`, given the effects of the steps `p` took on the way to
it, from `e`: a command that committed or may have (`Effects.ofOutcome`), or an outside call. -/
def bindFrom.{w₁, w₂} {α : Type w₁} {β : Type w₂} (e : Effects) :
    RouteM.Of S E Cmd C A α → (Effects → α → RouteM.Of S E Cmd C A β) → RouteM.Of S E Cmd C A β
  | .done a, k => k e a
  | .query q k', k => .query q fun o => bindFrom e (k' o) k
  | .txn c k', k => .txn c fun o => bindFrom (e.join (Effects.ofOutcome o)) (k' o) k
  | .watch q k', k => .watch q fun o => bindFrom e (k' o) k
  | .call request deadline_ms k', k =>
    .call request deadline_ms fun reply => bindFrom (e.join .taken) (k' reply) k
  | .offload op k', k => .offload op fun b => bindFrom e (k' b) k

/-- Go on from `m`'s value with `f`, or end in `m`'s fault. A fault of `f` after `m` took an
effect (a command that committed or may have, or an outside call) is `unknown`
(`StoreFault.after`): the request may have taken effect, so it is not answered as safe to repeat.
It is the bind of a handler's `do` block, which keeps one universe; written out, it goes from a
value to a `RouteResult` (a stream or a socket), which is of a higher universe:
`HandlerM.andThen (HandlerM.total q) fun rows => HandlerM.streamResponse 200 hs (rows.map encode)`. -/
def andThen.{w'} {α : Type w} {β : Type w'} (m : HandlerM.Of S E Cmd C A α)
    (f : α → HandlerM.Of S E Cmd C A β) : HandlerM.Of S E Cmd C A β :=
  mk (bindFrom .clean (run m) fun e => fun
    | .ok a => (run (f a)).map (Except.mapError (·.after e))
    | .error fault => .done (.error fault))

instance : Monad (HandlerM.Of S E Cmd C A) where
  pure a := mk (.done (.ok a))
  bind := andThen

/-- A `RouteM` step in a handler: it has no fault. -/
instance : MonadLift (RouteM.Of S E Cmd C A) (HandlerM.Of S E Cmd C A) where
  monadLift p := mk (p.map .ok)

/-- Draw `n` cryptographic random bytes. -/
def randomBytes (n : Nat) : HandlerM.Of S E Cmd C A { b : ByteArray // b.size = n } :=
  mk ((RouteM.randomBytes n).map .ok)

/-- Compute `f ()` off the core's loop. -/
def compute {β : Type} (f : Unit → β) : HandlerM.Of S E Cmd C A β :=
  mk ((RouteM.compute f).map .ok)

/-- Make a modelled outside call. -/
def call (request : C) (deadline_ms : Nat) : HandlerM.Of S E Cmd C A (Rpc.Reply A) :=
  mk ((RouteM.runCall request deadline_ms).map .ok)

/-- Answer with a body sent in `chunks` (`RouteResult.stream`). -/
def streamResponse (status : Nat) (headers : List (String × String)) (chunks : List ByteArray) :
    HandlerM.Of S E Cmd C A (RouteResult S E Cmd C A) :=
  mk (.done (.ok (.stream status headers chunks)))

/-- Answer with a body pulled from `source` as the client reads it (`RouteResult.streamPull`). -/
def streamPullResponse (status : Nat) (headers : List (String × String)) (source : StreamSource C A) :
    HandlerM.Of S E Cmd C A (RouteResult S E Cmd C A) :=
  mk (.done (.ok (.streamPull status headers source)))

/-- End the handler in a fault, for the endpoint to answer. -/
def fail {α : Type w} (fault : StoreFault) : HandlerM.Of S E Cmd C A α := mk (.done (.error fault))

/-- The outcome of a store call as a handler has it: the value or the application's abort, or
the fault the endpoint answers. -/
def ofOutcome {β : Type} : Db.Outcome E β → Except StoreFault (Except E β)
  | .ok a => .ok (.ok a)
  | .aborted e => .ok (.error e)
  | .failed _ => .error .failed
  | .unknown _ => .error .unknown

/-- Run a query: its rows, or the application's abort. -/
def query {β : Type} (q : QueryM S E β) : HandlerM.Of S E Cmd C A (Except E β) :=
  mk (.query q fun o => .done (ofOutcome o))

/-- Run a query that cannot abort: its rows, with no abort to match. It is read at the
application's error type, whatever that is. -/
def total {β : Type} (q : QueryM S Empty β) : HandlerM.Of S E Cmd C A β :=
  mk (.query (q.mapError Empty.elim) fun
    | .ok a => .done (.ok a)
    -- No run of `q.mapError Empty.elim` aborts: `q` has no abort to map. Failing closed here
    -- keeps the match total without an arm a handler could reach.
    | .aborted _ => .done (.error .failed)
    | .failed _ => .done (.error .failed)
    | .unknown _ => .done (.error .unknown))

/-- Run a command: its result, or the application's abort. -/
def cmd {R : Type} (c : Cmd R) : HandlerM.Of S E Cmd C A (Except E R) :=
  mk (.txn c fun o => .done (ofOutcome o))

/-- Run a live query and go on with its rows, or the application's abort, and the token to watch
them by; the answer carries the token's headers (`LiveToken.applyHeaders`). -/
def live {β : Type} (q : QueryM S E β) (topic : String)
    (k : Except E β → Option LiveToken → HandlerM.Of S E Cmd C A Response) :
    HandlerM.Of S E Cmd C A Response :=
  mk (.watch q fun
    | .ok (a, v, spans) =>
      .offload (.liveToken topic v spans) fun tok =>
        (run (k (.ok a) (some tok))).map (Except.map tok.applyHeaders)
    | .aborted e => run (k (.error e) none)
    | .failed _ => .done (.error .failed)
    | .unknown _ => .done (.error .unknown))

/-- Run a live query that cannot abort and go on with its rows and the token to watch them by,
with no abort to match. It is `live` on the query read at the application's error type. -/
def liveTotal {β : Type} (q : QueryM S Empty β) (topic : String)
    (k : β → Option LiveToken → HandlerM.Of S E Cmd C A Response) :
    HandlerM.Of S E Cmd C A Response :=
  live (q.mapError Empty.elim) topic fun
    | .ok a, tok => k a tok
    -- No run of `q.mapError Empty.elim` aborts (`DbM.runQuery_mapError`). Failing closed here
    -- keeps the match total without an arm a handler could reach.
    | .error _, _ => fail .failed

/-- The program an endpoint runs for the rest of a handler after steps whose effects are `e`: the
handler's, with a fault answered by `formatError` as of the request (`StoreFault.after`). -/
def answerAfter.{v'} {Cmd' : Type → Type v'} {R : Type r} [RouteEnd S E Cmd C A R]
    (e : Effects) (formatError : Request → Nat → String → Response)
    (request : Request) (m : HandlerM.Of S E Cmd' C A R) :
    RouteM.Of S E Cmd' C A (RouteResult S E Cmd C A) :=
  (run m).map fun
    | .ok r => RouteEnd.toResult r
    | .error fault => .response ((fault.after e).response formatError request)

/-- The program an endpoint runs for a handler: the handler's, with a fault answered by
`formatError`. A read handler's program (`Cmd' = Db.NoCmd`) ends in a result of the router's
commands all the same. -/
def answer.{v'} {Cmd' : Type → Type v'} {R : Type r} [RouteEnd S E Cmd C A R]
    (formatError : Request → Nat → String → Response)
    (request : Request) (m : HandlerM.Of S E Cmd' C A R) :
    RouteM.Of S E Cmd' C A (RouteResult S E Cmd C A) :=
  answerAfter .clean formatError request m

/-! ### Going on after the effects of steps (`bindFrom`) -/

@[simp] theorem bindFrom_done.{w₁, w₂} {α : Type w₁} {β : Type w₂} (e : Effects) (a : α)
    (k : Effects → α → RouteM.Of S E Cmd C A β) : bindFrom e (.done a) k = k e a := rfl

/-- Steps from `p.join q` go on as steps from `q`, with `p` joined to what they took. -/
theorem bindFrom_join.{w₁, w₂} {α : Type w₁} {β : Type w₂} (p q : Effects)
    (x : RouteM.Of S E Cmd C A α) (k : Effects → α → RouteM.Of S E Cmd C A β) :
    bindFrom (p.join q) x k = bindFrom q x fun e r => k (p.join e) r := by
  induction x generalizing q with
  | done => rfl
  | query _ _ ih | watch _ _ ih | offload _ _ ih =>
    simp only [bindFrom]; congr; funext o; exact ih o q
  | txn _ _ ih =>
    simp only [bindFrom]; congr; funext o; rw [Effects.join_assoc]; exact ih o _
  | call _ _ _ ih =>
    simp only [bindFrom]; congr; funext o; rw [Effects.join_assoc]; exact ih o _

/-- Steps from `e` that end in their own result go on to nothing. -/
theorem bindFrom_done_right.{w₁} {α : Type w₁} (e : Effects) (x : RouteM.Of S E Cmd C A α) :
    bindFrom e x (fun _ r => .done r) = x := by
  induction x generalizing e with
  | done => rfl
  | query _ _ ih | txn _ _ ih | watch _ _ ih | call _ _ _ ih | offload _ _ ih =>
    simp only [bindFrom]; congr; funext o; exact ih o _

theorem bindFrom_map.{w₁, w₂, w₃} {α : Type w₁} {α' : Type w₂} {β : Type w₃} (e : Effects)
    (φ : α → α') (x : RouteM.Of S E Cmd C A α) (k : Effects → α' → RouteM.Of S E Cmd C A β) :
    bindFrom e (x.map φ) k = bindFrom e x fun e' r => k e' (φ r) := by
  induction x generalizing e with
  | done => rfl
  | query _ _ ih | txn _ _ ih | watch _ _ ih | call _ _ _ ih | offload _ _ ih =>
    simp only [bindFrom, Db.Workflow.Of.map]; congr; funext o; exact ih o _

theorem map_bindFrom.{w₁, w₂, w₃} {α : Type w₁} {β : Type w₂} {β' : Type w₃} (e : Effects)
    (ψ : β → β') (x : RouteM.Of S E Cmd C A α) (k : Effects → α → RouteM.Of S E Cmd C A β) :
    (bindFrom e x k).map ψ = bindFrom e x fun e' r => (k e' r).map ψ := by
  induction x generalizing e with
  | done => rfl
  | query _ _ ih | txn _ _ ih | watch _ _ ih | call _ _ _ ih | offload _ _ ih =>
    simp only [bindFrom, Db.Workflow.Of.map]; congr; funext o; exact ih o _

/-- Going on from steps that went on from others is going on from the first, with the effects
of both. -/
theorem bindFrom_bindFrom.{w₁, w₂, w₃} {α : Type w₁} {β : Type w₂} {γ : Type w₃} (p q : Effects)
    (x : RouteM.Of S E Cmd C A α) (k : Effects → α → RouteM.Of S E Cmd C A β)
    (h : Effects → β → RouteM.Of S E Cmd C A γ) :
    bindFrom (p.join q) (bindFrom q x k) h = bindFrom q x fun e r => bindFrom (p.join e) (k e r) h := by
  induction x generalizing q with
  | done => rfl
  | query _ _ ih | watch _ _ ih | offload _ _ ih =>
    simp only [bindFrom]; congr; funext o; exact ih o q
  | txn _ _ ih =>
    simp only [bindFrom]; congr; funext o; rw [Effects.join_assoc]; exact ih o _
  | call _ _ _ ih =>
    simp only [bindFrom]; congr; funext o; rw [Effects.join_assoc]; exact ih o _

/-- Steps from `e` go on as steps from no effect, with `e` joined to what they took. -/
theorem bindFrom_eq_clean.{w₁, w₂} {α : Type w₁} {β : Type w₂} (e : Effects)
    (x : RouteM.Of S E Cmd C A α) (k : Effects → α → RouteM.Of S E Cmd C A β) :
    bindFrom e x k = bindFrom .clean x fun e' r => k (e.join e') r := by
  have h := bindFrom_join e .clean x k
  rwa [Effects.join_clean] at h

theorem bindFrom_bindFrom_clean.{w₁, w₂, w₃} {α : Type w₁} {β : Type w₂} {γ : Type w₃}
    (x : RouteM.Of S E Cmd C A α) (k : Effects → α → RouteM.Of S E Cmd C A β)
    (h : Effects → β → RouteM.Of S E Cmd C A γ) :
    bindFrom .clean (bindFrom .clean x k) h = bindFrom .clean x fun e r => bindFrom e (k e r) h :=
  bindFrom_bindFrom .clean .clean x k h

/-! ### What a handler's program is, for `simp` -/

@[simp] theorem _root_.Lanes.Http.RouteEnd.toResult_response (r : Response) :
    (RouteEnd.toResult r : RouteResult S E Cmd C A) = .response r := rfl


@[simp] theorem run_mk {α : Type w} (p : RouteM.Of S E Cmd C A (Except StoreFault α)) :
    run (mk p) = p := rfl

@[simp] theorem run_pure {α : Type w} (a : α) :
    run (pure a : HandlerM.Of S E Cmd C A α) = .done (.ok a) := rfl

@[simp] theorem run_andThen.{w'} {α : Type w} {β : Type w'} (m : HandlerM.Of S E Cmd C A α)
    (f : α → HandlerM.Of S E Cmd C A β) :
    run (andThen m f) = bindFrom .clean (run m) fun e => fun
      | .ok a => (run (f a)).map (Except.mapError (·.after e))
      | .error fault => .done (.error fault) := rfl

@[simp] theorem run_bind {α β : Type w} (m : HandlerM.Of S E Cmd C A α)
    (f : α → HandlerM.Of S E Cmd C A β) :
    run (m >>= f) = bindFrom .clean (run m) fun e => fun
      | .ok a => (run (f a)).map (Except.mapError (·.after e))
      | .error fault => .done (.error fault) := rfl

@[simp] theorem run_monadLift {α : Type w} (p : RouteM.Of S E Cmd C A α) :
    run (monadLift p : HandlerM.Of S E Cmd C A α) = p.map .ok := rfl

@[simp] theorem run_randomBytes (n : Nat) :
    run (randomBytes n : HandlerM.Of S E Cmd C A _) = .offload (.randomBytes n) fun b => .done (.ok b) :=
  rfl

@[simp] theorem run_compute {β : Type} (f : Unit → β) :
    run (compute f : HandlerM.Of S E Cmd C A β) = .offload (.compute f) fun b => .done (.ok b) := rfl

@[simp] theorem run_call (request : C) (deadline_ms : Nat) :
    run (call request deadline_ms : HandlerM.Of S E Cmd C A _) =
      .call request deadline_ms fun r => .done (.ok r) := rfl

@[simp] theorem run_streamResponse (status : Nat) (headers : List (String × String))
    (chunks : List ByteArray) :
    run (streamResponse status headers chunks : HandlerM.Of S E Cmd C A _) =
      .done (.ok (.stream status headers chunks)) := rfl

@[simp] theorem run_streamPullResponse (status : Nat) (headers : List (String × String))
    (source : StreamSource C A) :
    run (streamPullResponse status headers source : HandlerM.Of S E Cmd C A _) =
      .done (.ok (.streamPull status headers source)) := rfl

@[simp] theorem run_fail {α : Type w} (fault : StoreFault) :
    run (fail fault : HandlerM.Of S E Cmd C A α) = .done (.error fault) := rfl

@[simp] theorem run_query {β : Type} (q : QueryM S E β) :
    run (query q : HandlerM.Of S E Cmd C A _) = .query q fun o => .done (ofOutcome o) := rfl

@[simp] theorem run_cmd_eq {R : Type} (c : Cmd R) :
    run (cmd c : HandlerM.Of S E Cmd C A _) = .txn c fun o => .done (ofOutcome o) := rfl

@[simp] theorem run_total {β : Type} (q : QueryM S Empty β) :
    run (total q : HandlerM.Of S E Cmd C A β) = .query (q.mapError Empty.elim) fun
      | .ok a => .done (.ok a)
      | .aborted _ => .done (.error .failed)
      | .failed _ => .done (.error .failed)
      | .unknown _ => .done (.error .unknown) := rfl

@[simp] theorem run_live {β : Type} (q : QueryM S E β) (topic : String)
    (k : Except E β → Option LiveToken → HandlerM.Of S E Cmd C A Response) :
    run (live q topic k) = .watch q fun
      | .ok (a, v, spans) =>
        .offload (.liveToken topic v spans) fun tok =>
          (run (k (.ok a) (some tok))).map (Except.map tok.applyHeaders)
      | .aborted e => run (k (.error e) none)
      | .failed _ => .done (.error .failed)
      | .unknown _ => .done (.error .unknown) := rfl

@[simp] theorem run_liveTotal {β : Type} (q : QueryM S Empty β) (topic : String)
    (k : β → Option LiveToken → HandlerM.Of S E Cmd C A Response) :
    run (liveTotal q topic k) = .watch (q.mapError Empty.elim) fun
      | .ok (a, v, spans) =>
        .offload (.liveToken topic v spans) fun tok =>
          (run (k a (some tok))).map (Except.map tok.applyHeaders)
      | .aborted _ => .done (.error .failed)
      | .failed _ => .done (.error .failed)
      | .unknown _ => .done (.error .unknown) := rfl

@[simp] theorem ofOutcome_ok {β : Type} (a : β) :
    ofOutcome (E := E) (.ok a) = .ok (.ok a) := rfl

@[simp] theorem ofOutcome_aborted {β : Type} (e : E) :
    ofOutcome (β := β) (.aborted e) = .ok (.error e) := rfl

@[simp] theorem ofOutcome_failed {β : Type} (why : _) :
    ofOutcome (E := E) (β := β) (.failed why) = .error .failed := rfl

@[simp] theorem ofOutcome_unknown {β : Type} (why : _) :
    ofOutcome (E := E) (β := β) (.unknown why) = .error .unknown := rfl

/-- `ofOutcome` loses nothing a handler may answer on: the outcome it came from is the value's,
the abort's, or a fault of the same kind. -/
theorem ofOutcome_eq_error_iff {β : Type} (o : Db.Outcome E β) (fault : StoreFault) :
    ofOutcome o = .error fault ↔
      (fault = .failed ∧ ∃ why, o = .failed why) ∨ (fault = .unknown ∧ ∃ why, o = .unknown why) := by
  cases o <;> cases fault <;> simp [ofOutcome]

/-- The program an endpoint runs for a handler is the handler's, with its value made a result and
its fault the sub-router formatter's answer: `503` on `.failed`, `504` on `.unknown`. -/
theorem answer_eq.{v'} {Cmd' : Type → Type v'} {R : Type r} [RouteEnd S E Cmd C A R]
    (formatError : Request → Nat → String → Response) (request : Request)
    (m : HandlerM.Of S E Cmd' C A R) :
    answer (Cmd := Cmd) formatError request m = (run m).map fun
      | .ok r => RouteEnd.toResult r
      | .error fault => .response (formatError request fault.status fault.message) := rfl

/-- An endpoint answers a handler as the rest of one after no effect. -/
@[simp] theorem answer_eq_answerAfter.{v'} {Cmd' : Type → Type v'} {R : Type r}
    [RouteEnd S E Cmd C A R]
    (formatError : Request → Nat → String → Response) (request : Request)
    (m : HandlerM.Of S E Cmd' C A R) :
    answer (Cmd := Cmd) formatError request m = answerAfter .clean formatError request m := rfl

@[simp] theorem answerAfter_pure.{v'} {Cmd' : Type → Type v'} {R : Type r}
    [RouteEnd S E Cmd C A R] (e : Effects)
    (formatError : Request → Nat → String → Response) (request : Request) (r : R) :
    answerAfter (Cmd := Cmd) e formatError request (pure r : HandlerM.Of S E Cmd' C A R) =
      .done (RouteEnd.toResult r) := rfl

/-- A fault is answered as of the request: after an effect, `504`. -/
@[simp] theorem answerAfter_fail.{v'} {Cmd' : Type → Type v'} {R : Type r}
    [RouteEnd S E Cmd C A R] (e : Effects)
    (formatError : Request → Nat → String → Response) (request : Request) (fault : StoreFault) :
    answerAfter (Cmd := Cmd) e formatError request (fail fault : HandlerM.Of S E Cmd' C A R) =
      .done (.response (formatError request (fault.after e).status (fault.after e).message)) :=
  rfl

/-- What a handler's fault becomes after effects `e'` is answered as after `e` and `e'`. -/
theorem answerAfter_mapError.{v'} {Cmd' : Type → Type v'} {R : Type r}
    [RouteEnd S E Cmd C A R] (e e' : Effects)
    (formatError : Request → Nat → String → Response) (request : Request)
    (m : HandlerM.Of S E Cmd' C A R) :
    ((run m).map (Except.mapError (·.after e'))).map (fun
      | .ok r => (RouteEnd.toResult r : RouteResult S E Cmd C A)
      | .error fault => .response ((fault.after e).response formatError request)) =
      answerAfter (Cmd := Cmd) (e.join e') formatError request m := by
  rw [Db.Workflow.Of.map_map]
  unfold answerAfter
  congr 1; funext x
  cases x <;> simp [Except.mapError, StoreFault.after_after]

/-! The program an endpoint runs for a handler, one step at a time: each `answerAfter_andThen_*`
rule takes the first step of a handler, whatever its result's universe (a `Response`, or a
`RouteResult` stream or socket), and goes on with the rest after the effects so far: once a
command committed or may have, or an outside call was made, a later fault is answered `504`. A
`do` block's bind is `andThen` (`bind_eq_andThen`), and `answer` is `answerAfter .clean`
(`answer_eq_answerAfter`), so the same rules take a handler's steps. -/

/-- A handler's bind is `andThen`, stated so that `simp` takes a `do` block's steps with the
`andThen` rules. -/
@[simp] theorem bind_eq_andThen {α β : Type w} (m : HandlerM.Of S E Cmd C A α)
    (f : α → HandlerM.Of S E Cmd C A β) : m >>= f = andThen m f := rfl

/-- A handler that binds a query is answered by the endpoint on its fault: the rest of the
handler does not run, and the answer is the formatter's. A query takes no effect. -/
@[simp] theorem answerAfter_andThen_query.{v'} {Cmd' : Type → Type v'} {β : Type} {R : Type r}
    [RouteEnd S E Cmd C A R] (e : Effects)
    (formatError : Request → Nat → String → Response) (request : Request) (q : QueryM S E β)
    (f : Except E β → HandlerM.Of S E Cmd' C A R) :
    answerAfter (Cmd := Cmd) e formatError request (andThen (query q) f) = .query q fun
      | .ok a => answerAfter e formatError request (f (.ok a))
      | .aborted er => answerAfter e formatError request (f (.error er))
      | .failed _ => .done (.response (formatError request
          (StoreFault.failed.after e).status (StoreFault.failed.after e).message))
      | .unknown _ => .done (.response (formatError request 504 StoreFault.unknown.message)) := by
  simp only [answerAfter, run_andThen, run_query, bindFrom, Db.Workflow.Of.map]
  congr 1; funext o
  cases o with
  | ok a => exact (answerAfter_mapError e .clean formatError request (f (.ok a))).trans (by simp [answerAfter])
  | aborted er =>
    exact (answerAfter_mapError e .clean formatError request (f (.error er))).trans (by simp [answerAfter])
  | failed => rfl
  | unknown => cases e <;> rfl

/-- As `answerAfter_andThen_query`, for a command: on a fault nothing after it runs, and a
`.unknown` commit is answered `504`, never as a success or an abort. A commit is an effect: a
fault of the rest of the handler is answered `504`, never as safe to repeat. -/
@[simp] theorem answerAfter_andThen_cmd {β : Type} {R : Type r} [RouteEnd S E Cmd C A R]
    (e : Effects)
    (formatError : Request → Nat → String → Response) (request : Request) (c : Cmd β)
    (f : Except E β → HandlerM.Of S E Cmd C A R) :
    answerAfter (Cmd := Cmd) e formatError request (andThen (cmd c) f) = .txn c fun
      | .ok a => answerAfter .taken formatError request (f (.ok a))
      | .aborted er => answerAfter e formatError request (f (.error er))
      | .failed _ => .done (.response (formatError request
          (StoreFault.failed.after e).status (StoreFault.failed.after e).message))
      | .unknown _ => .done (.response (formatError request 504 StoreFault.unknown.message)) := by
  simp only [answerAfter, run_andThen, run_cmd_eq, bindFrom, Db.Workflow.Of.map]
  congr 1; funext o
  cases o with
  | ok a =>
    exact (answerAfter_mapError e _ formatError request (f (.ok a))).trans (by simp [Effects.ofOutcome, answerAfter])
  | aborted er =>
    exact (answerAfter_mapError e _ formatError request (f (.error er))).trans
      (by simp [Effects.ofOutcome, answerAfter])
  | failed => rfl
  | unknown => cases e <;> rfl

/-- A query that cannot abort hands its rows on, and the endpoint answers its fault. -/
@[simp] theorem answerAfter_andThen_total.{v'} {Cmd' : Type → Type v'} {β : Type} {R : Type r}
    [RouteEnd S E Cmd C A R] (e : Effects)
    (formatError : Request → Nat → String → Response) (request : Request) (q : QueryM S Empty β)
    (f : β → HandlerM.Of S E Cmd' C A R) :
    answerAfter (Cmd := Cmd) e formatError request (andThen (total q) f) =
      .query (q.mapError Empty.elim) fun
      | .ok a => answerAfter e formatError request (f a)
      | .aborted _ => .done (.response (formatError request
          (StoreFault.failed.after e).status (StoreFault.failed.after e).message))
      | .failed _ => .done (.response (formatError request
          (StoreFault.failed.after e).status (StoreFault.failed.after e).message))
      | .unknown _ => .done (.response (formatError request 504 StoreFault.unknown.message)) := by
  simp only [answerAfter, run_andThen, run_total, bindFrom, Db.Workflow.Of.map]
  congr 1; funext o
  cases o with
  | ok a => exact (answerAfter_mapError e .clean formatError request (f a)).trans (by simp [answerAfter])
  | aborted => rfl
  | failed => rfl
  | unknown => cases e <;> rfl

/-- Random bytes have no fault and take no effect: the handler goes on with them. -/
@[simp] theorem answerAfter_andThen_randomBytes.{v'} {Cmd' : Type → Type v'} {R : Type r}
    [RouteEnd S E Cmd C A R] (e : Effects)
    (formatError : Request → Nat → String → Response) (request : Request) (n : Nat)
    (f : { b : ByteArray // b.size = n } → HandlerM.Of S E Cmd' C A R) :
    answerAfter (Cmd := Cmd) e formatError request (andThen (randomBytes n) f) =
      .offload (.randomBytes n) fun b => answerAfter e formatError request (f b) := by
  simp only [answerAfter, run_andThen, run_randomBytes, bindFrom, Db.Workflow.Of.map]
  congr 1; funext b
  exact (answerAfter_mapError e .clean formatError request (f b)).trans (by simp [answerAfter])

/-- A computation off the core has no fault and takes no effect: the handler goes on with its
value. -/
@[simp] theorem answerAfter_andThen_compute.{v'} {Cmd' : Type → Type v'} {β : Type} {R : Type r}
    [RouteEnd S E Cmd C A R] (e : Effects)
    (formatError : Request → Nat → String → Response) (request : Request) (g : Unit → β)
    (f : β → HandlerM.Of S E Cmd' C A R) :
    answerAfter (Cmd := Cmd) e formatError request (andThen (compute g) f) =
      .offload (.compute g) fun b => answerAfter e formatError request (f b) := by
  simp only [answerAfter, run_andThen, run_compute, bindFrom, Db.Workflow.Of.map]
  congr 1; funext b
  exact (answerAfter_mapError e .clean formatError request (f b)).trans (by simp [answerAfter])

/-- An outside call has no store fault: the handler goes on with its reply, an unknown one
included. The call is an effect: a fault of the rest of the handler is answered `504`. -/
@[simp] theorem answerAfter_andThen_call.{v'} {Cmd' : Type → Type v'} {R : Type r}
    [RouteEnd S E Cmd C A R] (e : Effects)
    (formatError : Request → Nat → String → Response) (request : Request) (req : C)
    (deadline_ms : Nat) (f : Rpc.Reply A → HandlerM.Of S E Cmd' C A R) :
    answerAfter (Cmd := Cmd) e formatError request (andThen (call req deadline_ms) f) =
      .call req deadline_ms fun reply => answerAfter .taken formatError request (f reply) := by
  simp only [answerAfter, run_andThen, run_call, bindFrom, Db.Workflow.Of.map]
  congr 1; funext reply
  exact (answerAfter_mapError e _ formatError request (f reply)).trans (by simp [answerAfter])

/-- A live query's rows go on to the handler with their token, whose headers the answer carries;
a fault is the formatter's answer, without them. -/
@[simp] theorem answerAfter_live.{v'} {Cmd' : Type → Type v'} {β : Type} (e : Effects)
    (formatError : Request → Nat → String → Response) (request : Request) (q : QueryM S E β)
    (topic : String) (k : Except E β → Option LiveToken → HandlerM.Of S E Cmd' C A Response) :
    answerAfter (Cmd := Cmd) e formatError request (live q topic k) = .watch q fun
      | .ok (a, v, spans) =>
        .offload (.liveToken topic v spans) fun tok =>
          (run (k (.ok a) (some tok))).map fun
            | .ok r => .response (tok.applyHeaders r)
            | .error fault => .response (formatError request
                (fault.after e).status (fault.after e).message)
      | .aborted er => answerAfter e formatError request (k (.error er) none)
      | .failed _ => .done (.response (formatError request
          (StoreFault.failed.after e).status (StoreFault.failed.after e).message))
      | .unknown _ => .done (.response (formatError request 504 StoreFault.unknown.message)) := by
  simp only [answerAfter, run_live, Db.Workflow.Of.map]
  congr 1; funext o
  rcases o with ⟨a, v, spans⟩ | er | _ | _
  · simp only [Db.Workflow.Of.map]
    congr 1; funext tok
    rw [Db.Workflow.Of.map_map]
    congr 1; funext r; cases r <;> rfl
  · rfl
  · rfl
  · cases e <;> rfl

/-- A live query that cannot abort hands its rows on with their token, whose headers the answer
carries; a fault is the formatter's answer, without them. -/
@[simp] theorem answerAfter_liveTotal.{v'} {Cmd' : Type → Type v'} {β : Type} (e : Effects)
    (formatError : Request → Nat → String → Response) (request : Request) (q : QueryM S Empty β)
    (topic : String) (k : β → Option LiveToken → HandlerM.Of S E Cmd' C A Response) :
    answerAfter (Cmd := Cmd) e formatError request (liveTotal q topic k) =
      .watch (q.mapError Empty.elim) fun
      | .ok (a, v, spans) =>
        .offload (.liveToken topic v spans) fun tok =>
          (run (k a (some tok))).map fun
            | .ok r => .response (tok.applyHeaders r)
            | .error fault => .response (formatError request
                (fault.after e).status (fault.after e).message)
      | .aborted _ => .done (.response (formatError request
          (StoreFault.failed.after e).status (StoreFault.failed.after e).message))
      | .failed _ => .done (.response (formatError request
          (StoreFault.failed.after e).status (StoreFault.failed.after e).message))
      | .unknown _ => .done (.response (formatError request 504 StoreFault.unknown.message)) := by
  simp only [liveTotal, answerAfter_live]
  congr 1

/-- A fault mapped as after no effect is the fault. -/
theorem map_mapError_after_clean.{w₁} {α : Type w₁} (x : RouteM.Of S E Cmd C A (Except StoreFault α)) :
    x.map (Except.mapError (·.after .clean)) = x := by
  have h : (Except.mapError (·.after Effects.clean) : Except StoreFault α → Except StoreFault α) =
      id := by
    funext r; cases r <;> rfl
  rw [h, Db.Workflow.Of.map_eq_bind]
  exact Db.Workflow.Of.bind_done x

instance : LawfulMonad (HandlerM.Of S E Cmd C A) :=
  LawfulMonad.mk'
    (id_map := fun m => by
      change bindFrom .clean (run m) _ = run m
      conv => rhs; rw [← bindFrom_done_right .clean (run m)]
      congr 1; funext e r; cases r <;> rfl)
    (pure_bind := fun a f => map_mapError_after_clean (run (f a)))
    (bind_assoc := fun m f g => by
      change bindFrom .clean (bindFrom .clean (run m) _) _ = bindFrom .clean (run m) _
      rw [bindFrom_bindFrom_clean]
      congr 1; funext e r
      cases r with
      | error fault => rfl
      | ok a =>
        dsimp only
        rw [bindFrom_map]
        change _ = Db.Workflow.Of.map _ (bindFrom .clean (run (f a)) _)
        rw [map_bindFrom]
        rw [bindFrom_eq_clean e]
        congr 1; funext e' r
        cases r with
        | error fault => rfl
        | ok b =>
          change Db.Workflow.Of.map _ _ = _
          rw [Db.Workflow.Of.map_map]
          congr 1; funext x
          cases x <;> simp [Except.mapError, StoreFault.after_after])

end HandlerM

end Lanes.Http
