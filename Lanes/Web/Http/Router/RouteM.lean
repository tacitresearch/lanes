/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Moment
public import Lanes.Db.LiveCodec
public import Lanes.Db.Workflow
public import Lanes.Data.Mem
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
public import Lanes.Web.Http.LiveWire
public import Lanes.Web.Http.Negotiate
public import Lanes.Web.Http.Ops
public import Lanes.Web.Http.Route
public import Lanes.Web.Http.Static
public import Lanes.Web.Http.TrustedProxy
public import Lanes.Web.Http.WebSocketSession
public import Lanes.Web.Http.Wire
public import Lanes.Web.Http.WsTopic

/-!
# Handlers and live pages: `HandlerM`, `<Live>`

A handler is a `HandlerM` program (`ReadHandlerM` for an `Endpoint.read`, which has no commands),
written with `do`, whose steps the server, `Loopback` and the model check all perform:

- `HandlerM.query q`: a `QueryM`, its rows or the application's abort; `HandlerM.total q` for
  a `QueryM … Empty`, which cannot abort, so there is no abort to match;
- `HandlerM.cmd c`: one of the application's commands, its result or its abort;
- `HandlerM.live request q k` and `HandlerM.liveTotal`: a query the page watches, handing on its
  rows and the page's `LiveToken`, which the `<Live of={live} id={…}>` component (`Lanes.Live`)
  turns into a region that `live.js` refreshes when a commit changes what the query read
  (`docs/LIVE.md`);
- `HandlerM.call`, `HandlerM.randomBytes`, `HandlerM.compute`: a modelled outside call, random
  bytes, and pure work off the core's loop;
- `HandlerM.mem op`: a step of the process memory of the instance serving the request
  (`Lanes.Mem`, which the application builds from its config at start and passes to `App.Config`,
  `Http.Loopback` and `Check.Service.ofApp`), lost when the instance restarts; `RouteM.mapMem`
  lifts a route written for one memory into an application's larger one.

A store fault ends the handler, and the endpoint answers it (`503` when nothing took effect,
`504` after a commit or an outside call), so a handler matches only its own outcomes. Instead
of: matching a store fault in each handler, an abort type kept only to be matched away
(`HandlerM.total`), a page that polls, or a handler that runs `IO`.

Beneath `HandlerM` are the route programs it is built on (`RouteM`, `ReadRouteM`), their terminal
results, pull streams, and the store faults an endpoint answers (`StoreFault`).
-/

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

@[simp] theorem ofOutcome_ok {E β : Type} (a : β) : ofOutcome (.ok a : Db.Outcome E β) = .taken := rfl
@[simp] theorem ofOutcome_unknown {E β : Type} (w : _) :
    ofOutcome (.unknown w : Db.Outcome E β) = .taken := rfl
@[simp] theorem ofOutcome_aborted {E β : Type} (e : E) :
    ofOutcome (.aborted e : Db.Outcome E β) = .clean := rfl
@[simp] theorem ofOutcome_failed {E β : Type} (w : _) :
    ofOutcome (.failed w : Db.Outcome E β) = .clean := rfl

@[simp] theorem clean_join (e : Effects) : clean.join e = e := rfl
@[simp] theorem taken_join (e : Effects) : taken.join e = taken := rfl
@[simp] theorem join_clean (e : Effects) : e.join clean = e := by cases e <;> rfl
@[simp] theorem join_taken (e : Effects) : e.join taken = taken := by cases e <;> rfl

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

/-- The answer to a fault, as the sub-router's `formatError` writes it. -/
def response (fault : StoreFault) (formatError : Request → Nat → String → Response)
    (request : Request) : Response :=
  formatError request fault.status fault.message

end StoreFault

/-! ## Live tokens and pull streams -/

/-- What a live query gives the page that shows it: the route the page is fetched again at, and
the token and version to watch it by (`OffloadOp.liveToken`). The route is the request's own
(`Request.target`, its query string kept), so a live region refreshes the page it is on. The page
marks the region with it (`Lanes.Live`). -/
structure LiveToken where
  route : String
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

/-! ## Local operations, terminal `RouteResult`, and route programs -/

/-- Non-DB local operations a route program may run, given the operations `L` of the
application's process memory (`Mem`):
- `liveToken`: mints a live subscription token on the core's thread,
- `randomBytes n`: draws `n` cryptographic random bytes (`{ b : ByteArray // b.size = n }`),
- `compute f`: evaluates a pure CPU-bound function `f ()` off the core on the bounded offload pool
  (answering `500`/`503`/`504` at the gate via `Serving.Lost` if refused, timed out, or failed),
- `mem op`: takes `op` on the memory of the instance that serves the request, on the core's
  thread, at once and alone (`Mem.step`). -/
inductive OffloadOp (L : Type → Type) : Type → Type 1 where
  | liveToken (route : String) (version : Version) (spans : List Span) : OffloadOp L LiveToken
  | randomBytes (n : Nat) : OffloadOp L { b : ByteArray // b.size = n }
  | compute {β : Type} (f : Unit → β) : OffloadOp L β
  | mem {β : Type} (op : L β) : OffloadOp L β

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

/-- The operation in an application whose memory's operations are `L'`: a memory operation
mapped by `g`, every other operation as it was. -/
def mapMem {L L' : Type → Type} (g : ∀ {β : Type}, L β → L' β) {β : Type} :
    OffloadOp L β → OffloadOp L' β
  | .liveToken route version spans => .liveToken route version spans
  | .randomBytes n => .randomBytes n
  | .compute f => .compute f
  | .mem op => .mem (g op)

end OffloadOp

/-- What a route handler with modelled outside calls `(C, A)` does: a `Db.Workflow.Of` over typed
`QueryM S E` queries, commands `Cmd`, local `OffloadOp`s (`liveToken`, `randomBytes`, `compute`,
and `mem`, a step of the process memory of operations `L`), and outside calls `(C, A)`. -/
abbrev RouteM.Of (S : Type) [DbState S] (E : Type) (Cmd : Type → Type v)
    (C : Type := Empty) (A : Type := Empty) (L : Type → Type := Mem.None) (α : Type w) :=
  Db.Workflow.Of (QueryM S E) Cmd (OffloadOp L) E C A α

/-- What a route handler does when it makes no outside calls (`C = Empty, A = Empty`). -/
abbrev RouteM (S : Type) [DbState S] (E : Type) (Cmd : Type → Type v) (α : Type w) :=
  RouteM.Of S E Cmd Empty Empty Mem.None α

/-- Read-only route program (`Cmd = Db.NoCmd`) with modelled outside calls `(C, A)`. -/
abbrev ReadRouteM.Of (S : Type) [DbState S] (E : Type)
    (C : Type := Empty) (A : Type := Empty) (L : Type → Type := Mem.None) (α : Type w) :=
  RouteM.Of S E Db.NoCmd C A L α

/-- Read-only route program (`Cmd = Db.NoCmd`) required by `Endpoint.read`: can query, watch, and
offload, and cannot issue any database write transaction by type. -/
abbrev ReadRouteM (S : Type) [DbState S] (E : Type := String) (α : Type w) :=
  ReadRouteM.Of S E Empty Empty Mem.None α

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

/-- Shared topic-level watch configuration carried by an accepted `WsProgram`.
`poll` receives only the current topic cursor (closing over `env` and `topic` only, never `r.me`
or `r.request`). -/
structure WsTopicWatch (S : Type) [DbState S] (E : Type) (State : Type) where
  topic : String
  initCursor : Int64
  poll : Int64 → QueryM S E (List WsTopicBatch)
  advance : State → Int64 → State := fun s _ => s
  cursorOf : State → Option Int64 := fun _ => none

/-- Compiled announcement-driven watch specification stored inside a `WsWatchProgram`.
`onChanges` and `onLost` depend only on `(env, topic)` — never on the caller's identity or HTTP
request (`Endpoint.ws_changes_independent`). -/
structure WsChangesWatch (S : Type) [DbState S] (E : Type) where
  topic : String
  onChanges : List Db.Change → QueryM S E (Option (List WebSocket.Message))
  onLost : List WebSocket.Message := []

/-- How an accepted `WsProgram` watches for database updates. -/
inductive WsWatchProgram (S : Type) [DbState S] (E : Type) (State : Type) where
  | none
  | perSocket (watch : State → QueryM S E (State × List WebSocket.Message))
  | topic (watch : WsTopicWatch S E State)
  | changes (watch : WsChangesWatch S E)

/-- `p` in an application whose memory's operations are `L'`: each memory operation mapped by `g`,
every other step as it was. `RouteM.mapMem (fun op => nomatch op)` lifts a program that keeps no
memory (`Mem.None`) into any application. -/
def RouteM.mapMem {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L L' : Type → Type}
    {α : Type w} (g : ∀ {β : Type}, L β → L' β) (p : RouteM.Of S E Cmd C A L α) :
    RouteM.Of S E Cmd C A L' α :=
  p.mapOp (OffloadOp.mapMem g)

/-- Type-erased stateless WebSocket session program returned once an upgrade is accepted. -/
structure WsProgram (S : Type) [DbState S] (E : Type) (Cmd : Type → Type v)
    (C : Type := Empty) (A : Type := Empty) (L : Type → Type := Mem.None) : Type (max 1 v) where
  name : String := "ws"
  State : Type
  init : State
  initialSend : List WebSocket.Message := []
  protocol : Option String := none
  config : WebSocket.Session.Config := {}
  onMessage : State → WebSocket.Message → RouteM.Of S E Cmd C A L (WsStep State)
  watch : WsWatchProgram S E State := .none

namespace WsProgram

/-- Map every command issued by `onMessage` through `f`. -/
def mapCmd {S E : Type} [DbState S] {Cmd : Type → Type v} {Cmd' : Type → Type v'}
    {C A : Type} {L : Type → Type} (f : ∀ {β : Type}, Cmd β → Cmd' β)
    (p : WsProgram S E Cmd C A L) : WsProgram S E Cmd' C A L where
  name := p.name
  State := p.State
  init := p.init
  initialSend := p.initialSend
  protocol := p.protocol
  config := p.config
  onMessage s msg := (p.onMessage s msg).mapCmd f
  watch := p.watch

/-- Map every outside call and reply in `onMessage` through `toCall` and `fromReply`. -/
def mapCall {S E : Type} [DbState S] {Cmd : Type → Type v} {C A C' A' : Type} {L : Type → Type}
    (toCall : C → C') (fromReply : Rpc.Reply A' → Rpc.Reply A)
    (p : WsProgram S E Cmd C A L) : WsProgram S E Cmd C' A' L where
  name := p.name
  State := p.State
  init := p.init
  initialSend := p.initialSend
  protocol := p.protocol
  config := p.config
  onMessage s msg := (p.onMessage s msg).mapCall toCall fromReply
  watch := p.watch

@[simp] theorem mapCmd_name {S E : Type} [DbState S] {Cmd : Type → Type v} {Cmd' : Type → Type v'}
    {C A : Type} {L : Type → Type} (f : ∀ {β : Type}, Cmd β → Cmd' β) (p : WsProgram S E Cmd C A L) :
    (p.mapCmd f).name = p.name := rfl

@[simp] theorem mapCmd_State {S E : Type} [DbState S] {Cmd : Type → Type v} {Cmd' : Type → Type v'}
    {C A : Type} {L : Type → Type} (f : ∀ {β : Type}, Cmd β → Cmd' β) (p : WsProgram S E Cmd C A L) :
    (p.mapCmd f).State = p.State := rfl

@[simp] theorem mapCmd_watch {S E : Type} [DbState S] {Cmd : Type → Type v} {Cmd' : Type → Type v'}
    {C A : Type} {L : Type → Type} (f : ∀ {β : Type}, Cmd β → Cmd' β) (p : WsProgram S E Cmd C A L) :
    (p.mapCmd f).watch = p.watch := rfl

@[simp] theorem mapCall_name {S E : Type} [DbState S] {Cmd : Type → Type v} {C A C' A' : Type} {L : Type → Type}
    (toCall : C → C') (fromReply : Rpc.Reply A' → Rpc.Reply A) (p : WsProgram S E Cmd C A L) :
    (p.mapCall toCall fromReply).name = p.name := rfl

@[simp] theorem mapCall_State {S E : Type} [DbState S] {Cmd : Type → Type v} {C A C' A' : Type} {L : Type → Type}
    (toCall : C → C') (fromReply : Rpc.Reply A' → Rpc.Reply A) (p : WsProgram S E Cmd C A L) :
    (p.mapCall toCall fromReply).State = p.State := rfl

@[simp] theorem mapCall_watch {S E : Type} [DbState S] {Cmd : Type → Type v} {C A C' A' : Type} {L : Type → Type}
    (toCall : C → C') (fromReply : Rpc.Reply A' → Rpc.Reply A) (p : WsProgram S E Cmd C A L) :
    (p.mapCall toCall fromReply).watch = p.watch := rfl

/-- Map every memory operation of `onMessage` through `g`. -/
def mapMem {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L L' : Type → Type}
    (g : ∀ {β : Type}, L β → L' β) (p : WsProgram S E Cmd C A L) : WsProgram S E Cmd C A L' where
  name := p.name
  State := p.State
  init := p.init
  initialSend := p.initialSend
  protocol := p.protocol
  config := p.config
  onMessage s msg := RouteM.mapMem g (p.onMessage s msg)
  watch := p.watch

section MapMem
variable {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L L' : Type → Type}
  (g : ∀ {β : Type}, L β → L' β) (p : WsProgram S E Cmd C A L)

@[simp] theorem mapMem_name : (p.mapMem g).name = p.name := rfl
@[simp] theorem mapMem_State : (p.mapMem g).State = p.State := rfl
@[simp] theorem mapMem_onMessage (s : p.State) (msg : WebSocket.Message) :
    (p.mapMem g).onMessage s msg = RouteM.mapMem g (p.onMessage s msg) := rfl
@[simp] theorem mapMem_watch : (p.mapMem g).watch = p.watch := rfl

end MapMem

end WsProgram

/-- Terminal result of an HTTP route handler. -/
inductive RouteResult (S : Type) [DbState S] (E : Type) (Cmd : Type → Type v)
    (C : Type := Empty) (A : Type := Empty) (L : Type → Type := Mem.None) : Type (max 1 v) where
  | response (resp : Response)
  | stream (status : Nat) (headers : List (String × String)) (chunks : List ByteArray)
  | streamPull (status : Nat) (headers : List (String × String)) (source : StreamSource C A)
  | ws (prog : WsProgram S E Cmd C A L)

instance {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type} :
    Coe Response (RouteResult S E Cmd C A L) where
  coe := .response

/-- What a route handler may finish with: a `Response` or a `RouteResult`. -/
class RouteEnd (S : Type) [DbState S] (E : Type) (Cmd : Type → Type v)
    (C : Type) (A : Type) (L : Type → Type) (R : Type r) where
  toResult : R → RouteResult S E Cmd C A L

@[default_instance]
instance {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type} :
    RouteEnd S E Cmd C A L Response where
  toResult := .response

instance {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type} :
    RouteEnd S E Cmd C A L (RouteResult S E Cmd C A L) where
  toResult r := r

instance {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type} :
    RouteEnd S E Cmd C A L (RouteResult S E Db.NoCmd C A L) where
  toResult r := match r with
    | .response resp => .response resp
    | .stream s hs cs => .stream s hs cs
    | .streamPull s hs src => .streamPull s hs src
    | .ws prog => .ws (prog.mapCmd fun c => nomatch c)

/-- What an answer the cache is told of is: a whole answer, or the head of a stream, whose body is not
known when it is sent, so it has no ETag. -/
inductive Cache.Part where
  | whole
  | head
  deriving DecidableEq, Repr

/-- Apply response post-processing `f` (security headers, flash clearing, middleware, CORS)
to the whole response or just the stream head, leaving `.ws` upgrades intact. -/
def RouteResult.mapResponse {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (f : Cache.Part → Response → Response) :
    RouteResult S E Cmd C A L → RouteResult S E Cmd C A L
  | .response r => .response (f .whole r)
  | .stream s hs cs =>
    let r := f .head { status := s, headers := hs, body := ByteArray.empty }
    .stream r.status r.headers cs
  | .streamPull s hs src =>
    let r := f .head { status := s, headers := hs, body := ByteArray.empty }
    .streamPull r.status r.headers src
  | .ws prog => .ws prog

def RouteResult.mapCmd {S E : Type} [DbState S] {Cmd : Type → Type v} {Cmd' : Type → Type v'}
    {C A : Type} {L : Type → Type} (f : ∀ {β : Type}, Cmd β → Cmd' β) :
    RouteResult S E Cmd C A L → RouteResult S E Cmd' C A L
  | .response r => .response r
  | .stream s hs cs => .stream s hs cs
  | .streamPull s hs src => .streamPull s hs src
  | .ws prog => .ws (prog.mapCmd f)

def RouteResult.mapCall {S E : Type} [DbState S] {Cmd : Type → Type v} {C A C' A' : Type} {L : Type → Type}
    (toCall : C → C') (fromReply : Rpc.Reply A' → Rpc.Reply A) :
    RouteResult S E Cmd C A L → RouteResult S E Cmd C' A' L
  | .response r => .response r
  | .stream s hs cs => .stream s hs cs
  | .streamPull s hs src => .streamPull s hs (src.mapCall toCall fromReply)
  | .ws prog => .ws (prog.mapCall toCall fromReply)

/-- Map every memory operation of a WebSocket program the result upgrades to through `g`; any other
result as it was. -/
def RouteResult.mapMem {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L L' : Type → Type}
    (g : ∀ {β : Type}, L β → L' β) : RouteResult S E Cmd C A L → RouteResult S E Cmd C A L'
  | .response r => .response r
  | .stream s hs cs => .stream s hs cs
  | .streamPull s hs src => .streamPull s hs src
  | .ws prog => .ws (prog.mapMem g)

namespace StreamSource

/-- Interpret one `PullStep` inside `RouteM.Of S E Cmd C A L ByteArray`. -/
def evalPullRouteM {S E : Type} [DbState S] {Cmd : Type → Type v} {C A St : Type} {L : Type → Type}
    (onYield : ByteArray → St → RouteM.Of S E Cmd C A L ByteArray) (acc : ByteArray) :
    PullStep C A St → RouteM.Of S E Cmd C A L ByteArray
  | .done => .done acc
  | .yield chunk next => onYield chunk next
  | .call req deadline_ms k =>
    .call req deadline_ms fun reply => evalPullRouteM onYield acc (k reply)
  | .compute f k =>
    .offload (.compute f) fun b => evalPullRouteM onYield acc (k b)

def drainRouteMGo {S E : Type} [DbState S] {Cmd : Type → Type v} {C A St : Type} {L : Type → Type}
    (step : St → PullStep C A St) :
    Nat → St → ByteArray → RouteM.Of S E Cmd C A L ByteArray
  | 0, _, acc => .done acc
  | fuel + 1, st, acc =>
    evalPullRouteM (fun chunk next => drainRouteMGo step fuel next (acc ++ chunk)) acc (step st)

/-- Drain `src` up to `streamChunks_max` chunks inside `RouteM.Of`, executing stream `.call`
and `.compute` steps through the handler's interpreter (`Loopback` and `Check.Service`). -/
def drainRouteM {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type}
    (src : StreamSource C A) (streamChunks_max : Nat := 100000) :
    RouteM.Of S E Cmd C A L ByteArray :=
  drainRouteMGo src.step streamChunks_max src.init .empty

end StreamSource

/-- What a terminal `RouteResult` answers as a `RouteM.Of`: a stream drained whole up to
`streamChunks_max` chunks, executing stream `.call` and `.compute` steps inside the handler. -/
def RouteResult.answer {S E : Type} [DbState S] {Cmd : Type → Type v}
    {C A : Type} {L : Type → Type} (streamChunks_max : Nat) :
    RouteResult S E Cmd C A L → RouteM.Of S E Cmd C A L Response
  | .response resp => .done resp
  | .stream status headers chunks => .done { status, headers, body := chunks.foldl (· ++ ·) .empty }
  | .streamPull status headers src =>
    (src.drainRouteM streamChunks_max).map fun body => { status, headers, body }
  | .ws _ => .done { status := 101 }

namespace RouteM

variable {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}

/-- Apply response post-processing `f` to every terminal `RouteResult` the program produces. -/
def mapResponse (f : Cache.Part → Response → Response) (p : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)) :
    RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L) :=
  p.map (·.mapResponse f)

abbrev Of.mapResponse (f : Cache.Part → Response → Response) (p : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)) :
    RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L) :=
  RouteM.mapResponse f p

def runQuery {β : Type} (q : QueryM S E β) : RouteM.Of S E Cmd C A L (Db.Outcome E β) :=
  .query q .done

def runCmd {R : Type} (c : Cmd R) : RouteM.Of S E Cmd C A L (Db.Outcome E R) :=
  .txn c .done

/-- Make a single-attempt modelled outside call `request` with explicit `deadline_ms`. In a
handler, `HandlerM.call` is this step. -/
def runCall (request : C) (deadline_ms : Nat) : RouteM.Of S E Cmd C A L (Rpc.Reply A) :=
  .call request deadline_ms .done

/-- Draw `n` cryptographic random bytes (`{ b : ByteArray // b.size = n }`). In a handler,
`HandlerM.randomBytes` is this step. -/
def randomBytes (n : Nat) : RouteM.Of S E Cmd C A L { b : ByteArray // b.size = n } :=
  .offload (.randomBytes n) .done

/-- Evaluate a pure CPU-bound computation `f ()` off the core on the bounded offload pool. In a
handler, `HandlerM.compute` is this step. -/
def compute {β : Type} (f : Unit → β) : RouteM.Of S E Cmd C A L β :=
  .offload (.compute f) .done

/-- Take `op` on the process memory of the instance serving the request (`Mem`): at once,
alone, and never refused. In a handler, `HandlerM.mem` is this step. -/
def mem {β : Type} (op : L β) : RouteM.Of S E Cmd C A L β :=
  .offload (.mem op) .done

end RouteM

/-! ## Handlers whose store faults the endpoint answers -/

/-- A handler's program: a `RouteM.Of` that may end in a `StoreFault`, which the endpoint answers.
Its helpers hand back values, so a handler is `let rows ← HandlerM.total q; return page rows`,
and `HandlerM.randomBytes`, `compute`, `mem` and `call` are the `RouteM` steps of those names in a
handler. Any other `RouteM` step lifts into it with no fault (`monadLift`): `RouteM.runQuery` or
`runCmd` where a route answers a store fault itself. `return` in its `do` block ends the handler early with a response. It is `ExceptT StoreFault`
over `RouteM.Of`, written out because a handler may end in a `RouteResult`, which is of a higher
universe than `StoreFault`. -/
def HandlerM.Of (S : Type) [DbState S] (E : Type) (Cmd : Type → Type v)
    (C A : Type) (L : Type → Type) (α : Type w) :=
  RouteM.Of S E Cmd C A L (Except StoreFault α)

/-- A handler's program in an application with no outside calls. -/
abbrev HandlerM (S : Type) [DbState S] (E : Type) (Cmd : Type → Type v) (α : Type w) :=
  HandlerM.Of S E Cmd Empty Empty Mem.None α

/-- A read handler's program: it cannot write, by type. -/
abbrev ReadHandlerM.Of (S : Type) [DbState S] (E : Type) (C A : Type) (L : Type → Type)
    (α : Type w) :=
  HandlerM.Of S E Db.NoCmd C A L α

/-- A read handler's program in an application with no outside calls. -/
abbrev ReadHandlerM (S : Type) [DbState S] (E : Type) (α : Type w) :=
  ReadHandlerM.Of S E Empty Empty Mem.None α

namespace HandlerM

variable {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}

/-- The program of a handler: each step, and the value or the fault it ends in. -/
def run {α : Type w} (m : HandlerM.Of S E Cmd C A L α) : RouteM.Of S E Cmd C A L (Except StoreFault α) := m

/-- The handler of a program that ends in a value or a fault. -/
def mk {α : Type w} (p : RouteM.Of S E Cmd C A L (Except StoreFault α)) : HandlerM.Of S E Cmd C A L α := p

/-- Go on from the result of `p` with `k`, given the effects of the steps `p` took on the way to
it, from `e`: a command that committed or may have (`Effects.ofOutcome`), or an outside call. -/
def bindFrom.{w₁, w₂} {α : Type w₁} {β : Type w₂} (e : Effects) :
    RouteM.Of S E Cmd C A L α → (Effects → α → RouteM.Of S E Cmd C A L β) → RouteM.Of S E Cmd C A L β
  | .done a, k => k e a
  | .query q k', k => .query q fun o => bindFrom e (k' o) k
  | .txn c k', k => .txn c fun o => bindFrom (e.join (Effects.ofOutcome o)) (k' o) k
  | .watch q k', k => .watch q fun o => bindFrom e (k' o) k
  | .call request deadline_ms k', k =>
    .call request deadline_ms fun reply => bindFrom (e.join .taken) (k' reply) k
  | .offload op k', k => .offload op fun b => bindFrom e (k' b) k

/-- Go on from `m`'s value with `f`, or end in `m`'s fault, as the step that failed said it. The
endpoint answers a fault as of the request (`answer`): after an effect, `unknown`. It is the bind
of a handler's `do` block, which keeps one universe; written out, it goes from a value to a
`RouteResult` (a stream or a socket), which is of a higher universe:
`HandlerM.andThen (HandlerM.total q) fun rows => HandlerM.streamResponse 200 hs (rows.map encode)`. -/
def andThen.{w'} {α : Type w} {β : Type w'} (m : HandlerM.Of S E Cmd C A L α)
    (f : α → HandlerM.Of S E Cmd C A L β) : HandlerM.Of S E Cmd C A L β :=
  mk ((run m).bind fun
    | .ok a => run (f a)
    | .error fault => .done (.error fault))

instance : Monad (HandlerM.Of S E Cmd C A L) where
  pure a := mk (.done (.ok a))
  bind := andThen

/-- A `RouteM` step in a handler: it has no fault. -/
instance : MonadLift (RouteM.Of S E Cmd C A L) (HandlerM.Of S E Cmd C A L) where
  monadLift p := mk (p.map .ok)

/-- Draw `n` cryptographic random bytes. -/
def randomBytes (n : Nat) : HandlerM.Of S E Cmd C A L { b : ByteArray // b.size = n } :=
  mk ((RouteM.randomBytes n).map .ok)

/-- Compute `f ()` off the core's loop. -/
def compute {β : Type} (f : Unit → β) : HandlerM.Of S E Cmd C A L β :=
  mk ((RouteM.compute f).map .ok)

/-- Take `op` on the process memory of the instance serving the request (`Mem`). -/
def mem {β : Type} (op : L β) : HandlerM.Of S E Cmd C A L β :=
  mk ((RouteM.mem op).map .ok)

/-- `m` in an application whose memory's operations are `L'`: each memory operation mapped by
`g`. `HandlerM.mapMem (fun op => nomatch op)` lifts a handler that keeps no memory into any
application. -/
def mapMem {L' : Type → Type} {α : Type w} (g : ∀ {β : Type}, L β → L' β)
    (m : HandlerM.Of S E Cmd C A L α) : HandlerM.Of S E Cmd C A L' α :=
  RouteM.mapMem g (run m)

@[simp] theorem run_mapMem {L' : Type → Type} {α : Type w} (g : ∀ {β : Type}, L β → L' β)
    (m : HandlerM.Of S E Cmd C A L α) : run (mapMem g m) = RouteM.mapMem g (run m) := rfl

/-- Make a modelled outside call. -/
def call (request : C) (deadline_ms : Nat) : HandlerM.Of S E Cmd C A L (Rpc.Reply A) :=
  mk ((RouteM.runCall request deadline_ms).map .ok)

/-- Answer with a body sent in `chunks` (`RouteResult.stream`). -/
def streamResponse (status : Nat) (headers : List (String × String)) (chunks : List ByteArray) :
    HandlerM.Of S E Cmd C A L (RouteResult S E Cmd C A L) :=
  mk (.done (.ok (.stream status headers chunks)))

/-- Answer with a body pulled from `source` as the client reads it (`RouteResult.streamPull`). -/
def streamPullResponse (status : Nat) (headers : List (String × String)) (source : StreamSource C A) :
    HandlerM.Of S E Cmd C A L (RouteResult S E Cmd C A L) :=
  mk (.done (.ok (.streamPull status headers source)))

/-- End the handler in a fault, for the endpoint to answer. -/
def fail {α : Type w} (fault : StoreFault) : HandlerM.Of S E Cmd C A L α := mk (.done (.error fault))

/-- The outcome of a store call as a handler has it: the value or the application's abort, or
the fault the endpoint answers. -/
def ofOutcome {β : Type} : Db.Outcome E β → Except StoreFault (Except E β)
  | .ok a => .ok (.ok a)
  | .aborted e => .ok (.error e)
  | .failed _ => .error .failed
  | .unknown _ => .error .unknown

/-- Run a query: its rows, or the application's abort. -/
def query {β : Type} (q : QueryM S E β) : HandlerM.Of S E Cmd C A L (Except E β) :=
  mk (.query q fun o => .done (ofOutcome o))

/-- Run a query that cannot abort: its rows, with no abort to match. It is read at the
application's error type, whatever that is. Use it instead of `HandlerM.query` on a query mapped to
the application's error type, with an arm for an abort that cannot happen. -/
def total {β : Type} (q : QueryM S Empty β) : HandlerM.Of S E Cmd C A L β :=
  mk (.query q fun
    | .ok a => .done (.ok a)
    -- No run of `q`, lifted to `E` (`DbM.liftM_mapError`), aborts: `q` has no abort to map. Failing closed here
    -- keeps the match total without an arm a handler could reach.
    | .aborted _ => .done (.error .failed)
    | .failed _ => .done (.error .failed)
    | .unknown _ => .done (.error .unknown))

/-- Run a command: its result, or the application's abort. -/
def cmd {R : Type} (c : Cmd R) : HandlerM.Of S E Cmd C A L (Except E R) :=
  mk (.txn c fun o => .done (ofOutcome o))

/-- Run a live query for the page `request` asks for, and go on with its rows and the page's
handle (`LiveToken`: the route the page is fetched again at, which is `request.target`, and the
token to watch it by), or the application's abort, which has no handle. The answer carries the token's headers
(`LiveToken.applyHeaders`). It is a read handler's step (`ReadHandlerM`, with no commands): a read
serves `GET` and `HEAD` only (`Endpoint.read`), so there the route is one the client can fetch
again. A write handler of an application with commands cannot call it. One of an application with
none has the same type and can, and must not: the target of a `POST` is no page to fetch again. -/
def live {β : Type} (request : Request) (q : QueryM S E β)
    (k : Except E (β × LiveToken) → HandlerM.Of S E Db.NoCmd C A L Response) :
    HandlerM.Of S E Db.NoCmd C A L Response :=
  mk (.watch q fun
    | .ok (a, v, spans) =>
      .offload (.liveToken request.target v spans) fun tok =>
        (run (k (.ok (a, tok)))).map (Except.map tok.applyHeaders)
    | .aborted e => run (k (.error e))
    | .failed _ => .done (.error .failed)
    | .unknown _ => .done (.error .unknown))

/-- Run a live query that cannot abort and go on with its rows and the page's handle, with no
abort to match. It is `live` on the query read at the application's error type. Use it instead of
`HandlerM.live` with an arm for an abort that cannot happen. -/
def liveTotal {β : Type} (request : Request) (q : QueryM S Empty β)
    (k : β → LiveToken → HandlerM.Of S E Db.NoCmd C A L Response) :
    HandlerM.Of S E Db.NoCmd C A L Response :=
  live request q fun
    | .ok (a, tok) => k a tok
    -- No run of `q`, lifted to `E`, aborts (`DbM.runQuery_mapError`). Failing closed here
    -- keeps the match total without an arm a handler could reach.
    | .error _ => fail .failed

/-- What the endpoint answers for a value or a fault at the end of a handler's steps, whose
effects are `e`: a fault as of the request (`StoreFault.after`). -/
def answered {R : Type r} [RouteEnd S E Cmd C A L R] (formatError : Request → Nat → String → Response)
    (request : Request) (e : Effects) : Except StoreFault R → RouteResult S E Cmd C A L
  | .ok r => RouteEnd.toResult r
  | .error fault => .response ((fault.after e).response formatError request)

/-- The program an endpoint runs for the rest of a handler after steps whose effects are `e`: the
handler's, each fault answered by `formatError` as of the request, from the effects of the steps
on its own path and before it (`bindFrom`): once a command committed or may have, or an outside
call was made, `504`, whatever the fault the step said. -/
def answerAfter.{v'} {Cmd' : Type → Type v'} {R : Type r} [RouteEnd S E Cmd C A L R]
    (e : Effects) (formatError : Request → Nat → String → Response)
    (request : Request) (m : HandlerM.Of S E Cmd' C A L R) :
    RouteM.Of S E Cmd' C A L (RouteResult S E Cmd C A L) :=
  bindFrom e (run m) fun e' r => .done (answered formatError request e' r)

/-- The program an endpoint runs for a handler: the handler's, with a fault answered by
`formatError`. A read handler's program (`Cmd' = Db.NoCmd`) ends in a result of the router's
commands all the same. -/
def answer.{v'} {Cmd' : Type → Type v'} {R : Type r} [RouteEnd S E Cmd C A L R]
    (formatError : Request → Nat → String → Response)
    (request : Request) (m : HandlerM.Of S E Cmd' C A L R) :
    RouteM.Of S E Cmd' C A L (RouteResult S E Cmd C A L) :=
  answerAfter .clean formatError request m

/-! ### Going on after the effects of steps (`bindFrom`) -/

@[simp] theorem bindFrom_done.{w₁, w₂} {α : Type w₁} {β : Type w₂} (e : Effects) (a : α)
    (k : Effects → α → RouteM.Of S E Cmd C A L β) : bindFrom e (.done a) k = k e a := rfl

/-- Going on from a program bound to a continuation is going on from the program, then from the
continuation with the effects so far. -/
theorem bindFrom_bind.{w₁, w₂, w₃} {α : Type w₁} {β : Type w₂} {γ : Type w₃} (e : Effects)
    (x : RouteM.Of S E Cmd C A L α) (k : α → RouteM.Of S E Cmd C A L β)
    (h : Effects → β → RouteM.Of S E Cmd C A L γ) :
    bindFrom e (x.bind k) h = bindFrom e x fun e' r => bindFrom e' (k r) h := by
  induction x generalizing e with
  | done => rfl
  | query _ _ ih | txn _ _ ih | watch _ _ ih | call _ _ _ ih | offload _ _ ih =>
    simp only [bindFrom, Db.Workflow.Of.bind]; congr; funext o; exact ih o _

theorem bindFrom_map.{w₁, w₂, w₃} {α : Type w₁} {α' : Type w₂} {β : Type w₃} (e : Effects)
    (φ : α → α') (x : RouteM.Of S E Cmd C A L α) (k : Effects → α' → RouteM.Of S E Cmd C A L β) :
    bindFrom e (x.map φ) k = bindFrom e x fun e' r => k e' (φ r) := by
  induction x generalizing e with
  | done => rfl
  | query _ _ ih | txn _ _ ih | watch _ _ ih | call _ _ _ ih | offload _ _ ih =>
    simp only [bindFrom, Db.Workflow.Of.map]; congr; funext o; exact ih o _

theorem map_bindFrom.{w₁, w₂, w₃} {α : Type w₁} {β : Type w₂} {β' : Type w₃} (e : Effects)
    (ψ : β → β') (x : RouteM.Of S E Cmd C A L α) (k : Effects → α → RouteM.Of S E Cmd C A L β) :
    (bindFrom e x k).map ψ = bindFrom e x fun e' r => (k e' r).map ψ := by
  induction x generalizing e with
  | done => rfl
  | query _ _ ih | txn _ _ ih | watch _ _ ih | call _ _ _ ih | offload _ _ ih =>
    simp only [bindFrom, Db.Workflow.Of.map]; congr; funext o; exact ih o _

/-! ### What a handler's program is, for `simp` -/

@[simp] theorem _root_.Lanes.Http.RouteEnd.toResult_response (r : Response) :
    (RouteEnd.toResult r : RouteResult S E Cmd C A L) = .response r := rfl


@[simp] theorem run_mk {α : Type w} (p : RouteM.Of S E Cmd C A L (Except StoreFault α)) :
    run (mk p) = p := rfl

@[simp] theorem run_pure {α : Type w} (a : α) :
    run (pure a : HandlerM.Of S E Cmd C A L α) = .done (.ok a) := rfl

@[simp] theorem run_andThen.{w'} {α : Type w} {β : Type w'} (m : HandlerM.Of S E Cmd C A L α)
    (f : α → HandlerM.Of S E Cmd C A L β) :
    run (andThen m f) = (run m).bind fun
      | .ok a => run (f a)
      | .error fault => .done (.error fault) := rfl

@[simp] theorem run_bind {α β : Type w} (m : HandlerM.Of S E Cmd C A L α)
    (f : α → HandlerM.Of S E Cmd C A L β) :
    run (m >>= f) = (run m).bind fun
      | .ok a => run (f a)
      | .error fault => .done (.error fault) := rfl

@[simp] theorem run_monadLift {α : Type w} (p : RouteM.Of S E Cmd C A L α) :
    run (monadLift p : HandlerM.Of S E Cmd C A L α) = p.map .ok := rfl

@[simp] theorem run_randomBytes (n : Nat) :
    run (randomBytes n : HandlerM.Of S E Cmd C A L _) = .offload (.randomBytes n) fun b => .done (.ok b) :=
  rfl

@[simp] theorem run_compute {β : Type} (f : Unit → β) :
    run (compute f : HandlerM.Of S E Cmd C A L β) = .offload (.compute f) fun b => .done (.ok b) := rfl

@[simp] theorem run_mem {β : Type} (op : L β) :
    run (mem op : HandlerM.Of S E Cmd C A L β) = .offload (.mem op) fun b => .done (.ok b) := rfl

@[simp] theorem run_call (request : C) (deadline_ms : Nat) :
    run (call request deadline_ms : HandlerM.Of S E Cmd C A L _) =
      .call request deadline_ms fun r => .done (.ok r) := rfl

@[simp] theorem run_streamResponse (status : Nat) (headers : List (String × String))
    (chunks : List ByteArray) :
    run (streamResponse status headers chunks : HandlerM.Of S E Cmd C A L _) =
      .done (.ok (.stream status headers chunks)) := rfl

@[simp] theorem run_streamPullResponse (status : Nat) (headers : List (String × String))
    (source : StreamSource C A) :
    run (streamPullResponse status headers source : HandlerM.Of S E Cmd C A L _) =
      .done (.ok (.streamPull status headers source)) := rfl

@[simp] theorem run_fail {α : Type w} (fault : StoreFault) :
    run (fail fault : HandlerM.Of S E Cmd C A L α) = .done (.error fault) := rfl

@[simp] theorem run_query {β : Type} (q : QueryM S E β) :
    run (query q : HandlerM.Of S E Cmd C A L _) = .query q fun o => .done (ofOutcome o) := rfl

@[simp] theorem run_cmd_eq {R : Type} (c : Cmd R) :
    run (cmd c : HandlerM.Of S E Cmd C A L _) = .txn c fun o => .done (ofOutcome o) := rfl

@[simp] theorem run_total {β : Type} (q : QueryM S Empty β) :
    run (total q : HandlerM.Of S E Cmd C A L β) = .query (q.mapError nofun) fun
      | .ok a => .done (.ok a)
      | .aborted _ => .done (.error .failed)
      | .failed _ => .done (.error .failed)
      | .unknown _ => .done (.error .unknown) := rfl

@[simp] theorem run_live {β : Type} (request : Request) (q : QueryM S E β)
    (k : Except E (β × LiveToken) → HandlerM.Of S E Db.NoCmd C A L Response) :
    run (live request q k) = .watch q fun
      | .ok (a, v, spans) =>
        .offload (.liveToken request.target v spans) fun tok =>
          (run (k (.ok (a, tok)))).map (Except.map tok.applyHeaders)
      | .aborted e => run (k (.error e))
      | .failed _ => .done (.error .failed)
      | .unknown _ => .done (.error .unknown) := rfl

@[simp] theorem run_liveTotal {β : Type} (request : Request) (q : QueryM S Empty β)
    (k : β → LiveToken → HandlerM.Of S E Db.NoCmd C A L Response) :
    run (liveTotal request q k) = .watch (q.mapError nofun) fun
      | .ok (a, v, spans) =>
        .offload (.liveToken request.target v spans) fun tok =>
          (run (k a tok)).map (Except.map tok.applyHeaders)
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
its fault the sub-router formatter's answer as of the request: `503` on `.failed` when no step on
its path took an effect, else `504`. -/
theorem answer_eq.{v'} {Cmd' : Type → Type v'} {R : Type r} [RouteEnd S E Cmd C A L R]
    (formatError : Request → Nat → String → Response) (request : Request)
    (m : HandlerM.Of S E Cmd' C A L R) :
    answer (Cmd := Cmd) formatError request m =
      bindFrom .clean (run m) fun e r => .done (answered formatError request e r) := rfl

/-- An endpoint answers a handler as the rest of one after no effect. -/
@[simp] theorem answer_eq_answerAfter.{v'} {Cmd' : Type → Type v'} {R : Type r}
    [RouteEnd S E Cmd C A L R]
    (formatError : Request → Nat → String → Response) (request : Request)
    (m : HandlerM.Of S E Cmd' C A L R) :
    answer (Cmd := Cmd) formatError request m = answerAfter .clean formatError request m := rfl

@[simp] theorem answered_ok {R : Type r} [RouteEnd S E Cmd C A L R]
    (formatError : Request → Nat → String → Response) (request : Request) (e : Effects) (r : R) :
    answered (S := S) (E := E) (Cmd := Cmd) (C := C) (A := A) (L := L) formatError request e (.ok r) =
      RouteEnd.toResult r := rfl

@[simp] theorem answered_error {R : Type r} [RouteEnd S E Cmd C A L R]
    (formatError : Request → Nat → String → Response) (request : Request) (e : Effects)
    (fault : StoreFault) :
    answered (S := S) (E := E) (Cmd := Cmd) (C := C) (A := A) (L := L) (R := R) formatError request e
      (.error fault) =
      .response (formatError request (fault.after e).status (fault.after e).message) := rfl

@[simp] theorem answerAfter_pure.{v'} {Cmd' : Type → Type v'} {R : Type r}
    [RouteEnd S E Cmd C A L R] (e : Effects)
    (formatError : Request → Nat → String → Response) (request : Request) (r : R) :
    answerAfter (Cmd := Cmd) e formatError request (pure r : HandlerM.Of S E Cmd' C A L R) =
      .done (RouteEnd.toResult r) := rfl

/-- A fault is answered as of the request: after an effect, `504`. -/
@[simp] theorem answerAfter_fail.{v'} {Cmd' : Type → Type v'} {R : Type r}
    [RouteEnd S E Cmd C A L R] (e : Effects)
    (formatError : Request → Nat → String → Response) (request : Request) (fault : StoreFault) :
    answerAfter (Cmd := Cmd) e formatError request (fail fault : HandlerM.Of S E Cmd' C A L R) =
      .done (.response (formatError request (fault.after e).status (fault.after e).message)) :=
  rfl

/-- **A fault after a commit is never answered as safe to repeat**, however the handler is
written: a program that commits and then ends in any fault is answered `504`. -/
theorem answerAfter_txn_ok_fault {β : Type} {R : Type r} [RouteEnd S E Cmd C A L R] (e : Effects)
    (formatError : Request → Nat → String → Response) (request : Request) (c : Cmd β)
    (k : Db.Outcome E β → HandlerM.Of S E Cmd C A L R) (a : β) (fault : StoreFault)
    (hk : run (k (.ok a)) = .done (.error fault)) :
    ∃ k', answerAfter (Cmd := Cmd) e formatError request (mk (.txn c fun o => run (k o))) =
      .txn c k' ∧ k' (.ok a) = .done (.response (formatError request 504 StoreFault.unknown.message)) :=
  ⟨_, rfl, by simp [hk, Effects.ofOutcome, StoreFault.status]⟩

/-! The program an endpoint runs for a handler, one step at a time: each `answerAfter_andThen_*`
rule takes the first step of a handler, whatever its result's universe (a `Response`, or a
`RouteResult` stream or socket), and goes on with the rest after the effects so far: once a
command committed or may have, or an outside call was made, a later fault is answered `504`. A
`do` block's bind is `andThen` (`bind_eq_andThen`), and `answer` is `answerAfter .clean`
(`answer_eq_answerAfter`), so the same rules take a handler's steps. -/

/-- A handler's bind is `andThen`, stated so that `simp` takes a `do` block's steps with the
`andThen` rules. -/
@[simp] theorem bind_eq_andThen {α β : Type w} (m : HandlerM.Of S E Cmd C A L α)
    (f : α → HandlerM.Of S E Cmd C A L β) : m >>= f = andThen m f := rfl

/-- The answer to a handler that binds `m` goes on after `m`'s steps with the rest, from the
effects so far. -/
theorem answerAfter_andThen.{v'} {Cmd' : Type → Type v'} {α : Type} {R : Type r}
    [RouteEnd S E Cmd C A L R] (e : Effects)
    (formatError : Request → Nat → String → Response) (request : Request)
    (m : HandlerM.Of S E Cmd' C A L α) (f : α → HandlerM.Of S E Cmd' C A L R) :
    answerAfter (Cmd := Cmd) e formatError request (andThen m f) = bindFrom e (run m) fun e' => fun
      | .ok a => answerAfter e' formatError request (f a)
      | .error fault => .done (answered formatError request e' (.error fault)) := by
  simp only [answerAfter, run_andThen, bindFrom_bind]
  congr 1; funext e' r; cases r <;> rfl

/-- A handler that binds a query is answered by the endpoint on its fault: the rest of the
handler does not run, and the answer is the formatter's. A query takes no effect. -/
@[simp] theorem answerAfter_andThen_query.{v'} {Cmd' : Type → Type v'} {β : Type} {R : Type r}
    [RouteEnd S E Cmd C A L R] (e : Effects)
    (formatError : Request → Nat → String → Response) (request : Request) (q : QueryM S E β)
    (f : Except E β → HandlerM.Of S E Cmd' C A L R) :
    answerAfter (Cmd := Cmd) e formatError request (andThen (query q) f) = .query q fun
      | .ok a => answerAfter e formatError request (f (.ok a))
      | .aborted er => answerAfter e formatError request (f (.error er))
      | .failed _ => .done (.response (formatError request
          (StoreFault.failed.after e).status (StoreFault.failed.after e).message))
      | .unknown _ => .done (.response (formatError request 504 StoreFault.unknown.message)) := by
  rw [answerAfter_andThen]
  simp only [run_query, bindFrom]
  congr 1; funext o; cases o <;> try rfl
  cases e <;> rfl

/-- As `answerAfter_andThen_query`, for a command: on a fault nothing after it runs, and a
`.unknown` commit is answered `504`, never as a success or an abort. A commit is an effect: a
fault of the rest of the handler is answered `504`, never as safe to repeat. -/
@[simp] theorem answerAfter_andThen_cmd {β : Type} {R : Type r} [RouteEnd S E Cmd C A L R]
    (e : Effects)
    (formatError : Request → Nat → String → Response) (request : Request) (c : Cmd β)
    (f : Except E β → HandlerM.Of S E Cmd C A L R) :
    answerAfter (Cmd := Cmd) e formatError request (andThen (cmd c) f) = .txn c fun
      | .ok a => answerAfter .taken formatError request (f (.ok a))
      | .aborted er => answerAfter e formatError request (f (.error er))
      | .failed _ => .done (.response (formatError request
          (StoreFault.failed.after e).status (StoreFault.failed.after e).message))
      | .unknown _ => .done (.response (formatError request 504 StoreFault.unknown.message)) := by
  rw [answerAfter_andThen]
  simp only [run_cmd_eq, bindFrom]
  congr 1; funext o
  cases o with
  | ok a => simp [Effects.ofOutcome]
  | aborted er => simp [Effects.ofOutcome]
  | failed => simp only [Effects.ofOutcome, Effects.join_clean]; rfl
  | unknown => simp only [Effects.ofOutcome, Effects.join_taken]; rfl

/-- A query that cannot abort hands its rows on, and the endpoint answers its fault. -/
@[simp] theorem answerAfter_andThen_total.{v'} {Cmd' : Type → Type v'} {β : Type} {R : Type r}
    [RouteEnd S E Cmd C A L R] (e : Effects)
    (formatError : Request → Nat → String → Response) (request : Request) (q : QueryM S Empty β)
    (f : β → HandlerM.Of S E Cmd' C A L R) :
    answerAfter (Cmd := Cmd) e formatError request (andThen (total q) f) =
      .query (q.mapError nofun) fun
      | .ok a => answerAfter e formatError request (f a)
      | .aborted _ => .done (.response (formatError request
          (StoreFault.failed.after e).status (StoreFault.failed.after e).message))
      | .failed _ => .done (.response (formatError request
          (StoreFault.failed.after e).status (StoreFault.failed.after e).message))
      | .unknown _ => .done (.response (formatError request 504 StoreFault.unknown.message)) := by
  rw [answerAfter_andThen]
  simp only [run_total, bindFrom]
  congr 1; funext o; cases o <;> try rfl
  cases e <;> rfl

/-- Random bytes have no fault and take no effect: the handler goes on with them. -/
@[simp] theorem answerAfter_andThen_randomBytes.{v'} {Cmd' : Type → Type v'} {R : Type r}
    [RouteEnd S E Cmd C A L R] (e : Effects)
    (formatError : Request → Nat → String → Response) (request : Request) (n : Nat)
    (f : { b : ByteArray // b.size = n } → HandlerM.Of S E Cmd' C A L R) :
    answerAfter (Cmd := Cmd) e formatError request (andThen (randomBytes n) f) =
      .offload (.randomBytes n) fun b => answerAfter e formatError request (f b) := by
  rw [answerAfter_andThen]; rfl

/-- A computation off the core has no fault and takes no effect: the handler goes on with its
value. -/
@[simp] theorem answerAfter_andThen_compute.{v'} {Cmd' : Type → Type v'} {β : Type} {R : Type r}
    [RouteEnd S E Cmd C A L R] (e : Effects)
    (formatError : Request → Nat → String → Response) (request : Request) (g : Unit → β)
    (f : β → HandlerM.Of S E Cmd' C A L R) :
    answerAfter (Cmd := Cmd) e formatError request (andThen (compute g) f) =
      .offload (.compute g) fun b => answerAfter e formatError request (f b) := by
  rw [answerAfter_andThen]; rfl

/-- A step of the process memory has no fault and takes no effect on the store: the handler goes
on with what the step answers. -/
@[simp] theorem answerAfter_andThen_mem.{v'} {Cmd' : Type → Type v'} {β : Type} {R : Type r}
    [RouteEnd S E Cmd C A L R] (e : Effects)
    (formatError : Request → Nat → String → Response) (request : Request) (op : L β)
    (f : β → HandlerM.Of S E Cmd' C A L R) :
    answerAfter (Cmd := Cmd) e formatError request (andThen (mem op) f) =
      .offload (.mem op) fun b => answerAfter e formatError request (f b) := by
  rw [answerAfter_andThen]; rfl

/-- An outside call has no store fault: the handler goes on with its reply, an unknown one
included. The call is an effect: a fault of the rest of the handler is answered `504`. -/
@[simp] theorem answerAfter_andThen_call.{v'} {Cmd' : Type → Type v'} {R : Type r}
    [RouteEnd S E Cmd C A L R] (e : Effects)
    (formatError : Request → Nat → String → Response) (request : Request) (req : C)
    (deadline_ms : Nat) (f : Rpc.Reply A → HandlerM.Of S E Cmd' C A L R) :
    answerAfter (Cmd := Cmd) e formatError request (andThen (call req deadline_ms) f) =
      .call req deadline_ms fun reply => answerAfter .taken formatError request (f reply) := by
  rw [answerAfter_andThen]
  simp only [run_call, bindFrom, Effects.join_taken]

/-- A live query's rows go on to the handler with their token, whose headers the answer carries;
a fault is the formatter's answer, without them. -/
@[simp] theorem answerAfter_live {β : Type} (e : Effects)
    (formatError : Request → Nat → String → Response) (request page : Request) (q : QueryM S E β)
    (k : Except E (β × LiveToken) → HandlerM.Of S E Db.NoCmd C A L Response) :
    answerAfter (Cmd := Cmd) e formatError request (live page q k) = .watch q fun
      | .ok (a, v, spans) =>
        .offload (.liveToken page.target v spans) fun tok =>
          bindFrom e (run (k (.ok (a, tok)))) fun e' => fun
            | .ok r => .done (.response (tok.applyHeaders r))
            | .error fault => .done (.response (formatError request
                (fault.after e').status (fault.after e').message))
      | .aborted er => answerAfter e formatError request (k (.error er))
      | .failed _ => .done (.response (formatError request
          (StoreFault.failed.after e).status (StoreFault.failed.after e).message))
      | .unknown _ => .done (.response (formatError request 504 StoreFault.unknown.message)) := by
  simp only [answerAfter, run_live, bindFrom]
  congr 1; funext o
  rcases o with ⟨a, v, spans⟩ | er | _ | _
  · simp only [bindFrom]
    congr 1; funext tok
    rw [bindFrom_map]
    congr 1; funext e' r; cases r <;> rfl
  · rfl
  · rfl
  · cases e <;> rfl

/-- A live query that cannot abort hands its rows on with the page's handle, whose token's headers
the answer carries; a fault is the formatter's answer, without them. -/
@[simp] theorem answerAfter_liveTotal {β : Type} (e : Effects)
    (formatError : Request → Nat → String → Response) (request page : Request)
    (q : QueryM S Empty β) (k : β → LiveToken → HandlerM.Of S E Db.NoCmd C A L Response) :
    answerAfter (Cmd := Cmd) e formatError request (liveTotal page q k) =
      .watch (q.mapError nofun) fun
      | .ok (a, v, spans) =>
        .offload (.liveToken page.target v spans) fun tok =>
          bindFrom e (run (k a tok)) fun e' => fun
            | .ok r => .done (.response (tok.applyHeaders r))
            | .error fault => .done (.response (formatError request
                (fault.after e').status (fault.after e').message))
      | .aborted _ => .done (.response (formatError request
          (StoreFault.failed.after e).status (StoreFault.failed.after e).message))
      | .failed _ => .done (.response (formatError request
          (StoreFault.failed.after e).status (StoreFault.failed.after e).message))
      | .unknown _ => .done (.response (formatError request 504 StoreFault.unknown.message)) := by
  simp only [liveTotal, answerAfter_live]
  congr 1

instance : LawfulMonad (HandlerM.Of S E Cmd C A L) :=
  LawfulMonad.mk'
    (id_map := fun m => by
      change (run m).bind _ = run m
      conv => rhs; rw [← Db.Workflow.Of.bind_done (run m)]
      congr 1; funext r; cases r <;> rfl)
    (pure_bind := fun _ _ => rfl)
    (bind_assoc := fun m f g => by
      change ((run m).bind _).bind _ = (run m).bind _
      rw [Db.Workflow.Of.bind_assoc]
      congr 1; funext r; cases r <;> rfl)


section Steps
universe w₁ w₂
variable {α : Type w₁} {β : Type w₂} (e : Effects)

@[simp] theorem bindFrom_query {γ : Type} (q : QueryM S E γ) (k' : Db.Outcome E γ → RouteM.Of S E Cmd C A L α)
    (k : Effects → α → RouteM.Of S E Cmd C A L β) :
    bindFrom e (.query q k') k = .query q fun o => bindFrom e (k' o) k := rfl
@[simp] theorem bindFrom_txn {γ : Type} (c : Cmd γ) (k' : Db.Outcome E γ → RouteM.Of S E Cmd C A L α)
    (k : Effects → α → RouteM.Of S E Cmd C A L β) :
    bindFrom e (.txn c k') k = .txn c fun o => bindFrom (e.join (Effects.ofOutcome o)) (k' o) k := rfl
@[simp] theorem bindFrom_offload {γ : Type} (op : OffloadOp L γ) (k' : γ → RouteM.Of S E Cmd C A L α)
    (k : Effects → α → RouteM.Of S E Cmd C A L β) :
    bindFrom e (.offload op k') k = .offload op fun b => bindFrom e (k' b) k := rfl

end Steps

end HandlerM

end Lanes.Http

namespace Lanes

/-- A live region: `<Live of={live} id={counterId}>…</Live>` in a template, where `live` is the
handle `HandlerM.live` gave the page and `counterId` its `Html.Id`. It is the one way to mark an
element live.

- It renders the element `tag` (a `div` unless given) with `id` around the children, marked with
  the page's route and, when the query ran, its token and version, so `live.js` watches the page
  with no first fetch.
- When told the page may have changed, `live.js` fetches the page again and morphs the children
  of the element of this `id` in the page it gets into this one. The region and what refreshes it
  are the same route and the same query, since they are the same handler.
- It places the `<script>` that loads `live.js` after the element; a page with several regions
  loads it once.
- Other attributes are spliced, as on a tag: `{Hx.target (.id outId)}`. A spliced `id` or
  `data-lanes-*` attribute is dropped: the element has one id, and its marks are the handle's. -/
def Live (of : Http.LiveToken) (id : Html.Id) (tag : String := "div") (attrs : List Html.Attr := [])
    (children : List Html := []) : Html :=
  let marks : List Html.Attr :=
    [⟨"id", some id.name⟩, ⟨"data-lanes-live", some of.route⟩]
      ++ (of.token.map fun t => (⟨"data-lanes-token", some t⟩ : Html.Attr)).toList
      ++ (of.versionHeader.map fun v => (⟨"data-lanes-version", some v⟩ : Html.Attr)).toList
  .fragment [
    .element tag (marks ++ attrs.filter fun a =>
        a.name.toLower != "id" && !a.name.toLower.startsWith "data-lanes-") children,
    .element "script"
      [⟨"src", some ("/" ++ "/".intercalate Http.Live.scriptPath)⟩, ⟨"defer", some "defer"⟩] []]

end Lanes
