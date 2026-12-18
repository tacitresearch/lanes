/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router.Endpoint
public import Lanes.Web.Http.LiveWire

/-! What one core of a server decides for the requests its gate admits, their programs, live
subscriptions and the streams their answers open (`Serving.step`); `Lanes/Web/IO/Router/Serve.lean`
performs what it says. -/

@[expose] public section

namespace Lanes.Http.Serving

open Lanes.Db
open Lanes.Runtime (ReqId)

universe v

/-- A stream a core holds: one of `/_lanes/live`, whose pulls the live machine answers, or one a
route opened, whose source is stepped on the core unless its work is `away` off it. -/
inductive Stream where
  | live
  | pulled (away : Bool)
  deriving DecidableEq, Repr

/-- What stepping a route's stream on the core gave. -/
inductive Stepped where
  | part (chunk : ByteArray)
  | ended
  /-- Its work off the core gave no part: it failed, expired, or was refused. -/
  | lost
  /-- Its next step needs work off the core, which was sent. -/
  | away
  deriving DecidableEq, Repr, Inhabited

/-- Why the work of a request in IO gave no answer. -/
inductive Lost where
  | failed
  | expired
  /-- Refused by `ServerConfig.offload_max`, or by the server stopping. -/
  | refused
  deriving DecidableEq, Repr

/-- The answer to a request whose work in IO gave none. -/
def Lost.response : Lost → Response
  | .failed => .text "internal error\n" 500
  | .expired => timedOut
  | .refused => busy

/-- Which shared rate-limit table a `Serving.Effect.checkLimit` checks. -/
inductive LimitTarget where
  | top
  | mount (subRouter : String)
  deriving DecidableEq, Repr

/-- A request paused waiting for a cross-core sharded rate-limit check (`Effect.checkLimit`). -/
inductive PendingLimit where
  | top (request : Request) (policy : RateLimitPolicy)
  | mount (prepared : Request) (subCors : Option Cors.Config) (policy : RateLimitPolicy)

/-- What a core needs to decide. -/
structure Config (S : Type) [DbState S] (E : Type) (Cmd : Type → Type v)
    (C : Type := Empty) (A : Type := Empty) (L : Type → Type := Mem.None) where
  router : Router S E Cmd C A L
  /-- `/_lanes/live` is served. -/
  live : Bool
  /-- A subscription's work checks the session in IO, so it runs off the core. -/
  liveOffCore : Bool
  /-- The answer to a request for the live script, if it is one. -/
  script : Request → Option Response
  /-- The store answers live queries. -/
  watches : Bool

abbrev RouteM (S : Type) [DbState S] (E : Type) (Cmd : Type → Type v)
    (C : Type := Empty) (A : Type := Empty) (L : Type → Type := Mem.None) :=
  RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)

abbrev Ask (S : Type) [DbState S] (E : Type) (Cmd : Type → Type v)
    (C : Type := Empty) (A : Type := Empty) (L : Type → Type := Mem.None) :=
  Db.Workflow.Ask (QueryM S E) Cmd (OffloadOp L) E C A

/-- What a core holds between steps. -/
structure State where
  /-- Requests waiting for a cross-core rate-limit check to return `.limitChecked`. -/
  limiting : Std.HashMap ReqId PendingLimit := {}
  /-- The requests whose programs run, with the route name each is counted under. -/
  running : Std.HashMap ReqId (Request × String) := {}
  /-- The streams answers opened that are still written, by the id their request entered with. -/
  streams : Std.HashMap ReqId Stream := {}

inductive Input (S : Type) [DbState S] (E : Type) (Cmd : Type → Type v)
    (C : Type := Empty) (A : Type := Empty) (L : Type → Type := Mem.None) where
  /-- The gate admitted `request` under `id`. -/
  | request (id : ReqId) (request : Request)
  /-- The cross-core sharded rate-limit check for `id` answered `allowed`. -/
  | limitChecked (id : ReqId) (allowed : Bool)
  /-- An ask of the program of `id` was answered: `next` is what follows. -/
  | resumed (id : ReqId) (next : Serving.RouteM S E Cmd C A L)
  /-- The connection asks for part `index` of the stream of `id`. -/
  | pull (id : ReqId) (head : Request) (index : Nat) (after : Option String)
  /-- The live machine answered the subscription request of `id`. -/
  | subscribed (id : ReqId) (response : Response)
  /-- The work of the request `id` in IO gave no answer. -/
  | lost (id : ReqId) (why : Lost)
  /-- Stepping the stream of `id` on the core gave `got`. -/
  | stepped (id : ReqId) (got : Stepped)
  /-- The work of the stream of `id` came back from off the core. -/
  | worked (id : ReqId)
  /-- No connection writes the stream of `id` any more. -/
  | closed (id : ReqId)
  /-- The gate answered `id` itself, for taking too long. -/
  | cancel (id : ReqId)
  | stop

inductive Effect (S : Type) [DbState S] (E : Type) (Cmd : Type → Type v)
    (C : Type := Empty) (A : Type := Empty) (L : Type → Type := Mem.None) where
  /-- Answer `id` at the gate. -/
  | answer (id : ReqId) (response : Response)
  /-- Check the shared 64-shard rate-limit table `target` for `key` at `now_ms` with `cost` under
  `cfg` (`RateLimit.shardConfig`), and immediately feed back `limitChecked id allowed`. -/
  | checkLimit (id : ReqId) (target : LimitTarget) (cfg : RateLimit.Table.Config)
      (key : String) (now_ms cost : Nat)
  /-- Ask the store or the world `ask` for the program of `id`, off the core if `offCore`, and
  give back `resumed id (k answer)`. -/
  | ask {γ : Type} (id : ReqId) (ask : Ask S E Cmd C A L γ) (k : γ → Serving.RouteM S E Cmd C A L)
      (offCore : Bool)
  /-- The live machine answers the subscription `request` of `id`, off the core if `offCore`, and
  gives back `subscribed id response`. -/
  | subscribe (id : ReqId) (request : Request) (offCore : Bool)
  /-- The answer to the pull. -/
  | reply (part : Http.Stream.Part)
  /-- The live machine answers the pull. -/
  | livePull (id : ReqId) (head : Request) (index : Nat) (after : Option String)
  /-- Hold `source` as the stream of `id`. -/
  | hold (id : ReqId) (source : StreamSource C A)
  /-- Step the stream of `id` on the core, and give back `stepped id got`; work it needs off the
  core gives back `worked id` once done. -/
  | step (id : ReqId)
  /-- The connection of the stream of `id` pulls again now. -/
  | wake (id : ReqId)
  /-- What runs in IO for `id` is let go: its store call, its work off the core, its live
  stream. -/
  | release (id : ReqId)
  /-- Upgrade the HTTP connection of `id` to a stateless WebSocket session running `prog`. -/
  | wsUpgrade (id : ReqId) (prog : WsProgram S E Cmd C A L)

variable {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}

/-- Whether `ask` runs off the core: outside calls and CPU `compute` offload; live tokens and random
draws run on the core. -/
def offCore {γ : Type} : Ask S E Cmd C A L γ → Bool
  | .query _ | .txn _ | .watch _ => false
  | .call _ _ => true
  | .offload (.liveToken ..) | .offload (.randomBytes _) => false
  | .offload (.compute _) => true
  | .offload (.mem _) => false

/-- What a program that ended with `result` leaves: its answer, and the stream or WebSocket it opens. -/
def finish (s : State) (id : ReqId) : RouteResult S E Cmd C A L → State × List (Effect S E Cmd C A L)
  | .response response => ({ s with running := s.running.erase id }, [.answer id response])
  | .stream status headers chunks =>
    ({ s with running := s.running.erase id, streams := s.streams.insert id (.pulled false) },
      [.hold id (.ofList chunks), .answer id (Response.stream status headers)])
  | .streamPull status headers src =>
    ({ s with running := s.running.erase id, streams := s.streams.insert id (.pulled false) },
      [.hold id src, .answer id (Response.stream status headers)])
  | .ws prog =>
    ({ s with running := s.running.erase id }, [.wsUpgrade id prog])

/-- The program of `id` goes on: one `Workflow.Of.step` (fast-forwarding `.watch` asks when the store
does not watch queries). -/
def run (watches : Bool) (s : State) (id : ReqId) :
    Serving.RouteM S E Cmd C A L → State × List (Effect S E Cmd C A L)
  | .watch q k =>
    if watches then (s, [.ask id (.watch q) k false])
    else run watches s id (k (.failed (.refused "this store does not watch queries")))
  | p =>
    match p.step with
    | .inl result => finish s id result
    | .inr ⟨_, ask, k⟩ => (s, [.ask id ask k (offCore ask)])

/-- What happens after the top-level rate limit (if any) allows `request`: `/_lanes/live`
subscription, stream, preflight, or script, then `Router.prepareRequest`, route matching,
sub-router rate-limit check (`.checkLimit`), or running the matched route's program. -/
def afterTop (cfg : Config S E Cmd C A L) (s : State) (id : ReqId) (request : Request) :
    State × List (Effect S E Cmd C A L) :=
  if cfg.live && Live.isSubRequest request then
    ({ s with running := s.running.insert id (request, "/live") },
      [.subscribe id request cfg.liveOffCore])
  else if cfg.live && request.method == .get && request.path == Live.streamPath then
    ({ s with streams := s.streams.insert id .live },
      [.answer id (Cors.applyOpt cfg.router.cors request (Response.events []))])
  else match (if cfg.live && request.method == .options && request.path == Live.streamPath then
      cfg.router.cors.bind (·.preflight? request) else none) with
  | some response => (s, [.answer id response])
  | none =>
    match (if cfg.live then cfg.script request else none) with
    | some response => (s, [.answer id response])
    | none =>
      let request := Router.prepareRequest request
      let routed := cfg.router.route request
      match routed.endpoint with
      | some ep =>
        match ep.rateLimit with
        | some policy =>
          match policy.keyOf (request.resolveClient cfg.router.proxy) request with
          | some key =>
            ({ s with limiting := s.limiting.insert id (.mount request ep.cors policy) },
              [.checkLimit id (.mount ep.subRouter) (RateLimit.shardConfig policy.config)
                key request.arrived_ms policy.cost])
          | none =>
            run cfg.watches { s with running := s.running.insert id (request, ep.name) } id routed.program
        | none =>
          run cfg.watches { s with running := s.running.insert id (request, ep.name) } id routed.program
      | none =>
        run cfg.watches { s with running := s.running.insert id (request, "query") } id routed.program

/-- A request the gate admitted: checked against the top-level rate limit first (via `.checkLimit`),
then `afterTop`. -/
def enter (cfg : Config S E Cmd C A L) (s : State) (id : ReqId) (request : Request) :
    State × List (Effect S E Cmd C A L) :=
  match cfg.router.rateLimit with
  | some policy =>
    match policy.keyOf (request.resolveClient cfg.router.proxy) request with
    | some key =>
      ({ s with limiting := s.limiting.insert id (.top request policy) },
        [.checkLimit id .top (RateLimit.shardConfig policy.config)
          key request.arrived_ms policy.cost])
    | none => afterTop cfg s id request
  | none => afterTop cfg s id request

/-- What a core does about one thing that happened. -/
def step (cfg : Config S E Cmd C A L) (s : State) : Input S E Cmd C A L →
    State × List (Effect S E Cmd C A L)
  | .request id request => enter cfg s id request
  | .limitChecked id allowed =>
    match s.limiting[id]? with
    | none => (s, [])
    | some (.top request policy) =>
      let s := { s with limiting := s.limiting.erase id }
      if allowed then afterTop cfg s id request
      else (s, [.answer id (Cors.applyOpt cfg.router.cors request (policy.onLimited request))])
    | some (.mount prepared subCors policy) =>
      let s := { s with limiting := s.limiting.erase id }
      if allowed then
        let routed := cfg.router.route prepared
        let kind := (routed.endpoint.map (·.name)).getD "query"
        run cfg.watches { s with running := s.running.insert id (prepared, kind) } id routed.program
      else
        (s, [.answer id (Cors.applyOpt cfg.router.cors prepared
          (Cors.applyOpt subCors prepared (policy.onLimited prepared)))])
  | .resumed id next => if s.running.contains id then run cfg.watches s id next else (s, [])
  | .subscribed id response =>
    match s.running[id]? with
    | some (request, _) =>
      ({ s with running := s.running.erase id },
        [.answer id (Cors.applyOpt cfg.router.cors request response)])
    | none => (s, [])
  | .lost id why =>
    if s.running.contains id then ({ s with running := s.running.erase id }, [.answer id why.response])
    else (s, [])
  | .pull id head index after =>
    match s.streams[id]? with
    | some .live => (s, [.livePull id head index after])
    | some (.pulled false) => (s, [.step id])
    | some (.pulled true) => (s, [.reply .nothing])
    | none => (s, [.reply .cut])
  | .stepped id got =>
    match got with
    | .part chunk => (s, [.reply (.data chunk)])
    | .ended => ({ s with streams := s.streams.erase id }, [.release id, .reply .finish])
    | .lost => ({ s with streams := s.streams.erase id }, [.release id, .reply .cut])
    | .away =>
      if s.streams.contains id then
        ({ s with streams := s.streams.insert id (.pulled true) }, [.reply .nothing])
      else (s, [.reply .nothing])
  | .worked id =>
    match s.streams[id]? with
    | some (.pulled true) => ({ s with streams := s.streams.insert id (.pulled false) }, [.wake id])
    | some (.pulled false) | some .live | none => (s, [])
  | .closed id =>
    if s.streams.contains id then ({ s with streams := s.streams.erase id }, [.release id])
    else (s, [])
  | .cancel id =>
    let s := { s with limiting := s.limiting.erase id }
    if s.running.contains id then ({ s with running := s.running.erase id }, [.release id])
    else (s, [])
  | .stop =>
    ({ s with limiting := {}, running := {}, streams := {} },
      (s.running.keys ++ s.streams.keys).map .release)

end Lanes.Http.Serving
