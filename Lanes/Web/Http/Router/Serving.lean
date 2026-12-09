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

/-- What a core needs to decide. -/
structure Config (S : Type) [Tables S] (Cmd : Type → Type v) (E : Type)
    (C : Type := Empty) (A : Type := Empty) where
  router : Router S Cmd E C A
  /-- The server's cores, among which each rate limit is divided. -/
  cores : Nat
  /-- `/_lanes/live` is served. -/
  live : Bool
  /-- A subscription's work checks the session in IO, so it runs off the core. -/
  liveOffCore : Bool
  /-- The answer to a request for the live script, if it is one. -/
  script : Request → Option Response
  /-- The store answers live queries. -/
  watches : Bool

abbrev Program (S : Type) [Tables S] (Cmd : Type → Type v) (E : Type)
    (C : Type := Empty) (A : Type := Empty) :=
  RouteProgram.Of S Cmd E C A (RouteResult C A)

abbrev Ask (S : Type) [Tables S] (Cmd : Type → Type v) (E : Type)
    (C : Type := Empty) (A : Type := Empty) :=
  Db.Program.Ask (QueryM S E) Cmd OffloadOp E C A

/-- What a core holds between steps. -/
structure State where
  top : RateLimit.Table String := {}
  /-- Each mounted router's rate limit, by its mount key. -/
  mounts : Std.HashMap String (RateLimit.Table String) := {}
  /-- The requests whose programs run, with the route name each is counted under. -/
  running : Std.HashMap ReqId (Request × String) := {}
  /-- The streams answers opened that are still written, by the id their request entered with. -/
  streams : Std.HashMap ReqId Stream := {}

inductive Input (S : Type) [Tables S] (Cmd : Type → Type v) (E : Type)
    (C : Type := Empty) (A : Type := Empty) where
  /-- The gate admitted `request` under `id`. -/
  | request (id : ReqId) (request : Request)
  /-- An ask of the program of `id` was answered: `next` is what follows. -/
  | resumed (id : ReqId) (next : Program S Cmd E C A)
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

inductive Effect (S : Type) [Tables S] (Cmd : Type → Type v) (E : Type)
    (C : Type := Empty) (A : Type := Empty) where
  /-- Answer `id` at the gate. -/
  | answer (id : ReqId) (response : Response)
  /-- Ask the store or the world `ask` for the program of `id`, off the core if `offCore`, and
  give back `resumed id (k answer)`. -/
  | ask {γ : Type} (id : ReqId) (ask : Ask S Cmd E C A γ) (k : γ → Program S Cmd E C A)
      (offCore : Bool)
  /-- The live machine answers the subscription `request` of `id`, off the core if `offCore`, and
  gives back `subscribed id response`. -/
  | subscribe (id : ReqId) (request : Request) (offCore : Bool)
  /-- The answer to the pull. -/
  | reply (response : Response)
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

variable {S : Type} [Tables S] {Cmd : Type → Type v} {E C A : Type}

/-- Whether `ask` runs off the core: outside calls and CPU `compute` offload; live tokens and random
draws run on the core. -/
def offCore {γ : Type} : Ask S Cmd E C A γ → Bool
  | .query _ | .txn _ | .watch _ => false
  | .call _ _ => true
  | .offload (.liveToken ..) | .offload (.randomBytes _) => false
  | .offload (.compute _) => true

/-- What a program that ended with `result` leaves: its answer, and the stream it opens. -/
def finish (s : State) (id : ReqId) : RouteResult C A → State × List (Effect S Cmd E C A)
  | .response response => ({ s with running := s.running.erase id }, [.answer id response])
  | .stream status headers chunks =>
    ({ s with running := s.running.erase id, streams := s.streams.insert id (.pulled false) },
      [.hold id (.ofList chunks), .answer id (Response.stream status headers)])
  | .streamPull status headers src =>
    ({ s with running := s.running.erase id, streams := s.streams.insert id (.pulled false) },
      [.hold id src, .answer id (Response.stream status headers)])

/-- The program of `id` goes on: it ends, or asks. -/
def run (watches : Bool) (s : State) (id : ReqId) :
    Program S Cmd E C A → State × List (Effect S Cmd E C A)
  | .done result => finish s id result
  | .query q k => (s, [.ask id (.query q) k false])
  | .txn c k => (s, [.ask id (.txn c) k false])
  | .watch q k =>
    if watches then (s, [.ask id (.watch q) k false])
    else run watches s id (k (.failed (.refused "this store does not watch queries")))
  | .call request deadline_ms k => (s, [.ask id (.call request deadline_ms) k true])
  | .offload op k =>
    (s, [.ask id (.offload op) k (offCore (S := S) (Cmd := Cmd) (E := E) (C := C) (A := A) (.offload op))])

/-- The answer of a rate limit that refuses `request`, if `policy` refuses it. -/
def limited (cfg : Config S Cmd E C A) (policy : RateLimitPolicy) (table : RateLimit.Table String)
    (request : Request) : Option Response × RateLimit.Table String :=
  (policy.forCore cfg.cores).check cfg.router.proxy table request

/-- A request the gate admitted: a live subscription, the live stream, its preflight, or script, one
a rate limit refuses, or one whose route's program runs. -/
def enter (cfg : Config S Cmd E C A) (s : State) (id : ReqId) (request : Request) :
    State × List (Effect S Cmd E C A) :=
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
      let (top?, top) := match cfg.router.rateLimit with
        | some policy => limited cfg policy s.top request
        | none => (none, s.top)
      let s := { s with top }
      match top? with
      | some response => (s, [.answer id (Cors.applyOpt cfg.router.cors request response)])
      | none =>
        let routed := cfg.router.route request
        let (mounted?, s) := match routed.endpoint with
          | some ep =>
            match ep.rateLimit with
            | some policy =>
              let key := ep.bucketKey
              let (refused?, table) := limited cfg policy (s.mounts[key]?.getD {}) request
              (refused?.map (Cors.applyOpt ep.cors request),
                { s with mounts := s.mounts.insert key table })
            | none => (none, s)
          | none => (none, s)
        match mounted? with
        | some response => (s, [.answer id (Cors.applyOpt cfg.router.cors request response)])
        | none =>
          let kind := (routed.endpoint.map (·.name)).getD "query"
          run cfg.watches { s with running := s.running.insert id (request, kind) } id routed.eff

/-- The answer to a pull no stream answers: the response is cut short. -/
def unpulled : Response := .text "no one answers this stream\n" 500

/-- What a core does about one thing that happened. -/
def step (cfg : Config S Cmd E C A) (s : State) : Input S Cmd E C A →
    State × List (Effect S Cmd E C A)
  | .request id request => enter cfg s id request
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
    | some (.pulled true) => (s, [.reply Response.nothing])
    | none => (s, [.reply unpulled])
  | .stepped id got =>
    match got with
    | .part chunk => (s, [.reply (Response.part chunk)])
    | .ended => ({ s with streams := s.streams.erase id }, [.release id, .reply Response.finished])
    | .lost => ({ s with streams := s.streams.erase id }, [.release id, .reply unpulled])
    | .away =>
      if s.streams.contains id then
        ({ s with streams := s.streams.insert id (.pulled true) }, [.reply Response.nothing])
      else (s, [.reply Response.nothing])
  | .worked id =>
    match s.streams[id]? with
    | some (.pulled true) => ({ s with streams := s.streams.insert id (.pulled false) }, [.wake id])
    | some (.pulled false) | some .live | none => (s, [])
  | .closed id =>
    if s.streams.contains id then ({ s with streams := s.streams.erase id }, [.release id])
    else (s, [])
  | .cancel id =>
    if s.running.contains id then ({ s with running := s.running.erase id }, [.release id])
    else (s, [])
  | .stop =>
    ({ s with running := {}, streams := {} },
      (s.running.keys ++ s.streams.keys).map .release)

end Lanes.Http.Serving
