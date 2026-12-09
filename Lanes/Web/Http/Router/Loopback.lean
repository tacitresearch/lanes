/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router.Endpoint

/-! Pure deterministic `Loopback`: route programs folded (`Db.Program.Of.fold`) over fakes, with zero sockets. -/

@[expose] public section

namespace Lanes.Http

open Lanes.Db

universe v w

namespace RouteProgram

/-- The token a live query is given by a server with no live keys, and by `Loopback`. -/
def defaultMint (topic : String) (v : Version) (_spans : List Span) : LiveToken :=
  { topic, version := v.xmax, versionHeader := some (Db.Live.version v) }

end RouteProgram

/-! ## Pure deterministic `Loopback` folding route programs -/

/-- Unified pure deterministic interpreter for `Router S Cmd E C A`, running DB queries and
transactions (preserving all 4 `Db.Outcome E` outcomes), live queries, deterministic `randomBytes`,
pure `compute`, modelled outside `.call`s, chunked & pull-based streaming, and rate-limit buckets,
with zero sockets. -/
structure Loopback (S : Type) [Tables S] (Cmd : Type → Type v)
    (E : Type := String) (C : Type := Empty) (A : Type := Empty) : Type (max 1 v) where
  router : Router S Cmd E C A
  runQuery : ∀ {β : Type}, Moment → S → QueryM S E β → Lanes.Db.Outcome E β := fun m db q =>
    match q.runQuery m db with
    | .ok a => .ok a
    | .error e => .aborted e
  runCmd : ∀ {R : Type}, Moment → (Nat → Int64) → S → Cmd R → Lanes.Db.Outcome E (R × S × Nat)
  runCall : (callId : Nat) → C → (deadline_ms : Nat) → Rpc.Reply A := fun _ _ _ => .unknown
  db : S
  now_ms : Nat := 1_700_000_000_000
  nextId : Int64 := 1
  nextCall : Nat := 0
  rngCounter : Nat := 1
  /-- Transactions committed: a live query reads at the version of this count. -/
  commits : Nat := 0
  streamMaxChunks : Nat := 100000
  mint : String → Version → List Span → LiveToken := RouteProgram.defaultMint
  /-- Top-level rate-limit token-bucket table. -/
  rateLimitTable : RateLimit.Table String := {}
  /-- Per-mounted-router rate-limit token-bucket tables. -/
  subRateLimitTables : Std.HashMap String (RateLimit.Table String) := ∅

namespace Loopback

def moment {S : Type} [Tables S] {Cmd : Type → Type v} {E C A : Type}
    (lb : Loopback S Cmd E C A) : Moment :=
  { now_ms := lb.now_ms, seed := UInt64.ofNat lb.rngCounter }

def atTime {S : Type} [Tables S] {Cmd : Type → Type v} {E C A : Type}
    (lb : Loopback S Cmd E C A) (now_ms : Nat) : Loopback S Cmd E C A :=
  { lb with now_ms := max lb.now_ms now_ms }

/-- Execute one `OffloadOp β` deterministically in `Loopback`. -/
def evalOffload {S : Type} [Tables S] {Cmd : Type → Type v} {E C A β : Type}
    (lb : Loopback S Cmd E C A) : OffloadOp β → Loopback S Cmd E C A × β
  | .liveToken topic v spans => (lb, lb.mint topic v spans)
  | .randomBytes n =>
    ({ lb with rngCounter := lb.rngCounter + 1 }, OffloadOp.seededBytes lb.rngCounter n)
  | .compute f => (lb, f ())

/-- `Loopback`'s answer to what a route program asks. -/
def answer {S : Type} [Tables S] {Cmd : Type → Type v} {E C A γ : Type}
    (lb : Loopback S Cmd E C A) :
    Lanes.Db.Program.Ask (QueryM S E) Cmd OffloadOp E C A γ → Loopback S Cmd E C A × γ
  | .query q => (lb, lb.runQuery lb.moment lb.db q)
  | .watch q =>
    match lb.runQuery lb.moment lb.db q with
    | .ok a => (lb, .ok (a, Version.ofCount lb.commits, []))
    | .aborted e => (lb, .aborted e)
    | .failed why => (lb, .failed why)
    | .unknown why => (lb, .unknown why)
  | .txn c =>
    let ids : Nat → Int64 := fun n => lb.nextId + Int64.ofNat n
    match lb.runCmd lb.moment ids lb.db c with
    | .ok (r, db', used) =>
      ({ lb with db := db', nextId := lb.nextId + Int64.ofNat used, commits := lb.commits + 1 }, .ok r)
    | .aborted e => (lb, .aborted e)
    | .failed why => (lb, .failed why)
    | .unknown why => (lb, .unknown why)
  | .call request deadline_ms =>
    let reply := lb.runCall lb.nextCall request deadline_ms
    ({ lb with nextCall := lb.nextCall + 1 }, reply)
  | .offload op => lb.evalOffload op

/-- Run a route program in `Loopback`: the fold over its steps, each answered by `answer`. -/
def runProgram {S : Type} [Tables S] {Cmd : Type → Type v} {E C A : Type} {α : Type w}
    (lb : Loopback S Cmd E C A) (p : RouteProgram.Of S Cmd E C A α) : Loopback S Cmd E C A × α :=
  p.fold (fun a lb => (lb, a)) (fun ask k lb => let (lb', g) := lb.answer ask; k g lb') lb

/-- What a terminal result answers, as a program: a stream drained whole, as `Check.Service`
takes it. -/
def _root_.Lanes.Http.RouteResult.answer {S : Type} [Tables S] {Cmd : Type → Type v}
    {E C A : Type} (evalCall : C → Nat → Rpc.Reply A) (streamMaxChunks : Nat) :
    RouteResult C A → RouteProgram.Of S Cmd E C A Response
  | .response resp => .done resp
  | .stream status headers chunks => .done { status, headers, body := chunks.foldl (· ++ ·) .empty }
  | .streamPull status headers src => .done { status, headers, body := src.drain evalCall streamMaxChunks }

def execEff {S : Type} [Tables S] {Cmd : Type → Type v} {E C A : Type}
    (lb : Loopback S Cmd E C A)
    (eff : RouteProgram.Of S Cmd E C A (RouteResult C A)) : Loopback S Cmd E C A × Response :=
  lb.runProgram (eff.bind (RouteResult.answer (lb.runCall lb.nextCall) lb.streamMaxChunks))

def checkSubRateLimit {S : Type} [Tables S] {Cmd : Type → Type v} {E C A : Type}
    (lb : Loopback S Cmd E C A) (endpoint : Option (MountedEndpoint S Cmd E C A))
    (req : Request) : Option Response × Loopback S Cmd E C A :=
  match endpoint with
  | none => (none, lb)
  | some ep =>
    match ep.rateLimit with
    | none => (none, lb)
    | some rl =>
      let bucketKey := ep.bucketKey
      let tab := lb.subRateLimitTables[bucketKey]?.getD {}
      let (lim?, tab') := rl.check lb.router.proxy tab req
      (lim?.map (Cors.applyOpt ep.cors req),
        { lb with subRateLimitTables := lb.subRateLimitTables.insert bucketKey tab' })

/-- Send one `Request` through shared `Router.prepareRequest` (lowercase headers, single-pass
`parseMultipart`, `Form.overrideMethod`), top-level and sub-router `RateLimitPolicy` checks,
`router.route`, and `execEff`. -/
def send {S : Type} [Tables S] {Cmd : Type → Type v} {E C A : Type}
    (lb : Loopback S Cmd E C A) (request : Request) : Loopback S Cmd E C A × Response :=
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
    | none => lb.execEff routed.eff

/-- Construct a pure `Loopback` directly over a typed `Tables S` schema (`QueryM S E`, `Cmd`). -/
def ofSchema {S E : Type} [Tables S] {Cmd : Type → Type v} {C A : Type}
    (router : Router S Cmd E C A)
    (runCmd : ∀ {β : Type}, Cmd β → TxnM S E β) (init : S)
    (runCall : (callId : Nat) → C → (deadline_ms : Nat) → Rpc.Reply A := fun _ _ _ => .unknown) :
    Loopback S Cmd E C A where
  router := router
  runQuery m db q :=
    match q.runQuery m db with
    | .ok a => .ok a
    | .error e => .aborted e
  runCmd m ids db c :=
    match (runCmd c).run m ids 0 db with
    | .ok r => .ok r
    | .error e => .aborted e
  runCall := runCall
  db := init

/-- Construct a pure `Loopback` for a store-less or read-only `Router Unit Db.NoCmd E C A`. -/
def ofUnit {E : Type} {C A : Type}
    (router : Router Unit Db.NoCmd E C A)
    (runCall : (callId : Nat) → C → (deadline_ms : Nat) → Rpc.Reply A := fun _ _ _ => .unknown) :
    Loopback Unit Db.NoCmd E C A :=
  ofSchema router (fun c => nomatch c) () runCall

end Loopback

end Lanes.Http
