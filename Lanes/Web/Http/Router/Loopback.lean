/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router.Endpoint

/-! Pure deterministic `Loopback`: route programs folded (`Db.Program.Of.fold`) over fakes, with zero sockets. -/

@[expose] public section

namespace Lanes.Http.Effect

open Lanes.Http Lanes.Db

universe u v w

namespace RouteProgram

/-- Shared deterministic mock password hash used by both `Loopback` and `Check.Service.Routes`. -/
def defaultMockHash (pw : String) : String := "argon2id$mock$" ++ pw

/-- Shared deterministic mock password verifier used by both `Loopback` and `Check.Service.Routes`. -/
def defaultMockVerify (pw stored : String) : Bool := stored == defaultMockHash pw

/-- Shared deterministic mock byte generator used by `Check.Service.Routes` and `Loopback`. -/
def defaultMockRandom (seed n : Nat) : ByteArray :=
  ByteArray.mk (Array.ofFn fun (i : Fin n) => UInt8.ofNat ((seed + i.val) % 256))

/-- The token a live query is given by a server with no live keys, and by `Loopback`. -/
def defaultMint (topic : String) (v : Version) (_spans : List Span) : LiveToken :=
  { topic, version := v.xmax, versionHeader := some (Db.Live.version v) }

end RouteProgram

/-! ## Pure deterministic `Loopback` folding route programs -/

/-- Unified pure deterministic interpreter for `Router Q Cmd Ext E`, running DB queries and
transactions (preserving all 4 `Db.Outcome E` outcomes), live queries, password hashing/verification,
CSPRNG bytes, outbound HTTP mocks, chunked & pull-based streaming, rate-limit buckets, and optional
extension effects `Ext` (defaulting to `Empty.elim` when `Ext = NoExt`), with zero sockets. -/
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
  /-- Transactions committed: a live query reads at the version of this count. -/
  commits : Nat := 0
  streamMaxChunks : Nat := 100000
  hashFn : String → String := RouteProgram.defaultMockHash
  verifyFn : String → String → Bool := RouteProgram.defaultMockVerify
  mint : String → Version → List Span → LiveToken := RouteProgram.defaultMint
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
      RouteProgram.defaultMockRandom lb.rngCounter n )
  | .httpCall req => (lb, lb.httpMock req)
  | .liveToken topic v spans => (lb, lb.mint topic v spans)
  | .ext op => (lb, lb.runExt op)

/-- `Loopback`'s answer to what a route program asks. -/
def answer {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E Db γ : Type}
    (lb : Loopback Q Cmd Db Ext E) :
    Lanes.Db.Program.Ask Q Cmd (OffloadOp Ext) E Empty Empty γ → Loopback Q Cmd Db Ext E × γ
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
  | .call request _ => nomatch request
  | .offload op => lb.evalOffload op

/-- Run a route program in `Loopback`: the fold over its steps, each answered by `answer`. -/
def runProgram {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E Db : Type} {α : Type w}
    (lb : Loopback Q Cmd Db Ext E) (p : RouteProgram Q Cmd Ext E α) : Loopback Q Cmd Db Ext E × α :=
  p.fold (fun a lb => (lb, a)) (fun ask k lb => let (lb', g) := lb.answer ask; k g lb') lb

/-- What a terminal result answers, as a program: a stream drained whole, as `Check.Service`
takes it. -/
def _root_.Lanes.Http.Effect.RouteResult.answer {Q : Type → Type u} {Cmd : Type → Type v}
    {Ext : Type → Type} {E : Type} (runExt : ∀ {β : Type}, Ext β → β) (streamMaxChunks : Nat) :
    RouteResult Ext → RouteProgram Q Cmd Ext E Response
  | .response resp => .done resp
  | .stream status headers chunks => .done { status, headers, body := chunks.foldl (· ++ ·) .empty }
  | .streamPull status headers src => .done { status, headers, body := src.drain runExt streamMaxChunks }

def execEff {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E Db : Type}
    (lb : Loopback Q Cmd Db Ext E)
    (eff : RouteProgram Q Cmd Ext E (RouteResult Ext)) : Loopback Q Cmd Db Ext E × Response :=
  lb.runProgram (eff.bind (RouteResult.answer lb.runExt lb.streamMaxChunks))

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
    | none => lb.execEff routed.eff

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

end Lanes.Http.Effect
