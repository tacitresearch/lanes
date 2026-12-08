/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router.Endpoint

/-! Pure deterministic `Loopback`: route programs folded (`Db.Program.Of.fold`) over fakes, and stateful WebSocket sessions, with zero sockets. -/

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

/-! ## Pure deterministic `Loopback` folding route programs, and stateful WS sessions -/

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

/-- What a terminal result answers, as a program: a stream drained whole, and a WebSocket's
`onConnect` asked, as `Check.Service` takes it. -/
def _root_.Lanes.Http.Effect.RouteResult.answer {Q : Type → Type u} {Cmd : Type → Type v}
    {Ext : Type → Type} {E : Type} (runExt : ∀ {β : Type}, Ext β → β) (streamMaxChunks : Nat)
    (upgrade : Bool) : RouteResult Q Cmd Ext E → RouteProgram Q Cmd Ext E Response
  | .response resp => .done resp
  | .stream status headers chunks => .done { status, headers, body := chunks.foldl (· ++ ·) .empty }
  | .streamPull status headers src => .done { status, headers, body := src.drain runExt streamMaxChunks }
  | .ws handler post =>
    if !upgrade then .done (wsUpgradeRequired post)
    else .query handler.onConnect fun o =>
      match wsConnectOutcome post o with
      | .ok _ => .done (wsAcceptResponse handler post)
      | .error resp => .done resp

def execEff {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E Db : Type}
    (request : Request) (lb : Loopback Q Cmd Db Ext E)
    (eff : RouteProgram Q Cmd Ext E (RouteResult Q Cmd Ext E)) : Loopback Q Cmd Db Ext E × Response :=
  lb.runProgram (eff.bind (RouteResult.answer lb.runExt lb.streamMaxChunks (isWsUpgrade request)))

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

/-- Extract a `WsSession` by running the route program up to its terminal `.ws` leaf (running
`checkDb` queries first), returning `.ok (lb, session)` on accepted `101` upgrade or
`.error (lb, resp)` on rejection (`401`/`403`/`404`/`405`/`503`/`504`). -/
def openWsEff {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E Db : Type}
    (lb : Loopback Q Cmd Db Ext E)
    (eff : RouteProgram Q Cmd Ext E (RouteResult Q Cmd Ext E)) :
    Except (Loopback Q Cmd Db Ext E × Response) (Loopback Q Cmd Db Ext E × WsSession Q Cmd E) :=
  let (lb', res) := lb.runProgram eff
  match res with
  | .ws (S := S) handler post =>
    match wsConnectOutcome post (lb'.runQuery lb'.moment lb'.db handler.onConnect) with
    | .ok st => .ok (lb'.execWsActions { State := S, state := st, endpoint := handler } (handler.onOpen st))
    | .error resp => .error (lb', resp)
  | res@(.response _) | res@(.stream ..) | res@(.streamPull ..) =>
    .error (lb'.runProgram (RouteResult.answer lb'.runExt lb'.streamMaxChunks false res))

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

end Lanes.Http.Effect
