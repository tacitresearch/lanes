/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router.Endpoint

/-!
# `Loopback`: the router run with no socket

Pure deterministic `Loopback`: route programs folded (`Db.Workflow.Of.fold`) over fakes, with zero
sockets. It runs the router the server serves, with its policies, CSRF checks, rate limits and
handlers, over typed state, so a test of a front end takes milliseconds and a proof can state
what a request answers (`Loopback.send_eq_execProgram`).

Use it for a router's tests: `Loopback.ofSchema router (cmdHandler config).run <S>.empty` (or
`Loopback.ofUnit` for a router with no store), then the requests in order in a
`Loopback.session` with `Loopback.fetch` and `Loopback.peek` (`Lanes.Testing`), each request
made from its typed route (`Route.request`, `Route.formRequest`). `Testing.parity` checks that a
served instance answers the same requests alike. Instead of: threading `lb0 … lbN` through
`Loopback.send` by hand, a server started for what a pure run shows, or a mock of the store.
-/

@[expose] public section

namespace Lanes.Http

open Lanes.Db

universe v w

namespace RouteM

/-- The token a live query is given by a server with no live keys, and by `Loopback`. -/
def defaultMint (route : String) (v : Version) (_spans : List Span) : LiveToken :=
  { route, version := v.xmax, versionHeader := some (Db.Live.version v) }

end RouteM

/-! ## Pure deterministic `Loopback` folding route programs -/

/-- Unified pure deterministic interpreter for `Router S E Cmd C A L`, running DB queries and
transactions (preserving all 4 `Db.Outcome E` outcomes), live queries, deterministic `randomBytes`,
pure `compute`, outside `.call`s answered by a fake (`Rpc.Fake`), chunked & pull-based streaming,
and rate-limit buckets, with zero sockets. -/
structure Loopback (S : Type) [DbState S] (E : Type) (Cmd : Type → Type v)
    (C : Type := Empty) (A : Type := Empty) (L : Type → Type := Mem.None) :
    Type (max 1 v) where
  router : Router S E Cmd C A L
  runQuery : ∀ {β : Type}, Moment → S → QueryM S E β → Lanes.Db.Outcome E β := fun m db q =>
    match q.runQuery m db with
    | .ok a => .ok a
    | .error e => .aborted e
  runCmd : ∀ {R : Type}, Moment → (Nat → Int64) → S → Cmd R → Lanes.Db.Outcome E (R × S × Nat)
  /-- Whether `c` performed a database write on `(m, ids, db)` (controls whether a committed `c`
  advances `commits`; `Loopback.ofSchema` sets this to `(runCmd c).wrote m ids 0 db`, matching
  `Db.Memory` and `Check.Service`). -/
  cmdWrote : ∀ {R : Type}, Moment → (Nat → Int64) → S → Cmd R → Bool := fun _ _ _ _ => true
  /-- The outside service the routes call, as the test plays it (`Rpc.Fake`) and what it holds
  now: each `.call` is answered by its step, which may change it. A restart of the instance leaves
  it as it is. By default no call is answered. -/
  outside : Mem.Held (Rpc.Calls C A) := Mem.held Rpc.Fake.unanswered
  db : S
  now_ms : Nat := 1_700_000_000_000
  nextId : Int64 := 1
  nextCall : Nat := 0
  rngCounter : Nat := 1
  /-- Mutating transactions committed: a live query reads at the version of this count. -/
  commits : Nat := 0
  streamChunks_max : Nat := 100000
  mint : String → Version → List Span → LiveToken := RouteM.defaultMint
  /-- Top-level rate-limit token-bucket table. -/
  rateLimitTable : RateLimit.Table String := {}
  /-- Per-mounted-router rate-limit token-bucket tables. -/
  subRateLimitTables : Std.HashMap String (RateLimit.Table String) := ∅
  /-- Monotonic counter for stable `WsConn.id` values inside `Loopback`. -/
  nextWsId : Nat := 1
  /-- The process memory of the instance and what it holds now: the application's as the instance
  starts it, then as each `OffloadOp.mem` step leaves it. None (`Mem.none`) by default, for a
  router that keeps none. Its state's type is hidden (`Mem.Held`): the memory is a value the
  application builds, so there is no one type to read it as. A proof states the value it holds
  (`lb.memory = ⟨M, m, s⟩`), and a test steps an operation of the memory that answers it. Unlike
  a server's, it carries no proof: a test may set it to any state, and the constructors start it
  from a `Mem.Kept`. -/
  memory : Mem.Held L := by exact Mem.held Mem.none

namespace Loopback

def moment {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (lb : Loopback S E Cmd C A L) : Moment :=
  { now_ms := lb.now_ms, seed := UInt64.ofNat lb.rngCounter }

def atTime {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (lb : Loopback S E Cmd C A L) (now_ms : Nat) : Loopback S E Cmd C A L :=
  { lb with now_ms := max lb.now_ms now_ms }

/-- Execute one `OffloadOp β` deterministically in `Loopback`. -/
def evalOffload {S E : Type} [DbState S] {Cmd : Type → Type v} {C A β : Type} {L : Type → Type}
    (lb : Loopback S E Cmd C A L) : OffloadOp L β → Loopback S E Cmd C A L × β
  | .liveToken route v spans => (lb, lb.mint route v spans)
  | .randomBytes n =>
    ({ lb with rngCounter := lb.rngCounter + 1 }, OffloadOp.seededBytes lb.rngCounter n)
  | .compute f => (lb, f ())
  | .mem op => ({ lb with memory := (lb.memory.step op).2 }, (lb.memory.step op).1)

/-- The instance restarted: what it held in its process is lost, its memory back at its start
and its rate-limit buckets empty, while the database and the clock go on. -/
def restart {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (lb : Loopback S E Cmd C A L) : Loopback S E Cmd C A L :=
  { lb with memory := lb.memory.restart, rateLimitTable := {}, subRateLimitTables := ∅ }

/-- `Loopback`'s answer to what a route program asks. -/
def answer {S E : Type} [DbState S] {Cmd : Type → Type v} {C A γ : Type} {L : Type → Type}
    (lb : Loopback S E Cmd C A L) :
    Lanes.Db.Workflow.Ask (QueryM S E) Cmd (OffloadOp L) E C A γ → Loopback S E Cmd C A L × γ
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
      let commits := if lb.cmdWrote lb.moment ids lb.db c then lb.commits + 1 else lb.commits
      ({ lb with db := db', nextId := lb.nextId + Int64.ofNat used, commits }, .ok r)
    | .aborted e => (lb, .aborted e)
    | .failed why => (lb, .failed why)
    | .unknown why => (lb, .unknown why)
  | .call request deadline_ms =>
    let step := lb.outside.step (.call ⟨lb.nextCall, deadline_ms, request⟩)
    ({ lb with nextCall := lb.nextCall + 1, outside := step.2 }, step.1)
  | .offload op => lb.evalOffload op

/-- Run a route program in `Loopback`: the fold over its steps, each answered by `answer`. -/
def runProgram {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type} {α : Type w}
    (lb : Loopback S E Cmd C A L) (p : RouteM.Of S E Cmd C A L α) : Loopback S E Cmd C A L × α :=
  p.fold (fun a lb => (lb, a)) (fun ask k lb => let (lb', g) := lb.answer ask; k g lb') lb

def execProgram {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (lb : Loopback S E Cmd C A L)
    (p : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)) : Loopback S E Cmd C A L × Response :=
  lb.runProgram (p.bind (RouteResult.answer lb.streamChunks_max))

def checkSubRateLimit {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (lb : Loopback S E Cmd C A L) (endpoint : Option (MountedEndpoint S E Cmd C A L))
    (req : Request) : Option Response × Loopback S E Cmd C A L :=
  match endpoint with
  | none => (none, lb)
  | some ep =>
    match ep.rateLimit with
    | none => (none, lb)
    | some rl =>
      let bucketKey := ep.subRouter
      let tab := lb.subRateLimitTables[bucketKey]?.getD {}
      let (lim?, tab') := rl.check lb.router.proxy tab req
      (lim?.map (Cors.applyOpt ep.cors req),
        { lb with subRateLimitTables := lb.subRateLimitTables.insert bucketKey tab' })

/-- Send one `Request` through `Router.lowercaseHeaders`, top-level `RateLimitPolicy` check,
`Router.prepareRequest` (single-pass `parseMultipart`, `Form.overrideMethod`), `router.route`,
sub-router `RateLimitPolicy` check, and `execProgram`, matching `Serving.enter`. A router a server
does not start on (`Router.subRoutersDistinct`) serves nothing here either: every request is
answered `500`, naming the sub-router names that repeat. -/
def send {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (lb : Loopback S E Cmd C A L) (request : Request) : Loopback S E Cmd C A L × Response :=
  if !lb.router.subRoutersDistinct then
    (lb, Response.text s!"two sub-routers of one name in router: \
      {", ".intercalate lb.router.repeatedSubRouters}\n" 500)
  else
  let baseReq := Router.lowercaseHeaders { request with
    arrived_ms := if request.arrived_ms == 0 then lb.now_ms else request.arrived_ms }
  let (topLim?, topTab) := match lb.router.rateLimit with
    | none => (none, lb.rateLimitTable)
    | some rl => rl.check lb.router.proxy lb.rateLimitTable baseReq
  let lb := { lb with rateLimitTable := topTab }
  match topLim? with
  | some resp => (lb, Cors.applyOpt lb.router.cors baseReq resp)
  | none =>
    let req := Router.prepareRequest baseReq
    let routed := lb.router.route req
    let (subLim?, lb) := lb.checkSubRateLimit routed.endpoint req
    match subLim? with
    | some resp => (lb, Cors.applyOpt lb.router.cors req resp)
    | none => lb.execProgram routed.program

/-- Construct a pure `Loopback` directly over a typed `Tables S` schema (`QueryM S E`, `Cmd`), with
the application's `memory` (`Mem.Kept`: a memory with the proof of what it keeps within) as the
instance starts it, at `Mem.init` (none by default), and `outside` answering its calls. -/
def ofSchema {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (router : Router S E Cmd C A L)
    (runCmd : ∀ {β : Type}, Cmd β → TxnM S E β) (init : S)
    (outside : Mem.Held (Rpc.Calls C A) := Mem.held Rpc.Fake.unanswered)
    (memory : Mem.Kept L := by exact Mem.Kept.none) :
    Loopback S E Cmd C A L where
  router := router
  runQuery m db q :=
    match q.runQuery m db with
    | .ok a => .ok a
    | .error e => .aborted e
  runCmd m ids db c :=
    match (runCmd c).run m ids 0 db with
    | .ok r => .ok r
    | .error e => .aborted e
  cmdWrote m ids db c := (runCmd c).wrote m ids 0 db
  outside := outside
  db := init
  memory := memory.held

/-- Construct a pure `Loopback` for a store-less or read-only `Router Unit E Db.NoCmd C A L`. -/
def ofUnit {E : Type} {C A : Type} {L : Type → Type}
    (router : Router Unit E Db.NoCmd C A L)
    (outside : Mem.Held (Rpc.Calls C A) := Mem.held Rpc.Fake.unanswered)
    (memory : Mem.Kept L := by exact Mem.Kept.none) :
    Loopback Unit E Db.NoCmd C A L :=
  ofSchema router (fun c => nomatch c) () outside memory

/-- Construct a pure `Loopback` for a stateless `Router Unit E Db.NoCmd C A L`. -/
abbrev stateless {E : Type} {C A : Type} {L : Type → Type}
    (router : Router Unit E Db.NoCmd C A L)
    (outside : Mem.Held (Rpc.Calls C A) := Mem.held Rpc.Fake.unanswered)
    (memory : Mem.Kept L := by exact Mem.Kept.none) :
    Loopback Unit E Db.NoCmd C A L :=
  ofUnit router outside memory

/-- Active pure WebSocket connection inside `Loopback` (zero sockets, zero actors). -/
structure WsConn (S : Type) [DbState S] (E : Type) (Cmd : Type → Type v)
    (C : Type := Empty) (A : Type := Empty) (L : Type → Type := Mem.None) : Type (max 1 v) where
  id : Lanes.Runtime.ReqId := 0
  prog : WsProgram S E Cmd C A L
  state : prog.State
  subCursor : Option Int64 := none
  closed : Bool := false
  closeCode : Option Nat := none
  closeReason : String := ""

/-- Connect to an `Endpoint.ws` route in `Loopback` through the unified `router.route` pipeline
(enforcing rate limits, CORS, trailing-slash, auth/authz, fail-closed CSWSH `checkWsOrigin`,
RFC 6455 handshake, and `onConnect`). Returns `.error resp` on refusal, or
`.ok (conn, initialSend)` on upgrade. -/
def connectWs {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (lb : Loopback S E Cmd C A L) (request : Request) :
    Loopback S E Cmd C A L × Except Response (WsConn S E Cmd C A L × List WebSocket.Message) :=
  let baseReq := Router.lowercaseHeaders { request with
    arrived_ms := if request.arrived_ms == 0 then lb.now_ms else request.arrived_ms }
  let (topLim?, topTab) := match lb.router.rateLimit with
    | none => (none, lb.rateLimitTable)
    | some rl => rl.check lb.router.proxy lb.rateLimitTable baseReq
  let lb := { lb with rateLimitTable := topTab }
  match topLim? with
  | some resp => (lb, .error (Cors.applyOpt lb.router.cors baseReq resp))
  | none =>
    let req := Router.prepareRequest baseReq
    let routed := lb.router.route req
    let (subLim?, lb) := lb.checkSubRateLimit routed.endpoint req
    match subLim? with
    | some resp => (lb, .error (Cors.applyOpt lb.router.cors req resp))
    | none =>
      let (lb', res) := lb.runProgram routed.program
      match res with
      | .ws wsProg =>
        let initSubCursor := match wsProg.watch with
          | .topic tw => some tw.initCursor
          | .none | .perSocket _ | .changes _ => none
        let wsId := lb'.nextWsId
        ({ lb' with nextWsId := wsId + 1 },
          .ok ({ id := wsId, prog := wsProg, state := wsProg.init, subCursor := initSubCursor },
            wsProg.initialSend))
      | other =>
        let (lb'', resp) := lb'.runProgram (other.answer lb'.streamChunks_max)
        (lb'', .error resp)

/-- Send one client frame on a `Loopback.WsConn`, running `onMessage` against `lb` and returning
the updated `(lb, conn, sentFrames)`. -/
def WsConn.send {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (conn : WsConn S E Cmd C A L) (lb : Loopback S E Cmd C A L) (msg : WebSocket.Message) :
    Loopback S E Cmd C A L × WsConn S E Cmd C A L × List WebSocket.Message :=
  if conn.closed then (lb, conn, [])
  else
    let (lb', step) := lb.runProgram (conn.prog.onMessage conn.state msg)
    match step with
    | .reply state' frames =>
      let subCursor' := match conn.prog.watch with
        | .topic tw =>
          match tw.cursorOf state' with
          | some c =>
            some (match conn.subCursor with
              | some prev => if prev < c then c else prev
              | none => c)
          | none => conn.subCursor
        | .none | .perSocket _ | .changes _ => conn.subCursor
      (lb', { conn with state := state', subCursor := subCursor' }, frames)
    | .close code reason frames =>
      (lb', { conn with closed := true, closeCode := some code, closeReason := reason }, frames)

/-- Poll `prog.watch` once against `lb.db` (read-only), advancing `conn.state` and returning any
server-pushed frames. -/
def WsConn.pollWatch {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (conn : WsConn S E Cmd C A L) (lb : Loopback S E Cmd C A L) :
    WsConn S E Cmd C A L × List WebSocket.Message :=
  if conn.closed then (conn, [])
  else match conn.prog.watch with
    | .none | .changes _ => (conn, [])
    | .perSocket w =>
      match lb.runQuery lb.moment lb.db (w conn.state) with
      | .ok (state', frames) => ({ conn with state := state' }, frames)
      | .aborted _ | .failed _ | .unknown _ => (conn, [])
    | .topic tw =>
      let cur := conn.subCursor.getD tw.initCursor
      match lb.runQuery lb.moment lb.db (tw.poll cur) with
      | .ok batches =>
        let (cur', state', revFrames) := batches.foldl (fun (c, st, acc) b =>
          if c < b.cursor then
            (b.cursor, tw.advance st b.cursor, acc ++ b.frames)
          else (c, st, acc)) (cur, conn.state, [])
        ({ conn with state := state', subCursor := some cur' }, revFrames)
      | .aborted _ | .failed _ | .unknown _ => (conn, [])

/-- Poll all topic-watched WebSocket connections in `conns` using `WsTopic.Hub`, keyed by each
connection's stable `WsConn.id` (reconciling departed or closed connections out of `hub` first)
and executing each distinct `(endpoint, topic)` `poll` query at most once across all connections.
Returns `(hub', conns', deliveredFramesPerConn, queriesExecuted)`. -/
def pollTopic {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (lb : Loopback S E Cmd C A L) (cfg : WsTopic.Config) (hub : WsTopic.Hub)
    (conns : List (WsConn S E Cmd C A L)) :
    WsTopic.Hub × List (WsConn S E Cmd C A L) × List (List WebSocket.Message) × Nat :=
  let activePairs : List (WsTopic.TopicKey × Lanes.Runtime.ReqId) :=
    conns.filterMap fun conn =>
      if conn.closed then none
      else match conn.prog.watch with
        | .topic tw => some ((conn.prog.name, tw.topic), conn.id)
        | .none | .perSocket _ | .changes _ => none
  -- Reconcile any subscriber in `hub` whose connection was removed or closed since the last poll.
  let hub0 := hub.topics.foldl (fun h (key, topic) =>
    topic.subs.fold (fun h' subId _ =>
      if activePairs.any (fun p => p.1 == key && p.2 == subId) then h'
      else (h'.leave key subId).1) h) hub
  let rec joinAll (hub : WsTopic.Hub)
      (polls : List (WsTopic.TopicKey × (Int64 → QueryM S E (List WsTopicBatch))))
      (acts : List WsTopic.Action) :
      List (WsConn S E Cmd C A L) →
      WsTopic.Hub × List (WsTopic.TopicKey × (Int64 → QueryM S E (List WsTopicBatch))) ×
        List WsTopic.Action
    | [] => (hub, polls, acts)
    | conn :: rest =>
      match conn.prog.watch with
      | .topic tw =>
        let key : WsTopic.TopicKey := (conn.prog.name, tw.topic)
        if conn.closed then
          let (hub', _) := hub.leave key conn.id
          joinAll hub' polls acts rest
        else
          let cur := conn.subCursor.getD tw.initCursor
          let alreadyIn := match hub.topic? key with
            | some t => (t.subCursor? conn.id).isSome
            | none => false
          let (hub', newActs) :=
            if alreadyIn then (hub.advanceSub key conn.id cur, [])
            else hub.join cfg key conn.id cur
          let polls' :=
            if !(polls.any fun p => p.1 == key) && (hub'.topic? key).isSome then
              polls ++ [(key, tw.poll)]
            else polls
          joinAll hub' polls' (acts ++ newActs) rest
      | .none | .perSocket _ | .changes _ => joinAll hub polls acts rest
  let (hub1, polls, joinActs) := joinAll hub0 [] [] conns
  let (hub2, pollActs, queriesRun) := polls.foldl
    (fun (h, accActs, qCount) (key, pollFn) =>
      match h.topic? key with
      | none => (h, accActs, qCount)
      | some t =>
        match lb.runQuery lb.moment lb.db (pollFn t.headCursor) with
        | .ok batches =>
          let (h', acts) := h.applyPoll cfg key batches
          (h', accActs ++ acts, qCount + 1)
        | .aborted _ | .failed _ | .unknown _ => (h, accActs, qCount + 1))
    (hub1, joinActs, 0)
  let applyToConn (conn : WsConn S E Cmd C A L) :
      WsConn S E Cmd C A L × List WebSocket.Message :=
    pollActs.foldl (fun (c, out) act =>
      match act with
      | .push subId cur frames =>
        if c.id == subId && !c.closed then
          let c' := match c.prog.watch with
            | .topic tw =>
              let cur' := match c.subCursor with
                | some prev => if prev < cur then cur else prev
                | none => cur
              { c with state := tw.advance c.state cur, subCursor := some cur' }
            | .none | .perSocket _ | .changes _ => c
          (c', out ++ frames)
        else (c, out)
      | .lagged subId =>
        if c.id == subId then
          ({ c with closed := true, closeCode := some 1012, closeReason := "lagged" }, out)
        else (c, out)
      | .full subId =>
        if c.id == subId then
          ({ c with closed := true, closeCode := some 1013, closeReason := "topics full" }, out)
        else (c, out)) (conn, [])
  let applied := conns.map applyToConn
  (hub2, applied.map (·.1), applied.map (·.2), queriesRun)

/-- Deliver one `Db.Heard` announcement to all `WsWatch.changes` WebSocket connections in `conns`
via `WsTopic.ChangeHub`, executing each distinct active `(endpoint, topic)` `onChanges` query at
most once across all connections (`O(topics)` DB queries). On `Heard.lost`, queue overflow past
`cfg.changes_max`, `onChanges` returning `none`, or query failure/abort, delivers `onLost` frames
when non-empty or closes subscribers with `1012 "lagged"`.
Returns `(hub', conns', deliveredFramesPerConn, queriesExecuted)`. -/
def pollChanges {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (lb : Loopback S E Cmd C A L) (cfg : WsTopic.Config) (hub : WsTopic.ChangeHub)
    (conns : List (WsConn S E Cmd C A L)) (heard : Db.Heard) :
    WsTopic.ChangeHub × List (WsConn S E Cmd C A L) × List (List WebSocket.Message) × Nat :=
  let activePairs : List (WsTopic.TopicKey × Lanes.Runtime.ReqId) :=
    conns.filterMap fun conn =>
      if conn.closed then none
      else match conn.prog.watch with
        | .changes cw => some ((conn.prog.name, cw.topic), conn.id)
        | .none | .perSocket _ | .topic _ => none
  -- Reconcile departed/closed subscribers out of `hub`.
  let hub0 := hub.topics.foldl (fun h (key, topic) =>
    topic.subs.fold (fun h' subId _ =>
      if activePairs.any (fun p => p.1 == key && p.2 == subId) then h'
      else (h'.leave key subId).1) h) hub
  -- Join open `.changes` connections and collect unique topic watches.
  let rec joinAll (hub : WsTopic.ChangeHub)
      (watches : List (WsTopic.TopicKey × WsChangesWatch S E))
      (fullIds : List Lanes.Runtime.ReqId) :
      List (WsConn S E Cmd C A L) →
      WsTopic.ChangeHub × List (WsTopic.TopicKey × WsChangesWatch S E) × List Lanes.Runtime.ReqId
    | [] => (hub, watches, fullIds)
    | conn :: rest =>
      match conn.prog.watch with
      | .changes cw =>
        let key : WsTopic.TopicKey := (conn.prog.name, cw.topic)
        if conn.closed then
          let (hub', _) := hub.leave key conn.id
          joinAll hub' watches fullIds rest
        else
          let (hub', accepted) := hub.join cfg key conn.id
          if accepted then
            let watches' :=
              if !(watches.any fun p => p.1 == key) then watches ++ [(key, cw)]
              else watches
            joinAll hub' watches' fullIds rest
          else
            joinAll hub' watches (fullIds ++ [conn.id]) rest
      | .none | .perSocket _ | .topic _ => joinAll hub watches fullIds rest
  let (hub1, watches, fullIds) := joinAll hub0 [] [] conns
  let hub2 := hub1.pushAll cfg heard
  let (hub3, pushedFrames, laggedIds, queriesRun) := watches.foldl
    (fun (h, pushes, lagged, qCount) (key, cw) =>
      let (h', drained) := h.drain key
      let failClosed (hCur : WsTopic.ChangeHub) (qCnt : Nat) :=
        if cw.onLost.isEmpty then
          let (hEvicted, evicted) := hCur.evictAll key
          (hEvicted, pushes, lagged ++ evicted, qCnt)
        else
          let subs := hCur.subIds key
          (hCur, pushes ++ subs.map (·, cw.onLost), lagged, qCnt)
      match drained with
      | .ready [] => (h', pushes, lagged, qCount)
      | .lost => failClosed h' qCount
      | .ready cs =>
        match lb.runQuery lb.moment lb.db (cw.onChanges cs) with
        | .ok (some frames) =>
          let subs := h'.subIds key
          (h', pushes ++ subs.map (·, frames), lagged, qCount + 1)
        | .ok none | .aborted _ | .failed _ | .unknown _ =>
          failClosed h' (qCount + 1))
    (hub2, ([] : List (Lanes.Runtime.ReqId × List WebSocket.Message)), ([] : List Lanes.Runtime.ReqId), 0)
  let applyToConn (conn : WsConn S E Cmd C A L) :
      WsConn S E Cmd C A L × List WebSocket.Message :=
    if fullIds.contains conn.id then
      ({ conn with closed := true, closeCode := some 1013, closeReason := "topics full" }, [])
    else if laggedIds.contains conn.id then
      ({ conn with closed := true, closeCode := some 1012, closeReason := "lagged" }, [])
    else if conn.closed then (conn, [])
    else
      let frames := pushedFrames.foldl (fun acc (subId, fs) =>
        if subId == conn.id then acc ++ fs else acc) []
      (conn, frames)
  let applied := conns.map applyToConn
  (hub3, applied.map (·.1), applied.map (·.2), queriesRun)

end Loopback

end Lanes.Http
