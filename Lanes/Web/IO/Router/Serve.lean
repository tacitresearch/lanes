/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.IO.Cores
public import Lanes.Web.IO.Router.Run
public import Lanes.Web.Http.Router.Serving
public import Std.Sync.Mutex

/-! Serving a `Router` on per-core event loops (`Site.serveBackend`, `Site.serve`): the shell that performs what `Serving.step` decides. -/

public section

namespace Lanes.Http

open Lanes.Db Std.Async
open Lanes.Runtime (ReqId)

universe v

/-- Cross-core 64-shard rate-limit table backed by `Std.Mutex`. Concurrent requests for different
keys lock independent shards while requests for the same key share one exact token bucket across
all cores. -/
private structure ShardedLimiter where
  shards : Array (Std.Mutex (RateLimit.Table String))

private def ShardedLimiter.new : BaseIO ShardedLimiter := do
  let mut shards : Array (Std.Mutex (RateLimit.Table String)) := Array.mkEmpty RateLimit.shardCount
  for _ in [:RateLimit.shardCount] do
    shards := shards.push (← Std.Mutex.new {})
  return { shards }

private def ShardedLimiter.allow (lim : ShardedLimiter) (cfg : RateLimit.Table.Config)
    (key : String) (now_ms cost : Nat) : BaseIO Bool := do
  let idx := (RateLimit.shardOf key).val
  match lim.shards[idx]? with
  | none => return false
  | some mu =>
    mu.atomically do
      let tab ← get
      let (ok, tab') := RateLimit.Table.allow cfg tab key now_ms cost
      set tab'
      return ok

/-- Active stateless WebSocket connection callbacks on one core (closure over losable cursor
`state`, kept in `Type 0` like `Shell.sources`). -/
private structure WsActive where
  onAttached : BaseIO Unit
  deliver : Nat → WebSocket.Session.Incoming → BaseIO Unit
  pollWatch : BaseIO Unit
  onClosed : BaseIO Unit

/-- Per-core IO entry for one active coalesced WebSocket topic `(endpoint, topic)`, kept in
`Type 0` like `WsActive` and `Shell.sources`. -/
private structure TopicEntry where
  reqId : ReqId
  runPoll : ReqId → Int64 → (Option (List WsTopicBatch) → BaseIO Unit) → BaseIO Unit
  deliver : Std.HashMap ReqId (WsTopicBatch → BaseIO Unit) := {}
  inFlight : Bool := false
  pendingPoll : Bool := false

/-- Per-core IO entry for one active announcement-driven `WsWatch.changes` topic
`(endpoint, topic)`, kept in `Type 0` like `TopicEntry`. -/
private structure ChangeTopicEntry where
  reqId : ReqId
  runChanges : ReqId → List Db.Change → (Option (List WebSocket.Message) → BaseIO Unit) → BaseIO Unit
  deliver : Std.HashMap ReqId (Option (Nat × List Db.Change × List WebSocket.Message) → BaseIO Unit) := {}
  onLost : List WebSocket.Message
  inFlight : Bool := false
  pendingPoll : Bool := false
  gen : Nat := 0

/-- Per-core `WsTopic.ChangeHub` paired with a bounded recent-announcement history ring
(capped at `WsTopic.Config.ring_max`) and per-topic `drainedEpochs` under one mutex so
`onConnect` → `wsAttached` replay and drain-time target snapshotting are atomic and race-free. -/
private structure CoreChanges where
  hub : WsTopic.ChangeHub := {}
  epoch : Nat := 0
  /-- Oldest announcement epoch retained in `history` (inclusive), or `epoch + 1` if empty. -/
  oldest : Nat := 1
  history : Array (Nat × Db.Heard) := #[]
  /-- Highest announcement epoch already drained by each active topic's shared `pollChangeTopic`. -/
  drainedEpochs : Std.HashMap WsTopic.TopicKey Nat := {}

private def CoreChanges.pushTopic (cap : Nat) (hub : WsTopic.ChangeHub) (key : WsTopic.TopicKey)
    (hs : Array Db.Heard) : WsTopic.ChangeHub :=
  match hub.topic? key with
  | none => hub
  | some t =>
    let q' := hs.foldl (fun q h => q.push cap h) t.queue
    { topics := WsTopic.ChangeHub.upsertTopic key { t with queue := q' } hub.topics }

namespace PublicSnapshot

abbrev Key := String × List String

structure Entry where
  generation : Nat
  expires : Nat
  response : Option Response := none

structure Cache where
  next : Nat := 0
  entries : Std.HashMap Key Entry := {}

inductive Lookup where
  | refresh (generation : Nat)
  | wait (generation : Nat)
  | hit (response : Response)

/-- Allocate a generation even when a failed refresh is replaced in the same millisecond.
Read the clock under the lock so time spent acquiring it cannot extend eligibility. -/
def acquire (cache : Std.Mutex Cache) (key : Key) (clock : BaseIO Nat)
    (windowMs : Nat := 1000) : BaseIO Lookup :=
  cache.atomically do
    let state ← get
    let now ← clock
    if let some entry := state.entries[key]? then
      if now < entry.expires then
        return match entry.response with
          | none => .wait entry.generation
          | some r => .hit r
    let generation := state.next
    let expires := now + min 5000 (max 1 windowMs)
    set ({ next := generation + 1, entries := state.entries.insert key { generation, expires } } : Cache)
    return .refresh generation

def complete (cache : Std.Mutex Cache) (key : Key) (generation : Nat)
    (result : Option Response) : BaseIO Unit :=
  cache.atomically do
    let state ← get
    if let some entry := state.entries[key]? then
      if entry.generation == generation && entry.response.isNone then
        let entries := match result with
          | some r => state.entries.insert key { entry with response := some r }
          | none => state.entries.erase key
        set { state with entries }

inductive Poll where
  | pending
  | lost
  | ready (response : Response)

def poll (cache : Std.Mutex Cache) (key : Key) (generation : Nat) (clock : BaseIO Nat) :
    BaseIO Poll :=
  cache.atomically do
    let some entry := (← get).entries[key]? | return .lost
    let now ← clock
    if entry.generation != generation || now ≥ entry.expires then return .lost
    return match entry.response with
      | some r => .ready r
      | none => .pending

end PublicSnapshot

/-- Whether the answer of an endpoint that declares a public freshness (checked where the snapshot
is looked up) may be shared: a `200` of at most 1 MiB whose headers are only those `Cache.answer`
writes and the listed metadata, so it sets no cookie. -/
private def shareable (spec : PublicSnapshot) (r : Response) : Bool :=
  r.status == 200 && r.body.size ≤ 1048576 &&
    r.headers.all (fun (k, _) => k == "content-type" || k == "cache-control" || k == "etag" ||
      k == "vary" || (k.startsWith "x-" && spec.metadata.contains k))

/-- What a core of a router server holds in IO beside `Serving.State`: its store driver, shared
cross-core sharded rate limiters, the work it sent off the core by request, the sources of the
streams it holds, and active WebSocket cursors. -/
private structure Shell (S E : Type) [DbState S] (Cmd : Type → Type v) (C A : Type)
    (L : Type → Type) where
  cfg : Serving.Config S E Cmd C A L
  driver : Cores.Driver S E Cmd
  opts : RouterOptions C A L
  /-- The process memory, which every core of the process steps. -/
  cell : MemCell L
  samples : Std.Mutex PublicSnapshot.Cache
  /-- At most one entry per admitted request. Never move request callbacks between cores. -/
  sampling : IO.Ref (Std.HashMap ReqId (PublicSnapshot.Key × Nat))
  live : Option Live.Shell
  place : Cores.Place
  topLimiter : Option ShardedLimiter
  mountLimiters : Std.HashMap String ShardedLimiter
  state : IO.Ref Serving.State
  /-- What cancels the work each request or stream has off the core. -/
  away : IO.Ref (Std.HashMap ReqId (BaseIO Unit))
  /-- Steps the source of each stream on the core. -/
  sources : IO.Ref (Std.HashMap ReqId (BaseIO Serving.Stepped))
  /-- Active upgraded WebSocket connections on this core, keyed by their upgrade `ReqId`. -/
  ws : IO.Ref (Std.HashMap ReqId WsActive)
  /-- Pure bounded topic hub for `WsWatch.topic` subscriptions on this core. -/
  wsTopics : IO.Ref WsTopic.Hub
  /-- Per-topic synthetic `ReqId`, `poll` runner, subscriber delivery callbacks, and single-flight flags. -/
  topicMeta : IO.Ref (Std.HashMap WsTopic.TopicKey TopicEntry)
  /-- Per-core `ChangeHub` + bounded announcement history ring shared with `heard.listen` via `Std.Mutex`. -/
  wsChanges : Std.Mutex CoreChanges
  /-- Per-topic synthetic `ReqId`, `onChanges` runner, `onLost` frames, and single-flight flags. -/
  changeMeta : IO.Ref (Std.HashMap WsTopic.TopicKey ChangeTopicEntry)
  /-- Announcement epoch captured when a WebSocket upgrade request enters (`onConnect` start),
  consumed when `.wsUpgrade` constructs `WsActive` (or erased on answer/release/cancel). -/
  wsConnectEpochs : IO.Ref (Std.HashMap ReqId Nat)
  /-- Monotonic counter for synthetic per-core topic `ReqId`s disjoint from socket `ReqId`s. -/
  nextTopicId : IO.Ref Nat
  /-- Monotonic announcement counter bumped by `opts.announcements` to trigger WS `watch` queries. -/
  wsEpoch : IO.Ref Nat
  lastWsEpoch : IO.Ref Nat
  lastWsPollMs : IO.Ref Nat

variable {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}

private def Shell.moment (sh : Shell S E Cmd C A L) : BaseIO Moment := do
  let now ← sh.place.wall_ms
  let seed := match ← (Random.randomUInt64).toBaseIO with
    | .ok s => s
    | .error _ => 0
  return { now_ms := now, seed }

/-- Allocate a synthetic per-core `ReqId` disjoint from normal connection `ReqId`s so that
disconnecting one subscriber never cancels the shared topic watch query. -/
private def Shell.allocTopicReqId (sh : Shell S E Cmd C A L) : BaseIO ReqId := do
  let seq ← sh.nextTopicId.modifyGet fun n => (n, n + 1)
  return (1 <<< 61) + sh.place.index * Lanes.Runtime.idSpan + seq

/-- Cancel any in-flight store query and offloaded work for socket `id`. Idempotent. -/
private def Shell.cancelWs (sh : Shell S E Cmd C A L) (id : ReqId) : BaseIO Unit := do
  sh.driver.cancel id
  if let some cancel ← sh.away.modifyGet fun m => (m[id]?, m.erase id) then cancel

private def Shell.performTopicActions (sh : Shell S E Cmd C A L) (key : WsTopic.TopicKey)
    (acts : List WsTopic.Action) : BaseIO Unit := do
  for act in acts do
    match act with
    | .push subId c frames =>
      if (← sh.ws.get).contains subId then
        if let some entry := (← sh.topicMeta.get)[key]? then
          if let some deliverBatch := entry.deliver[subId]? then
            deliverBatch { cursor := c, frames }
    | .lagged subId =>
      sh.topicMeta.modify fun m =>
        match m[key]? with
        | some entry => m.insert key { entry with deliver := entry.deliver.erase subId }
        | none => m
      sh.ws.modify (·.erase subId)
      sh.cancelWs subId
      sh.place.wsPush subId (.close 1012 "lagged")
    | .full subId =>
      sh.ws.modify (·.erase subId)
      sh.cancelWs subId
      sh.place.wsPush subId (.close 1013 "topics full")

private def Shell.leaveTopic (sh : Shell S E Cmd C A L) (key : WsTopic.TopicKey) (id : ReqId) :
    BaseIO Unit := do
  let erased ← sh.wsTopics.modifyGet fun hub =>
    let (hub', erased) := hub.leave key id
    (erased, hub')
  if erased then
    if let some entry ← sh.topicMeta.modifyGet fun m => (m[key]?, m.erase key) then
      sh.driver.cancel entry.reqId
  else
    sh.topicMeta.modify fun m =>
      match m[key]? with
      | some entry => m.insert key { entry with deliver := entry.deliver.erase id }
      | none => m

/-- Run one shared single-flight `poll` query for topic `key` on this core. -/
private partial def Shell.pollTopic (sh : Shell S E Cmd C A L) (key : WsTopic.TopicKey) :
    BaseIO Unit := do
  let some entry := (← sh.topicMeta.get)[key]? | return
  let some topic := (← sh.wsTopics.get).topic? key | return
  if entry.inFlight then
    sh.topicMeta.modify fun m =>
      match m[key]? with
      | some cur => m.insert key { cur with pendingPoll := true }
      | none => m
    return
  sh.topicMeta.modify fun m =>
    match m[key]? with
    | some cur => m.insert key { cur with inFlight := true, pendingPoll := false }
    | none => m
  entry.runPoll entry.reqId topic.headCursor fun batches? => do
    match (← sh.topicMeta.get)[key]? with
    | some cur => if cur.reqId != entry.reqId then return
    | none => return
    if let some batches := batches? then
      let acts ← sh.wsTopics.modifyGet fun hub =>
        let (hub', acts) := hub.applyPoll sh.opts.wsTopics key batches
        (acts, hub')
      sh.performTopicActions key acts
      if ((← sh.wsTopics.get).topic? key).isNone then
        if let some m ← sh.topicMeta.modifyGet fun mp =>
          match mp[key]? with
          | some cur => if cur.reqId == entry.reqId then (some cur, mp.erase key) else (none, mp)
          | none => (none, mp) then
          sh.driver.cancel m.reqId
        return
    let repoll ← sh.topicMeta.modifyGet fun m =>
      match m[key]? with
      | some cur =>
        if cur.reqId == entry.reqId then
          (cur.pendingPoll, m.insert key { cur with inFlight := false, pendingPoll := false })
        else
          (false, m)
      | none => (false, m)
    if repoll then
      sh.pollTopic key

private def Shell.leaveChangeTopic (sh : Shell S E Cmd C A L) (key : WsTopic.TopicKey) (id : ReqId) :
    BaseIO Unit := do
  let erased ← sh.wsChanges.atomically do
    let st ← get
    let (hub', erased) := st.hub.leave key id
    let drained' := if erased then st.drainedEpochs.erase key else st.drainedEpochs
    set { st with hub := hub', drainedEpochs := drained' }
    return erased
  if erased then
    if let some entry ← sh.changeMeta.modifyGet fun m => (m[key]?, m.erase key) then
      sh.driver.cancel entry.reqId
  else
    sh.changeMeta.modify fun m =>
      match m[key]? with
      | some entry => m.insert key { entry with deliver := entry.deliver.erase id }
      | none => m

private def Shell.failClosedChangeTargets (sh : Shell S E Cmd C A L) (key : WsTopic.TopicKey)
    (onLost : List WebSocket.Message) (targets : List ReqId) : BaseIO Unit := do
  if onLost.isEmpty then
    for subId in targets do
      if (← sh.ws.get).contains subId then
        sh.leaveChangeTopic key subId
        sh.ws.modify (·.erase subId)
        sh.cancelWs subId
        sh.place.wsPush subId (.close 1012 "lagged")
  else
    let deliverMap := match (← sh.changeMeta.get)[key]? with
      | some cur => cur.deliver
      | none => {}
    let active ← sh.ws.get
    for subId in targets do
      if active.contains subId then
        if let some deliverFn := deliverMap[subId]? then
          deliverFn none

/-- Run one shared single-flight `onChanges` query for `WsWatch.changes` topic `key` on this core.
Snapshots the eligible subscriber `targets` at drain time so subscribers joining while `onChanges`
is in flight never receive older row values after their newer `onConnect` snapshot. -/
private partial def Shell.pollChangeTopic (sh : Shell S E Cmd C A L) (key : WsTopic.TopicKey) :
    BaseIO Unit := do
  let some entry := (← sh.changeMeta.get)[key]? | return
  if entry.inFlight then
    sh.changeMeta.modify fun m =>
      match m[key]? with
      | some cur => m.insert key { cur with pendingPoll := true }
      | none => m
    return
  let (drained, targets) ← sh.wsChanges.atomically do
    let st ← get
    let (hub', q) := st.hub.drain key
    let targets := hub'.subIds key
    let drained' := if (hub'.topic? key).isSome then st.drainedEpochs.insert key st.epoch else st.drainedEpochs
    set { st with hub := hub', drainedEpochs := drained' }
    return (q, targets)
  match drained with
  | .ready [] => return
  | .lost =>
    sh.failClosedChangeTargets key entry.onLost targets
    return
  | .ready cs =>
    let qGen ← sh.changeMeta.modifyGet fun m =>
      match m[key]? with
      | some cur =>
        let g := cur.gen + 1
        (g, m.insert key { cur with inFlight := true, pendingPoll := false, gen := g })
      | none => (0, m)
    entry.runChanges entry.reqId cs fun frames? => do
      let some curEntry := (← sh.changeMeta.get)[key]? | return
      if curEntry.reqId != entry.reqId then return
      match frames? with
      | some frames =>
        let active ← sh.ws.get
        for subId in targets do
          if active.contains subId then
            if let some deliverFn := curEntry.deliver[subId]? then
              deliverFn (some (qGen, cs, frames))
      | none =>
        sh.failClosedChangeTargets key entry.onLost targets
      let repoll ← sh.changeMeta.modifyGet fun m =>
        match m[key]? with
        | some cur =>
          if cur.reqId == entry.reqId then
            (cur.pendingPoll, m.insert key { cur with inFlight := false, pendingPoll := false })
          else
            (false, m)
        | none => (false, m)
      let hasMore ← sh.wsChanges.atomically do
        match (← get).hub.topic? key with
        | some t => return !t.queue.isEmpty
        | none => return false
      if repoll || hasMore then
        sh.pollChangeTopic key

/-- Run `work` off the core for `id`, cancellable until it is told. -/
private def Shell.offload {γ : Type} (sh : Shell S E Cmd C A L) (id : ReqId) (work : IO γ)
    (told : Except Serving.Lost γ → BaseIO Unit) : BaseIO Unit := do
  let out ← IO.mkRef (none : Option γ)
  Lanes.Runtime.offloadKept sh.place.offloadCancellable (fun cancel => sh.away.modify (·.insert id cancel))
      (sh.away.modify (·.erase id)) (do out.set (some (← work))) fun t => do
    match t with
    | .done () =>
      match ← out.get with
      | some g => told (.ok g)
      | none => told (.error .failed)
    | .failed => told (.error .failed)
    | .expired => told (.error .expired)
    | .stopped | .refused => told (.error .refused)

/-- Run a generic `RouteM.Of S E Cmd C A L α` on this core's driver/offload pool and deliver its
result (or `none` on offload loss) to `done`. -/
private partial def Shell.runWsM.{u} {α : Type u} (sh : Shell S E Cmd C A L) (id : ReqId)
    (kind : String) (request : Request) (prog : RouteM.Of S E Cmd C A L α)
    (done : Option α → BaseIO Unit) : BaseIO Unit := do
  match prog with
  | .done a => done (some a)
  | .query q k =>
    sh.driver.query id kind (← sh.moment) q fun o => sh.runWsM id kind request (k o) done
  | .txn c k =>
    sh.driver.txn id (← sh.moment) c fun o => sh.runWsM id kind request (k o) done
  | .watch q k =>
    match sh.driver.watchQuery with
    | some watch => watch id kind (← sh.moment) q fun o => sh.runWsM id kind request (k o) done
    | none => done none
  | .call req deadline_ms k =>
    sh.offload id (sh.opts.call req deadline_ms) fun
      | .ok reply => sh.runWsM id kind request (k reply) done
      | .error .refused => done none
      | .error .failed | .error .expired => sh.runWsM id kind request (k .unknown) done
  | .offload op k =>
    let work := execOffloadIO (mintLiveToken sh.live request) sh.cell op
    if Serving.offCore (S := S) (E := E) (Cmd := Cmd) (C := C) (A := A) (L := L) (.offload op) then
      sh.offload id work fun
        | .ok g => sh.runWsM id kind request (k g) done
        | .error _ => done none
    else
      match ← work.toBaseIO with
      | .ok g => sh.runWsM id kind request (k g) done
      | .error _ => done none

private partial def Shell.mkWsActive (sh : Shell S E Cmd C A L) (id : ReqId) (name : String)
    (wsProg : WsProgram S E Cmd C A L) (connectEpoch : Option Nat) : BaseIO WsActive := do
  let stateRef ← IO.mkRef wsProg.init
  let busyRef ← IO.mkRef false
  let pendingWatchRef ← IO.mkRef false
  let pendingMsgRef ← IO.mkRef (none : Option (Nat × WebSocket.Message))
  let pendingTopicBatchesRef ← IO.mkRef ([] : List WsTopicBatch)
  let onClosed : BaseIO Unit := do
    pendingTopicBatchesRef.set []
    match wsProg.watch with
    | .topic tw => sh.leaveTopic (name, tw.topic) id
    | .changes cw => sh.leaveChangeTopic (name, cw.topic) id
    | .none | .perSocket _ => pure ()
  let rec runTurn (task : Option (Nat × WebSocket.Message)) : BaseIO Unit := do
    let finishTurn : BaseIO Unit := do
      if !(← sh.ws.get).contains id then
        busyRef.set false
        return
      match ← pendingMsgRef.modifyGet fun m => (m, none) with
      | some item => runTurn (some item)
      | none =>
        if ← pendingWatchRef.modifyGet fun p => (p, false) then
          runTurn none
        else
          busyRef.set false
    match task with
    | none =>
      if let .perSocket watch := wsProg.watch then
        let cur ← stateRef.get
        sh.driver.query id (name ++ ".watch") (← sh.moment) (watch cur) fun
          | .ok (nextState, frames) => do
            if (← sh.ws.get).contains id then
              stateRef.set nextState
              for m in frames do sh.place.wsPush id m.push
            finishTurn
          | .aborted _ | .failed _ | .unknown _ => finishTurn
      else
        finishTurn
    | some (index, msg) =>
      let cur ← stateRef.get
      let dummyReq : Request := { method := .get, path := [] }
      sh.runWsM id (name ++ ".ws") dummyReq (wsProg.onMessage cur msg) fun
        | none => do
          busyRef.set false
          onClosed
          sh.ws.modify (·.erase id)
          sh.cancelWs id
          sh.place.wsAnswer id index (.close WebSocket.internalError "")
        | some (.reply nextState frames) => do
          if !(← sh.ws.get).contains id then
            pendingTopicBatchesRef.set []
            busyRef.set false
            return
          for m in frames do sh.place.wsPush id m.push
          let finalState ← match wsProg.watch with
            | .topic tw =>
              let deferred ← pendingTopicBatchesRef.modifyGet fun qs => (qs, [])
              let echoed? := tw.cursorOf nextState
              let mut st := nextState
              for b in deferred do
                let alreadyEchoed := match echoed? with
                  | some ec => !(ec < b.cursor)
                  | none => false
                if !alreadyEchoed then
                  st := tw.advance st b.cursor
                  for m in b.frames do sh.place.wsPush id m.push
              if let some c := tw.cursorOf st then
                sh.wsTopics.modify fun hub => hub.advanceSub (name, tw.topic) id c
              pure st
            | .none | .perSocket _ | .changes _ => pure nextState
          stateRef.set finalState
          sh.place.wsAnswer id index .ok
          sh.wsEpoch.modify (· + 1)
          finishTurn
        | some (.close code reason frames) => do
          busyRef.set false
          for m in frames do sh.place.wsPush id m.push
          onClosed
          sh.ws.modify (·.erase id)
          sh.cancelWs id
          sh.place.wsAnswer id index (.close code reason)
  let deliver (index : Nat) (incoming : WebSocket.Session.Incoming) : BaseIO Unit := do
    match incoming with
    | .closed _ =>
      onClosed
      sh.ws.modify (·.erase id)
      sh.cancelWs id
      sh.place.wsAnswer id index .ok
    | .text s =>
      let busy ← busyRef.modifyGet fun b => (b, true)
      if busy then pendingMsgRef.set (some (index, .text s))
      else runTurn (some (index, .text s))
    | .binary b =>
      let busy ← busyRef.modifyGet fun b => (b, true)
      if busy then pendingMsgRef.set (some (index, .binary b))
      else runTurn (some (index, .binary b))
  let pollWatch : BaseIO Unit := do
    if let .perSocket _ := wsProg.watch then
      let busy ← busyRef.modifyGet fun b => (b, true)
      if busy then pendingWatchRef.set true
      else runTurn none
  let onAttached : BaseIO Unit := do
    for m in wsProg.initialSend do sh.place.wsPush id m.push
    if let .topic tw := wsProg.watch then
      let key : WsTopic.TopicKey := (name, tw.topic)
      let changeCount ← sh.wsChanges.atomically (return (← get).hub.topics.length)
      let cfgForTopic := { sh.opts.wsTopics with
        topics_max := sh.opts.wsTopics.topics_max - changeCount }
      let acts ← sh.wsTopics.modifyGet fun hub =>
        let (hub', acts) := hub.join cfgForTopic key id tw.initCursor
        (acts, hub')
      let rejected := acts.any fun | .lagged _ | .full _ => true | .push _ _ _ => false
      let hub ← sh.wsTopics.get
      if !rejected && (hub.topic? key).isSome then
        let deliverBatch : WsTopicBatch → BaseIO Unit := fun b => do
          if ← busyRef.get then
            let q ← pendingTopicBatchesRef.modifyGet fun qs =>
              let qs' := qs ++ [b]
              (qs', qs')
            if q.length > sh.opts.wsTopics.ring_max ||
                WsTopic.ringBytes q > sh.opts.wsTopics.ringBytes_max ||
                WsTopic.ringFrames q > sh.opts.wsTopics.ringFrames_max then
              onClosed
              sh.ws.modify (·.erase id)
              sh.cancelWs id
              sh.place.wsPush id (.close 1012 "lagged")
          else
            stateRef.modify fun s => tw.advance s b.cursor
            for m in b.frames do sh.place.wsPush id m.push
        match (← sh.topicMeta.get)[key]? with
        | some entry =>
          sh.topicMeta.modify fun m =>
            m.insert key { entry with deliver := entry.deliver.insert id deliverBatch }
        | none =>
          let topicReqId ← sh.allocTopicReqId
          let kind := name ++ ".watch"
          let entry : TopicEntry := {
            reqId := topicReqId
            runPoll := fun reqId cursor done => do
              sh.driver.query reqId kind (← sh.moment) (tw.poll cursor) fun
                | .ok batches => done (some batches)
                | .aborted _ | .failed _ | .unknown _ => done none
            deliver := ({} : Std.HashMap ReqId (WsTopicBatch → BaseIO Unit)).insert id deliverBatch }
          sh.topicMeta.modify fun m => m.insert key entry
      sh.performTopicActions key acts
    if let .changes cw := wsProg.watch then
      if sh.opts.announcements.isNone then
        for m in cw.onLost do
          sh.place.wsPush id m.push
        sh.ws.modify (·.erase id)
        sh.cancelWs id
        sh.place.wsPush id (.close 1012 "lagged")
      else
        let key : WsTopic.TopicKey := (name, cw.topic)
        let cursorCount := (← sh.wsTopics.get).topics.length
        let cfgForChanges := { sh.opts.wsTopics with
          topics_max := sh.opts.wsTopics.topics_max - cursorCount }
        let joinRes ← sh.wsChanges.atomically do
          let st ← get
          let existed := (st.hub.topic? key).isSome
          let (hub', ok) := st.hub.join cfgForChanges key id
          if !ok then
            return (none : Option (Sum Bool WsTopic.ChangeQueue))
          if !existed then
            -- First subscriber on this core: replay `ep > connectEpoch` into the new topic's queue
            let mut hubFinal := hub'
            let mut replayed := false
            let mut initDrained := st.epoch
            match connectEpoch with
            | none =>
              hubFinal := CoreChanges.pushTopic sh.opts.wsTopics.changes_max hubFinal key
                #[.lost (Db.Version.ofCount 0)]
              replayed := true
            | some cEp =>
              initDrained := cEp
              if st.epoch > cEp then
                if cEp + 1 < st.oldest then
                  hubFinal := CoreChanges.pushTopic sh.opts.wsTopics.changes_max hubFinal key
                    #[.lost (Db.Version.ofCount 0)]
                  replayed := true
                else
                  let missed := st.history.filterMap fun (ep, h) =>
                    if ep > cEp then some h else none
                  if !missed.isEmpty then
                    hubFinal := CoreChanges.pushTopic sh.opts.wsTopics.changes_max hubFinal key missed
                    replayed := true
            set { st with hub := hubFinal, drainedEpochs := st.drainedEpochs.insert key initDrained }
            return some (.inl replayed)
          else
            -- Existing topic: DO NOT push into shared ChangeQueue; compute subscriber-private catch-up
            -- covering `connectEpoch < ep ≤ drainedEp` only.
            let drainedEp := (st.drainedEpochs[key]?).getD st.epoch
            let catchup : WsTopic.ChangeQueue := match connectEpoch with
              | none => .lost
              | some cEp =>
                if drainedEp > cEp then
                  if cEp + 1 < st.oldest then .lost
                  else
                    st.history.foldl (fun q (ep, h) =>
                      if ep > cEp && ep ≤ drainedEp then q.push sh.opts.wsTopics.changes_max h
                      else q) WsTopic.ChangeQueue.empty
                else
                  .ready []
            set { st with hub := hub' }
            return some (.inr catchup)
        match joinRes with
        | none =>
          sh.ws.modify (·.erase id)
          sh.cancelWs id
          sh.place.wsPush id (.close 1013 "topics full")
        | some outcome =>
          let catchingUpRef ← IO.mkRef false
          let minSafeGenRef ← IO.mkRef (0 : Nat)
          let pendingChangesRef ← IO.mkRef WsTopic.ChangeQueue.empty
          let catchupFuelRef ← IO.mkRef (4 : Nat)
          let catchupEpochRef ← IO.mkRef (0 : Nat)
          let failClosedSelf : BaseIO Unit := do
            catchupEpochRef.modify (· + 1)
            catchingUpRef.set false
            pendingChangesRef.set WsTopic.ChangeQueue.empty
            minSafeGenRef.set 0
            if (← sh.ws.get).contains id then
              if cw.onLost.isEmpty then
                sh.leaveChangeTopic key id
                sh.ws.modify (·.erase id)
                sh.cancelWs id
                sh.place.wsPush id (.close 1012 "lagged")
              else
                for m in cw.onLost do sh.place.wsPush id m.push
          let rec runCatchup : Nat → List Db.Change → BaseIO Unit
            | 0, _ => failClosedSelf
            | fuel + 1, cs => do
              let myEp ← catchupEpochRef.modifyGet fun e => (e + 1, e + 1)
              catchingUpRef.set true
              catchupFuelRef.set fuel
              sh.driver.query id (name ++ ".catchup") (← sh.moment) (cw.onChanges cs) fun
                | .ok (some frames) => do
                  if (← catchupEpochRef.get) != myEp then return
                  if !(← sh.ws.get).contains id then
                    catchingUpRef.set false
                    pendingChangesRef.set WsTopic.ChangeQueue.empty
                    return
                  for m in frames do sh.place.wsPush id m.push
                  let nextQ ← pendingChangesRef.modifyGet fun q => (q, WsTopic.ChangeQueue.empty)
                  match nextQ with
                  | .lost => failClosedSelf
                  | .ready [] =>
                    let curGen := ((← sh.changeMeta.get)[key]?).map (·.gen) |>.getD 0
                    minSafeGenRef.set (curGen + 1)
                    catchingUpRef.set false
                  | .ready moreCs =>
                    runCatchup fuel moreCs
                | .ok none | .aborted _ | .failed _ | .unknown _ => do
                  if (← catchupEpochRef.get) != myEp then return
                  failClosedSelf
          let deliverFrames : Option (Nat × List Db.Change × List WebSocket.Message) → BaseIO Unit
            | none => failClosedSelf
            | some (qGen, cs, frames) => do
              if ← catchingUpRef.get then
                let q' ← pendingChangesRef.modifyGet fun q =>
                  let q1 := q.push sh.opts.wsTopics.changes_max (.commit (Db.Version.ofCount 0) cs)
                  (q1, q1)
                if let .lost := q' then
                  failClosedSelf
              else if qGen < (← minSafeGenRef.get) then
                -- Shared query started before catch-up finished, so its snapshot may be older;
                -- re-query its changed keys strictly after our catch-up snapshot.
                let fuel ← catchupFuelRef.get
                runCatchup fuel cs
              else
                for m in frames do sh.place.wsPush id m.push
          match (← sh.changeMeta.get)[key]? with
          | some entry =>
            sh.changeMeta.modify fun m =>
              m.insert key { entry with deliver := entry.deliver.insert id deliverFrames }
          | none =>
            let topicReqId ← sh.allocTopicReqId
            let kind := name ++ ".watch"
            let entry : ChangeTopicEntry := {
              reqId := topicReqId
              runChanges := fun reqId cs done => do
                sh.driver.query reqId kind (← sh.moment) (cw.onChanges cs) fun
                  | .ok (some frames) => done (some frames)
                  | .ok none | .aborted _ | .failed _ | .unknown _ => done none
              deliver := ({} : Std.HashMap ReqId (Option (Nat × List Db.Change × List WebSocket.Message) → BaseIO Unit)).insert id deliverFrames
              onLost := cw.onLost }
            sh.changeMeta.modify fun m => m.insert key entry
          match outcome with
          | .inl needPoll =>
            if needPoll then
              sh.pollChangeTopic key
          | .inr (.ready []) => pure ()
          | .inr .lost => failClosedSelf
          | .inr (.ready catchupCs) => runCatchup 4 catchupCs
  return { onAttached, deliver, pollWatch, onClosed }

mutual

/-- Tell the core's step `input` and perform what it says; the answer to a pull, if it was one. -/
private partial def Shell.feed (sh : Shell S E Cmd C A L) (input : Serving.Input S E Cmd C A L) :
    BaseIO (Option Stream.Part) := do
  let (state, effects) := Serving.step sh.cfg (← sh.state.get) input
  sh.state.set state
  sh.performAll effects

private partial def Shell.performAll (sh : Shell S E Cmd C A L) :
    List (Serving.Effect S E Cmd C A L) → BaseIO (Option Stream.Part)
  | [] => pure none
  | e :: rest => do
    let first ← sh.perform e
    let later ← sh.performAll rest
    return first <|> later

private partial def Shell.perform (sh : Shell S E Cmd C A L) :
    Serving.Effect S E Cmd C A L → BaseIO (Option Stream.Part)
  | .answer id response => do
    sh.wsConnectEpochs.modify (·.erase id)
    sh.place.answer (id, response)
    return none
  | .checkLimit id target cfg key now_ms cost => do
    let lim? := match target with
      | .top => sh.topLimiter
      | .mount name => sh.mountLimiters[name]?
    let ok ← match lim? with
      | some lim => lim.allow cfg key now_ms cost
      | none => pure false
    sh.feed (.limitChecked id ok)
  | .ask id ask k offCore => do
    if let some (request, kind) := (← sh.state.get).running[id]? then
      sh.ask id request kind ask k offCore
    return none
  | .subscribe id request offCore => do
    match sh.live with
    | none => discard <| sh.feed (.lost id .failed)
    | some runner =>
      if offCore then
        sh.offload id (runner.handleSub request) fun
          | .ok response => discard <| sh.feed (.subscribed id response)
          | .error why => discard <| sh.feed (.lost id why)
      else
        match ← (runner.handleSub request).toBaseIO with
        | .ok response => discard <| sh.feed (.subscribed id response)
        | .error _ => discard <| sh.feed (.lost id .failed)
    return none
  | .reply part => return some part
  | .livePull id head index after => do
    match sh.live with
    | some runner => return some ((← runner.pull head id index after).getD .cut)
    | none => return some .cut
  | .hold id source => do
    sh.sources.modify (·.insert id (← sh.source id source))
    return none
  | .step id => do
    match (← sh.sources.get)[id]? with
    | some next => sh.feed (.stepped id (← next))
    | none => sh.feed (.stepped id .ended)
  | .wake id => do
    sh.place.wakeStream id
    return none
  | .release id => do
    sh.driver.cancel id
    sh.sampling.modify (·.erase id)
    sh.sources.modify (·.erase id)
    sh.wsConnectEpochs.modify (·.erase id)
    if let some cancel ← sh.away.modifyGet fun m => (m[id]?, m.erase id) then cancel
    if let some runner := sh.live then runner.disconnect id
    return none
  | .wsUpgrade id wsProg => do
    let connectEpoch ← sh.wsConnectEpochs.modifyGet fun m => (m[id]?, m.erase id)
    let active ← sh.mkWsActive id wsProg.name wsProg connectEpoch
    sh.ws.modify (·.insert id active)
    sh.place.wsConfigure id wsProg.config
    sh.place.answer (id, WebSocket.accept wsProg.protocol)
    return none

private partial def Shell.ask (sh : Shell S E Cmd C A L) (id : ReqId) (request : Request)
    (kind : String) :
    {γ : Type} → Db.Workflow.Ask (QueryM S E) Cmd (OffloadOp L) E C A γ →
    (γ → Serving.RouteM S E Cmd C A L) → Bool → BaseIO Unit
  | _, .query q, k, _ => do
    -- Serving has already routed and checked policy and limits. Never intercept
    -- commands, authentication queries, or reads for callers sending credentials.
    let key := (kind, request.path)
    let spec? := sh.opts.publicSnapshots.find? fun spec => spec.endpoint == kind && spec.path == request.path
    let some spec := spec?.filter (fun _ => request.method == .get && request.query.isEmpty && request.body.isEmpty &&
      -- A conditional request is answered by its own run, which `Cache.answer` revalidates: a
      -- snapshot would give it a full `200`, and a `304` it led would not be shareable.
      !request.headers.any (fun (name, _) =>
        ["cookie", "authorization", "cache-control", "if-none-match"].contains name) &&
      ((sh.cfg.router.route request).endpoint.any fun ep =>
        ep.name == kind && ep.auth == .anon && ep.allowHead && ep.cors.isNone &&
          ep.policy.cache.any (·.isPublic))) | do
      sh.driver.query id kind (← sh.moment) q fun o => discard <| sh.feed (.resumed id (k o))
      return
    match ← PublicSnapshot.acquire sh.samples key IO.monoMsNow spec.windowMs with
    | .hit hit => discard <| sh.feed (.resumed id (.done (.response hit)))
    | .wait generation => sh.sampling.modify (·.insert id (key, generation))
    | .refresh generation =>
      sh.driver.query id kind (← sh.moment) q fun o => do
        let next := k o
        let result := match next with
          | .done (.response r) =>
            if shareable spec r then
              some { r with headers := r.headers.map fun (name,v) =>
                (name, if name == "cache-control" then "no-store" else v) }
            else none
          | .done (.stream ..) | .done (.streamPull ..) | .done (.ws ..)
          | .query .. | .txn .. | .call .. | .watch .. | .offload .. => none
        PublicSnapshot.complete sh.samples key generation result
        discard <| sh.feed (.resumed id next)
  | _, .txn c, k, _ => do
    sh.driver.txn id (← sh.moment) c fun o => discard <| sh.feed (.resumed id (k o))
  | _, .watch q, k, _ => do
    match sh.driver.watchQuery with
    | some watch => watch id kind (← sh.moment) q fun o => discard <| sh.feed (.resumed id (k o))
    | none => discard <| sh.feed (.lost id .failed)
  | _, .call req deadline_ms, k, _ => do
    sh.offload id (sh.opts.call req deadline_ms) fun
      | .ok reply => discard <| sh.feed (.resumed id (k reply))
      | .error .refused => discard <| sh.feed (.lost id .refused)
      | .error .failed | .error .expired => discard <| sh.feed (.resumed id (k .unknown))
  | _, .offload op, k, offCore => do
    let work := execOffloadIO (mintLiveToken sh.live request) sh.cell op
    if offCore then
      sh.offload id work fun
        | .ok g => discard <| sh.feed (.resumed id (k g))
        | .error why => discard <| sh.feed (.lost id why)
    else
      match ← work.toBaseIO with
      | .ok g => discard <| sh.feed (.resumed id (k g))
      | .error _ => discard <| sh.feed (.lost id .failed)

/-- What steps `source` on the core for the stream of `id`: a step that needs work sends it off
the core, and the part it gives is the next step's. -/
private partial def Shell.source (sh : Shell S E Cmd C A L) (id : ReqId)
    (source : StreamSource C A) : BaseIO (BaseIO Serving.Stepped) := do
  let at_ ← IO.mkRef (some source.init)
  let back ← IO.mkRef (none : Option (Except Serving.Lost (Option (ByteArray × source.State))))
  return do
    match ← back.modifyGet fun b => (b, none) with
    | some (.ok (some (chunk, next))) =>
      at_.set (some next)
      return .part chunk
    | some (.ok none) => return .ended
    | some (.error _) => return .lost
    | none =>
      match ← at_.get with
      | none => return .ended
      | some state =>
        match source.step state with
        | .done => return .ended
        | .yield chunk next =>
          at_.set (some next)
          return .part chunk
        | step@(.call _ _ _) | step@(.compute _ _) =>
          at_.set none
          sh.offload id (evalPullStepIO sh.opts.call step) fun got => do
            back.set (some got)
            discard <| sh.feed (.worked id)
          -- Work refused is told before `offload` returns, while this pull is still asked: the
          -- `worked` fed then wakes nothing, so its outcome is this pull's answer. Left for a
          -- wake that never comes, the stream would be asked for nothing for ever.
          match ← back.modifyGet fun b => (b, none) with
          | some (.ok (some (chunk, next))) =>
            at_.set (some next)
            return .part chunk
          | some (.ok none) => return .ended
          | some (.error _) => return .lost
          | none => return .away

end

/-- Wait only for the same generation. A failed, cancelled or slow refresh cannot
serve a stale board. Each waiting request also retains its normal gate deadline. -/
private def Shell.finishSamples (sh : Shell S E Cmd C A L) : BaseIO Unit := do
  let waiting ← sh.sampling.get
  if waiting.isEmpty then return
  for (id, (key, generation)) in waiting do
    match ← PublicSnapshot.poll sh.samples key generation IO.monoMsNow with
    | .pending => continue
    | .ready r =>
      sh.sampling.modify (·.erase id)
      discard <| sh.feed (.resumed id (.done (.response r)))
    | .lost =>
      sh.sampling.modify (·.erase id)
      discard <| sh.feed (.lost id .refused)

/-- Re-run read-only `watch` queries for per-socket watches and active coalesced topics on this core. -/
private def Shell.pollWsWatches (sh : Shell S E Cmd C A L) : BaseIO Unit := do
  let active ← sh.ws.get
  for (_, slot) in active.toList do
    slot.pollWatch
  let topicKeys := (← sh.topicMeta.get).toList.map (·.1)
  for key in topicKeys do
    sh.pollTopic key
  let changeKeys := (← sh.changeMeta.get).toList.map (·.1)
  for key in changeKeys do
    sh.pollChangeTopic key

private def Shell.wsAttached (sh : Shell S E Cmd C A L) (id : ReqId) : BaseIO Unit := do
  if let some slot := (← sh.ws.get)[id]? then
    slot.onAttached

private def Shell.wsDeliver (sh : Shell S E Cmd C A L) (id : ReqId) (index : Nat)
    (incoming : WebSocket.Session.Incoming) : BaseIO Unit := do
  match (← sh.ws.get)[id]? with
  | some slot => slot.deliver index incoming
  | none => sh.place.wsAnswer id index (.close 1000 "")

private def Shell.wsClosed (sh : Shell S E Cmd C A L) (id : ReqId) : BaseIO Unit := do
  let slot? ← sh.ws.modifyGet fun m => (m[id]?, m.erase id)
  if let some slot := slot? then
    slot.onClosed
    sh.cancelWs id

/-- Serve a `Router S E Cmd C A L` on per-core event loops over an on-loop
`Cores.Backend S E Cmd`, which `Site.serve` makes of a store. Each core decides with
`Serving.step` and its shell performs what it says: `.query`, `.watch`, and `.txn` on the core's
`Driver`, `.call` and `.compute` off the core, live subscriptions and pulls on the live machine,
each stream's source stepped on the core, and stateless `Endpoint.ws` WebSocket sessions. Fails
closed at startup if two sub-routers share a name (`Router.subRoutersDistinct`) or any two mounted
endpoints do (`Router.duplicateNames`). The process keeps one copy of the application's `memory`
(`Mem.Kept`: a memory with the proof of what it keeps within; none by default), which every core
steps. It starts at `Mem.init`: every boot starts cold. -/
def Site.serveBackend (router : Router S E Cmd C A L)
    (backend : Cores.Backend S E Cmd)
    (opts : RouterOptions C A L := by exact {})
    (runLiveQuery : Option ({β : Type} → QueryM S E β → IO (Outcome E β)) := none)
    (memory : Mem.Kept L := by exact Mem.Kept.none) : Site where
  start _ wake := do
    unless router.subRoutersDistinct do
      throw (IO.userError
        s!"two sub-routers of one name in router: {", ".intercalate router.repeatedSubRouters}")
    let dups := router.duplicateNames
    unless dups.isEmpty do
      throw (IO.userError s!"duplicate endpoint names in router: {", ".intercalate dups}")
    let checkSession : Option (String → IO Bool) ← match router.liveCheckSession, runLiveQuery with
      | some checkQ, some runQ =>
        pure <| some fun sess => do
          match ← runQ (checkQ sess) with
          | .ok ok => return ok
          | .aborted _ => return false
          | .failed e => throw (IO.userError (toString (repr e)))
          | .unknown why => throw (IO.userError why)
      | some _, none =>
        throw (IO.userError "router.liveCheckSession requires a store (use Site.serve or pass runLiveQuery)")
      | none, _ => pure none
    let live : Option Live.Shell ←
      match opts.live.signing, opts.announcements with
      | some keys, some heard => pure (some (← Live.Shell.start (router.liveOptions opts.live) keys heard checkSession router.proxy))
      | some _, none | none, some _ | none, none => pure none
    if let some runner := live then runner.attachWake wake
    let topLimiter : Option ShardedLimiter ←
      if router.rateLimit.isSome then pure (some (← ShardedLimiter.new)) else pure none
    let mut mountLimiters : Std.HashMap String ShardedLimiter := {}
    for ep in router.endpoints do
      if ep.rateLimit.isSome && !mountLimiters.contains ep.subRouter then
        mountLimiters := mountLimiters.insert ep.subRouter (← ShardedLimiter.new)
    let wsEpoch ← IO.mkRef 0
    let coreChangeHubs ← Std.Mutex.new (#[] : Array (Std.Mutex CoreChanges))
    let stopWsListen : BaseIO Unit ← match opts.announcements with
      | some heard =>
        heard.listen fun h => do
          let hubs ← coreChangeHubs.atomically get
          let cap := max 1 opts.wsTopics.ring_max
          for hubMu in hubs do
            hubMu.atomically do
              let st ← get
              let ep' := st.epoch + 1
              let hist' :=
                if st.history.size ≥ cap then
                  (st.history.extract (st.history.size - (cap - 1)) st.history.size).push (ep', h)
                else
                  st.history.push (ep', h)
              let oldest' := match hist'[0]? with
                | some (e, _) => e
                | none => ep' + 1
              set ({ st with
                hub := st.hub.pushAll opts.wsTopics h
                epoch := ep'
                oldest := oldest'
                history := hist' } : CoreChanges)
          wsEpoch.modify (· + 1)
      | none => pure (pure ())
    let samples ← Std.Mutex.new ({} : PublicSnapshot.Cache)
    let cell := MemCell.ofRef memory (← IO.mkRef memory.mem.init)
    return {
      prepare := Router.lowercaseHeaders
      metrics := opts.metrics
      stop := do
        stopWsListen
        if let some runner := live then runner.stop
      core := fun place => do
        let driver := backend.driver (← backend.openCore place.toLoopPlace)
        let wsChanges ← Std.Mutex.new ({} : CoreChanges)
        coreChangeHubs.atomically (modify (·.push wsChanges))
        let sh : Shell S E Cmd C A L := {
          cfg := { router, live := live.isSome
                   liveOffCore := live.any (·.checkSession.isSome)
                   script := Live.scriptResponse?, watches := driver.watchQuery.isSome }
          sampling := ← IO.mkRef {}
          driver, opts, cell, samples, live, place, topLimiter, mountLimiters
          state := ← IO.mkRef {}, away := ← IO.mkRef {}, sources := ← IO.mkRef {}
          ws := ← IO.mkRef {}, wsTopics := ← IO.mkRef {}, topicMeta := ← IO.mkRef {}
          wsChanges, changeMeta := ← IO.mkRef {}, wsConnectEpochs := ← IO.mkRef {}
          nextTopicId := ← IO.mkRef 0, wsEpoch, lastWsEpoch := ← IO.mkRef 0
          lastWsPollMs := ← IO.mkRef (← place.now_ms) }
        return {
          enter := fun id request => do
            if request.method == .get && request.headers.any (fun (k, _) => k == "upgrade") then
              let ep ← sh.wsChanges.atomically (return (← get).epoch)
              sh.wsConnectEpochs.modify (·.insert id ep)
            discard <| sh.feed (.request id request)
          pull := fun id head index after => do
            return (← sh.feed (.pull id head index after)).getD .cut
          closed := fun id => discard <| sh.feed (.closed id)
          cancel := fun id => do
            sh.wsConnectEpochs.modify (·.erase id)
            sh.wsClosed id
            discard <| sh.feed (.cancel id)
          wsAttached := sh.wsAttached
          wsDeliver := sh.wsDeliver
          wsClosed := sh.wsClosed
          ready := driver.ready
          tick := do
            driver.tick
            sh.finishSamples
            let ep ← sh.wsEpoch.get
            let now ← sh.place.now_ms
            let lastPoll ← sh.lastWsPollMs.get
            let lastEp ← sh.lastWsEpoch.get
            let sockets ← sh.ws.get
            if ep != lastEp || (now - lastPoll ≥ 1000 && !sockets.isEmpty) then
              sh.lastWsEpoch.set ep
              sh.lastWsPollMs.set now
              sh.pollWsWatches
          wakeAt := driver.wakeAt
          stop := do
            for (_, entry) in (← sh.topicMeta.get).toList do
              sh.driver.cancel entry.reqId
            sh.topicMeta.set {}
            sh.wsTopics.set {}
            for (_, entry) in (← sh.changeMeta.get).toList do
              sh.driver.cancel entry.reqId
            sh.changeMeta.set {}
            sh.wsChanges.atomically (set ({} : CoreChanges))
            sh.wsConnectEpochs.set {}
            sh.ws.set {}
            discard <| sh.feed .stop
            driver.stop } }

/-- Serve `router` on per-core event loops over `store`: `run` gives each command its
transaction, counted under `CmdKind.cmdKind` (or an explicit `kind`). -/
def Site.serve {S E : Type} [Db.DbState S] {Cmd : Type → Type v} [Lanes.CmdKind Cmd] {C A : Type} {L : Type → Type}
    (router : Router S E Cmd C A L) (store : Db.Store S E)
    (run : {R : Type} → Cmd R → Db.TxnM S E R)
    (kind : {R : Type} → Cmd R → String := Lanes.CmdKind.cmdKind)
    (opts : RouterOptions C A L := by exact {})
    (memory : Mem.Kept L := by exact Mem.Kept.none) : Site :=
  Site.serveBackend router (store.backend.mapCmd fun c => (kind c, run c)) opts
    (runLiveQuery := some fun q => do Lanes.block (store.query "live.auth" (← Moment.read) q))
    (memory := memory)

end Lanes.Http
