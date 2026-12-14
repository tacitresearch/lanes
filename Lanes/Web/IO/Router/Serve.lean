/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.IO.Cores
public import Lanes.Web.IO.Router.Run
public import Lanes.Web.Http.Router.Serving

/-! Serving a `Router` on per-core event loops (`Site.serveBackend`, `Site.serve`): the shell that performs what `Serving.step` decides. -/

public section

namespace Lanes.Http

open Lanes.Db Std.Async
open Lanes.Runtime (ReqId)

universe v

/-- Active stateless WebSocket connection callbacks on one core (closure over losable cursor
`state`, kept in `Type 0` like `Shell.sources`). -/
private structure WsActive where
  onAttached : BaseIO Unit
  deliver : Nat → WebSocket.Session.Incoming → BaseIO Unit
  pollWatch : BaseIO Unit

/-- What a core of a router server holds in IO beside `Serving.State`: its store driver, the work
it sent off the core by request, the sources of the streams it holds, and active WebSocket cursors. -/
private structure Shell (S E : Type) [DbState S] (Cmd : Type → Type v) (C A : Type) where
  cfg : Serving.Config S E Cmd C A
  driver : Cores.Driver S E Cmd
  opts : RouterOptions C A
  live : Option Live.Shell
  place : Cores.Place
  state : IO.Ref Serving.State
  /-- What cancels the work each request or stream has off the core. -/
  away : IO.Ref (Std.HashMap ReqId (BaseIO Unit))
  /-- Steps the source of each stream on the core. -/
  sources : IO.Ref (Std.HashMap ReqId (BaseIO Serving.Stepped))
  /-- Active upgraded WebSocket connections on this core, keyed by their upgrade `ReqId`. -/
  ws : IO.Ref (Std.HashMap ReqId WsActive)
  /-- Monotonic announcement counter bumped by `opts.announcements` to trigger WS `watch` queries. -/
  wsEpoch : IO.Ref Nat
  lastWsEpoch : IO.Ref Nat
  lastWsPollMs : IO.Ref Nat

variable {S E : Type} [DbState S] {Cmd : Type → Type v} {C A : Type}

private def Shell.moment (sh : Shell S E Cmd C A) : BaseIO Moment := do
  let now ← sh.place.wall_ms
  let seed := match ← (Random.randomUInt64).toBaseIO with
    | .ok s => s
    | .error _ => 0
  return { now_ms := now, seed }

/-- Run `work` off the core for `id`, cancellable until it is told. -/
private def Shell.offload {γ : Type} (sh : Shell S E Cmd C A) (id : ReqId) (work : IO γ)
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

/-- Run a generic `RouteM.Of S E Cmd C A α` on this core's driver/offload pool and deliver its
result (or `none` on offload loss) to `done`. -/
private partial def Shell.runWsM.{u} {α : Type u} (sh : Shell S E Cmd C A) (id : ReqId)
    (kind : String) (request : Request) (prog : RouteM.Of S E Cmd C A α)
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
    let work := execOffloadIO (mintLiveToken sh.live request) op
    if Serving.offCore (S := S) (E := E) (Cmd := Cmd) (C := C) (A := A) (.offload op) then
      sh.offload id work fun
        | .ok g => sh.runWsM id kind request (k g) done
        | .error _ => done none
    else
      match ← work.toBaseIO with
      | .ok g => sh.runWsM id kind request (k g) done
      | .error _ => done none

private partial def Shell.mkWsActive (sh : Shell S E Cmd C A) (id : ReqId) (name : String)
    (wsProg : WsProgram S E Cmd C A) : BaseIO WsActive := do
  let stateRef ← IO.mkRef wsProg.init
  let busyRef ← IO.mkRef false
  let pendingWatchRef ← IO.mkRef false
  let pendingMsgRef ← IO.mkRef (none : Option (Nat × WebSocket.Message))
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
      if let some watch := wsProg.watch then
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
          sh.ws.modify (·.erase id)
          sh.place.wsAnswer id index (.close WebSocket.internalError "")
        | some (.reply nextState frames) => do
          stateRef.set nextState
          for m in frames do sh.place.wsPush id m.push
          sh.place.wsAnswer id index .ok
          sh.wsEpoch.modify (· + 1)
          finishTurn
        | some (.close code reason frames) => do
          busyRef.set false
          for m in frames do sh.place.wsPush id m.push
          sh.ws.modify (·.erase id)
          sh.place.wsAnswer id index (.close code reason)
  let deliver (index : Nat) (incoming : WebSocket.Session.Incoming) : BaseIO Unit := do
    match incoming with
    | .closed _ =>
      sh.ws.modify (·.erase id)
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
    if wsProg.watch.isSome then
      let busy ← busyRef.modifyGet fun b => (b, true)
      if busy then pendingWatchRef.set true
      else runTurn none
  let onAttached : BaseIO Unit := do
    for m in wsProg.initialSend do sh.place.wsPush id m.push
  return { onAttached, deliver, pollWatch }

mutual

/-- Tell the core's step `input` and perform what it says; the answer to a pull, if it was one. -/
private partial def Shell.feed (sh : Shell S E Cmd C A) (input : Serving.Input S E Cmd C A) :
    BaseIO (Option Stream.Part) := do
  let (state, effects) := Serving.step sh.cfg (← sh.state.get) input
  sh.state.set state
  sh.performAll effects

private partial def Shell.performAll (sh : Shell S E Cmd C A) :
    List (Serving.Effect S E Cmd C A) → BaseIO (Option Stream.Part)
  | [] => pure none
  | e :: rest => do
    let first ← sh.perform e
    let later ← sh.performAll rest
    return first <|> later

private partial def Shell.perform (sh : Shell S E Cmd C A) :
    Serving.Effect S E Cmd C A → BaseIO (Option Stream.Part)
  | .answer id response => do
    sh.place.answer (id, response)
    return none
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
    sh.sources.modify (·.erase id)
    if let some cancel ← sh.away.modifyGet fun m => (m[id]?, m.erase id) then cancel
    if let some runner := sh.live then runner.disconnect id
    return none
  | .wsUpgrade id wsProg => do
    let active ← sh.mkWsActive id "ws" wsProg
    sh.ws.modify (·.insert id active)
    sh.place.wsConfigure id wsProg.config
    sh.place.answer (id, WebSocket.accept wsProg.protocol)
    return none

private partial def Shell.ask (sh : Shell S E Cmd C A) (id : ReqId) (request : Request)
    (kind : String) :
    {γ : Type} → Db.Workflow.Ask (QueryM S E) Cmd OffloadOp E C A γ →
    (γ → Serving.RouteM S E Cmd C A) → Bool → BaseIO Unit
  | _, .query q, k, _ => do
    sh.driver.query id kind (← sh.moment) q fun o => discard <| sh.feed (.resumed id (k o))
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
    let work := execOffloadIO (mintLiveToken sh.live request) op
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
private partial def Shell.source (sh : Shell S E Cmd C A) (id : ReqId)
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

/-- Re-run read-only `watch` queries for all active WebSocket connections on this core. -/
private def Shell.pollWsWatches (sh : Shell S E Cmd C A) : BaseIO Unit := do
  let active ← sh.ws.get
  for (_, slot) in active.toList do
    slot.pollWatch

private def Shell.wsAttached (sh : Shell S E Cmd C A) (id : ReqId) : BaseIO Unit := do
  if let some slot := (← sh.ws.get)[id]? then
    slot.onAttached

private def Shell.wsDeliver (sh : Shell S E Cmd C A) (id : ReqId) (index : Nat)
    (incoming : WebSocket.Session.Incoming) : BaseIO Unit := do
  match (← sh.ws.get)[id]? with
  | some slot => slot.deliver index incoming
  | none => sh.place.wsAnswer id index (.close 1000 "")

private def Shell.wsClosed (sh : Shell S E Cmd C A) (id : ReqId) : BaseIO Unit := do
  let wasWs ← sh.ws.modifyGet fun m => (m.contains id, m.erase id)
  if wasWs then
    sh.driver.cancel id
    if let some cancel ← sh.away.modifyGet fun m => (m[id]?, m.erase id) then cancel

/-- Serve a `Router S E Cmd C A` on per-core event loops over an on-loop
`Cores.Backend S E Cmd`, which `Site.serve` makes of a store. Each core decides with
`Serving.step` and its shell performs what it says: `.query`, `.watch`, and `.txn` on the core's
`Driver`, `.call` and `.compute` off the core, live subscriptions and pulls on the live machine,
each stream's source stepped on the core, and stateless `Endpoint.ws` WebSocket sessions. Fails
closed at startup if two sub-routers share a name (`Router.subRoutersDistinct`) or any two mounted
endpoints do (`Router.duplicateNames`). -/
def Site.serveBackend (router : Router S E Cmd C A) (backend : Cores.Backend S E Cmd)
    (opts : RouterOptions C A := by exact {})
    (runLiveQuery : Option ({β : Type} → QueryM S E β → IO (Outcome E β)) := none) : Site where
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
      | some keys, some heard => pure (some (← Live.Shell.start opts.live keys heard checkSession router.proxy))
      | some _, none | none, some _ | none, none => pure none
    if let some runner := live then runner.attachWake wake
    let wsEpoch ← IO.mkRef 0
    let stopWsListen : BaseIO Unit ← match opts.announcements with
      | some heard => heard.listen fun _ => wsEpoch.modify (· + 1)
      | none => pure (pure ())
    return {
      prepare := Router.lowercaseHeaders
      metrics := opts.metrics
      stop := do
        stopWsListen
        if let some runner := live then runner.stop
      core := fun place => do
        let driver := backend.driver (← backend.openCore place.toLoopPlace)
        let sh : Shell S E Cmd C A := {
          cfg := { router, cores := place.cores, live := live.isSome
                   liveOffCore := live.any (·.checkSession.isSome)
                   script := Live.scriptResponse?, watches := driver.watchQuery.isSome }
          driver, opts, live, place
          state := ← IO.mkRef {}, away := ← IO.mkRef {}, sources := ← IO.mkRef {}
          ws := ← IO.mkRef {}, wsEpoch, lastWsEpoch := ← IO.mkRef 0
          lastWsPollMs := ← IO.mkRef (← place.now_ms) }
        return {
          enter := fun id request => discard <| sh.feed (.request id request)
          pull := fun id head index after => do
            return (← sh.feed (.pull id head index after)).getD .cut
          closed := fun id => discard <| sh.feed (.closed id)
          cancel := fun id => do
            sh.wsClosed id
            discard <| sh.feed (.cancel id)
          wsAttached := sh.wsAttached
          wsDeliver := sh.wsDeliver
          wsClosed := sh.wsClosed
          ready := driver.ready
          tick := do
            driver.tick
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
            sh.ws.set {}
            discard <| sh.feed .stop
            driver.stop } }

/-- Serve `router` on per-core event loops over `store`: `run` gives each command its
transaction, counted under `CmdKind.cmdKind` (or an explicit `kind`). -/
def Site.serve {S E : Type} [Db.DbState S] {Cmd : Type → Type v} [Lanes.CmdKind Cmd] {C A : Type}
    (router : Router S E Cmd C A) (store : Db.Store S E)
    (run : {R : Type} → Cmd R → Db.TxnM S E R)
    (kind : {R : Type} → Cmd R → String := Lanes.CmdKind.cmdKind)
    (opts : RouterOptions C A := by exact {}) : Site :=
  Site.serveBackend router (store.backend.mapCmd fun c => (kind c, run c)) opts
    (runLiveQuery := some fun q => do Lanes.block (store.query "live.auth" (← Moment.read) q))

end Lanes.Http
