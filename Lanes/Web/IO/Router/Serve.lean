/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.IO.Cores
public import Lanes.Web.IO.Router.Run
public import Lanes.Web.Http.Router.Serving

/-! Serving an `Effect.Router` on per-core event loops (`App.serveBackend`, `App.serve`): the shell that performs what `Serving.step` decides. -/

public section

namespace Lanes.Http

open Lanes.Db Std.Async

universe u v

/-- What a core of a router server holds in IO beside `Serving.State`: its store driver, the work
it sent off the core by request, and the sources of the streams it holds. -/
private structure Shell (Q : Type → Type u) (Cmd : Type → Type v) (Ext : Type → Type) (E : Type) where
  cfg : Serving.Config Q Cmd Ext E
  driver : Cores.EffectDriver Q Cmd E
  opts : EffectOptions Ext
  httpPool : Client.Pool
  live : Option Live.Runner
  place : Cores.Place
  state : IO.Ref Serving.State
  /-- What cancels the work each request or stream has off the core. -/
  away : IO.Ref (Std.HashMap ReqId (BaseIO Unit))
  /-- Steps the source of each stream on the core. -/
  sources : IO.Ref (Std.HashMap ReqId (BaseIO Serving.Stepped))

variable {Q : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type} {E : Type}

private def Shell.moment (sh : Shell Q Cmd Ext E) : BaseIO Moment := do
  let now ← sh.place.wall_ms
  let seed := match ← (Random.randomUInt64).toBaseIO with
    | .ok s => s
    | .error _ => 0
  return { now_ms := now, seed }

/-- Run `work` off the core for `id`, cancellable until it is told. -/
private def Shell.offload {γ : Type} (sh : Shell Q Cmd Ext E) (id : ReqId) (work : IO γ)
    (told : Except Serving.Lost γ → BaseIO Unit) : BaseIO Unit := do
  let out ← IO.mkRef (none : Option γ)
  let cancel ← sh.place.offloadCancellable (do out.set (some (← work))) fun t => do
    sh.away.modify (·.erase id)
    match t with
    | .done () =>
      match ← out.get with
      | some g => told (.ok g)
      | none => told (.error .failed)
    | .failed => told (.error .failed)
    | .expired => told (.error .expired)
    | .stopped | .refused => told (.error .refused)
  sh.away.modify (·.insert id cancel)

mutual

/-- Tell the core's step `input` and perform what it says; the answer to a pull, if it was one. -/
private partial def Shell.feed (sh : Shell Q Cmd Ext E) (input : Serving.Input Q Cmd Ext E) :
    BaseIO (Option Response) := do
  let (state, effects) := Serving.step sh.cfg (← sh.state.get) input
  sh.state.set state
  sh.performAll effects

private partial def Shell.performAll (sh : Shell Q Cmd Ext E) :
    List (Serving.Effect Q Cmd Ext E) → BaseIO (Option Response)
  | [] => pure none
  | e :: rest => do
    let first ← sh.perform e
    let later ← sh.performAll rest
    return first <|> later

private partial def Shell.perform (sh : Shell Q Cmd Ext E) :
    Serving.Effect Q Cmd Ext E → BaseIO (Option Response)
  | .answer id response => do
    sh.place.answer (id, response)
    return none
  | .ask id ask k offCore => do
    if let some request := (← sh.state.get).running[id]? then sh.ask id request ask k offCore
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
  | .reply response => return some response
  | .livePull id head index after => do
    match sh.live with
    | some runner => return some ((← runner.pull head id index after).getD Serving.unpulled)
    | none => return some Serving.unpulled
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

private partial def Shell.ask (sh : Shell Q Cmd Ext E) (id : ReqId) (request : Request) :
    {γ : Type} → Db.Program.Ask Q Cmd (Effect.OffloadOp Ext) E Empty Empty γ →
    (γ → Serving.Program Q Cmd Ext E) → Bool → BaseIO Unit
  | _, .query q, k, _ => do
    sh.driver.query id (← sh.moment) q fun o => discard <| sh.feed (.resumed id (k o))
  | _, .txn c, k, _ => do
    sh.driver.txn id (← sh.moment) c fun o => discard <| sh.feed (.resumed id (k o))
  | _, .watch q, k, _ => do
    match sh.driver.watchQuery with
    | some watch => watch id (← sh.moment) q fun o => discard <| sh.feed (.resumed id (k o))
    | none => discard <| sh.feed (.lost id .failed)
  | _, .call call _, _, _ => nomatch call
  | _, .offload op, k, offCore => do
    let work := execOffloadIO sh.opts sh.httpPool (mintEffectLiveToken sh.live request) op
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
private partial def Shell.source (sh : Shell Q Cmd Ext E) (id : ReqId)
    (source : Effect.StreamSource Ext) : BaseIO (BaseIO Serving.Stepped) := do
  let at_ ← IO.mkRef (some source.init)
  let back ← IO.mkRef (none : Option (Option (ByteArray × source.State)))
  return do
    match ← back.modifyGet fun b => (b, none) with
    | some (some (chunk, next)) =>
      at_.set (some next)
      return .part chunk
    | some none => return .ended
    | none =>
      match ← at_.get with
      | none => return .ended
      | some state =>
        match source.step state with
        | .done => return .ended
        | .yield chunk next =>
          at_.set (some next)
          return .part chunk
        | step@(.ext _ _) =>
          at_.set none
          sh.offload id (evalPullStepIO sh.opts.runExt step) fun got => do
            back.set (some (match got with | .ok g => g | .error _ => none))
            discard <| sh.feed (.worked id)
          return .away

end

/-- Serve an `Effect.Router Q Cmd Ext E` on per-core event loops over an on-loop
`Cores.EffectBackend Q Cmd E`, which `App.serve` makes of a store. Each core decides with
`Serving.step` and its shell performs what it says: `.query`, `.watch`, and `.txn` on the core's
`EffectDriver`, the other offloaded operations off the core, live subscriptions and pulls on the
live machine, and each stream's source stepped on the core. Fails closed at startup if any two
mounted endpoints share a name (`Router.duplicateNames`). -/
def App.serveBackend (router : Effect.Router Q Cmd Ext E) (backend : Cores.EffectBackend Q Cmd E)
    (opts : EffectOptions Ext := {}) : App where
  start _ wake := do
    let dups := router.duplicateNames
    unless dups.isEmpty do
      throw (IO.userError s!"duplicate endpoint names in router: {", ".intercalate dups}")
    let httpPool ← Client.Pool.new { client := opts.httpConfig }
    let closePool : BaseIO Unit := do
      match ← httpPool.close.asTask.toBaseIO with
      | .ok t => discard <| IO.wait t
      | .error _ => pure ()
    let live : Option Live.Runner ← try
        match opts.live.signing, opts.announcements with
        | some keys, some heard => pure (some (← Live.Runner.start opts.live keys heard))
        | some _, none | none, some _ | none, none => pure none
      catch e =>
        closePool
        throw e
    if let some runner := live then runner.attachWake wake
    return {
      prepare := Effect.Router.prepareRequest
      metrics := opts.metrics
      stop := do
        if let some runner := live then runner.stop
        closePool
      core := fun place => do
        let driver := backend.driver (← backend.openCore place.toLoopPlace)
        let sh : Shell Q Cmd Ext E := {
          cfg := { router, cores := place.cores, live := live.isSome
                   liveOffCore := live.any (·.opts.checkAuth.isSome)
                   script := Live.scriptResponse?, watches := driver.watchQuery.isSome }
          driver, opts, httpPool, live, place
          state := ← IO.mkRef {}, away := ← IO.mkRef {}, sources := ← IO.mkRef {} }
        return {
          enter := fun id request => discard <| sh.feed (.request id request)
          pull := fun id head index after => do
            return (← sh.feed (.pull id head index after)).getD Serving.unpulled
          closed := fun id => discard <| sh.feed (.closed id)
          cancel := fun id => discard <| sh.feed (.cancel id)
          ready := driver.ready
          tick := driver.tick
          wakeAt := driver.wakeAt
          stop := do
            discard <| sh.feed .stop
            driver.stop } }

/-- Raw `TxnM` commands (used in direct store tests) report `"txn"`; application command types
derive `Lanes.CmdKind` via `lanes_data inductive ... : Type → Type where ... deriving CmdKind`. -/
instance {S E : Type} [Db.Tables S] : Lanes.CmdKind (Db.TxnM S E) where
  cmdKind _ := "txn"

/-- Serve `router` on per-core event loops over `store`: `run` gives each command its
transaction, counted under `CmdKind.cmdKind` (or an explicit `kind`). -/
def App.serve {S E : Type} [Db.Tables S] {Cmd : Type → Type v} [Lanes.CmdKind Cmd] {Ext : Type → Type}
    (router : Effect.Router (Db.QueryM S E) Cmd Ext E) (store : Db.Store S E)
    (run : {R : Type} → Cmd R → Db.TxnM S E R)
    (kind : {R : Type} → Cmd R → String := Lanes.CmdKind.cmdKind)
    (opts : EffectOptions Ext := {}) : App :=
  App.serveBackend router (store.backend.mapCmd fun c => (kind c, run c)) opts

end Lanes.Http
