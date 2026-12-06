/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.IO.Client
public import Lanes.Web.IO.Store
public import Lanes.Db.Jobs
public import Lanes.Db.Worker
public import Lanes.Lib.Crypto.Random
public import Lanes.Lib.Net.IO.Hint
public import Lanes.Runtime.IO.Clock
public import Lanes.Web.IO.Ops
public import Std.Sync.Channel

/-!
The worker of a jobs table (`Lanes/Db/Worker.lean`) on a store, and an attempt whose work is a
call to another service.

`Worker.startDbM`, `Worker.startDbMWith`, and `Worker.startWith` run `Worker.step` directly on a
bounded channel and perform what it emits: a store call goes to the `TypedStoreE` (`DbM`) or
`Calls`, and an attempt goes to `perform` on a tracked task of its own, handing the answer (or
`unknown`) back as `Worker.In.ran`. A ticker waits on a cancellable `Hint` up to `poll_ms` and
wakes immediately whenever a batch finishes or frees slots after work was found, avoiding the
~16 jobs/s sleep cap while staying idle when the queue is empty.

`Worker.stop` wakes and joins the ticker immediately, drains and joins every in-flight HTTP/DB
task, and flushes all buffered `state.answers` to the store before returning.

`Jobs.http` is an attempt through the HTTP client: the run's key (`Run.sentKey`) goes in `header`,
the same for every attempt of the run.
-/

public section

namespace Lanes.Db.Jobs

open Std Std.Async

/-- The call with `key` in `header`, in place of any value it has there. -/
def replaceKey (header key : String) (call : Http.Client.Call) : Http.Client.Call :=
  { call with request := { call.request with
    headers := call.request.headers.filter (·.1.toLower != header.toLower) ++ [(header, key)] } }

/-- Make the call under its key (`Run.sentKey`), cut off at the attempt's deadline or the
client's timeout, whichever is shorter: the response, or `none` when there is none. `name`
makes the key unique beyond the table (the table's name, say). `named` gives a key the
application chose, from the work, for a job whose calls it also makes itself. -/
def http (config : Http.Client.Config) (name : KeyName) (header : String := "Idempotency-Key")
    (named : Http.Client.Call → Option KeyName := fun _ => none) :
    Run → Nat → Http.Client.Call → Async (Option Http.Response) :=
  fun run deadline_ms call =>
    Http.Client.exchange (replaceKey header (run.sentKey name (named call)) call)
      { config with timeout_ms := min config.timeout_ms deadline_ms }

end Lanes.Db.Jobs

namespace Lanes.Db

open Std Std.Async Lanes.Db.Jobs

structure Worker {W R : Type} (cfg : Worker.Config R) where
  private inbox : Std.CloseableChannel (Worker.In W R)
  private stopping : IO.Ref Bool
  private wake : Lanes.Hint
  private active : IO.Ref (Std.HashMap Nat (Option (AsyncTask Unit)))
  private ticker : Task (Except IO.Error Unit)
  private loop : Task (Except IO.Error Unit)

variable {W R : Type}

private def drainActive (active : IO.Ref (Std.HashMap Nat (Option (AsyncTask Unit)))) : Async Unit := do
  repeat
    let running ← active.get
    if running.isEmpty then break
    let mut waited := false
    for (_, mt) in running.toList do
      match mt with
      | some t =>
        discard <| observing (await t)
        waited := true
      | none => pure ()
    unless waited do Std.Async.sleep 1

private def flushRemainingFn (cfg : Worker.Config R)
    (callStore : Req → Async (Db.Result (Ans W))) (clock : Clock.Wall) (state : Worker.State) :
    IO Unit := do
  let pending := state.sent ++ state.answers
  if pending.isEmpty then return
  let now_ms := Int64.ofNat (← clock.now)
  let mut rest := pending
  while !rest.isEmpty do
    let batch := rest.take cfg.finish_max.val
    rest := rest.drop cfg.finish_max.val
    let work : Async Unit := do
      discard <| observing (callStore (.finish now_ms batch))
    discard <| IO.wait (← work.asTask)

private def outcomeToResult {E α : Type} : Db.Outcome E α → Db.Result α
  | .ok a => .committed a
  | .aborted _ => .failed (.aborted "aborted")
  | .failed why => .failed (.aborted why)
  | .unknown _ => .unknown

private def shouldRePoll (cfg : Worker.Config R) (hadWork : Bool) (state : Worker.State) : Bool :=
  hadWork && Worker.free cfg state > 0 && state.listing.isNone
    && state.claims.isEmpty && state.listed.isEmpty

private def inputHadWork (x : Worker.In W R) : Bool :=
  match x with
  | .store r =>
    match r.result with
    | .committed (.due ids) => !ids.isEmpty
    | .committed (.claimed (some _)) => true
    | .committed (.claimed none) => false
    | .committed (.finished counted) => counted.any id
    | .failed _ | .unknown => false
  | .ran .. => true
  | .tick .. => false

/-- Core worker runner over any store dispatch function `callStore : Req → Async (Db.Result (Ans W))`.
Wakes immediately via `Hint` to re-poll when work was found and free slots open up, removing the
artificial `batch_max / poll_ms` throughput cap while sleeping `poll_ms` when idle. -/
def Worker.startLoop (cfg : Worker.Config R)
    (callStore : Req → Async (Db.Result (Ans W)))
    (perform : Jobs.Run → Nat → W → Async (Option R)) (poll_ms : Nat := 1000)
    (inbox_max : Nat := 4096) :
    Async (Worker (W := W) cfg) := do
  let clock ← Clock.Wall.start
  let stopping ← IO.mkRef false
  let wake ← Lanes.Hint.new
  let salt ← Random.randomNat 8
  let inbox ← Std.CloseableChannel.new (some (max 1 inbox_max))
  let active ← IO.mkRef ({} : Std.HashMap Nat (Option (AsyncTask Unit)))
  let nextTaskId ← IO.mkRef (0 : Nat)
  let input : Worker.In W R → BaseIO Bool := fun x => inbox.trySend x
  let track (work : Async Unit) : IO Unit := do
    let tid ← nextTaskId.modifyGet fun n => (n, n + 1)
    active.modify (·.insert tid none)
    let wrapped : Async Unit := do
      try work
      finally active.modify (·.erase tid)
    let task ← wrapped.asTask
    active.modify fun m => if m.contains tid then m.insert tid (some task) else m
  let loop ← IO.asTask (prio := .dedicated) do
    let mut state : Worker.State := {}
    let mut sawWork := false
    repeat
      let some x ← inbox.sync.recv | break
      if inputHadWork x then
        sawWork := true
      else
        match x with
        | .store r =>
          match r.result with
          | .committed (.due []) => sawWork := false
          | .committed (.due (_ :: _)) | .committed (.claimed _) | .committed (.finished _)
          | .failed _ | .unknown => pure ()
        | .tick .. | .ran .. => pure ()
      let (next, outs) := Worker.step cfg state x
      state := next
      let isStopping ← stopping.get
      for out in outs do
        match out with
        | .store c =>
          -- During shutdown drain, still record `.finish` batches; skip new `.due`/`.claim` work.
          let allow := !isStopping || match c.request with
            | .finish .. => true
            | .due .. | .claim .. => false
          if allow then
            track do
              let result ← match ← observing (callStore c.request) with
                | .ok r => pure r
                | .error _ => pure .unknown
              discard <| input (.store { id := c.id, result })
        | .run run lease deadline_ms work =>
          unless isStopping do
            track do
              let answer ← match ← observing (perform run deadline_ms work) with
                | .ok a => pure a
                | .error _ => pure none
              discard <| input (.ran run.job lease (match answer with
                | some r => .answer r
                | none => .unknown))
      if !isStopping && shouldRePoll cfg sawWork state then
        wake.give
    -- Wait for any `.finish` tasks spawned during drain, then flush remaining `state.answers`.
    let drainWork : Async Unit := drainActive active
    discard <| IO.wait (← drainWork.asTask)
    flushRemainingFn cfg callStore clock state
  let ticker ← IO.asTask (prio := .dedicated) do
    repeat
      if ← stopping.get then break
      discard <| inbox.trySend (.tick (Int64.ofNat (← clock.now)) salt)
      if ← stopping.get then break
      let waitWork : Async Bool := wake.wait poll_ms
      discard <| IO.wait (← waitWork.asTask)
  return { inbox, stopping, wake, active, ticker, loop }

/-- Start a worker directly on a `DbM` `TypedStoreE` using an application command lift
`liftReq : Jobs.Req → Cmd (Jobs.Ans W)` (for sharing one `TypedStoreE` and running atomic
`onFinish` saga hooks via `Queue.handlerWithM`). `.due` listings run as read-only queries via
`store.query`. -/
def Worker.startDbMWith {S E : Type} {Cmd : Type → Type}
    (cfg : Worker.Config R) (q : Jobs.Queue W) (ref : TableRef S Int64 JobRow)
    (store : TypedStoreE S E Cmd) (liftReq : Req → Cmd (Ans W))
    (perform : Jobs.Run → Nat → W → Async (Option R)) (poll_ms : Nat := 1000)
    (inbox_max : Nat := 4096)
    (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms := by intro r; rfl)
    (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) =
      ref.codec.of.toRow { r with due_ms := d } := by intro r d; rfl)
    (hdueValid : 3 < ref.table.columns.length := by decide)
    (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status := by intro r; rfl)
    (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) =
      ref.codec.of.toRow { r with status := s } := by intro r s; rfl)
    (hstValid : 4 < ref.table.columns.length := by decide) :
    Async (Worker (W := W) cfg) :=
  let callStore : Req → Async (Db.Result (Ans W))
    | .due now_ms limit => do
      let res ← store.query (q.listDueM ref now_ms limit hdueGet hdueSet hdueValid hstGet hstSet hstValid)
      return match outcomeToResult res with
        | .committed ids => .committed (.due ids)
        | .failed why => .failed why
        | .unknown => .unknown
    | req@(.claim ..) => do
      return outcomeToResult (← store.exec (liftReq req))
    | req@(.finish ..) => do
      return outcomeToResult (← store.exec (liftReq req))
  Worker.startLoop cfg callStore perform poll_ms inbox_max

/-- Start a standalone `DbM` jobs worker directly on a `TypedStoreE S E (Jobs.WorkerCmd W)`
backed by `Queue.workerCmdHandler` or `Queue.workerCmdHandlerWith`. -/
def Worker.startDbM {S E : Type}
    (cfg : Worker.Config R) (q : Jobs.Queue W) (ref : TableRef S Int64 JobRow)
    (store : TypedStoreE S E (WorkerCmd W))
    (perform : Jobs.Run → Nat → W → Async (Option R)) (poll_ms : Nat := 1000)
    (inbox_max : Nat := 4096)
    (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms := by intro r; rfl)
    (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) =
      ref.codec.of.toRow { r with due_ms := d } := by intro r d; rfl)
    (hdueValid : 3 < ref.table.columns.length := by decide)
    (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status := by intro r; rfl)
    (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) =
      ref.codec.of.toRow { r with status := s } := by intro r s; rfl)
    (hstValid : 4 < ref.table.columns.length := by decide) :
    Async (Worker (W := W) cfg) :=
  Worker.startDbMWith cfg q ref store WorkerCmd.req perform poll_ms inbox_max
    hdueGet hdueSet hdueValid hstGet hstSet hstValid

/-- Start a worker on any `Program Req (Ans W)` (such as `Queue.workerProgram` or
`Queue.workerProgramWith` with an atomic `onFinish` transaction hook). -/
def Worker.startWith (cfg : Worker.Config R) {p : Program Req (Ans W)} (calls : Calls p)
    (perform : Jobs.Run → Nat → W → Async (Option R)) (poll_ms : Nat := 1000)
    (inbox_max : Nat := 4096) :
    Async (Worker (W := W) cfg) :=
  Worker.startLoop cfg calls.call perform poll_ms inbox_max

/-- Start the worker of the table `q` on the calls of a program whose handler is `q.handler cfg.jobs`.
`perform run deadline_ms work` does one attempt of `run` through its adapter, with the run as the
idempotency key (`Run.key`), and answers by `deadline_ms`, or with `none`. -/
def Worker.start (cfg : Worker.Config R) (_q : Jobs.Queue W)
    {p : Program Req (Ans W)} (calls : Calls p)
    (_same : p.handler = { txn := _q.handler cfg.jobs })
    (perform : Jobs.Run → Nat → W → Async (Option R)) (poll_ms : Nat := 1000)
    (inbox_max : Nat := 4096) :
    Async (Worker (W := W) cfg) :=
  Worker.startWith cfg calls perform poll_ms inbox_max

/-- Stop the worker cleanly: wake and join the ticker thread, wait for all in-flight HTTP/DB tasks
so their results reach the state machine, then close the inbox and flush all buffered answers. -/
def Worker.stop {cfg : Worker.Config R} (w : Worker (W := W) cfg) : Async Unit := do
  w.stopping.set true
  w.wake.give
  discard <| await w.ticker
  -- Drain all currently in-flight tasks so their `.ran`/`.store` messages enqueue before close.
  drainActive w.active
  discard <| w.inbox.close.toBaseIO
  discard <| await w.loop

/-- A standalone `Program` for running a jobs worker on any `Store`. -/
def Jobs.Queue.workerProgram {W : Type} (q : Jobs.Queue W) (cfg : Jobs.Config) :
    Program Req (Ans W) where
  schema := [q.table]
  handler := { txn := q.handler cfg }
  queries := fun r => (q.queries cfg r).map fun x => ⟨x.val, fun _ => x.property⟩
  kind r := r.kind

/-- A standalone `Program` for running a jobs worker with an atomic `onFinish` transaction hook
executed in the same `SERIALIZABLE` transaction as each counted job completion. `extraSchema`
declares any application tables updated by `onFinish`, and `ids` reserves fresh IDs per call. -/
def Jobs.Queue.workerProgramWith {W : Type} (q : Jobs.Queue W) (cfg : Jobs.Config)
    (ids : Nat := 0) (onFinish : Handler.Ctx ids → Job W → Verdict → Txn Unit)
    (extraSchema : List Table := []) :
    Program Req (Ans W) where
  schema := q.table :: extraSchema
  handler := q.handlerWithCtx cfg ids onFinish
  queries
    | .due now_ms limit => some ⟨Ans.due <$> q.listDue now_ms limit, fun _ => rfl⟩
    | .claim .. | .finish .. => none
  kind r := r.kind

/-- Start a jobs worker directly on `store`, completely decoupled from the application's HTTP
`Program Q A`. -/
def Worker.startOnStore {S W R : Type} [Store S]
    (store : S) (cfg : Worker.Config R) (q : Jobs.Queue W)
    (perform : Jobs.Run → Nat → W → Async (Option R)) (poll_ms : Nat := 1000)
    (inbox_max : Nat := 4096) :
    Async (Except (List String) (Worker (W := W) cfg)) := do
  match ← Store.start store (q.workerProgram cfg.jobs) with
  | .error errs => return .error errs
  | .ok calls =>
    return .ok (← Worker.start cfg q calls rfl perform poll_ms inbox_max)

/-- Start a jobs worker directly on `store` with an atomic `onFinish` transaction hook that runs in
the same `SERIALIZABLE` transaction as `Jobs.Queue.finish` (zero crash window for multi-step
sagas). -/
def Worker.startOnStoreWith {S W R : Type} [Store S]
    (store : S) (cfg : Worker.Config R) (q : Jobs.Queue W)
    (ids : Nat := 0) (onFinish : Handler.Ctx ids → Job W → Verdict → Txn Unit)
    (perform : Jobs.Run → Nat → W → Async (Option R))
    (extraSchema : List Table := [])
    (poll_ms : Nat := 1000) (inbox_max : Nat := 4096) :
    Async (Except (List String) (Worker (W := W) cfg)) := do
  match ← Store.start store (q.workerProgramWith cfg.jobs ids onFinish extraSchema) with
  | .error errs => return .error errs
  | .ok calls =>
    return .ok (← Worker.startWith cfg calls perform poll_ms inbox_max)

end Lanes.Db
