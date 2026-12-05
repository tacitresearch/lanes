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
public import Lanes.Runtime.IO.Clock
public import Lanes.Web.IO.Ops
public import Std.Sync.Channel

/-!
The worker of a jobs table (`Lanes/Db/Worker.lean`) on a store, and an attempt whose work is a
call to another service.

`Worker.start` runs `Worker.step` directly on a bounded channel and performs what it emits: a store
call goes directly to `calls.call`, and an attempt goes to `perform` on a tracked task of its own,
handing the answer (or `unknown`) back as `Worker.In.ran`. A clock ticks every `poll_ms` with
`Clock.Wall` and the worker's salt (8 random bytes drawn at startup).

`Worker.stop` stops the ticker promptly (interruptible sleep + join), drains and joins every
in-flight HTTP/DB task, and flushes all buffered `state.answers` to the store before returning.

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

private def sleepInterruptible (stopping : IO.Ref Bool) (total_ms : Nat) : BaseIO Unit := do
  let mut rem := total_ms
  while rem > 0 do
    if ← stopping.get then break
    let step := min rem 25
    IO.sleep (Http.clampUInt32 step)
    rem := rem - step

private def flushRemaining {p : Program Req (Ans W)} (cfg : Worker.Config R)
    (calls : Calls p) (clock : Clock.Wall) (state : Worker.State) : IO Unit := do
  let pending := state.sent ++ state.answers
  if pending.isEmpty then return
  let now_ms := Int64.ofNat (← clock.now)
  let mut rest := pending
  while !rest.isEmpty do
    let batch := rest.take cfg.finish_max.val
    rest := rest.drop cfg.finish_max.val
    let work : Async Unit := do
      discard <| observing (calls.call (.finish now_ms batch))
    discard <| IO.wait (← work.asTask)

/-- Start a worker on any `Program Req (Ans W)` (such as `Queue.workerProgram` or
`Queue.workerProgramWith` with an atomic `onFinish` transaction hook). -/
def Worker.startWith (cfg : Worker.Config R) {p : Program Req (Ans W)} (calls : Calls p)
    (perform : Jobs.Run → Nat → W → Async (Option R)) (poll_ms : Nat := 1000)
    (inbox_max : Nat := 4096) :
    Async (Worker (W := W) cfg) := do
  let clock ← Clock.Wall.start
  let stopping ← IO.mkRef false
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
    repeat
      let some x ← inbox.sync.recv | break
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
              let result ← match ← observing (calls.call c.request) with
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
    -- Wait for any `.finish` tasks spawned during drain, then flush remaining `state.answers`.
    let drainWork : Async Unit := drainActive active
    discard <| IO.wait (← drainWork.asTask)
    flushRemaining cfg calls clock state
  let ticker ← IO.asTask (prio := .dedicated) do
    repeat
      if ← stopping.get then break
      discard <| inbox.trySend (.tick (Int64.ofNat (← clock.now)) salt)
      sleepInterruptible stopping poll_ms
  return { inbox, stopping, active, ticker, loop }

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

/-- Stop the worker cleanly: join the ticker thread, wait for all in-flight HTTP/DB tasks so
their results reach the state machine, then close the inbox and flush all buffered answers. -/
def Worker.stop {cfg : Worker.Config R} (w : Worker (W := W) cfg) : Async Unit := do
  w.stopping.set true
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
