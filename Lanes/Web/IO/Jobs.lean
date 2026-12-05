/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.IO.Client
public import Lanes.Web.IO.Store
public import Lanes.Db.Jobs
public import Lanes.Db.Worker
public import Lanes.Outside.IO.Clock
public import Lanes.Web.IO.Ops
public import Std.Sync.Channel

/-!
The worker of a jobs table (`Lanes/Db/Worker.lean`) on a store, and an attempt whose work is a
call to another service.

`Worker.start` runs `Worker.step` directly on a bounded channel and performs what it emits: a store
call goes directly to `calls.call`, and an attempt goes to `perform` on a task of its own, handing
the answer (or `unknown`) back as `Worker.In.ran`. A clock ticks every `poll_ms` with `Clock.Wall`
and the worker's salt (8 random bytes drawn at startup).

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
  private loop : Task (Except IO.Error Unit)

variable {W R : Type}

/-- Start the worker of the table `q` on the calls of a program whose handler is `q.handler cfg.jobs`.
`perform run deadline_ms work` does one attempt of `run` through its adapter, with the run as the
idempotency key (`Run.key`), and answers by `deadline_ms`, or with `none`. -/
def Worker.start (cfg : Worker.Config R) (_q : Jobs.Queue W)
    {p : Program Req (Ans W)} (calls : Calls p)
    (_same : p.handler = { txn := _q.handler cfg.jobs })
    (perform : Jobs.Run → Nat → W → Async (Option R)) (poll_ms : Nat := 1000)
    (inbox_max : Nat := 4096) :
    Async (Worker (W := W) cfg) := do
  let clock ← Clock.Wall.start
  let stopping ← IO.mkRef false
  let salt := (← IO.getRandomBytes 8).foldl (fun n b => 256 * n + b.toNat) 0
  let inbox ← Std.CloseableChannel.new (some (max 1 inbox_max))
  let input : Worker.In W R → BaseIO Bool := fun x => inbox.trySend x
  let loop ← IO.asTask (prio := .dedicated) do
    let mut state : Worker.State := {}
    repeat
      let some x ← inbox.sync.recv | break
      let (next, outs) := Worker.step cfg state x
      state := next
      for out in outs do
        match out with
        | .store c =>
          discard <| (show Async Unit from do
            let result ← match ← observing (calls.call c.request) with
              | .ok r => pure r
              | .error _ => pure .unknown
            discard <| input (.store { id := c.id, result })).asTask
        | .run run lease deadline_ms work =>
          discard <| (show Async Unit from do
            let answer ← match ← observing (perform run deadline_ms work) with
              | .ok a => pure a
              | .error _ => pure none
            discard <| input (.ran run.job lease (match answer with
              | some r => .answer r
              | none => .unknown))).asTask
  background do
    repeat
      if ← stopping.get then break
      discard <| inbox.trySend (.tick (Int64.ofNat (← clock.now)) salt)
      Std.Async.sleep (.ofNat poll_ms)
  return { inbox, stopping, loop }

def Worker.stop {cfg : Worker.Config R} (w : Worker (W := W) cfg) : Async Unit := do
  w.stopping.set true
  discard <| w.inbox.close.toBaseIO
  discard <| await w.loop

/-- A standalone `Program` for running a jobs worker on any `Store`. -/
def Jobs.Queue.workerProgram {W : Type} (q : Jobs.Queue W) (cfg : Jobs.Config) :
    Program Req (Ans W) where
  schema := [q.table]
  handler := { txn := q.handler cfg }
  queries := fun r => (q.queries cfg r).map fun x => ⟨x.val, fun _ => x.property⟩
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

end Lanes.Db
