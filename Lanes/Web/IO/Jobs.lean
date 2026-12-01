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
public import Lanes.Runtime.IO.Cores
public import Lanes.Web.IO.Ops

/-!
The worker of a jobs table (`Lanes/Db/Worker.lean`) on a store, and an attempt whose work is a
call to another service.

`Worker.start` runs the worker's system on a core of its own (`Cores.Runtime`) and does what it emits,
deciding nothing (rule 3.9): a call to the store goes to the store (`Calls.handler`), an attempt
to `perform`, the job's adapter, on a task of its own, whose answer, or `unknown` when it throws
or gives none, is handed back as an input. A clock ticks every `poll_ms` with the wall clock's
time (`Clock.Wall`) and the worker's salt, 8 random bytes drawn at its start. An input that finds
the inbox full is dropped: a tick comes again, and an attempt whose answer is lost is attempted
again when its lease runs out.

`Jobs.http` is an attempt through the HTTP client: the run's key (`Run.sentKey`) goes in the
header `header`, the same for every attempt of the run, so that the service can tell a repeat
from a new request and take it once.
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

structure Worker {Q A W R : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R]
    (cfg : Worker.Config R) where
  runtime : Cores.Runtime (Worker.system (Q := Q) (A := A) (W := W) cfg)
  private stopping : IO.Ref Bool

variable {Q A W R : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R]
  [Hashable Q] [Hashable A] [Hashable W] [Hashable R]

/-- Start the worker of the table `q` on the calls of a program whose handler is the
application's transactions beside the worker's under `cfg.jobs` (`same`, by `rfl`): the store
leases and counts as the worker expects. `perform run deadline_ms work` does one attempt of `run`
through its adapter, with the run as the idempotency key (`Run.key`), and answers by
`deadline_ms`, or with `none`. With `telemetry`, an attempt of a job whose work names the span
of the request that wrote it (`trace`) is recorded as a span, its child. -/
def Worker.start (cfg : Worker.Config R) (q : Jobs.Queue W) {app : Handler Q A}
    {p : Program (Q ⊕ Req) (A ⊕ Ans W)} (calls : Calls p)
    (_same : p.handler = beside app (q.handler cfg.jobs))
    (perform : Jobs.Run → Nat → W → Async (Option R)) (poll_ms : Nat := 1000)
    (telemetry : Option Http.Telemetry := none) (trace : W → Option Lanes.Trace.Parent := fun _ => none) :
    Async (Worker (Q := Q) (A := A) (W := W) cfg) := do
  let clock ← Clock.Wall.start
  let stopping ← IO.mkRef false
  let salt := (← IO.getRandomBytes 8).foldl (fun n b => 256 * n + b.toNat) 0
  let rt ← Cores.Runtime.startWith (Worker.system (Q := Q) (A := A) (W := W) cfg) { cores := 1 }
      (handle := fun input out => do
        match out with
        | .store _ => calls.handler Worker.storePort input out
        | .run run lease deadline_ms work =>
          background do
            let start ← IO.monoNanosNow
            let start_ns ← Http.Ops.wallNs
            let answer ← try perform run deadline_ms work catch _ => pure none
            if let (some t, some parent) := (telemetry, trace work) then
              let end_ns := start_ns + ((← IO.monoNanosNow) - start)
              t.span ((Http.Trace.jobSpan parent (← Http.Ops.freshSpan).span q.name run.job
                run.number answer.isSome start_ns.toUInt64 end_ns.toUInt64).bounded t.limits)
            discard <| input (.ran run.job lease (match answer with
              | some r => .answer r
              | none => .unknown)))
  background do
    repeat
      if ← stopping.get then break
      discard <| rt.tryInput (.tick (Int64.ofNat (← clock.now)) salt)
      Std.Async.sleep (.ofNat poll_ms)
  return { runtime := rt, stopping }

def Worker.stop {cfg : Worker.Config R} (w : Worker (Q := Q) (A := A) (W := W) cfg) : Async Unit := do
  w.stopping.set true
  w.runtime.stop

end Lanes.Db
