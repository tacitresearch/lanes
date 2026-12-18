/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Metrics
public import Lanes.Lib.Net.IO.Loop
public import Lanes.Lib.TimerQueue
public import Lanes.Runtime.Offload
public import Lanes.Web.CoresTypes
public import Std.Sync.Mutex

/-!
Off-core blocking IO worker pool (`JobQueue`, `worker`, `offloadWith`): bounded FIFO queue shared
across cores with lazy on-demand worker threads, wake-pipe completion delivery, O(log n) deadline
tracking via `TimerQueue`, and per-call cancellation hooks (`#323`).
-/

public section

namespace Lanes.Http.Cores

open Lanes.Runtime

/-- A call's work, as an offload thread takes it: run, or skipped with its place given back. -/
structure Job where
  due_ms : Nat
  cancelled : IO.Ref Bool
  run : BaseIO Unit
  skip : BaseIO Unit

private structure JobQueueState where
  front : List Job := []
  back : List Job := []
  size : Nat := 0
  closed : Bool := false
  spawned : Nat := 0
  started : Nat := 0
  idle : Nat := 0

/-- Bounded FIFO offload queue backed by `Std.Mutex` + `Std.Condvar` (`notifyOne`), growing worker
threads on demand up to `maxWorkers` so idle threads do not contend on cheap work (issue #565). -/
structure JobQueue where
  cap : Nat
  maxWorkers : Nat
  private mu : Std.Mutex JobQueueState
  private cv : Std.Condvar

namespace JobQueue

def new (cap maxWorkers : Nat) : BaseIO JobQueue :=
  return { cap := max 1 cap, maxWorkers := max 1 maxWorkers
           mu := ← Std.Mutex.new {}, cv := ← Std.Condvar.new }

/-- Create a bounded job queue with zero automatic worker threads (`maxWorkers := 0`), so a
deterministic simulator can step queued jobs via `tryRecv` without spawning OS threads. -/
def newManual (cap : Nat) : BaseIO JobQueue :=
  return { cap := max 1 cap, maxWorkers := 0
           mu := ← Std.Mutex.new {}, cv := ← Std.Condvar.new }

def trySend (q : JobQueue) (job : Job) (spawn : BaseIO Unit) : BaseIO Bool := do
  let (accepted, needSpawn, notify) ← q.mu.atomically do
    let st ← get
    if st.closed || st.size ≥ q.cap then
      return (false, false, false)
    let needSpawn := st.size + 1 > st.idle && st.spawned < q.maxWorkers
    let spawned := if needSpawn then st.spawned + 1 else st.spawned
    set { st with back := job :: st.back, size := st.size + 1, spawned }
    return (true, needSpawn, !needSpawn && st.idle > 0)
  if accepted then
    if needSpawn then spawn
    else if notify then q.cv.notifyOne
  return accepted

/-- Pop the next queued job without blocking, for deterministic simulation. -/
def tryRecv (q : JobQueue) : BaseIO (Option Job) :=
  q.mu.atomically do
    let st ← get
    match st.front with
    | j :: rest =>
      set { st with front := rest, size := st.size - 1 }
      return some j
    | [] =>
      match st.back.reverse with
      | j :: rest =>
        set { st with front := rest, back := [], size := st.size - 1 }
        return some j
      | [] => return none

private def recv (q : JobQueue) : BaseIO (Option Job) :=
  q.mu.atomically do
    let st ← get
    if st.size == 0 && !st.closed then
      set { st with idle := st.idle + 1 }
      q.cv.waitUntil q.mu.mutex do
        let st ← get
        return st.size > 0 || st.closed
      modify fun st => { st with idle := st.idle - 1 }
    let st ← get
    match st.front with
    | j :: rest =>
      set { st with front := rest, size := st.size - 1 }
      return some j
    | [] =>
      match st.back.reverse with
      | j :: rest =>
        set { st with front := rest, back := [], size := st.size - 1 }
        return some j
      | [] => return none

/-- Capture counters together under the queue lock. A reserved spawn only counts
once the worker enters its loop. The scrape itself can occupy a worker. -/
def metrics (q : JobQueue) : BaseIO (List Metrics.Family) := do
  let (started, idle, queued) ← q.mu.atomically do
    let st ← get
    return (st.started, st.idle, st.size)
  return [
    { name := "lanes_http_offload_workers_created_total"
      help := "Offload workers started by this HTTP server."
      series := .counter [([], started)] },
    { name := "lanes_http_offload_workers_active"
      help := "Started workers outside the idle wait, including a metrics renderer."
      series := .gauge [([], started - idle)] },
    { name := "lanes_http_offload_workers_idle"
      help := "Workers waiting on the offload queue."
      series := .gauge [([], idle)] },
    { name := "lanes_http_offload_workers_limit"
      help := "Maximum workers in the shared HTTP offload pool."
      series := .gauge [([], q.maxWorkers)] },
    { name := "lanes_http_offload_queued"
      help := "Jobs waiting for an offload worker."
      series := .gauge [([], queued)] } ]

def close (q : JobQueue) : BaseIO Unit := do
  q.mu.atomically (modify fun st => { st with closed := true })
  q.cv.notifyAll

end JobQueue

/-- Step one queued offload job using `net.monoMsNow` and `Offload.runs`; returns `true` if a job
was popped. -/
def stepOffloadJob (phase : IO.Ref Phase) (jobs : JobQueue) (net : Loop.Ops := .real) :
    BaseIO Bool := do
  let some job ← jobs.tryRecv | return false
  let now ← net.monoMsNow
  let cancelled ← job.cancelled.get
  let waits := now < job.due_ms && !cancelled
  if Offload.runs ((← phase.get) == .stopping) waits then job.run else job.skip
  return true

/-- An offload thread: takes each job in turn and runs its work unless the server stopped,
its deadline passed, or it was cancelled (`Offload.runs`). The core that started it is pinned
to one CPU, which the thread would inherit, so it unpins itself first. -/
def worker (phase : IO.Ref Phase) (jobs : JobQueue) : BaseIO Unit := do
  Loop.unpin
  jobs.mu.atomically (modify fun st => { st with started := st.started + 1 })
  repeat
    let some job ← jobs.recv | break
    let now ← IO.monoMsNow
    let cancelled ← job.cancelled.get
    let waits := now < job.due_ms && !cancelled
    if Offload.runs ((← phase.get) == .stopping) waits then job.run else job.skip

/-- Let go of the wake pipe: the last of the core and the jobs closes it. -/
def releaseWake (holders : IO.Ref Nat) (wake waker : UInt32) (net : Loop.Ops := .real) :
    BaseIO Unit := do
  if ← holders.modifyGet fun n => (n == 1, n - 1) then
    net.close wake
    net.close waker

/-- Callbacks stored in a core's `Offload.Pool`: `(onLanded, onExpired, onStopped, cancelled)`. -/
abbrev OffloadWaiter := BaseIO Unit × BaseIO Unit × BaseIO Unit × IO.Ref Bool

/-- Run `work` off the core's thread, returning a cancellation hook that marks queued work skipped
and drops the waiter immediately on Gate `504` cancellation (#323). -/
def offloadCancellableWith {β : Type} (phase : IO.Ref Phase) (offloaded : IO.Ref Nat)
    (jobs : JobQueue) (max timeout_ms : Nat) (stopped : IO.Ref Bool)
    (now_ms : IO.Ref Nat) (calls : IO.Ref (Offload.Pool OffloadWaiter))
    (callDeadlines : IO.Ref (TimerQueue Nat)) (landed : IO.Ref (Array Nat))
    (wake waker : UInt32) (holders : IO.Ref Nat)
    (onExpired : BaseIO Unit := pure ()) (work : IO β)
    (tell : Offload.Outcome β → BaseIO Unit) (net : Loop.Ops := .real) : BaseIO (BaseIO Unit) := do
  let stopped ← stopped.get
  let taken ← offloaded.modifyGet fun n =>
    match Offload.take stopped max n with
    | some n => (true, n)
    | none => (false, n)
  unless taken do
    tell .refused
    return pure ()
  let due_ms := (← now_ms.get) + timeout_ms
  let cancelled ← IO.mkRef false
  let ran ← IO.mkRef (Offload.Ran.failed : Offload.Ran β)
  let landedTell : BaseIO Unit := do tell (← ran.get).outcome
  let (id, pool) := Offload.start (landedTell, tell .expired, tell .stopped, cancelled) (← calls.get)
  -- A finished call's deadline stays in the heap until due; `prune` drops those once they
  -- outnumber the calls still flying, so the heap holds within a constant of them.
  let flying := pool.flying.length
  callDeadlines.modify fun q =>
    (q.push due_ms id).prune flying fun e => (pool.flying.lookup e.value).isSome
  calls.set pool
  holders.modify (· + 1)
  let job : Job := {
    due_ms
    cancelled
    run := do
      ran.set (Offload.ran (← work.toBaseIO))
      landed.modify (·.push id)
      -- Given back before the wake, so a request the result's answer lets the client send finds
      -- the place free.
      offloaded.modify (· - 1)
      discard <| net.give waker 0
      releaseWake holders wake waker net
    skip := do
      offloaded.modify (· - 1)
      releaseWake holders wake waker net }
  unless ← jobs.trySend job (discard <| BaseIO.asTask (prio := .dedicated) (worker phase jobs)) do
    job.skip
    let (_, pool) := Offload.finish id (← calls.get)
    calls.set pool
    tell .refused
    return pure ()
  return do
    cancelled.set true
    let (waiter, pool) := Offload.finish id (← calls.get)
    calls.set pool
    if waiter.isSome then onExpired

/-- Run `work` off the core's thread without retaining the cancel handle. -/
def offloadWith {β : Type} (phase : IO.Ref Phase) (offloaded : IO.Ref Nat)
    (jobs : JobQueue) (max timeout_ms : Nat) (stopped : IO.Ref Bool)
    (now_ms : IO.Ref Nat) (calls : IO.Ref (Offload.Pool OffloadWaiter))
    (callDeadlines : IO.Ref (TimerQueue Nat)) (landed : IO.Ref (Array Nat))
    (wake waker : UInt32) (holders : IO.Ref Nat) (work : IO β)
    (tell : Offload.Outcome β → BaseIO Unit) (net : Loop.Ops := .real) : BaseIO Unit :=
  discard <| offloadCancellableWith phase offloaded jobs max timeout_ms stopped now_ms calls
    callDeadlines landed wake waker holders (pure ()) work tell net

end Lanes.Http.Cores
