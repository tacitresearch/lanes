/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async
public import Lanes.Runtime.LoopPlace
public import Lanes.Lib.Net.IO.Loop
public import Lanes.Lib.Net.IO.Resolve
public import Lanes.Lib.Time.IO.Clock
public import Lanes.Lib.Crypto.Random
public import Lanes.Data.Moment

/-! A loop on a thread of its own for callers off the cores (`Runner`), and the moment such a
caller reads (`Moment.read`). -/

@[expose] public section

namespace Lanes

/-- The moment of a call made now: the wall clock and 64 random bits. -/
def Moment.read : IO Moment := do
  return { now_ms := ← Clock.wallMs, seed := ← Random.randomUInt64 }

end Lanes

namespace Lanes.Runtime

/-- What a runner's loop calls of the state it was started with. -/
structure Runner.Hooks where
  ready : UInt32 → UInt64 → BaseIO Unit := fun _ _ => pure ()
  tick : BaseIO Unit := pure ()
  wakeAt : BaseIO (Option Nat) := pure none
  stop : BaseIO Unit := pure ()
  /-- Whether the thread stays while no call, wake or offloaded work waits, as for a driver whose
  connections the server may write to. Otherwise it ends then, and the next call starts another,
  so a database left open does not keep its process from ending. -/
  keepsThread : Bool := false

structure Runner.Config where
  /-- The most works offloaded from the runner's thread at once; one more is refused. -/
  offload_max : Nat := 64
  /-- The most calls waiting for the thread (`submit`); one more is refused. -/
  queue_max : Nat := 1024
  /-- How long a thread with nothing to do waits for a call before it ends (`Hooks.keepsThread`). -/
  linger_ms : Nat := 100

/-- A call handed to the runner's thread, and what tells its caller it will not run. -/
private structure Runner.Item where
  run : ReqId → BaseIO Unit
  refuse : BaseIO Unit

private inductive Runner.Phase where
  /-- No thread runs. -/
  | parked
  | running (items : Array Runner.Item)
  | stopped

/-- A loop on a thread of its own: each call handed to it (`submit`) runs on its thread, with its
own `ReqId`, and its state is touched by no other thread at once. -/
structure Runner where
  private mk ::
  private phase : IO.Ref Runner.Phase
  /-- Wakes the thread from its wait. -/
  private wake : BaseIO Unit
  private queue_max : Nat
  /-- Starts the thread. -/
  private resume : IO.Ref (BaseIO Unit)
  /-- Runs the hooks' `stop` and lets go of the loop, on a parked runner. -/
  private finish : BaseIO Unit
  private ended : IO.Promise Unit

namespace Runner

/-- Hand `item` to the thread, starting it if parked; once stopped, or with `limit` items
waiting, it is refused. -/
private def push (phase : IO.Ref Phase) (wake : BaseIO Unit) (resume : IO.Ref (BaseIO Unit))
    (item : Item) (limit : Option Nat := none) : BaseIO Bool := do
  let (taken, start) ← phase.modifyGet fun
    | .parked => ((true, true), .running #[item])
    | .running items =>
      if limit.all (items.size < ·) then ((true, false), .running (items.push item))
      else ((false, false), .running items)
    | .stopped => ((false, false), .stopped)
  if start then (← resume.get)
  else if taken then wake
  else item.refuse
  return taken

/-- Run `work` off the thread, told on the thread what became of it, within `offload_max`; the
action returned cancels it, and a cancelled work's waiter is told nothing. -/
private def offload (push : Item → BaseIO Bool) (flying : IO.Ref Nat) (offload_max : Nat)
    (work : IO Unit) (tell : Offload.Outcome Unit → BaseIO Unit) : BaseIO (BaseIO Unit) := do
  let taken ← flying.modifyGet fun n => if n < offload_max then (true, n + 1) else (false, n)
  unless taken do
    tell .refused
    return pure ()
  let waits ← IO.mkRef true
  let told (t : Offload.Outcome Unit) : BaseIO Unit := do
    if ← waits.modifyGet fun w => (w, false) then tell t
  discard <| IO.asTask (prio := .dedicated) do
    Loop.unpin
    let ran := Offload.ran (← work.toBaseIO)
    -- Pushed before it is given back, so the thread does not park while its outcome is on the way.
    discard <| push { run := fun _ => told ran.outcome, refuse := told .stopped }
    flying.modify (· - 1)
  return waits.set false

/-- Start the runner on the state `openOn` makes for its place; the state is the runner's from
now on, and what the hooks call of it. -/
@[no_expose] def start {State : Type} (cfg : Config) (openOn : LoopPlace → IO State) (hooks : State → Hooks) :
    IO (Runner × State) := do
  let loopFd ← Loop.new
  if loopFd == Loop.failed then throw (IO.userError "Runner: Loop.new failed")
  let pair ← Loop.pipe
  let pipeRead := pair.toUInt32
  let pipeWrite := (pair >>> 32).toUInt32
  let added ← if pipeRead == Loop.failed || pipeWrite == Loop.failed then pure false
    else Loop.add loopFd pipeRead
  if !added then
    if pipeRead != Loop.failed then Loop.close pipeRead
    if pipeWrite != Loop.failed then Loop.close pipeWrite
    Loop.close loopFd
    throw (IO.userError "Runner: wake pipe setup failed")
  -- Each wake holds the pipe while it writes, and the last holder closes it: no write reaches a reused fd.
  let held ← IO.mkRef 1
  let letGo : BaseIO Unit := do
    if ← held.modifyGet fun n => (n == 1, n - 1) then
      Loop.close pipeRead
      Loop.close pipeWrite
  let wake : BaseIO Unit := do
    if ← held.modifyGet fun n => if n > 0 then (true, n + 1) else (false, 0) then
      discard <| Loop.give pipeWrite 0
      letGo
  let phase ← IO.mkRef Phase.parked
  let resume ← IO.mkRef (pure () : BaseIO Unit)
  let flying ← IO.mkRef 0
  let place : LoopPlace := {
    index := 0, cores := 1
    watch := fun fd => Loop.add loopFd fd
    close := Loop.close
    now_ms := IO.monoMsNow
    wall_ms := do match ← Clock.wallMs.toBaseIO with | .ok t => pure t | .error _ => pure 0
    offloadCancellable := offload (push phase wake resume) flying cfg.offload_max }
  let state ← match ← (openOn place).toBaseIO with
    | .ok s => pure s
    | .error e =>
      Loop.close pipeRead; Loop.close pipeWrite; Loop.close loopFd
      throw e
  let h := hooks state
  let ended ← IO.Promise.new
  let finish : BaseIO Unit := do
    h.stop
    letGo
    Loop.close loopFd
    ended.resolve ()
  let nextId ← IO.mkRef 1
  let run : BaseIO Unit := do
    -- A call from a pinned HTTP core may start this thread, which would inherit its one CPU.
    Loop.unpin
    let mut events := ByteArray.empty
    let mut idle := false
    repeat
      match ← phase.modifyGet fun
          | .running items => (some items, .running #[])
          | .parked => (none, .parked)
          | .stopped => (none, .stopped) with
      | some items =>
        unless items.isEmpty do idle := false
        for item in items do item.run (← nextId.modifyGet fun n => (n, n + 1))
      | none =>
        finish
        break
      h.tick
      let due ← h.wakeAt
      let inFlight ← flying.get
      let parks := !h.keepsThread && due.isNone && inFlight == 0
      if parks && idle then
        if ← phase.modifyGet fun
            | .running items => if items.isEmpty then (true, .parked) else (false, .running items)
            | .parked => (false, .parked)
            | .stopped => (false, .stopped) then
          break
      let waitMs : UInt32 ← match due with
        | none => pure (if parks then cfg.linger_ms.toUInt32 else 5000)
        | some due =>
          let now ← IO.monoMsNow
          pure (if due ≤ now then 0 else (min (due - now) 1000).toUInt32)
      events ← Loop.wait loopFd events waitMs
      idle := parks && events.isEmpty
      for i in [0:events.size / 8] do
        let ev := Loop.event events i.toUSize
        let sock := (ev >>> 8).toUInt32
        let flags := ev &&& 0xFF
        if sock == pipeRead then
          repeat
            if (← Loop.receive pipeRead) ≥ Loop.ended then break
        else h.ready sock flags
  resume.set (discard <| BaseIO.asTask run (prio := .dedicated))
  if h.keepsThread then
    phase.set (.running #[])
    (← resume.get)
  return ({ phase, wake, queue_max := cfg.queue_max, resume, finish, ended }, state)

/-- Stop the runner: calls not yet run are refused, the hooks' `stop` runs, and its thread, if
one runs, is joined. -/
@[no_expose] def stop (r : Runner) : BaseIO Unit := do
  match ← r.phase.modifyGet fun p => (p, .stopped) with
  | .stopped => pure ()
  | .parked => r.finish
  | .running items =>
    for item in items do item.refuse
    r.wake
  discard <| IO.wait r.ended.result?

/-- Run `act` on the thread, with a `ReqId` of its own, and wait for what it tells; `refused`
when the runner has stopped, `queue_max` calls wait, or `act` tells nothing. -/
@[no_expose] def submit {α : Type} (r : Runner) (refused : α) (act : ReqId → (α → BaseIO Unit) → BaseIO Unit) :
    Std.Async.Async α := do
  have : Nonempty α := ⟨refused⟩
  let done ← IO.Promise.new
  let item : Item := { run := fun id => act id done.resolve, refuse := done.resolve refused }
  unless ← push r.phase r.wake r.resume item (some r.queue_max) do return refused
  return (← Net.resolved done).getD refused

end Runner

end Lanes.Runtime
