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

structure Runner.Config where
  /-- The most works offloaded from the runner's thread at once; one more is refused. -/
  offload_max : Nat := 64

/-- A call handed to the runner's thread, and what tells its caller it will not run. -/
private structure Runner.Item where
  run : ReqId → BaseIO Unit
  refuse : BaseIO Unit

/-- A loop on a thread of its own: each call handed to it (`submit`) runs on its thread, with its
own `ReqId`, and its state is touched by no other thread. -/
structure Runner where
  private mk ::
  /-- `none` once stopped. -/
  private pending : IO.Ref (Option (Array Runner.Item))
  private waker : UInt32
  private nextId : IO.Ref Nat
  private task : Task (Except IO.Error Unit)

namespace Runner

private def wake (waker : UInt32) : BaseIO Unit :=
  discard <| Loop.give waker 0

/-- Hand `run` to the thread's queue; false once stopped. -/
private def push (pending : IO.Ref (Option (Array Item))) (waker : UInt32) (item : Item) :
    BaseIO Bool := do
  let taken ← pending.modifyGet fun
    | none => (false, none)
    | some items => (true, some (items.push item))
  if taken then wake waker
  return taken

/-- Run `work` off the thread, told on the thread what became of it, within `offload_max`; the
action returned cancels it, and a cancelled work's waiter is told nothing. -/
private def offload (pending : IO.Ref (Option (Array Item))) (waker : UInt32)
    (flying : IO.Ref Nat) (offload_max : Nat) (work : IO Unit)
    (tell : Offload.Told Unit → BaseIO Unit) : BaseIO (BaseIO Unit) := do
  let taken ← flying.modifyGet fun n => if n < offload_max then (true, n + 1) else (false, n)
  unless taken do
    tell .refused
    return pure ()
  let waits ← IO.mkRef true
  let told (t : Offload.Told Unit) : BaseIO Unit := do
    if ← waits.modifyGet fun w => (w, false) then tell t
  discard <| IO.asTask (prio := .dedicated) do
    let outcome := Offload.outcome (← work.toBaseIO)
    flying.modify (· - 1)
    discard <| push pending waker { run := fun _ => told outcome.told, refuse := told .stopped }
  return waits.set false

/-- Start the thread on the state `openOn` makes for its place; the state is the thread's from
now on, and what the hooks call of it. -/
@[no_expose] def start {State : Type} (cfg : Config) (openOn : LoopPlace → IO State) (hooks : State → Hooks) :
    IO (Runner × State) := do
  let loopFd ← Loop.new
  if loopFd == Loop.failed then throw (IO.userError "Runner: Loop.new failed")
  let pair ← Loop.pipe
  let pipeRead := pair.toUInt32
  let pipeWrite := (pair >>> 32).toUInt32
  if pipeRead == Loop.failed || pipeWrite == Loop.failed || !(← Loop.add loopFd pipeRead) then
    if pipeRead != Loop.failed then Loop.close pipeRead
    if pipeWrite != Loop.failed then Loop.close pipeWrite
    Loop.close loopFd
    throw (IO.userError "Runner: wake pipe setup failed")
  let pending ← IO.mkRef (some #[] : Option (Array Item))
  let flying ← IO.mkRef 0
  let place : LoopPlace := {
    index := 0, cores := 1
    watch := fun fd => Loop.add loopFd fd
    close := Loop.close
    now_ms := IO.monoMsNow
    wall_ms := do match ← Clock.wallMs.toBaseIO with | .ok t => pure t | .error _ => pure 0
    offloadCancellable := offload pending pipeWrite flying cfg.offload_max }
  let state ← match ← (openOn place).toBaseIO with
    | .ok s => pure s
    | .error e =>
      Loop.close pipeRead; Loop.close pipeWrite; Loop.close loopFd
      throw e
  let h := hooks state
  let nextId ← IO.mkRef 1
  let run : IO Unit := do
    let mut events := ByteArray.empty
    repeat
      match ← pending.modifyGet fun p => (p, p.map fun _ => #[]) with
      | some items => for item in items do item.run (← nextId.modifyGet fun n => (n, n + 1))
      | none =>
        h.stop
        Loop.close pipeRead
        Loop.close pipeWrite
        Loop.close loopFd
        break
      h.tick
      let waitMs : UInt32 ← match ← h.wakeAt with
        | none => pure 5000
        | some due =>
          let now ← IO.monoMsNow
          pure (if due ≤ now then 0 else (min (due - now) 1000).toUInt32)
      events ← Loop.wait loopFd events waitMs
      for i in [0:events.size / 8] do
        let ev := Loop.event events i.toUSize
        let sock := (ev >>> 8).toUInt32
        let flags := ev &&& 0xFF
        if sock == pipeRead then
          repeat
            if (← Loop.receive pipeRead) ≥ Loop.ended then break
        else h.ready sock flags
  let task ← IO.asTask run (prio := .dedicated)
  return ({ pending, waker := pipeWrite, nextId, task }, state)

/-- Stop the thread: calls not yet run are refused, the hooks' `stop` runs, and it is joined. -/
@[no_expose] def stop (r : Runner) : BaseIO Unit := do
  let some items ← r.pending.modifyGet fun p => (p, none) | return
  for item in items do item.refuse
  wake r.waker
  discard <| IO.wait r.task

/-- Run `act` on the thread, with a `ReqId` of its own, and wait for what it tells; `refused`
when the runner has stopped or `act` tells nothing. -/
@[no_expose] def submit {α : Type} (r : Runner) (refused : α) (act : ReqId → (α → BaseIO Unit) → BaseIO Unit) :
    Std.Async.Async α := do
  have : Nonempty α := ⟨refused⟩
  let done ← IO.Promise.new
  let item : Item := { run := fun id => act id done.resolve, refuse := done.resolve refused }
  unless ← push r.pending r.waker item do return refused
  return (← Net.resolved done).getD refused

end Runner

end Lanes.Runtime
