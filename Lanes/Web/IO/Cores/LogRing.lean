/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Runtime.IO.Log
public import Std.Sync.Mutex

/-!
Bounded non-blocking log ring for per-core HTTP event loops: core threads enqueue formatted access
log lines without ever blocking on stderr/stdout syscalls, while one background thread drains
batches to the underlying `Log.Sink` and is joined cleanly on `LogRing.stop`.
-/

public section

namespace Lanes.Http.Cores

private structure LogRingState where
  queue : Array String := #[]
  closed : Bool := false
  dropped : Nat := 0

/-- Bounded non-blocking log ring flushed by a single background thread joined on `stop`. -/
structure LogRing where
  private mk ::
  cap : Nat
  private target : Log.Sink
  private mu : Std.Mutex LogRingState
  private cv : Std.Condvar
  private worker : Option (Task Unit)

namespace LogRing

private def flushLoop (target : Log.Sink) (mu : Std.Mutex LogRingState) (cv : Std.Condvar) :
    BaseIO Unit := do
  repeat
    let (batch, done) ← mu.atomically do
      let st ← get
      if st.queue.isEmpty && !st.closed then
        cv.waitUntil mu.mutex do
          let st ← get
          return !st.queue.isEmpty || st.closed
      let st ← get
      let batch := st.queue
      let done := st.closed && batch.isEmpty
      set { st with queue := #[] }
      return (batch, done)
    for line in batch do
      target.write line
    if done then break

/-- Start a bounded log ring writing to `target`. When `target` is `.off`, starts no thread. -/
def start (target : Log.Sink) (cap : Nat := 4096) : BaseIO LogRing := do
  let cap := max 1 cap
  let mu ← Std.Mutex.new ({} : LogRingState)
  let cv ← Std.Condvar.new
  match target with
  | .off => return { cap, target, mu, cv, worker := none }
  | .stderr | .call _ =>
    let task ← BaseIO.asTask (prio := .dedicated) (flushLoop target mu cv)
    return { cap, target, mu, cv, worker := some task }

/-- Non-blocking enqueue: returns `false` and increments `dropped` if full or closed. -/
private def tryPush (r : LogRing) (line : String) : BaseIO Bool := do
  let (accepted, wake) ← r.mu.atomically do
    let st ← get
    if st.closed || st.queue.size ≥ r.cap then
      set { st with dropped := st.dropped + 1 }
      return (false, false)
    let wasEmpty := st.queue.isEmpty
    set { st with queue := st.queue.push line }
    return (true, wasEmpty)
  if wake then r.cv.notifyOne
  return accepted

/-- A `Log.Sink` backed by this ring (`.off` when the target is `.off`). -/
def sink (r : LogRing) : Log.Sink :=
  match r.target with
  | .off => .off
  | .stderr | .call _ => .call fun line => discard <| r.tryPush line

/-- Number of lines dropped because the ring reached `cap` or was closed. -/
def dropped (r : LogRing) : BaseIO Nat :=
  r.mu.atomically (return (← get).dropped)

/-- Mark the ring closed, flush all already-enqueued lines, and join the background thread. -/
def stop (r : LogRing) : BaseIO Unit := do
  r.mu.atomically (modify fun st => { st with closed := true })
  r.cv.notifyAll
  match r.worker with
  | some t => IO.wait t
  | none => pure ()

end LogRing

end Lanes.Http.Cores
