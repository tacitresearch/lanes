/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.DHashMap
public import Std.Data.TreeMap
public import Std.Sync
public import Std.Time
public import Lanes.Runtime.Plan
public import Lanes.Runtime.IO.Mailbox
public import Lanes.Runtime.IO.Park

/-!
Actors on cores (issue #415). Each actor lives on one core (`Cores.Plan.home`), and only that
core's thread steps it or reads its slot. A message for an actor of another core, and an input
from any other thread, crosses through that core's mailbox (`Lanes.Mailbox`): the one place a
value crosses a thread. A core is a `Cores.Host`, what one thread does; `Cores.Runtime` runs one
a thread.

It performs the transitions of `Cores.Step` (`Lanes/Runtime/Cores.lean`) and decides nothing
the pure functions do not: `Sched.Slot` for an actor, `Cores.Plan.split` for where a step's
messages go, `Mailbox.post` for a post.

- The boot is `Sched.Slot.boot` of each actor of `sys.boot`, in order, on the starting thread
  before any core runs; what it sent is in its receivers' mailboxes. Each core then makes its
  own references to its actors, so that their state is its thread's alone.
- A turn drains the inbox, rings each timer due that its actor still has pending, and steps
  each actor with mail on up to `budget` items. What a step sent to another core is posted
  before the core steps again.
- A step that sends to another core holds the process's lock shared from its write-back to its
  last post; a step that stops holds it alone, and drains its core's inbox under it, so no core
  has a message left to post and none to the stopping actor waits in the inbox (`Model.Clear`).
- A post that overflows its mailbox goes to `onOverflow`, by default the process's restart
  (`Cores.Step.restart`).
- With `record`, each transition is recorded under one lock, in the order it happened.
-/

public section

namespace Lanes.Cores

open Lanes.Sched (Slot Item)

variable {σ : Signature}

/-- A post that found its mailbox full of mail: which core posted, and to which. -/
structure Overflow where
  core : Nat
  target : Nat

/-- What the cores do by default when a post overflows: report it on standard error and end the
process with status 75, for its supervisor to start it again. -/
def Overflow.restart (o : Overflow) : IO Unit := do
  IO.eprintln s!"lanes: core {o.core} found the mailbox of core {o.target} full of messages; \
    restarting the process, which drops them"
  IO.Process.exit 75

/-- How actors run on cores. Every field has a default. -/
structure Config where
  /-- Cores; `0` is the machine's hardware threads. -/
  cores : Nat := 0
  /-- Inputs from other threads that wait in one core's mailbox, at most. -/
  inbox_max : Nat := 1024
  /-- Messages from other cores that wait in one core's mailbox, at most. -/
  mail_max : Nat := 65536
  /-- Items a core handles for one actor in a turn before it goes on to the next. At least one. -/
  budget : Nat := 64
  /-- Keep the events performed, for tests. -/
  record : Bool := false
  onOverflow : Overflow → IO Unit := Overflow.restart

/-- What a core shares with the other threads: its mailbox, the reads of its actors' states
asked of it, its wake, and the counts it publishes at the end of each turn. -/
structure Lane (sys : System σ) where
  inbox : Mailbox (Post σ)
  asks : IO.Ref (List ((i : σ.Id) × IO.Promise (sys.State i)))
  /-- Tells the core's thread there is something for it: a parker's unpark, or a write to a pipe
  its loop waits for. -/
  wake : BaseIO Unit
  /-- Messages posted to other cores, posts drained, pending timers, and whether the core has
  work left: written by the core at the end of each turn, read by `idle`. -/
  posted : IO.Ref Nat
  drained : IO.Ref Nat
  timers : IO.Ref Nat
  busy : IO.Ref Bool

/-- What every core shares. -/
structure Shared (sys : System σ) where
  plan : Plan σ
  lanes : Array (Lane sys)
  /-- Shared by a step that posts to another core, from its write-back to its last post; taken
  alone by a step that stops its actor. -/
  sending : Std.BaseSharedMutex
  recording : Option (Std.BaseMutex × IO.Ref (Array (Event σ)))
  /-- Inputs taken from other threads, in every mailbox. -/
  accepted : IO.Ref Nat
  stopping : IO.Ref Bool
  /-- The monotonic clock and the wall clock at the start. -/
  epoch : Nat
  wall : Nat

def Shared.lane (sh : Shared sys) (c : Nat) : Option (Lane sys) :=
  sh.lanes[c]?

/-- What every core of `sys` shares, a core for each of `wakes`, actor `i` on core `home i`
(counted round). -/
def Shared.new (sys : System σ) (config : Config) (home : σ.Id → Nat)
    (wakes : Array (BaseIO Unit)) : IO (Shared sys) := do
  let cores := max 1 wakes.size
  let plan : Plan σ :=
    { home := (fun i => home i % cores), inbox_max := config.inbox_max, mail_max := config.mail_max }
  let lanes ← wakes.mapM fun wake => do
    return ({ inbox := ← Mailbox.new plan.bounds wake, asks := ← IO.mkRef [], wake
              posted := ← IO.mkRef 0, drained := ← IO.mkRef 0, timers := ← IO.mkRef 0
              busy := ← IO.mkRef true } : Lane sys)
  let recording ← if config.record then
      some <$> (return (← Std.BaseMutex.new, ← IO.mkRef #[]))
    else pure none
  return { plan, lanes, sending := ← Std.BaseSharedMutex.new, recording
           accepted := ← IO.mkRef 0, stopping := ← IO.mkRef false, epoch := ← IO.monoMsNow
           wall := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.toInt.toNat }

/-- Post an input from any thread to its actor's core. `false`: that core's mailbox is full, or
the cores have stopped. -/
def Shared.offer {sys : System σ} (sh : Shared sys) (x : σ.In) : BaseIO Bool := do
  if ← sh.stopping.get then return false
  let some lane := sh.lane (sh.plan.home (sys.accept x).1) | return false
  match ← lane.inbox.send .input (.input x) with
  | .taken _ =>
    sh.accepted.modify (· + 1)
    return true
  | .refused | .overflow => return false

/-- One core: its actors, which only its thread touches. -/
structure Host (sys : System σ) [Hashable σ.Id] where
  index : Nat
  shared : Shared sys
  lane : Lane sys
  budget : Nat
  onOutput : σ.Out → BaseIO Unit
  onOverflow : Overflow → IO Unit
  slots : IO.Ref (Std.DHashMap σ.Id fun i => IO.Ref (Slot sys i))
  ready : IO.Ref (Fifo σ.Id)
  /-- The timers armed, by their deadline and the order they were armed in. -/
  agenda : IO.Ref (Std.TreeMap Kernel.Due ((i : σ.Id) × σ.Msg i × Kernel.Due))
  alarms : IO.Ref Nat
  seed : IO.Ref UInt64
  posted : IO.Ref Nat
  drained : IO.Ref Nat
  timers : IO.Ref Nat

/-- SplitMix64 (Steele, Lea and Flood, 2014): the next state of a generator, and its output. -/
def splitMix (x : UInt64) : UInt64 × UInt64 :=
  let x := x + 0x9E3779B97F4A7C15
  let z := (x ^^^ (x >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (x, z ^^^ (z >>> 31))

namespace Host

variable {sys : System σ} [Hashable σ.Id]

def clock (h : Host sys) : BaseIO Nat :=
  return h.shared.wall + ((← IO.monoMsNow) - h.shared.epoch)

def moment (h : Host sys) : BaseIO Moment := do
  let now_ms ← h.clock
  let seed ← h.seed.modifyGet fun x => match splitMix x with | (x, out) => (out, x)
  return { now_ms, seed }

def record (h : Host sys) (events : List (Event σ)) : BaseIO Unit := do
  if let some (_, log) := h.shared.recording then log.modify (· ++ events.toArray)

def locked {α : Type} (h : Host sys) (x : BaseIO α) : BaseIO α := do
  match h.shared.recording with
  | some (lock, _) =>
    lock.lock
    let a ← x
    lock.unlock
    return a
  | none => x

/-- The slot of `i`, made the first time it is asked for. -/
def slot (h : Host sys) (i : σ.Id) : BaseIO (IO.Ref (Slot sys i)) := do
  if let some r := (← h.slots.get).get? i then return r
  let r ← IO.mkRef (Slot.fresh sys i)
  h.slots.modify (·.insert i r)
  return r

/-- Put `x` in `i`'s mailbox, and `i` on the run queue if it was idle. -/
def push (h : Host sys) (i : σ.Id) (x : Item σ i) : BaseIO Unit := do
  let r ← h.slot i
  if ← r.modifyGet fun s => match s.push x with | (q, s) => (q, s) then
    h.ready.modify (·.push i)

def land (h : Host sys) : Post σ → BaseIO Unit
  | .input x => do
    h.record [.input x]
    match sys.accept x with
    | ⟨i, msg⟩ => h.push i (.msg none msg)
  | .mail e => h.push e.dst (.msg e.src e.msg)

/-- Drain the inbox into the actors' mailboxes (`Cores.Step.drain`). -/
def drain (h : Host sys) : BaseIO Unit := do
  let n ← h.locked do
    let posts ← h.lane.inbox.take
    for x in posts do h.land x
    return posts.length
  if n != 0 then h.drained.modify (· + n)

/-- Ring each timer due that its actor still has pending (`Cores.Step.ring`); an entry for one
cancelled or armed again is dropped. -/
def ring (h : Host sys) (now_ms : Nat) : BaseIO Unit := do
  let due ← h.agenda.modifyGet fun a =>
    let ready := a.toList.takeWhile (·.1.deadline_ms ≤ now_ms)
    (ready.map (·.2), ready.foldl (fun a e => a.erase e.1) a)
  for ⟨i, msg, d⟩ in due do
    let r ← h.slot i
    if (← r.get).cell.timers.contains (msg, d) then h.push i (.timer msg d)

def arm (h : Host sys) (i : σ.Id) (armed : List (σ.Msg i × Kernel.Due)) : BaseIO Unit := do
  for (msg, due) in armed do
    let n ← h.alarms.modifyGet fun n => (n, n + 1)
    h.agenda.modify (·.insert ⟨due.deadline_ms, n⟩ ⟨i, msg, due⟩)

/-- Post what a step of `i` sent to other cores, in order. -/
def post (h : Host sys) (away : List (Envelope σ)) : BaseIO Unit := do
  for e in away do
    let target := h.shared.plan.home e.dst
    let some lane := h.shared.lane target | continue
    match ← lane.inbox.send .mail (.mail e) with
    | .taken _ => h.posted.modify (· + 1)
    | .refused | .overflow =>
      discard <| (h.onOverflow { core := h.index, target }).toBaseIO

/-- Step `i` once on the next item of its mailbox (`Cores.Step.step`, `Cores.Step.stale`).
`false` when its mailbox was empty. -/
def step (h : Host sys) (i : σ.Id) (r : IO.Ref (Slot sys i)) : BaseIO Bool := do
  let t ← h.moment
  let (taken, before) ← r.modifyGet fun s =>
    let pending := s.pending
    match s.take with
    | (taken, s) => ((taken, pending), s)
  match taken with
  | .empty => return false
  | .stale => return true
  | .job j =>
    let result := j.run t
    let stops := result.2.any Effect.isStop
    let plan := h.shared.plan
    let crosses := plan.crosses i result.2
    if stops then
      h.shared.sending.write
      h.drain
    else if crosses then h.shared.sending.read
    let (c, after) ← h.locked do
      let (c, after) ← r.modifyGet fun s =>
        match s.put t.now_ms result with
        | (s, c) => ((c, s.pending), s)
      h.record (.tick t :: j.work.event :: c.outputs.map .output)
      return (c, after)
    let (here, away) := plan.split i c.sends
    for e in here do h.push e.dst (.msg e.src e.msg)
    h.post away
    if stops then h.shared.sending.unlockWrite
    else if crosses then h.shared.sending.unlockRead
    h.timers.modify (· + after - before)
    h.arm i c.armed
    for out in c.outputs do h.onOutput out
    return true

/-- Step `i` on up to `budget` items, then let it go, putting it back on the run queue if it
has mail left. -/
def serve (h : Host sys) (i : σ.Id) : BaseIO Unit := do
  let r ← h.slot i
  unless ← r.modifyGet fun s => match s.begin with | (ok, s) => (ok, s) do return
  let mut n := 0
  while n < max 1 h.budget do
    unless ← h.step i r do break
    n := n + 1
  if ← r.modifyGet fun s => match s.release with | (q, s) => (q, s) then
    h.ready.modify (·.push i)

/-- Answer the reads of states asked of this core. -/
def answer (h : Host sys) : BaseIO Unit := do
  let asks ← h.lane.asks.modifyGet fun a => (a, [])
  for ⟨i, reply⟩ in asks.reverse do
    reply.resolve (← (← h.slot i).get).cell.state

/-- Publish the counts `idle` reads. -/
def publish (h : Host sys) (busy : Bool) : BaseIO Unit := do
  h.lane.posted.set (← h.posted.get)
  h.lane.drained.set (← h.drained.get)
  h.lane.timers.set (← h.timers.get)
  h.lane.busy.set busy

/-- One turn: drain, ring, step every actor that had mail at its start. `true` if work is left. -/
def turn (h : Host sys) : BaseIO Bool := do
  h.answer
  h.drain
  h.ring (← h.clock)
  let queued := (← h.ready.get).length
  for _ in [0:queued] do
    let some i ← h.ready.modifyGet (fun q => match q.pop? with
      | some (i, q) => (some i, q)
      | none => (none, q)) | break
    h.serve i
  let busy := !(← h.ready.get).isEmpty
  h.publish busy
  return busy

/-- When the next timer is due, if one is armed. -/
def wakeAt (h : Host sys) : BaseIO (Option Nat) :=
  return (← h.agenda.get).minKey?.map (·.deadline_ms)

/-- An input that came to this core's thread: on its actor's core it arrives at once
(`Cores.Step.input`); for another core it is posted (`Cores.Step.forward`). `false`: refused. -/
def input (h : Host sys) (x : σ.In) : BaseIO Bool := do
  if h.shared.plan.home (sys.accept x).1 == h.index then
    h.locked do
      h.record [.input x]
      match sys.accept x with
      | ⟨i, msg⟩ => h.push i (.msg none msg)
    return true
  else h.shared.offer x

/-- The core's thread: take turns until the process stops, parking between them for at most
the time to the next timer. On a stop it drains once more. -/
def run (h : Host sys) (parker : Parker) : BaseIO Unit := do
  repeat
    if ← h.shared.stopping.get then
      h.answer
      h.drain
      h.publish false
      break
    if ← h.turn then continue
    match ← h.wakeAt with
    | some at_ms =>
      let now ← h.clock
      if now < at_ms then parker.parkAtMost (at_ms - now)
    | none => parker.park

end Host

/-- A system's actors running on cores. Start one with `Cores.Runtime.start`, hand it inputs
with `tryInput` or `input`, and end it with `stop`. -/
structure Runtime (sys : System σ) [Hashable σ.Id] where
  private mk ::
  shared : Shared sys
  private threads : Array (Task Unit)
  private finished : IO.Promise Unit

namespace Runtime

variable {sys : System σ} [Hashable σ.Id]

/-- The slots of `sys.boot` started in order (`Sched.Slot.boot`), what they sent put in their
receivers' mailboxes, the commits for their timers and outputs, and the events. -/
def boot (sys : System σ) (now_ms : Nat) :
    List ((i : σ.Id) × Slot sys i) × List ((i : σ.Id) × List (σ.Msg i × Kernel.Due)) ×
      List σ.Out × List (Event σ) := Id.run do
  let mut slots : Std.DHashMap σ.Id (Slot sys) := {}
  let mut armed := []
  let mut outputs := []
  let mut events := []
  for i in sys.boot do
    let s := (slots.get? i).getD (Slot.fresh sys i)
    let (s, c) := s.boot now_ms
    slots := slots.insert i s
    for e in c.sends do
      let d := (slots.get? e.dst).getD (Slot.fresh sys e.dst)
      slots := slots.insert e.dst (d.push (.msg e.src e.msg)).2
    armed := armed ++ [⟨i, c.armed⟩]
    outputs := outputs ++ c.outputs
    events := events ++ c.outputs.map .output
  return (slots.toList.map fun ⟨i, s⟩ => ⟨i, s⟩, armed, outputs, events)

/-- Make core `index`'s host on its own thread, with its actors of the boot. -/
def host (sh : Shared sys) (index budget : Nat) (onOutput : σ.Out → BaseIO Unit)
    (onOverflow : Overflow → IO Unit) (lane : Lane sys) (booted : List ((i : σ.Id) × Slot sys i))
    (armed : List ((i : σ.Id) × List (σ.Msg i × Kernel.Due))) : BaseIO (Host sys) := do
  let bytes ← IO.getRandomBytes 8 |>.toBaseIO
  let seed := match bytes with
    | .ok b => b.foldl (fun (x : UInt64) b => (x <<< 8) ||| b.toUInt64) 0
    | .error _ => index.toUInt64
  let h : Host sys := {
    index, shared := sh, lane, budget, onOutput, onOverflow
    slots := ← IO.mkRef {}, ready := ← IO.mkRef {}, agenda := ← IO.mkRef {}
    alarms := ← IO.mkRef 0, seed := ← IO.mkRef seed, posted := ← IO.mkRef 0
    drained := ← IO.mkRef 0, timers := ← IO.mkRef 0 }
  for ⟨i, s⟩ in booted do
    if sh.plan.home i == index then
      h.slots.modify (·.insert i (← IO.mkRef s))
      if !s.mail.isEmpty then h.ready.modify (·.push i)
      h.timers.modify (· + s.pending)
  for ⟨i, a⟩ in armed do
    if sh.plan.home i == index then h.arm i a
  return h

/-- Start `sys` on `config.cores` cores, actor `i` on core `home i` (counted round). Each output
goes to `onOutput` on the thread of the core that put it out, which must not wait. -/
def start (sys : System σ) (config : Config := {}) (home : σ.Id → Nat := fun i => (hash i).toNat)
    (onOutput : σ.Out → BaseIO Unit := fun _ => pure ()) : IO (Runtime sys) := do
  let cores := max 1 (if config.cores == 0 then
    (System.Platform.Internal.getHardwareConcurrency ()).toNat else config.cores)
  let parkers ← (Array.range cores).mapM fun _ => Parker.new
  let sh ← Shared.new sys config home (parkers.map (·.unpark))
  let recording := sh.recording
  let (booted, armed, outputs, events) := boot sys sh.wall
  if let some (_, log) := recording then log.set events.toArray
  for out in outputs do onOutput out
  let threads ← sh.lanes.mapIdxM fun index lane => do
    BaseIO.asTask (prio := .dedicated) do
      let h ← host sh index config.budget onOutput config.onOverflow lane booted armed
      h.run (parkers[index]?.getD (← Parker.new))
  let finished ← IO.Promise.new
  discard <| BaseIO.mapTasks (tasks := threads.toList) fun _ => finished.resolve ()
  return { shared := sh, threads, finished }

/-- Hand over an input if its core's mailbox has room. `false`: it is full, or the cores have
stopped. -/
def tryInput (rt : Runtime sys) (x : σ.In) : BaseIO Bool :=
  rt.shared.offer x

/-- Hand over an input, waiting while its core's mailbox is full. Throws once the cores have
stopped. -/
def input (rt : Runtime sys) (x : σ.In) : IO Unit := do
  repeat
    if ← rt.tryInput x then return
    if ← rt.shared.stopping.get then throw (IO.userError "lanes: the cores have stopped")
    IO.sleep 1

/-- Whether every core has published a quiet turn, every message and input posted has been
drained, and with `timers` no timer is pending; read twice a millisecond apart, with the same
counts both times. -/
def quiet (rt : Runtime sys) (timers : Bool) : BaseIO Bool := do
  let look : BaseIO (List (Nat × Nat × Nat × Bool) × Nat) := do
    let lanes ← rt.shared.lanes.toList.mapM fun l => do
      return (← l.posted.get, ← l.drained.get, ← l.timers.get, ← l.busy.get)
    return (lanes, ← rt.shared.accepted.get)
  let (a, accepted) ← look
  let posted := a.foldl (fun n l => n + l.1) 0
  let drained := a.foldl (fun n l => n + l.2.1) 0
  let pending := a.foldl (fun n l => n + l.2.2.1) 0
  let ok := a.all (!·.2.2.2) && posted + accepted == drained && (!timers || pending == 0)
  if !ok then return false
  IO.sleep 1
  let (b, accepted') ← look
  return a.map (fun l => (l.1, l.2.1)) == b.map (fun l => (l.1, l.2.1))
    && accepted == accepted' && b.all (!·.2.2.2)

/-- Wait until everything handed over so far is handled and no message is waiting. With
`timers`, also until no timer is pending. -/
def idle (rt : Runtime sys) (timers : Bool := false) : IO Unit := do
  repeat
    if ← rt.quiet timers then return
    if ← rt.shared.stopping.get then throw (IO.userError "lanes: the cores have stopped")
    IO.sleep 1

/-- The state of `i` between two of its steps, read on its core's thread. -/
def state (rt : Runtime sys) (i : σ.Id) : IO (sys.State i) := do
  have : Nonempty (sys.State i) := ⟨(sys.actor i).init⟩
  let some lane := rt.shared.lane (rt.shared.plan.home i)
    | throw (IO.userError "lanes: no core")
  let reply ← IO.Promise.new
  lane.asks.modify (⟨i, reply⟩ :: ·)
  lane.wake
  match ← IO.wait reply.result? with
  | some s => return s
  | none => throw (IO.userError "lanes: the cores have stopped")

/-- The events performed so far. Empty unless `Config.record` is on. -/
def trace (rt : Runtime sys) : BaseIO (Array (Event σ)) := do
  match rt.shared.recording with
  | some (_, log) => log.get
  | none => return #[]

/-- Stop, and return when every core has ended. It takes no more inputs, and each core drains
its mailbox once more, so every input it took is in its actor's mailbox. What waits in the
mailboxes is abandoned and pending timers never fire. -/
def stop (rt : Runtime sys) : IO Unit := do
  rt.shared.stopping.set true
  for l in rt.shared.lanes do l.wake
  for t in rt.threads do discard <| Parker.wait t

end Runtime

end Lanes.Cores
