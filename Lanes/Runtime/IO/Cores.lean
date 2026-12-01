/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.DHashMap
public import Std.Data.TreeMap
public import Std.Sync
public import Std.Time
public import Lanes.Runtime.Peek
public import Lanes.Runtime.Plan
public import Lanes.Runtime.Memo
public import Lanes.Runtime.IO.Mailbox
public import Lanes.Runtime.IO.Park

/-!
Actors on cores (issue #415): a core's thread performs the transitions of `Cores.Step`
(`Lanes/Runtime/Cores.lean`) for the actors that live on it, and `Cores.Runtime` runs one a
thread.
-/

public section

namespace Lanes.Cores

open Lanes.Sched (Slot Item)

variable {σ : Signature}

/-- A bound a core passed. -/
inductive Overflow where
  /-- A post of `core` found the mailbox of core `target` full of mail. -/
  | mail (core target : Nat)
  /-- The mailboxes of `core`'s actors held `items`, more than `held_max`. -/
  | held (core items : Nat)
  /-- `core` held as many answers lost and not yet told as its mailbox of answers holds
  (`Http.App.actors`). -/
  | lost (core : Nat)
  deriving DecidableEq, Repr

/-- What the cores do by default past a bound: report it on standard error and end the process
with status 75, for its supervisor to start it again. -/
def Overflow.restart (o : Overflow) : IO Unit := do
  match o with
  | .mail core target =>
    IO.eprintln s!"lanes: core {core} found the mailbox of core {target} full of messages; \
      restarting the process, which drops them"
  | .held core items =>
    IO.eprintln s!"lanes: the actors of core {core} held {items} items, more than held_max; \
      restarting the process, which drops them"
  | .lost core =>
    IO.eprintln s!"lanes: core {core} held as many lost answers as it holds answers; \
      restarting the process"
  IO.Process.exit 75

/-- How actors run on cores. Every field has a default. -/
structure Config where
  /-- Cores; `0` is the machine's hardware threads. -/
  cores : Nat := 0
  /-- Inputs from other threads that wait in one core's mailbox, at most; `0` refuses every one. -/
  inbox_max : Nat := 1024
  /-- Messages from other cores that wait in one core's mailbox, at most. -/
  mail_max : Nat := 65536
  /-- Items the mailboxes of one core's actors hold between them, at most (`Plan.held_max`). -/
  held_max : Nat := 1048576
  /-- Told when a core passes `mail_max` or `held_max`, at each post or push past it. Only a
  handler that does not return, as `Overflow.restart`, keeps the cores inside `Cores.Step`: one
  that returns lets the core go on past the bound, and is for tests. -/
  onOverflow : Overflow → IO Unit := Overflow.restart
  /-- Items a core handles for one actor in a turn before it goes on to the next. At least one. -/
  budget : Nat := 64
  /-- Keep the events performed, for tests. -/
  record : Bool := false
  /-- Microseconds a core of `Runtime.start` with no work polls for a wake before it sleeps, at
  most 1000; `0` sleeps at once. A message to a core caught spinning costs no wake-up by the
  operating system (`bench/README.md`). The loops of `Http.serve` do not spin. -/
  spin_us : Nat := 20

/-- A read asked of a core: the states of its actors `ids`, and of each actor of it started
that `every` holds of, told to `reply` on the core's thread. -/
structure Ask (sys : System σ) where
  ids : List σ.Id
  every : σ.Id → Bool
  reply : List ((i : σ.Id) × sys.State i) → List ((i : σ.Id) × sys.State i) → BaseIO Unit

/-- What a core shares with the other threads: its mailbox, the reads of its actors' states
asked of it, its wake, and the counts it publishes at the end of each turn. -/
structure Lane (sys : System σ) where
  inbox : Mailbox (Post σ)
  asks : IO.Ref (List (Ask sys))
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
  onOverflow : Overflow → IO Unit
  lanes : Array (Lane sys)
  /-- Shared by a step that posts to another core, from its write-back to its last post; taken
  alone by a step that stops its actor. -/
  sending : Std.BaseSharedMutex
  recording : Option (IO.Ref (Array (Event σ)))
  /-- Inputs taken from other threads, in every mailbox. -/
  accepted : IO.Ref Nat
  stopping : IO.Ref Bool
  /-- Calls of `tryInput` under way: `stop` waits for none before the cores end. -/
  offering : IO.Ref Nat
  /-- The cores drain once more and end. -/
  ending : IO.Ref Bool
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
    { home := (fun i => home i % cores), inbox_max := config.inbox_max
      mail_max := config.mail_max, held_max := config.held_max }
  let lanes ← wakes.mapM fun wake => do
    return ({ inbox := ← Mailbox.new plan.bounds wake, asks := ← IO.mkRef [], wake
              posted := ← IO.mkRef 0, drained := ← IO.mkRef 0, timers := ← IO.mkRef 0
              busy := ← IO.mkRef true } : Lane sys)
  let recording ← if config.record then some <$> IO.mkRef #[] else pure none
  return { plan, onOverflow := config.onOverflow, lanes, sending := ← Std.BaseSharedMutex.new, recording
           accepted := ← IO.mkRef 0, stopping := ← IO.mkRef false, offering := ← IO.mkRef 0
           ending := ← IO.mkRef false, epoch := ← IO.monoMsNow
           wall := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.toInt.toNat }

/-- Post an input from any thread to its actor's core. `false`: that core's mailbox is full, or
the cores have stopped. -/
def Shared.offer {sys : System σ} (sh : Shared sys) (x : σ.In) : BaseIO Bool := do
  sh.offering.modify (· + 1)
  -- Counted before the post, so that no core drains it before `idle` can see it was taken.
  sh.accepted.modify (· + 1)
  let posted ← if ← sh.stopping.get then pure .refused else
    match sh.lane (sh.plan.home (sys.accept x).1) with
    | some lane => lane.inbox.send .input (.input x)
    | none => pure .refused
  let taken := match posted with
    | .taken _ => true
    | .refused | .overflow => false
  unless taken do sh.accepted.modify (· - 1)
  sh.offering.modify (· - 1)
  return taken

/-- Ask for the states of the actors `ids`, and of every started actor that `every` holds of, as
`Runtime.tryPeek` does: each is read between two of its steps, on its core's thread, and the
states of different actors are not read at one moment. `reply` is given them on the thread of
the core that reads last. `false` means nothing was asked: the cores have stopped, or a core
already holds `asks_max` reads not yet answered (rule 2.6), as one held up does, whose reads may
have been given up by those who asked. A read asked before `Runtime.stop` is answered, as `stop`
waits for `offering` and each core answers once more. -/
def Shared.tryPeek {sys : System σ} (sh : Shared sys) (ids : List σ.Id)
    (reply : Option (Peek sys ids) → BaseIO Unit) (every : σ.Id → Bool := fun _ => false)
    (asks_max : Nat := 1024) : BaseIO Bool := do
  sh.offering.modify (· + 1)
  let mut full := false
  for lane in sh.lanes do
    if (← lane.asks.get).length ≥ asks_max then full := true
  if (← sh.stopping.get) || full then
    sh.offering.modify (· - 1)
    return false
  let left ← IO.mkRef sh.lanes.size
  let got ← IO.mkRef (([], []) : List ((i : σ.Id) × sys.State i) × List ((i : σ.Id) × sys.State i))
  let told := fun (states others : List ((i : σ.Id) × sys.State i)) => do
    got.modify fun (s, o) => (states ++ s, others ++ o)
    if ← left.modifyGet fun n => (n == 1, n - 1) then
      let (states, others) ← got.get
      reply (Peek.collect ids states every others)
  for c in [0:sh.lanes.size], lane in sh.lanes do
    lane.asks.modify ({ ids := ids.filter (sh.plan.home · == c), every, reply := told } :: ·)
    lane.wake
  sh.offering.modify (· - 1)
  return true

/-- One core: its actors, which only its thread touches. -/
structure Host (sys : System σ) [Hashable σ.Id] where
  index : Nat
  shared : Shared sys
  lane : Lane sys
  budget : Nat
  onOutput : σ.Out → BaseIO Unit
  slots : IO.Ref (Std.DHashMap σ.Id fun i => IO.Ref (Slot sys i))
  ready : IO.Ref (Fifo σ.Id)
  /-- The timers armed, by their deadline and the order they were armed in. -/
  agenda : IO.Ref (Std.TreeMap Kernel.Due ((i : σ.Id) × σ.Msg i × Kernel.Due))
  alarms : IO.Ref Nat
  seed : IO.Ref UInt64
  posted : IO.Ref Nat
  drained : IO.Ref Nat
  timers : IO.Ref Nat
  /-- The items the mailboxes of this core's actors hold between them. -/
  held : IO.Ref Nat
  /-- The actors and the homes this core's thread asked for last, made on it. -/
  actors : IO.Ref (Memo sys.actor)
  homes : IO.Ref (Memo shared.plan.home)

namespace Host

variable {sys : @& System σ} [inst : @& Hashable σ.Id]

def clock (h : @& Host sys) : BaseIO Nat :=
  return h.shared.wall + ((← IO.monoMsNow) - h.shared.epoch)

def moment (h : @& Host sys) : BaseIO Moment := do
  let now_ms ← h.clock
  let seed ← h.seed.modifyGet fun x => match Sched.splitMix x with | (x, out) => (out, x)
  return { now_ms, seed }

def record (h : @& Host sys) (events : List (Event σ)) : BaseIO Unit := do
  if let some log := h.shared.recording then log.modify (· ++ events.toArray)

/-- Buckets of each memo of a core. -/
def memo_buckets : Nat := 1024

def actor (h : @& Host sys) (i : σ.Id) : BaseIO (σ.Actor i (sys.State i)) :=
  h.actors.modifyGet fun m => match m.get i with | (a, m) => (a.val, m)

def home (h : @& Host sys) (i : σ.Id) : BaseIO Nat :=
  h.homes.modifyGet fun m => match m.get i with | (c, m) => (c.val, m)

/-- `Plan.split` of what an actor of this core sent, after `here` and `away`. -/
def split (h : @& Host sys) (here away : Array (Envelope σ)) :
    List (Envelope σ) → BaseIO (List (Envelope σ) × List (Envelope σ))
  | [] => return (here.toList, away.toList)
  | e :: rest => do
    if (← h.home e.dst) == h.index then h.split (here.push e) away rest
    else h.split here (away.push e) rest

/-- Whether a step of an actor of this core with these effects sends to another core. -/
def crosses {i : σ.Id} (h : @& Host sys) : List (Effect σ i) → BaseIO Bool
  | [] => return false
  | .send to _ :: rest => do if (← h.home to) != h.index then return true else h.crosses rest
  | .emit _ :: rest | .after .. :: rest | .cancel _ :: rest | .stop :: rest => h.crosses rest

/-- The slot of `i`, made the first time it is asked for. -/
def slot (h : @& Host sys) (i : σ.Id) : BaseIO (IO.Ref (Slot sys i)) := do
  if let some r := (← h.slots.get).get? i then return r
  let r ← IO.mkRef ({ cell := { state := (← h.actor i).init } } : Slot sys i)
  h.slots.modify (·.insert i r)
  return r

/-- Put `x` in `i`'s mailbox, and `i` on the ready list if it was idle. -/
def push (h : @& Host sys) (i : σ.Id) (x : Item σ i) : BaseIO Unit := do
  let r ← h.slot i
  if ← r.modifyGet fun s => match s.push x with | (q, s) => (q, s) then
    h.ready.modify (·.push i)
  let held ← h.held.modifyGet fun n => (n + 1, n + 1)
  if h.shared.plan.held_max < held then
    discard <| (h.shared.onOverflow (.held h.index held)).toBaseIO

def land (h : @& Host sys) : Post σ → BaseIO Unit
  | .input x => do
    h.record [.input x]
    match sys.accept x with
    | ⟨i, msg⟩ => h.push i (.msg none msg)
  | .mail e => h.push e.dst (.msg e.src e.msg)

def landAll (h : @& Host sys) : List (Post σ) → BaseIO Unit
  | [] => pure ()
  | x :: rest => do h.land x; h.landAll rest

def pushAll (h : @& Host sys) : List (Envelope σ) → BaseIO Unit
  | [] => pure ()
  | e :: rest => do h.push e.dst (.msg e.src e.msg); h.pushAll rest

def outputAll (h : @& Host sys) : List σ.Out → BaseIO Unit
  | [] => pure ()
  | out :: rest => do h.onOutput out; h.outputAll rest

/-- Drain the inbox into the actors' mailboxes (`Cores.Step.drain`). -/
def drain (h : @& Host sys) : BaseIO Unit := do
  let posts ← h.lane.inbox.take
  h.landAll posts
  if !posts.isEmpty then h.drained.modify (· + posts.length)

/-- Ring each timer due that its actor still has pending (`Cores.Step.ring`); an entry for one
cancelled or armed again is dropped. -/
def ring (h : @& Host sys) (now_ms : Nat) : BaseIO Unit := do
  repeat
    let due ← h.agenda.modifyGet fun a =>
      match a.minEntry? with
      | some (key, e) => if key.deadline_ms ≤ now_ms then (some e, a.erase key) else (none, a)
      | none => (none, a)
    let some ⟨i, msg, d⟩ := due | break
    -- An actor let go of had no timer pending: its entries are stale, and make no slot.
    let some r := (← h.slots.get).get? i | continue
    if (← r.get).cell.timers.contains (msg, d) then h.push i (.timer msg d)

def arm (h : @& Host sys) (i : σ.Id) (armed : List (σ.Msg i × Kernel.Due)) : BaseIO Unit := do
  for (msg, due) in armed do
    let n ← h.alarms.modifyGet fun n => (n, n + 1)
    h.agenda.modify (·.insert ⟨due.deadline_ms, n⟩ ⟨i, msg, due⟩)

/-- Post what a step of `i` sent to other cores, in order. -/
def post (h : @& Host sys) : List (Envelope σ) → BaseIO Unit
  | [] => pure ()
  | e :: rest => do
    let target ← h.home e.dst
    let posted ← match h.shared.lane target with
      | some lane => lane.inbox.send .mail (.mail e)
      | none => pure .overflow
    match posted with
    | .taken _ => h.posted.modify (· + 1)
    | .refused | .overflow =>
      discard <| (h.shared.onOverflow (.mail h.index target)).toBaseIO
    h.post rest

/-- Step `i` once on the next item of its mailbox (`Cores.Step.step`, `Cores.Step.stale`).
`false` when its mailbox was empty. -/
def step (h : @& Host sys) (i : σ.Id) (r : IO.Ref (Slot sys i)) : BaseIO Bool := do
  let t ← h.moment
  let a ← h.actor i
  let (taken, before) ← r.modifyGet fun s =>
    let pending := s.pending
    match s.takeWith a.init with
    | (taken, s) => ((taken, pending), s)
  match taken with
  | .empty => return false
  | .stale =>
    h.held.modify (· - 1)
    return true
  | .job j =>
    if j.work.consumes then h.held.modify (· - 1)
    let result := j.runBy a t
    let stops := result.2.any Effect.isStop
    let crosses ← h.crosses result.2
    if stops then
      h.shared.sending.write
      h.drain
    else if crosses then h.shared.sending.read
    let (c, after) ← r.modifyGet fun s =>
      match s.put t.now_ms result with
      | (s, c) => ((c, s.pending), s)
    h.held.modify (· - c.dropped)
    h.record (.tick t :: j.work.event :: c.outputs.map .output)
    let (here, away) ← h.split #[] #[] c.sends
    h.pushAll here
    h.post away
    if stops then h.shared.sending.unlockWrite
    else if crosses then h.shared.sending.unlockRead
    h.timers.modify (· + after - before)
    h.arm i c.armed
    h.outputAll c.outputs
    return true

/-- Step `i` on up to `n` items, fewer if its mailbox runs out first. -/
def steps (h : @& Host sys) (i : σ.Id) (r : IO.Ref (Slot sys i)) : Nat → BaseIO Unit
  | 0 => pure ()
  | n + 1 => do if ← h.step i r then h.steps i r n

/-- Step `i` on up to `budget` items, then let it go, putting it back on the ready list if it
has mail left. -/
def serve (h : @& Host sys) (i : σ.Id) : BaseIO Unit := do
  let r ← h.slot i
  let a ← h.actor i
  unless ← r.modifyGet fun s => match s.begin with | (ok, s) => (ok, s) do return
  h.steps i r (max 1 h.budget)
  let (again, rest) ← r.modifyGet fun s => match s.release with
    | (q, s) => ((q, !q && s.cell.up && s.cell.timers.isEmpty && a.fresh s.cell.state), s)
  if again then h.ready.modify (·.push i)
  -- Kept while steps are recorded: a run of the semantics keeps every actor it started.
  else if rest && h.shared.recording.isNone then h.slots.modify (·.erase i)

/-- Answer the reads of states asked of this core. -/
def answer (h : Host sys) : BaseIO Unit := do
  let asks ← h.lane.asks.modifyGet fun a => (a, [])
  for ask in asks.reverse do
    let mut states := []
    for i in ask.ids.reverse do
      -- A read makes no slot: an actor that has none has its initial state.
      let state ← match (← h.slots.get).get? i with
        | some r => pure (← r.get).cell.state
        | none => pure (sys.actor i).init
      states := ⟨i, state⟩ :: states
    let mut others := []
    for ⟨i, r⟩ in (← h.slots.get).toList do
      if ask.every i then
        let slot ← r.get
        if slot.cell.up then others := ⟨i, slot.cell.state⟩ :: others
    ask.reply states others

/-- Publish the counts `idle` reads. -/
def publish (h : @& Host sys) (busy : Bool) : BaseIO Unit := do
  h.lane.posted.set (← h.posted.get)
  h.lane.drained.set (← h.drained.get)
  h.lane.timers.set (← h.timers.get)
  h.lane.busy.set busy

/-- Serve the next `n` actors of the ready list. -/
def serveReady (h : @& Host sys) : Nat → BaseIO Unit
  | 0 => pure ()
  | n + 1 => do
    let some i ← h.ready.modifyGet (fun q => match q.pop? with
      | some (i, q) => (some i, q)
      | none => (none, q)) | return
    h.serve i
    h.serveReady n

/-- One turn: drain, ring, step every actor that had mail at its start. `true` if work is left. -/
def turn (h : @& Host sys) : BaseIO Bool := do
  h.lane.busy.set true
  h.answer
  h.drain
  h.ring (← h.clock)
  h.serveReady (← h.ready.get).length
  let busy := !(← h.ready.get).isEmpty
  h.publish busy
  return busy

/-- When the next timer is due, if one is armed. -/
def wakeAt (h : @& Host sys) : BaseIO (Option Nat) :=
  return (← h.agenda.get).minKey?.map (·.deadline_ms)

/-- An input that came to this core's thread: on its actor's core it arrives at once
(`Cores.Step.input`); for another core it is posted (`Cores.Step.forward`). `false`: refused. -/
def input (h : @& Host sys) (x : σ.In) : BaseIO Bool := do
  if (← h.home (sys.accept x).1) == h.index then
    h.record [.input x]
    match sys.accept x with
    | ⟨i, msg⟩ => h.push i (.msg none msg)
    return true
  else h.shared.offer x

/-- The core's thread: take turns until the process stops, parking between them for at most
the time to the next timer, spinning `spin_us` first. On a stop it drains once more. -/
def run (h : Host sys) (parker : Parker) (spin_us : Nat) : BaseIO Unit := do
  repeat
    if ← h.shared.ending.get then
      h.answer
      h.drain
      h.publish false
      break
    if ← h.turn then continue
    match ← h.wakeAt with
    | some at_ms =>
      let now ← h.clock
      if now < at_ms then parker.parkAtMost (at_ms - now) spin_us
    | none => parker.park spin_us

end Host

/-- A system's actors running on cores. Start one with `Cores.Runtime.start`, hand it inputs
with `tryInput` or `input`, and end it with `stop`. -/
structure Runtime (sys : System σ) [Hashable σ.Id] where
  private mk ::
  shared : Shared sys
  private threads : Array (Task Unit)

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
    (lane : Lane sys) (booted : List ((i : σ.Id) × Slot sys i))
    (armed : List ((i : σ.Id) × List (σ.Msg i × Kernel.Due))) : BaseIO (Host sys) := do
  let bytes ← IO.getRandomBytes 8 |>.toBaseIO
  let seed := match bytes with
    | .ok b => b.foldl (fun (x : UInt64) b => (x <<< 8) ||| b.toUInt64) 0
    | .error _ => index.toUInt64
  let h : Host sys := {
    index, shared := sh, lane, budget, onOutput
    slots := ← IO.mkRef {}, ready := ← IO.mkRef {}, agenda := ← IO.mkRef {}
    alarms := ← IO.mkRef 0, seed := ← IO.mkRef seed, posted := ← IO.mkRef 0
    drained := ← IO.mkRef 0, timers := ← IO.mkRef 0, held := ← IO.mkRef 0
    actors := ← IO.mkRef (Memo.empty _ Host.memo_buckets)
    homes := ← IO.mkRef (Memo.empty _ Host.memo_buckets) }
  for ⟨i, s⟩ in booted do
    if sh.plan.home i == index then
      h.slots.modify (·.insert i (← IO.mkRef s))
      -- A boot actor that a later one sent to and that stopped as it booted is queued with no
      -- mail: it goes on the ready list all the same, or no push would ever queue it again.
      if s.status == .queued then h.ready.modify (·.push i)
      h.timers.modify (· + s.pending)
      h.held.modify (· + s.mail.length)
  for ⟨i, a⟩ in armed do
    if sh.plan.home i == index then h.arm i a
  let held ← h.held.get
  if sh.plan.held_max < held then discard <| (sh.onOverflow (.held index held)).toBaseIO
  return h

/-- `start`, each output given to `onOutput` with what the cores share. -/
private def startOn (sys : System σ) (config : Config) (home : σ.Id → Nat)
    (onOutput : Shared sys → σ.Out → BaseIO Unit) : IO (Runtime sys) := do
  let cores := max 1 (if config.cores == 0 then
    (System.Platform.Internal.getHardwareConcurrency ()).toNat else config.cores)
  let parkers ← (Array.range cores).mapM fun _ => Parker.new
  let sh ← Shared.new sys config home (parkers.map (·.unpark))
  let onOutput := onOutput sh
  let (booted, armed, outputs, events) := boot sys sh.wall
  if let some log := sh.recording then log.set events.toArray
  for out in outputs do onOutput out
  let threads ← sh.lanes.mapIdxM fun index lane => do
    BaseIO.asTask (prio := .dedicated) do
      let h ← host sh index config.budget onOutput lane booted armed
      h.run (parkers[index]?.getD (← Parker.new)) config.spin_us
  return { shared := sh, threads }

/-- Start `sys` on `config.cores` cores, actor `i` on core `home i` (counted round). Each output
goes to `onOutput`, which must not wait: the boot's on the calling thread, a step's on the
thread of the core that put it out. -/
def start (sys : System σ) (config : Config := {}) (home : σ.Id → Nat := fun i => (hash i).toNat)
    (onOutput : σ.Out → BaseIO Unit := fun _ => pure ()) : IO (Runtime sys) :=
  startOn sys config home fun _ => onOutput

/-- Start `sys` as `start` does, each output handed to `handle` with a way to hand an input back
(`Shared.offer`), as an adapter's handler takes them: `handle` runs until its first wait on the
thread that put the output out, and on from there off it. An error it throws is written to
standard error, and the cores go on. It must not call `stop`, which waits for that thread. -/
def startWith (sys : System σ) (config : Config := {})
    (handle : (σ.In → BaseIO Bool) → σ.Out → Std.Async.Async Unit)
    (home : σ.Id → Nat := fun i => (hash i).toNat) : IO (Runtime sys) :=
  startOn sys config home fun sh out => do
    let task ← (handle sh.offer out).toBaseIO
    discard <| BaseIO.mapTask (t := task) fun
      | .ok () => pure ()
      | .error e => discard <| (IO.eprintln s!"lanes: an output handler failed: {e}").toBaseIO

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
  let told := fun (states : List ((i : σ.Id) × sys.State i)) _ => reply.resolve (Peek.lookup states i)
  lane.asks.modify ({ ids := [i], every := fun _ => false, reply := told } :: ·)
  lane.wake
  match ← IO.wait reply.result? with
  | some (some s) => return s
  | some none | none => throw (IO.userError "lanes: the cores have stopped")

/-- Returns once every core has ended, which they do only after `stop`. -/
def ended (rt : Runtime sys) : Std.Async.Async Unit := do
  for t in rt.threads do discard <| Std.Async.await t

/-- The events performed so far. Empty unless `Config.record` is on. -/
def trace (rt : Runtime sys) : BaseIO (Array (Event σ)) := do
  match rt.shared.recording with
  | some log => log.get
  | none => return #[]

/-- Stop, and return when every core has ended. It takes no more inputs, and each core drains
its mailbox once more, so every input it took is in its actor's mailbox. What waits in the
mailboxes is abandoned and pending timers never fire. -/
def stop (rt : Runtime sys) : IO Unit := do
  rt.shared.stopping.set true
  while (← rt.shared.offering.get) != 0 do IO.sleep 0
  rt.shared.ending.set true
  for l in rt.shared.lanes do l.wake
  for t in rt.threads do discard <| Parker.wait t

end Runtime

end Lanes.Cores
