/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Tests.Fixtures.Systems
import Tests.Signal

/-!
Actors on cores (`Lanes/Runtime/IO/Cores.lean`): systems run on several cores with recording
on, each trace replayed through the semantics (`SysState.run`). The systems are those of
`Tests/Fixtures/Systems.lean`, with actors placed so that messages cross cores, and one whose
actors stop while others send to them.
-/

namespace Tests.CoresActors

open Lanes

def replay {σ : Signature} (sys : System σ) [Hashable σ.Id] (rt : Cores.Runtime sys) :
    BaseIO (Option (SysState sys)) := do
  return (SysState.init sys Kernel.env).run Kernel.env (← rt.trace).toList

/-- Within `ms`, or `none`. -/
def within {α : Type} (ms : Nat) (x : IO α) : IO (Option α) := do
  let t ← IO.asTask x
  let deadline := (← IO.monoMsNow) + ms
  while !(← IO.hasFinished t) && (← IO.monoMsNow) < deadline do IO.sleep 2
  if ← IO.hasFinished t then
    match t.get with
    | .ok a => return some a
    | .error _ => return none
  else return none

/-- Two actors on two cores flood each other and themselves: every message arrives, in order. -/
def flood (spin_us : Nat) : IO (List (String × Bool)) := do
  let rt ← Cores.Runtime.start Tests.Systems.flood
    { cores := 2, record := true, inbox_max := 2, spin_us } (home := fun i => i.val)
  rt.input (0, 200)
  rt.input (1, 200)
  let idle ← within 20000 rt.idle
  let states ← (List.finRange 2).mapM fun k => rt.state k
  let replayed ← replay Tests.Systems.flood rt
  rt.stop
  return [
    (s!"cores: self-sends and a cycle of sends across two cores all arrive, spinning {spin_us} µs",
      idle.isSome && states == [(200, 200), (200, 200)]),
    (s!"cores: the trace of a flood across two cores is a run of the semantics, spinning {spin_us} µs",
      match replayed with
      | some c => (List.finRange 2).zip states |>.all fun (k, s) => c.state k == s
      | none => false) ]

/-- A hub fans out to 16 actors on four cores: each actor's outputs are in the order the hub
sent, and the trace replays. -/
def fan : IO (List (String × Bool)) := do
  let outputs ← IO.mkRef #[]
  let rt ← Cores.Runtime.start Tests.Systems.fan { cores := 4, record := true }
    (home := fun i => i.val) (onOutput := fun out => outputs.modify (·.push out))
  let inputs := List.replicate 20 (16, 2000) ++ List.replicate 300 (1, 0)
  for x in inputs do rt.input x
  let idle ← within 20000 rt.idle
  let replayed := (← replay Tests.Systems.fan rt).isSome
  rt.stop
  let out ← outputs.get
  return [
    ("cores: a fan-out on four cores is a run of the semantics", idle.isSome && replayed),
    ("cores: a fan-out on four cores puts out every step's output",
      out.size == 20 * 16 + 300) ]

inductive StopMsg where
  | burst (n : Nat)
  | ping
  deriving DecidableEq, Repr, Hashable

abbrev stopSig : Signature where
  Id := Fin 4
  Msg _ := StopMsg
  In := Fin 4 × Nat
  Out := Fin 4

/-- Each actor counts its pings and stops at every fifth; a burst sends pings to the next actor,
on another core. -/
abbrev stopper : System stopSig where
  State _ := Nat
  actor i := {
    init := 0
    step := fun n msg => match msg with
      | .burst k => (n, (List.range k).map fun _ => .send (i + 1) .ping)
      | .ping => if (n + 1) % 5 == 0 then (0, [.emit i, .stop]) else (n + 1, []) }
  accept x := ⟨x.1, .burst x.2⟩

/-- Actors stop while actors of other cores send to them: the trace replays, so no message to
an actor that stopped reached it from before its stop. -/
def stops : IO (List (String × Bool)) := do
  let rt ← Cores.Runtime.start stopper { cores := 4, record := true } (home := fun i => i.val)
  for round in [0:50] do
    for k in List.finRange 4 do rt.input (k, 3 + round % 4)
  let idle ← within 20000 rt.idle
  let events ← rt.trace
  let replayed := (← replay stopper rt).isSome
  rt.stop
  return [("cores: actors stopping while other cores send to them is a run of the semantics",
    idle.isSome && replayed && events.any fun | .output _ => true | _ => false)]

/-- One core whose actors' mailboxes hold at most seven items: a burst of seven pings from actor
0 to actor 1 is at the bound, twice, actor 1 stopping at its fifth ping and dropping two each
time; a burst of eight is past it, and is reported once. -/
def held : IO (List (String × Bool)) := do
  let reports ← IO.mkRef #[]
  let rt ← Cores.Runtime.start stopper
    { cores := 1, held_max := 7, onOverflow := fun o => reports.modify (·.push o) }
  rt.input (0, 7)
  let first ← within 20000 rt.idle
  rt.input (0, 7)
  let second ← within 20000 rt.idle
  let atBound ← reports.get
  rt.input (0, 8)
  let third ← within 20000 rt.idle
  let past ← reports.get
  rt.stop
  return [
    ("cores: a burst that fills one core's mailboxes to held_max is not reported, nor is it again "
      ++ "once a stop dropped what was left", first.isSome && second.isSome && atBound.isEmpty),
    ("cores: one item past held_max is reported, once, with how many the core's mailboxes held",
      third.isSome && past == #[.held 0 8]) ]

inductive FanMsg where
  | go
  | again
  | ping
  deriving DecidableEq, Repr, Hashable

abbrev fanSig : Signature where
  Id := Fin 9
  Msg _ := FanMsg
  In := Unit
  Out := Unit

/-- Actor 0 pings each of the eight others, which start on that ping, then pings them again. -/
abbrev fanOut : System fanSig where
  State _ := Nat
  actor _ := {
    init := 0
    step := fun n msg => match msg with
      | .go => (n + 1, ((List.finRange 9).tail.map fun k => .send k .ping) ++ [.send 0 .again])
      | .again => (n + 1, (List.finRange 9).tail.map fun k => .send k .ping)
      | .ping => (n + 1, []) }
  accept _ := ⟨0, .go⟩

/-- One core of nine actors that holds at most nine items, stepping one item an actor a turn:
each fresh actor's start leaves its ping in its mailbox, so the core holds sixteen at once and
is told past nine. -/
def heldFresh : IO (List (String × Bool)) := do
  let reports ← IO.mkRef #[]
  let rt ← Cores.Runtime.start fanOut
    { cores := 1, budget := 1, held_max := 9, onOverflow := fun o => reports.modify (·.push o) }
  rt.input ()
  let idle ← within 20000 rt.idle
  let told ← reports.get
  rt.stop
  return [("cores: a fresh actor's start leaves its message counted, so a core of fresh actors past "
      ++ "held_max is told", idle.isSome && told.contains (.held 0 16))]

/-- With an inbox of two inputs, inputs handed over faster than a core takes them are refused,
and the trace holds exactly those taken. -/
def refusals : IO (List (String × Bool)) := do
  let rt ← Cores.Runtime.start Tests.Systems.fan { cores := 1, record := true, inbox_max := 2 }
  let mut taken := 0
  let mut refused := 0
  for _ in [0:200] do
    if ← rt.tryInput (16, 5000) then taken := taken + 1 else refused := refused + 1
  let idle ← within 20000 rt.idle
  let inputs := (← rt.trace).toList.countP fun | .input _ => true | _ => false
  let replayed := (← replay Tests.Systems.fan rt).isSome
  rt.stop
  return [("cores: a full inbox refuses an input, and the trace holds exactly those taken",
    idle.isSome && refused != 0 && inputs == taken && replayed)]

/-- A timer armed on one core goes off, and the stop ends every core's thread. -/
def timers : IO (List (String × Bool)) := do
  let outputs ← IO.mkRef #[]
  let rt ← Cores.Runtime.start Tests.Systems.restingSystem { cores := 2, record := true }
    (onOutput := fun out => outputs.modify (·.push out))
  rt.input (.arm 30)
  let fired ← within 2000 (rt.idle (timers := true))
  let ticks ← within 2000 (rt.state ())
  let replayed := (← replay Tests.Systems.restingSystem rt).isSome
  let stopped ← within 2000 rt.stop
  return [("cores: a timer goes off, its trace replays, and the stop ends the cores",
    fired.isSome && ticks == some 1 && replayed && stopped.isSome
      && (← outputs.get) == #[Tests.Systems.tickOutput])]

/-- Unrecorded, so that an actor at rest is let go of: one with a timer pending is kept, and the
timer goes off. -/
def restingTimer : IO (List (String × Bool)) := do
  let outputs ← IO.mkRef #[]
  let rt ← Cores.Runtime.start Tests.Systems.restingSystem { cores := 2 }
    (onOutput := fun out => outputs.modify (·.push out))
  rt.input (.arm 30)
  let fired ← within 2000 (rt.idle (timers := true))
  let ticks ← within 2000 (rt.state ())
  rt.stop
  return [("cores: an actor at rest with a timer pending is kept, and the timer goes off",
    fired.isSome && ticks == some 1 && (← outputs.get) == #[Tests.Systems.tickOutput])]

/-- A handler that throws on one output: the cores go on, and later outputs are handled. -/
def handlerThrows : IO (List (String × Bool)) := do
  let handled ← IO.mkRef 0
  let rt ← Cores.Runtime.startWith Tests.Signal.counter { cores := 1 } fun _ n => do
    if n == 2 then throw (IO.userError "no")
    handled.modify (· + 1)
  for _ in [0:4] do rt.input ()
  rt.idle
  let later ← handled.get
  rt.stop
  return [("cores: a handler that throws does not end the cores", later == 3)]

abbrev bootSig : Signature where
  Id := Fin 2
  Msg _ := Nat
  In := Fin 2 × Nat

/-- Actor 0 boots first and sends actor 1 a message; actor 1 stops the first time it boots. Each
counts what it is sent. -/
abbrev bootStop : System bootSig where
  State _ := Nat
  actor i := {
    init := 0
    step := fun n _ => (n + 1, [])
    recover := fun n =>
      if i = 0 then (n, [.send 1 7]) else if n = 0 then (1, [.stop]) else (n, []) }
  accept x := ⟨x.1, x.2⟩
  boot := [0, 1]

/-- An actor that stops as it boots, with a message an earlier boot sent it dropped, is stepped
on its next input. -/
def bootStops : IO (List (String × Bool)) := do
  let rt ← Cores.Runtime.start bootStop { cores := 2, record := true } (home := fun i => i.val)
  rt.input (1, 0)
  let idle ← within 5000 rt.idle
  let n ← within 5000 (rt.state 1)
  let replayed := (← replay bootStop rt).isSome
  rt.stop
  return [("cores: an actor that stopped as it booted is stepped on its next input",
    idle.isSome && n == some 2 && replayed)]

/-! Timers with nothing left to timing but lower bounds, a budget of zero, timers armed at boot,
the step's context, and the parker the cores sleep on. -/

open Tests.Systems (ClockMsg clockSig tickOutput) in
/-- The state counts the ticks. -/
abbrev clockSystem : System clockSig where
  State _ := Nat
  actor _ := {
    init := 0
    step := fun s m => match m with
      | .echo n => (s, [.emit n])
      | .arm delay_ms => (s, [.after delay_ms .tick])
      | .disarm => (s, [.cancel .tick])
      | .tick => (s + 1, [.emit tickOutput])
    recover := fun s => (s, []) }
  accept x := ⟨(), x⟩

def timerCancel : IO (List (String × Bool)) := do
  let rt ← Cores.Runtime.start clockSystem { cores := 1 }
  let t0 ← IO.monoMsNow
  rt.input (.arm 60)
  rt.idle (timers := true)
  let fired ← IO.monoMsNow
  rt.input (.arm 5000)
  rt.input .disarm
  rt.idle (timers := true)
  let cancelled ← IO.monoMsNow
  let afterCancel ← rt.state ()
  let t1 ← IO.monoMsNow
  rt.input (.arm 5000)
  rt.input (.arm 90)
  rt.idle (timers := true)
  let rearmed ← IO.monoMsNow
  let results := [
    ("cores timer: it goes off no earlier than asked", fired - t0 ≥ 60 && afterCancel == 1),
    ("cores timer: a cancelled timer is not waited for and never goes off",
      cancelled - fired < 2500 && afterCancel == 1),
    ("cores timer: arming again replaces the pending timer",
      rearmed - t1 ≥ 90 && rearmed - t1 < 2500 && (← rt.state ()) == 2) ]
  rt.stop
  return results

def budgetZero : IO (List (String × Bool)) := do
  let rt ← Cores.Runtime.start clockSystem { cores := 1, budget := 0 }
  rt.input (.arm 1)
  let idle ← within 5000 (rt.idle (timers := true))
  let ticks ← within 2000 (rt.state ())
  rt.stop
  return [("cores: a budget of zero still makes progress", idle.isSome && ticks == some 1)]

inductive BootTick where
  | now
  | again
  | soon
  | late
  | gone
  deriving DecidableEq, Repr, Hashable

abbrev bootTimerSig : Signature where
  Id := Unit
  Msg _ := BootTick
  In := Unit
  Out := BootTick

def bootAgain_ms : Nat := 40
def bootSoon_ms : Nat := 80

abbrev bootTimer : System bootTimerSig where
  State _ := Unit
  actor _ := { init := (), step := fun _ m => ((), [.emit m]),
               recover := fun _ => ((), [.after 0 .now, .after 60000 .again,
                 .after bootSoon_ms .soon, .after 60000 .late, .after bootAgain_ms .again,
                 .after 0 .gone, .cancel .gone]) }
  accept _ := ⟨(), .now⟩
  boot := [()]

/-- A timer armed as a boot actor recovers counts from the start, as one armed by a step does. -/
def bootTimers : IO (List (String × Bool)) := do
  let outputs ← IO.mkRef #[]
  let t0 ← IO.monoMsNow
  let rt ← Cores.Runtime.start bootTimer { cores := 1 } (onOutput := fun out => do
    outputs.modify (·.push (out, (← IO.monoMsNow) - t0)))
  IO.sleep 400
  let seen ← outputs.get
  rt.stop
  let after (m : BootTick) (ms : Nat) := seen.all fun (m', at_ms) => m' != m || at_ms ≥ ms
  return [
    ("cores boot timer: one armed for now goes off, one for later and one armed again no earlier \
      than asked",
      seen.map (·.1) == #[.now, .again, .soon] && after .again bootAgain_ms
        && after .soon bootSoon_ms),
    ("cores boot timer: one armed for a minute has not gone off after 400 ms, nor has one cancelled",
      !seen.any fun (m, _) => m == .late || m == .gone) ]

abbrev ctxSig : Signature where
  Id := Fin 2
  Msg _ := Nat
  In := Nat
  Out := Nat × UInt64 × Bool

/-- Actor 0 passes each input on to actor 1, on another core, which emits the time, the seed and
whether the message is from actor 0. -/
abbrev ctxSystem : System ctxSig where
  State _ := Unit
  actor i := {
    init := ()
    stepAt := fun ctx s n =>
      if i = 0 then (s, [.send 1 n])
      else (s, [.emit (ctx.now_ms, ctx.seed, ctx.src == .actor 0)]) }
  accept x := ⟨0, x⟩

def wallMs : IO Nat :=
  return (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.toInt.toNat

def context : IO (List (String × Bool)) := do
  let outputs ← IO.mkRef #[]
  let before ← wallMs
  let rt ← Cores.Runtime.start ctxSystem { cores := 2, record := true } (home := fun i => i.val)
    (onOutput := fun out => outputs.modify (·.push out))
  for n in List.range 20 do rt.input n
  rt.idle
  let replayed := (← replay ctxSystem rt).isSome
  rt.stop
  let after ← wallMs
  let outs ← outputs.get
  return [
    ("cores context: a step is told the wall clock's time",
      outs.size == 20 && outs.all fun (now, _, _) => before ≤ now + 1000 && now ≤ after + 1000),
    ("cores context: a step is told who sent its message",
      outs.all fun (_, _, fromActor) => fromActor),
    ("cores context: the seeds differ", (outs.map (·.2.1)).toList.eraseDups.length > 1),
    ("cores context: the trace, with a tick before each step, is a run of the semantics",
      replayed) ]

/-- A parker: an `unpark` before the `park` is kept, a timed park ends, a task and an `Async`
are waited for on one. -/
def parker : IO (List (String × Bool)) := do
  let p ← Parker.new
  p.unpark
  let t0 ← IO.monoMsNow
  p.park
  let kept := (← IO.monoMsNow) - t0 < 1000
  let t1 ← IO.monoMsNow
  p.parkAtMost 50
  let timed := (← IO.monoMsNow) - t1
  let later ← IO.asTask (do IO.sleep 30; return 7)
  let waited ← Parker.wait later
  let blocked ← Lanes.block (do Std.Async.sleep 20; return 8 : Std.Async.Async Nat)
  let failed ← (Lanes.block (throw (IO.userError "no") : Std.Async.Async Nat)).toBaseIO
  p.unpark
  let t2 ← IO.monoMsNow
  p.park (spin_us := 1000)
  let keptSpinning := (← IO.monoMsNow) - t2 < 1000
  let t3 ← IO.monoMsNow
  p.parkAtMost 50 (spin_us := 1000)
  let timedSpinning := (← IO.monoMsNow) - t3
  let other ← IO.asTask (do IO.sleep 5; p.unpark)
  let t4 ← IO.monoMsNow
  p.park (spin_us := 1000)
  let woken := (← IO.monoMsNow) - t4 < 1000
  discard <| IO.wait other
  let mid ← IO.asTask (do IO.sleep 1; p.unpark)
  let t5 ← IO.monoMsNow
  p.parkAtMost 2000 (spin_us := 1000)
  let midSpin := (← IO.monoMsNow) - t5 < 1000
  discard <| IO.wait mid
  let workers := max 2 (System.Platform.Internal.getHardwareConcurrency ()).toNat + 2
  let holds ← (List.range workers).mapM fun _ => Parker.new
  let release ← IO.mkRef false
  let busy ← holds.mapM fun h => BaseIO.asTask do while !(← release.get) do h.park
  let watch ← Parker.new
  let fallback ← BaseIO.asTask (prio := .dedicated) do
    let until_ms := (← IO.monoMsNow) + 2000
    while !(← release.get) do
      let now ← IO.monoMsNow
      if now ≥ until_ms then
        release.set true
        for h in holds do h.unpark
        break
      watch.parkAtMost (until_ms - now)
  IO.sleep 20
  let fast ← BaseIO.asTask (prio := .dedicated) (do IO.sleep 10; return 9)
  let t6 ← IO.monoMsNow
  let unstarved ← Parker.wait fast
  let unstarvedOk := unstarved == 9 && (← IO.monoMsNow) - t6 < 1000
  release.set true
  watch.unpark
  for h in holds do h.unpark
  discard <| IO.wait fallback
  for t in busy do discard <| IO.wait t
  return [
    ("parker: wait wakes on the finishing thread even when every worker of the pool is parked",
      unstarvedOk),
    ("parker: an unpark about when a spin ends wakes the park", midSpin),
    ("parker: a spinning park keeps an unpark before it", keptSpinning),
    ("parker: a spinning park of at most 50 ms ends, and not long before",
      40 ≤ timedSpinning && timedSpinning < 2000),
    ("parker: an unpark from another thread ends a spinning park", woken),
    ("parker: an unpark before the park is kept", kept),
    ("parker: a park of at most 50 ms ends, and not long before", 40 ≤ timed && timed < 2000),
    ("parker: a task is waited for on a parker", waited matches .ok 7),
    ("parker: an Async is blocked on with a parker, its error thrown",
      blocked == 8 && failed matches .error _) ]

/-- A memo of two buckets gives `f`'s value at each key, on a hit and after an eviction. -/
def memo : List (String × Bool) :=
  let keys := [0, 1, 2, 0, 4, 4, 1, 3, 0]
  let (vals, _) := keys.foldl (fun (vs, m) k => match m.get k with | (v, m) => (vs ++ [v.val], m))
    (([] : List Nat), Memo.empty (fun n : Nat => n * 7 + 1) 2)
  let (none0, _) := (Memo.empty (fun n : Nat => n + 3) 0).get 5
  [("memo: each value is the function's, hit or evicted", vals == keys.map (· * 7 + 1)),
   ("memo: one of no buckets calls the function", none0.val == 8)]

def live : IO (List (String × Bool)) := do
  return memo ++ (← flood 0) ++ (← flood 20) ++ (← fan) ++ (← stops) ++ (← refusals) ++ (← timers) ++ (← restingTimer)
    ++ (← handlerThrows) ++ (← bootStops) ++ (← held) ++ (← heldFresh) ++ (← timerCancel)
    ++ (← budgetZero) ++ (← bootTimers) ++ (← context) ++ (← parker)

end Tests.CoresActors
