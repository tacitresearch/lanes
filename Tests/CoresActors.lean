/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Tests.Runtime
import Tests.Signal

/-!
Actors on cores (`Lanes/Runtime/IO/Cores.lean`): systems run on several cores with recording
on, each trace replayed through the semantics (`SysState.run`). The systems are those of
`Tests/Runtime.lean`, with actors placed so that messages cross cores, and one whose actors stop
while others send to them.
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
def flood : IO (List (String × Bool)) := do
  let rt ← Cores.Runtime.start Tests.Runtime.flood { cores := 2, record := true, inbox_max := 2 }
    (home := fun i => i.val)
  rt.input (0, 200)
  rt.input (1, 200)
  let idle ← within 20000 rt.idle
  let states ← (List.finRange 2).mapM fun k => rt.state k
  let replayed ← replay Tests.Runtime.flood rt
  rt.stop
  return [
    ("cores: self-sends and a cycle of sends across two cores all arrive",
      idle.isSome && states == [(200, 200), (200, 200)]),
    ("cores: the trace of a flood across two cores is a run of the semantics",
      match replayed with
      | some c => (List.finRange 2).zip states |>.all fun (k, s) => c.state k == s
      | none => false) ]

/-- A hub fans out to 16 actors on four cores: each actor's outputs are in the order the hub
sent, and the trace replays. -/
def fan : IO (List (String × Bool)) := do
  let outputs ← IO.mkRef #[]
  let rt ← Cores.Runtime.start Tests.Runtime.fan { cores := 4, record := true }
    (home := fun i => i.val) (onOutput := fun out => outputs.modify (·.push out))
  let inputs := List.replicate 20 (16, 2000) ++ List.replicate 300 (1, 0)
  for x in inputs do rt.input x
  let idle ← within 20000 rt.idle
  let replayed := (← replay Tests.Runtime.fan rt).isSome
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
  let rt ← Cores.Runtime.start Tests.Runtime.fan { cores := 1, record := true, inbox_max := 2 }
  let mut taken := 0
  let mut refused := 0
  for _ in [0:200] do
    if ← rt.tryInput (16, 5000) then taken := taken + 1 else refused := refused + 1
  let idle ← within 20000 rt.idle
  let inputs := (← rt.trace).toList.countP fun | .input _ => true | _ => false
  let replayed := (← replay Tests.Runtime.fan rt).isSome
  rt.stop
  return [("cores: a full inbox refuses an input, and the trace holds exactly those taken",
    idle.isSome && refused != 0 && inputs == taken && replayed)]

/-- A timer armed on one core goes off, and the stop ends every core's thread. -/
def timers : IO (List (String × Bool)) := do
  let outputs ← IO.mkRef #[]
  let rt ← Cores.Runtime.start Tests.Runtime.restingSystem { cores := 2, record := true }
    (onOutput := fun out => outputs.modify (·.push out))
  rt.input (.arm 30)
  let fired ← within 2000 (rt.idle (timers := true))
  let ticks ← within 2000 (rt.state ())
  let replayed := (← replay Tests.Runtime.restingSystem rt).isSome
  let stopped ← within 2000 rt.stop
  return [("cores: a timer goes off, its trace replays, and the stop ends the cores",
    fired.isSome && ticks == some 1 && replayed && stopped.isSome
      && (← outputs.get) == #[Tests.Runtime.tickOutput])]

/-- Unrecorded, so that an actor at rest is let go of: one with a timer pending is kept, and the
timer goes off. -/
def restingTimer : IO (List (String × Bool)) := do
  let outputs ← IO.mkRef #[]
  let rt ← Cores.Runtime.start Tests.Runtime.restingSystem { cores := 2 }
    (onOutput := fun out => outputs.modify (·.push out))
  rt.input (.arm 30)
  let fired ← within 2000 (rt.idle (timers := true))
  let ticks ← within 2000 (rt.state ())
  rt.stop
  return [("cores: an actor at rest with a timer pending is kept, and the timer goes off",
    fired.isSome && ticks == some 1 && (← outputs.get) == #[Tests.Runtime.tickOutput])]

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

def live : IO (List (String × Bool)) := do
  return (← flood) ++ (← fan) ++ (← stops) ++ (← refusals) ++ (← timers) ++ (← restingTimer)
    ++ (← handlerThrows) ++ (← bootStops) ++ (← held) ++ (← heldFresh)

end Tests.CoresActors
