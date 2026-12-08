/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check
import Lanes.Model

/-!
An adapter end to end: a stamper that asks the clock adapter for the time. Its property is
model-checked against what a monotonic clock may do (`monotonic`, an `Rpc.Server` asked a
question and answering it with a time no earlier than the last it gave), and a real run with the real clock is checked to be
one of the runs that model allows.
-/

namespace LanesTests.Clock

open Lanes Lanes.Model Std.Async

inductive In where
  | stamp (id : Nat)
  | time (id time_ms : Nat)
  deriving DecidableEq, Repr, Hashable

inductive Out where
  | ask (id : Nat)
  | stamped (id time_ms : Nat)
  deriving DecidableEq, Repr, Hashable

abbrev TraceItem := Out ⊕ In

/-- The state is the latest stamp given. `ahead` seeds a bug: a stamp the clock never gave. -/
def stamperStep (ahead : Bool := false) (latest : Nat) : In → Nat × List Out
  | .stamp id => (latest, [.ask id])
  | .time id time_ms =>
    let stamp := if ahead then max latest time_ms + 1 else max latest time_ms
    (stamp, [.stamped id stamp])

def monotonic : Rpc.Server Nat Unit Nat Empty where
  init := 0
  receive last _ := last
  answer last _ time_ms := if last ≤ time_ms then some time_ms else none

/-- The stamper, the clients that ask for each stamp once and remember the stamps they were
given, newest first, and the clock. -/
structure World where
  latest : Nat := 0
  asked : List Nat := []
  stamps : List Nat := []
  clock : Rpc.State Nat := monotonic.start
  deriving DecidableEq, Hashable

def World.allow (w : World) : In → Option World
  | .stamp id => if id ∈ w.asked then none else some { w with asked := id :: w.asked }
  | .time id time_ms =>
    (monotonic.step w.clock (.reply id (.answer time_ms))).map ({ w with clock := · })

def World.see (w : World) : Out → World
  | .ask id => { w with clock := (monotonic.step w.clock (.call ⟨id, 0, ()⟩)).getD w.clock }
  | .stamped _ time_ms => { w with stamps := time_ms :: w.stamps }

def World.allows (events : List TraceItem) : Bool :=
  (events.foldlM (fun (w : World) (e : TraceItem) => match e with
    | .inl out => some (w.see out)
    | .inr x => w.allow x) {}).isSome

/-- Two stamps, and a clock that answers each open question with the last time or the next. -/
def check (ahead : Bool) :=
  Check.search
    { init := [({} : World)]
      next := fun w =>
        (([.stamp 0, .stamp 1] : List In) ++ w.clock.pending.flatMap fun id =>
          [In.time id w.clock.server, In.time id (w.clock.server + 1)]).filterMap fun x =>
            (w.allow x).map fun w' =>
              let (latest, outs) := stamperStep ahead w'.latest x
              (x, outs.foldl World.see { w' with latest }) }
    [ .always "no stamp is ahead of the clock" fun w => w.stamps.all (· ≤ w.clock.server),
      .sometimes "both stamps are given" fun w => w.stamps.length == 2,
      .sometimes "time passes between two stamps" fun w => w.stamps.contains 2 ]

def tests : List (String × Bool) :=
  [ ("clock: no stamp is ahead of the clock, against everything a clock may do",
      (check false).ok),
    ("clock: a stamper that runs ahead of the clock is caught",
      match (check true).failure with
      | some (.violated "no stamp is ahead of the clock" _) => true
      | _ => false) ]

/-- Later than any wall clock will say while this test is of use. -/
def future : Nat := 99999999999999

def live : Async (List (String × Bool)) := do
  let clock ← Lanes.Clock.Wall.start future
  let mut stamps : List Nat := []
  let mut events : List TraceItem := []
  for id in [0:20] do
    let t ← clock.now
    stamps := stamps ++ [t]
    events := events ++ [.inr (.stamp id), .inl (.ask id), .inr (.time id t), .inl (.stamped id t)]
  let errFail ← (Lanes.Clock.checkWallMs (.error (IO.userError "clock failed"))).toBaseIO
  let zeroFail ← (Lanes.Clock.checkWallMs (.ok 0)).toBaseIO
  let negFail ← (Lanes.Clock.checkWallMs (.ok (-100))).toBaseIO
  let posOk ← (Lanes.Clock.checkWallMs (.ok 1700000000000)).toBaseIO
  let wallOk ← Lanes.Clock.wallMs
  let randBytes ← Lanes.Random.randomBytes 16
  let _ ← Lanes.Random.randomUInt64
  return [
    ("clock: the real clock does only what its model allows", World.allows events),
    ("clock: every stamp was given, in non-decreasing order",
      stamps.length == 20 && stamps.Pairwise (· ≤ ·) && stamps.all (· > 0)),
    ("clock: a clock started with a floor gives no time before it",
      stamps.all (future ≤ ·)),
    ("clock: checkWallMs fails closed on clock error, epoch 0, and negative timestamps",
      (errFail matches .error _) && (zeroFail matches .error _) && (negFail matches .error _)
        && (posOk matches .ok 1700000000000) && wallOk > 0),
    ("random: Random.randomBytes returns requested length and decodes big-endian integers",
      randBytes.size == 16
        && Lanes.Random.natOfBytes ⟨#[1, 2]⟩ == 258
        && Lanes.Random.uint64OfBytes ⟨#[0, 0, 0, 0, 0, 0, 1, 2]⟩ == 258) ]

end LanesTests.Clock
