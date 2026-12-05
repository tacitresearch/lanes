/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-!
An adapter end to end: a stamper that asks the clock adapter for the time. Its property is
model-checked against what a clock may do, and a real run with the real clock is checked to be
one of the runs that model allows.
-/

namespace LanesTests.Clock

open Lanes Std.Async

inductive In where
  | stamp (id : Nat)
  | time (id time_ms : Nat)
  deriving DecidableEq, Repr, Hashable

inductive Out where
  | ask (id : Nat)
  | stamped (id time_ms : Nat)
  deriving DecidableEq, Repr, Hashable

abbrev stampSig : Signature where
  Id := Unit
  Msg _ := In
  In := In
  Out := Out

/-- The state is the latest stamp given. `ahead` seeds a bug: a stamp the clock never gave. -/
abbrev stamper (ahead : Bool := false) : System stampSig where
  State _ := Nat
  machine _ :=
    { init := 0
      step := fun latest msg =>
        match msg with
        | .stamp id => (latest, [.emit (.ask id)])
        | .time id time_ms =>
          let stamp := if ahead then max latest time_ms + 1 else max latest time_ms
          (stamp, [.emit (.stamped id stamp)])
      recover := fun s => (s, []) }
  accept x := ⟨(), x⟩

def port : Lanes.Clock.Port stampSig where
  asked
    | .ask id => some id
    | .stamped .. => none
  tell id time_ms := .time id time_ms
  told
    | .time id time_ms => some (id, time_ms)
    | .stamp _ => none

/-- Clients ask for each stamp once, and remember the stamps they were given, newest first. -/
def clients : Outside stampSig (List Nat × List Nat) where
  init := ([], [])
  allow d x :=
    match x with
    | .stamp id => if id ∈ d.1 then none else some (id :: d.1, d.2)
    | .time .. => none
  observe d out :=
    match out with
    | .stamped _ time_ms => (d.1, time_ms :: d.2)
    | .ask _ => d

def world := clients.both (Lanes.Clock.outside port) fun x => x matches .stamp ..

instance : stampSig.Inspect := {}
instance (ahead : Bool) : (stamper ahead).Inspect := {}

/-- Two stamps, and a clock that answers each open question with the last time or the next.
The property is not "stamps arrive in order": outputs may be handed over in any order, and the
checker says so if that is claimed. -/
def check (ahead : Bool) :=
  Check.system (stamper ahead)
    { driver := world.driver fun d =>
        [.stamp 0, .stamp 1] ++ d.2.1.flatMap fun id => [.time id d.2.2, .time id (d.2.2 + 1)] }
    [ .always "no stamp is ahead of the clock" fun w => w.driver.1.2.all (· ≤ w.driver.2.2),
      .sometimes "both stamps are given" fun w => w.driver.1.2.length == 2,
      .sometimes "time passes between two stamps" fun w => w.driver.1.2.contains 2 ]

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
  let mut events : List (Event stampSig) := []
  for id in [0:20] do
    let t ← clock.now
    stamps := stamps ++ [t]
    events := events ++ [.input (.stamp id), .output (.ask id), .input (.time id t), .output (.stamped id t)]
  let errFail ← (Lanes.Clock.checkWallMs (.error (IO.userError "clock failed"))).toBaseIO
  let zeroFail ← (Lanes.Clock.checkWallMs (.ok 0)).toBaseIO
  let negFail ← (Lanes.Clock.checkWallMs (.ok (-100))).toBaseIO
  let posOk ← (Lanes.Clock.checkWallMs (.ok 1700000000000)).toBaseIO
  let wallOk ← Lanes.Clock.wallMs
  let randBytes ← Lanes.Random.randomBytes 16
  let _ ← Lanes.Random.randomUInt64
  return [
    ("clock: the real clock does only what its model allows", world.allows events),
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
