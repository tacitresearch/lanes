/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-!
A core's calls of work that runs off its thread, in their spec's world (`Http.Offload.step`):
requests arrive, a call's work ends with any outcome for any number, one in flight or not, and
the server stops, at any moment. Over every sequence of events the calls in flight stay within
the bound, every request is refused, waiting, entered or answered once, each call keeps its own
number, and none enters after the stop; the sequences reach a refusal at the bound, a delivery
for no call in flight, each outcome, and a request answered busy after the stop.
-/

namespace Tests.Offload

open Lanes.Http.Offload

def max : Nat := 2

def events : List Event :=
  [.arrive, .stop] ++ (List.range 3).flatMap fun id =>
    [.done id (.enter ()), .done id (.answer ()), .done id .failed]

def ok (w : World) : Bool :=
  w.pool.flying.length ≤ max
    && w.arrived == w.refused + w.pool.flying.length + w.entered + w.answered
    && (w.pool.flying.map (·.1)).eraseDups.length == w.pool.flying.length
    && w.pool.flying.all (·.1 < w.pool.next)

def atBound : Nat := 1
def stale : Nat := 2
def entered : Nat := 4
def answered : Nat := 8
def failed : Nat := 16
def busyAfterStop : Nat := 32

/-- The witnesses an event reaches in `w`. -/
def reached (w : World) : Event → Nat
  | .arrive => if start max () w.pool |>.isNone then atBound else 0
  | .done id outcome =>
    if (w.pool.flying.lookup id).isNone then stale
    else match classify w.stopped outcome with
      | .enter _ => entered
      | .answer _ => answered
      | .fail => failed
      | .busy => busyAfterStop
  | .stop => 0

/-- Whether every state of every sequence of `depth` events is `ok` and none enters after the
stop, and the witnesses the sequences reach. -/
def explore : Nat → World → Bool × Nat
  | 0, w => (ok w, 0)
  | depth + 1, w =>
    events.foldl (init := (ok w, 0)) fun (good, seen) event =>
      let w' := step max w event
      let (good', seen') := explore depth w'
      (good && good' && (!w.stopped || w'.entered == w.entered),
        seen ||| reached w event ||| seen')

def tests : List (String × Bool) :=
  let (good, seen) := explore 6 {}
  [ ("offload: over every 6 events of a core with room for 2 calls, with any outcome for any "
      ++ "number and a stop at any moment, the calls stay within the bound, every request is "
      ++ "refused, waiting, entered or answered once, each call keeps its own number, and none "
      ++ "enters after the stop", good),
    ("offload: the sequences reach a refusal at the bound, a delivery for no call in flight, "
      ++ "each outcome, and a request answered busy after the stop",
      seen == atBound ||| stale ||| entered ||| answered ||| failed ||| busyAfterStop),
    ("offload: a call is admitted below the bound, at it refused, and one past it refused",
      (start 2 () { flying := [(0, ())] }).isSome
        && (start 2 () { next := 2, flying := [(1, ()), (0, ())] }).isNone
        && (start 2 () { next := 3, flying := [(2, ()), (1, ()), (0, ())] }).isNone),
    ("offload: a delivery for a call is taken once",
      let w := step max (step max {} .arrive) (.done 0 (.answer ()))
      w.answered == 1 && (step max w (.done 0 (.answer ()))).answered == 1) ]

end Tests.Offload
