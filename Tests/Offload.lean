/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-!
A core's calls of work that runs off its thread, in their spec's world (`Http.Offload.step`):
requests arrive, a call's work ends with any outcome for any number, a request waits past its
deadline for any number, and the server stops, at any moment. Over every sequence of events
the calls whose work runs stay within the bound, every request is counted, each call keeps its
own number, each request is served once at most and with its own call's result, and none waits
after the stop; the sequences reach each kind of answer.
-/

namespace Tests.Offload

open Lanes.Http.Offload

def max : Nat := 2

def events : List Event :=
  [.arrive, .stop] ++ (List.range 2).flatMap fun id =>
    [.done id (.enter ()), .done id (.answer ()), .done id .failed, .expire id]

def ok (w : World) : Bool :=
  let keys := w.pool.flying.map (·.1)
  let waiting := w.pool.flying.map (·.2) ++ w.served
  w.running.length ≤ max
    && w.arrived == w.refused + w.pool.flying.length + w.entered + w.answered + w.expired
    && keys.eraseDups.length == keys.length && w.running.eraseDups.length == w.running.length
    && w.running.all (· < w.pool.next) && keys.all (w.running.contains ·)
    && waiting.eraseDups.length == waiting.length && waiting.all (· < w.arrived)
    && (!w.stopped || w.pool.flying.isEmpty)
    && (w.running.foldl (fun w id => step max w (.done id .failed)) w).running.isEmpty

/-- The witnesses: a refusal at the bound and one after the stop, a delivery for no call
running, one for a call whose request no longer waits, each outcome, an expiry, and requests
answered at the stop. -/
def atBound : Nat := 1
def afterStop : Nat := 2
def stale : Nat := 4
def late : Nat := 8
def entered : Nat := 16
def answered : Nat := 32
def failed : Nat := 64
def expired : Nat := 128
def atStop : Nat := 256

def reached (w : World) : Event → Nat
  | .arrive =>
    if w.stopped then afterStop else if (take max w.running.length).isNone then atBound else 0
  | .done id outcome =>
    if !w.running.contains id then stale
    else if (w.pool.flying.lookup id).isNone then late
    else match classify outcome with
      | .enter _ => entered
      | .answer _ => answered
      | .fail => failed
  | .expire id => if (w.pool.flying.lookup id).isSome then expired else 0
  | .stop => if !w.pool.flying.isEmpty then atStop else 0

def all : Nat := atBound ||| afterStop ||| stale ||| late ||| entered ||| answered ||| failed
  ||| expired ||| atStop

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
  [ ("offload: over every 6 events of a core with room for 2 calls, with any outcome or expiry "
      ++ "for any number and a stop at any moment, the calls stay within the bound, every "
      ++ "request is counted, each call keeps its own number, each request is served once at "
      ++ "most and with its own call's result, none waits after the stop and none enters, and the "
      ++ "end of every call's work frees every slot", good),
    ("offload: the sequences reach a refusal at the bound and after the stop, a delivery for no "
      ++ "call running and one whose request was answered, each outcome, an expiry, and "
      ++ "requests answered at the stop", seen == all),
    ("offload: a call is taken below the bound, and at it and past it refused",
      take 2 1 == some 2 && take 2 2 == none && take 2 3 == none && take 0 0 == none),
    ("offload: the calls past their deadline are those due at or before now",
      overdue 10 ({ flying := [(0, ((), 9)), (1, ((), 10)), (2, ((), 11))] } : Pool (Unit × Nat))
        == [0, 1]) ]

end Tests.Offload
