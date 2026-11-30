/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-!
A core's calls of work that runs off its thread, in their spec's world (`Http.Offload.step`):
requests arrive while the other cores run any number of calls, a call's work ends with any
outcome for any number, the core takes a result later, a request waits past its deadline for
any number, and the server stops, at any moment. Over every sequence of events
the calls whose work runs stay within the bound, every request is counted, each call keeps its
own number, each request is served once at most and with its own call's result, and none waits
after the stop; the sequences reach each kind of answer.
-/

namespace Tests.Offload

open Lanes.Http.Offload

def max : Nat := 2

def events : List Event :=
  [.arrive 0, .arrive 1, .land, .stop] ++ (List.range 2).flatMap fun id =>
    [.done id (.enter ()), .done id (.answer ()), .done id .failed, .expire id]

def ok (w : World) : Bool :=
  let keys := w.pool.flying.map (·.1)
  let waiting := w.pool.flying.map (·.2) ++ w.served
  w.running.length ≤ max
    && w.arrived == w.refused + w.pool.flying.length + w.entered + w.answered + w.expired
    && keys.eraseDups.length == keys.length && w.running.eraseDups.length == w.running.length
    && w.running.all (· < w.pool.next) && keys.all (· < w.pool.next)
    && waiting.eraseDups.length == waiting.length && waiting.all (· < w.arrived)
    && (!w.stopped || w.pool.flying.isEmpty)
    && (let w := w.running.foldl (fun w id => step max w (.done id .failed)) w
        let w := (List.range w.landed.length).foldl (fun w _ => step max w .land) w
        w.running.isEmpty && w.landed.isEmpty)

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
def byOthers : Nat := 512

def reached (w : World) : Event → Nat
  | .arrive others =>
    if w.stopped then afterStop
    else if (take false max (others + w.running.length)).isNone then
      if w.running.length < max then byOthers ||| atBound else atBound
    else 0
  | .done id _ => if !w.running.contains id then stale else 0
  | .land =>
    match w.landed with
    | [] => 0
    | (id, outcome) :: _ =>
      if (w.pool.flying.lookup id).isNone then late
      else match classify outcome with
        | .enter _ => entered
        | .answer _ => answered
        | .fail => failed
  | .expire id => if (w.pool.flying.lookup id).isSome then expired else 0
  | .stop => if !w.pool.flying.isEmpty then atStop else 0

def all : Nat := atBound ||| afterStop ||| stale ||| late ||| entered ||| answered ||| failed
  ||| expired ||| atStop ||| byOthers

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
    ("offload: the sequences reach a refusal at the bound, one while the other cores' calls fill "
      ++ "it, and one after the stop, a delivery for no call running and a result whose request "
      ++ "was answered, each outcome, an expiry, and requests answered at the stop", seen == all),
    ("offload: a call is taken below the bound, and at it, past it and after the stop refused",
      take false 2 1 == some 2 && take false 2 2 == none && take false 2 3 == none
        && take false 0 0 == none && take true 2 0 == none),
    ("offload: the work's request, its answer and its error are each the outcome they name",
      outcome (.ok (.ok 1) : Except Unit (Except String Nat)) == .enter 1
        && outcome (.ok (.error "no") : Except Unit (Except String Nat)) == .answer "no"
        && (outcome (.error () : Except Unit (Except String Nat))) == .failed),
    ("offload: the calls past their deadline are those due at or before now",
      overdue 10 ({ flying := [(0, ((), 9)), (1, ((), 10)), (2, ((), 11))] } : Pool (Unit × Nat))
        == [0, 1]) ]

end Tests.Offload
