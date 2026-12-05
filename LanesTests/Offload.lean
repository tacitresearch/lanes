/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check

/-!
A core's calls of work that runs off its thread, in their spec's world (`Http.Offload.step`):
requests arrive while the other cores have any number of calls, a thread takes the oldest
queued call while the other cores' calls hold any number of the threads, a call's work ends with
any outcome for any number, the core takes a result later, a request waits past its deadline for
any number, and the server stops, at any moment. Over every sequence of events the calls stay
within the bound and their work within the threads, each call waits for a thread or runs, every
request is counted, each call keeps its own number, each request is served once at most and with
its own call's result, none waits after the stop and none is delivered, no thread starts work
after the stop or for a request that no longer waits; the sequences reach each kind of answer.
-/

namespace LanesTests.Offload

open Lanes.Http.Offload

def max : Nat := 2
def threads : Nat := 1

def events : List Event :=
  [.arrive 0, .arrive 1, .begin 0 false, .begin 0 true, .begin 1 false, .land, .stop] ++ (List.range 2).flatMap fun id =>
    [.done id (.done ()), .done id .failed, .expire id]

def ok (w : World) : Bool :=
  let keys := w.pool.flying.map (·.1)
  let waiting := w.pool.flying.map (·.2) ++ w.served
  w.running.length ≤ max && w.started.length ≤ threads
    && w.running.isPerm (w.queued ++ w.started)
    && w.arrived == w.refused + w.pool.flying.length + w.delivered + w.expired + w.dropped
    && keys.eraseDups.length == keys.length && w.running.eraseDups.length == w.running.length
    && w.running.all (· < w.pool.next) && keys.all (· < w.pool.next)
    && waiting.eraseDups.length == waiting.length && waiting.all (· < w.arrived)
    && (!w.stopped || w.pool.flying.isEmpty)
    && (w.queued.zip w.queued.tail).all (fun (a, b) => a < b)
    && (let w := w.started.foldl (fun w id => step max threads w (.done id .failed)) w
        let w := (List.range w.queued.length).foldl (fun w _ =>
          let w := step max threads w (.begin 0 false)
          w.started.foldl (fun w id => step max threads w (.done id .failed)) w) w
        let w := (List.range w.landed.length).foldl (fun w _ => step max threads w .land) w
        w.running.isEmpty && w.landed.isEmpty)

/-- Whether a `begin` started work only for a request that waits, before the stop. -/
def begins (w w' : World) : Bool :=
  w'.started.all fun id => w.started.contains id || (!w.stopped && (w.pool.flying.lookup id).isSome)

/-- The witnesses: a refusal at the bound and one after the stop, a delivery for no call
running, one for a call whose request no longer waits, each outcome, an expiry, requests
answered at the stop, a call that waits for a thread the other cores hold, and calls a thread
skips after the stop and after their request expired. -/
def atBound : Nat := 1
def afterStop : Nat := 2
def stale : Nat := 4
def late : Nat := 8
def done : Nat := 16
def failed : Nat := 32
def expired : Nat := 64
def atStop : Nat := 128
def byOthers : Nat := 256
def waitsThread : Nat := 512
def skippedStopped : Nat := 1024
def skippedExpired : Nat := 2048
def skippedLate : Nat := 4096

def reached (w : World) : Event → Nat
  | .arrive others =>
    if w.stopped then afterStop
    else if (take false max (others + w.running.length)).isNone then
      if w.running.length < max then byOthers ||| atBound else atBound
    else 0
  | .begin others late =>
    match w.queued with
    | [] => 0
    | id :: _ =>
      if threads ≤ others + w.started.length then waitsThread
      else if w.stopped then skippedStopped
      else if (w.pool.flying.lookup id).isNone then skippedExpired
      else if late then skippedLate
      else 0
  | .done id _ => if !w.started.contains id then stale else 0
  | .land =>
    match w.landed with
    | [] => 0
    | (id, outcome) :: _ =>
      if (w.pool.flying.lookup id).isNone then late
      else match outcome with
        | .done () => done
        | .failed => failed
  | .expire id => if (w.pool.flying.lookup id).isSome then expired else 0
  | .stop => if !w.pool.flying.isEmpty then atStop else 0

private instance : BEq (Pool Nat) where
  beq a b := a.next == b.next && a.flying == b.flying

private instance : Hashable (Pool Nat) where
  hash p := mixHash (hash p.next) (hash p.flying)

private instance : Hashable (Outcome Unit) where
  hash
    | .done () => 1
    | .failed => 2

private instance : BEq World where
  beq a b := a.pool == b.pool && a.running == b.running && a.queued == b.queued
    && a.started == b.started && a.landed == b.landed && a.stopped == b.stopped
    && a.arrived == b.arrived && a.refused == b.refused && a.delivered == b.delivered
    && a.expired == b.expired && a.dropped == b.dropped && a.served == b.served

private instance : Hashable World where
  hash w := mixHash (hash w.pool) <| mixHash (hash w.running) <| mixHash (hash w.queued) <|
    mixHash (hash w.started) <| mixHash (hash w.landed) <| mixHash (hash w.stopped) <|
    mixHash (hash w.arrived) <| mixHash (hash w.refused) <| mixHash (hash w.delivered) <|
    mixHash (hash w.expired) <| mixHash (hash w.dropped) (hash w.served)

private structure State where
  world : World
  stepOk : Bool := true
  deriving BEq, Hashable

private def model : Lanes.Check.Model State Event where
  init := [{ world := {} }]
  next s := events.map fun ev =>
    let w' := step max threads s.world ev
    let good := s.stepOk && (!s.world.stopped || w'.delivered == s.world.delivered)
      && begins s.world w'
    (ev, { world := w', stepOk := good })

private def witnesses : List (String × Nat) :=
  [ ("refusal at bound", atBound), ("refusal after stop", afterStop),
    ("stale done", stale), ("late landed result", late), ("done outcome", done),
    ("failed outcome", failed), ("expired call", expired), ("dropped at stop", atStop),
    ("refusal filled by other cores", byOthers), ("call waits for thread", waitsThread),
    ("skipped after stop", skippedStopped), ("skipped after expiry", skippedExpired),
    ("skipped late thread", skippedLate) ]

private def props : List (Lanes.Check.Property State) :=
  .always "offload invariants and transition rules" (fun s => ok s.world && s.stepOk)
    :: witnesses.map fun (name, bit) =>
      .sometimes name fun s => events.any fun ev => (reached s.world ev &&& bit) != 0

set_option compiler.extract_closed false in
def tests (_ : Unit) : List (String × Bool) :=
  let report := Lanes.Check.search model props { constraint := fun s => s.world.arrived ≤ 3 }
  [ ("offload: over every reachable run of up to 3 arrivals on a core with room for 2 calls and 1 thread, with any outcome "
      ++ "or expiry for any number and a stop at any moment, the calls stay within the bound and "
      ++ "their work within the threads, each waits for a thread or runs, every request is counted, "
      ++ "each call keeps its own number, each request is served once at most and with its own "
      ++ "call's result, none waits after the stop and none is delivered, no thread starts work "
      ++ "after the stop or for a request that no longer waits, and the end of every call's work "
      ++ "frees every slot", report.ok),
    ("offload: the sequences reach a refusal at the bound, one while the other cores' calls fill "
      ++ "it, and one after the stop, a delivery for no call running and a result whose request "
      ++ "was answered, each outcome, an expiry, requests answered at the stop, a call that waits "
      ++ "for a thread, and calls skipped after the stop, after their request expired and when the thread was late",
      report.witnesses.length == witnesses.length),
    ("offload: a call is taken below the bound, and at it, past it and after the stop refused",
      take false 2 1 == some 2 && take false 2 2 == none && take false 2 3 == none
        && take false 0 0 == none && take true 2 0 == none),
    ("offload: a thread runs a call's work only before the stop and while its request waits",
      runs false true && !runs true true && !runs false false && !runs true false),
    ("offload: the work's result and its error are each the outcome they name",
      outcome (.ok 1 : Except Unit Nat) == .done 1 && outcome (.error () : Except Unit Nat) == .failed),
    ("offload: a request's work lets it in, answers it, fails, expires or is refused as it was told",
      (classify (.done (.ok 1)) : Act Nat String) == .enter 1
        && (classify (.done (.error "no")) : Act Nat String) == .answer "no"
        && (classify .failed : Act Nat String) == .fail
        && (classify .expired : Act Nat String) == .expire
        && (classify .stopped : Act Nat String) == .refuse
        && (classify .refused : Act Nat String) == .refuse),
    ("offload: the calls past their deadline are those due at or before now",
      overdue 10 ({ flying := [(0, ((), 9)), (1, ((), 10)), (2, ((), 11))] } : Pool (Unit × Nat))
        == [0, 1]),
    ("offload: Offloaded.result classifies each outcome of a store call off the core",
      Lanes.Http.Offloaded.result (some (.committed (7 : Nat))) (.done ()) == .committed 7
        && Lanes.Http.Offloaded.result (none : Option (Lanes.Db.Result Nat)) (.done ()) == .unknown
        && Lanes.Http.Offloaded.result (some (.committed (7 : Nat))) .failed == .unknown
        && Lanes.Http.Offloaded.result (some (.committed (7 : Nat))) .expired == .unknown
        && Lanes.Http.Offloaded.result (some (.committed (7 : Nat))) .stopped == .unknown
        && Lanes.Http.Offloaded.result (none : Option (Lanes.Db.Result Nat)) .refused == .failed .unavailable) ]

end LanesTests.Offload
