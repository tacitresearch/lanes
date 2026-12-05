/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-!
The acceptor of a server on loops in its spec's world (`Http.Acceptor.step`), which is no
kinder than a process: a core closes a connection at any moment, the acceptor decides on what
it last read of a core's closes, a pipe refuses when it will, and the acceptor and each core
see the stop at moments of their own. Over every sequence of events each connection is counted
and the cores never have more than `connections_max` open; the sequences reach each kind of
refusal; a server that stops ends with no connection open; and one that did not start takes
none. Then what the acceptor makes of an accept, and how often it logs a failed one.
-/

namespace LanesTests.Accept

open Lanes.Http Lanes.Http.Acceptor

def connections_max : Nat := 2
def cores : Nat := 2

def events : List Event :=
  [.offer, .stop] ++ (List.range cores).flatMap fun c =>
    [.answer c true, .answer c false, .read c, .take c, .close c, .halt c]

def sound (w : World) : Bool :=
  w.open ≤ connections_max
    && w.cores.all fun c => c.dealt == c.left + c.offered + c.piped + c.serving && c.seen ≤ c.left

def atMax : Nat := 1
def notKept : Nat := 2
def staleCount : Nat := 4

/-- Which kind of refusal an event is in `w`. -/
def refusal (w : World) : Event → Nat
  | .offer =>
    if w.stopped then 0
    else match Acceptor.decide connections_max (w.cores.map Core.estimate) with
      | .refuse => if w.open < connections_max then staleCount else atMax
      | .hand _ => 0
  | .answer core false => if w.cores[core]?.any (0 < ·.offered) then notKept else 0
  | .answer _ true | .read _ | .take _ | .close _ | .stop | .halt _ => 0

/-- The server stops: every pipe answers, and each core takes what its pipe holds and closes
what it serves. -/
def drained (w : World) : World :=
  let act := fun w e => (List.range connections_max).foldl (fun w _ => step connections_max w e) w
  (List.range w.cores.length).foldl (init := step connections_max w .stop) fun w core =>
    [.halt core, .answer core true, .take core, .close core].foldl act w

def holds (w : World) : Bool :=
  sound w && (drained w).open == 0
    && step connections_max (drained w) .offer == drained w

/-- Whether `holds` after every sequence of `depth` events, and the kinds of refusal the
sequences reach. -/
def explore : Nat → World → Bool × Nat
  | 0, w => (holds w, 0)
  | depth + 1, w =>
    events.foldl (init := (holds w, 0)) fun (ok, reached) event =>
      let (ok', reached') := explore depth (step connections_max w event)
      (ok && ok', reached ||| refusal w event ||| reached')

def chosen (connections_max : Nat) (held : List Nat) : Option Nat :=
  match Acceptor.decide connections_max held with
  | .hand core => some core
  | .refuse => none

def core? (events : List Event) : Option Core :=
  (events.foldl (step connections_max) (.start 1 true)).cores[0]?

set_option compiler.extract_closed false in
def tests (_ : Unit) : List (String × Bool) :=
  let start := World.start cores true
  let (okEmpty, reachedEmpty) := explore 5 start
  let (okHeld, reachedHeld) :=
    explore 4 ([.offer, .answer 0 true].foldl (step connections_max) start)
  let ok := okEmpty && okHeld
  let reached := reachedEmpty ||| reachedHeld
  let (unstarted, _) := explore 3 (.start cores false)
  [ ("acceptor: over every 5 events of 2 cores with room for 2 connections, and every 4 after one "
      ++ "is held, with closes, stale "
      ++ "counts, pipes that refuse and stops seen at any moment, each connection is counted, the "
      ++ "cores stay within the bound, and a stop leaves none open and takes none", ok),
    ("acceptor: the sequences reach a refusal at the bound, one by a pipe, and one on a stale "
      ++ "count while a core has room", reached == atMax ||| notKept ||| staleCount),
    ("acceptor: a server one of whose cores did not start has no connection after any 3 events",
      unstarted && (step connections_max (.start cores false) .offer).open == 0),
    ("acceptor: a connection is counted before its pipe answers, kept if the pipe took it, and "
      ++ "taken back and refused if it did not",
      core? [.offer] == some { dealt := 1, offered := 1 }
        && core? [.offer, .answer 0 true] == some { dealt := 1, piped := 1 }
        && core? [.offer, .answer 0 false] == some {}
        && settle 3 true == ⟨3, false⟩ && settle 3 false == ⟨2, true⟩),
    ("acceptor: a core that has seen the stop closes what it takes, and one that has not serves it",
      core? [.offer, .answer 0 true, .halt 0, .take 0] == some { dealt := 1, left := 1, stopped := true }
        && core? [.offer, .answer 0 true, .stop, .take 0] == some { dealt := 1, serving := 1 }),
    ("acceptor: a failed accept is not taken for none waiting",
      next .failed == .report && next .none == .sleep && next (.socket 7) == .place 7),
    ("acceptor: a failed accept is logged the first time, and then once each interval",
      logs 10 none 5 && !logs 10 (some 5) 14 && logs 10 (some 5) 15),
    ("acceptor: connections go to the first core that holds the fewest",
      chosen 9 [2, 1, 1] == some 1 && chosen 9 [0, 0] == some 0),
    ("acceptor: a connection at the bound, one past it, and one with no core are refused",
      chosen 3 [2, 1] == none && chosen 3 [2, 2] == none
        && chosen 3 [1, 1] == some 0 && chosen 3 [] == none) ]

end LanesTests.Accept
