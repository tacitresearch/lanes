/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-!
The acceptor of a server on loops in its spec's world (`Http.Acceptor.step`), which is no
kinder than a process: a core closes a connection at any moment, the acceptor decides on what
it last read of a core's closes, a pipe answers full or broken when it will, and the server
stops at any moment. Over every sequence of events each connection is counted and the cores
never have more than `connections_max` open; the sequences reach each kind of refusal; a
server that stops ends with no connection open; and one that did not start takes none.
-/

namespace Tests.Accept

open Lanes.Http Lanes.Http.Acceptor

def connections_max : Nat := 3
def cores : Nat := 2

def events : List Event :=
  [.accept .taken, .accept .full, .accept .broken, .stop]
    ++ (List.range cores).flatMap fun c => [.read c, .take c, .close c]

def sound (w : World) : Bool :=
  w.open ≤ connections_max
    && w.cores.all fun c => c.dealt == c.left + c.piped + c.serving && c.seen ≤ c.left

def atMax : Nat := 1
def notKept : Nat := 2
def staleCount : Nat := 4

/-- Which kind of refusal an event is in `w`. -/
def refusal (w : World) : Event → Nat
  | .accept pipe =>
    if w.stopped then 0
    else match Acceptor.decide connections_max (w.cores.map Core.estimate) with
      | .refuse => if w.open < connections_max then staleCount else atMax
      | .hand _ => if pipe.kept then 0 else notKept
  | _ => 0

/-- The server stops, and each core takes what its pipe holds and closes what it serves. -/
def drained (w : World) : World :=
  let w := step connections_max w .stop
  (List.range w.cores.length).foldl (init := w) fun w core =>
    let w := (List.range connections_max).foldl (fun w _ => step connections_max w (.take core)) w
    (List.range connections_max).foldl (fun w _ => step connections_max w (.close core)) w

def holds (w : World) : Bool :=
  sound w && (drained w).open == 0
    && step connections_max (drained w) (.accept .taken) == drained w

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

def tests : List (String × Bool) :=
  let (ok, reached) := explore 6 (.start cores true)
  let (unstarted, _) := explore 4 (.start cores false)
  [ ("acceptor: over every 6 events of 2 cores with room for 3 connections, with closes, stale "
      ++ "counts, pipes that refuse and a stop at any moment, each connection is counted, the "
      ++ "cores stay within the bound, and a stop leaves none open and takes none", ok),
    ("acceptor: the sequences reach a refusal at the bound, one by a pipe, and one on a stale "
      ++ "count while a core has room", reached == atMax ||| notKept ||| staleCount),
    ("acceptor: a server one of whose cores did not start has no connection after any 4 events",
      unstarted && (step connections_max (.start cores false) (.accept .taken)).open == 0),
    ("acceptor: a connection the pipe took is counted and held, and one it did not take is neither",
      (step 3 (.start 1 true) (.accept .taken)).cores == [{ dealt := 1, piped := 1 }]
        && (step 3 (.start 1 true) (.accept .full)).cores == [{}]
        && (step 3 (.start 1 true) (.accept .broken)).cores == [{}]),
    ("acceptor: connections go to the first core that holds the fewest",
      chosen 9 [2, 1, 1] == some 1 && chosen 9 [0, 0] == some 0),
    ("acceptor: a connection at the bound, one past it, and one with no core are refused",
      chosen 3 [2, 1] == none && chosen 3 [2, 2] == none
        && chosen 3 [1, 1] == some 0 && chosen 3 [] == none) ]

end Tests.Accept
