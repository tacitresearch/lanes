/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-!
The acceptor of a server on loops (`Http.Acceptor`) in a small world that is no kinder than a
process: a core closes a connection at any moment, the acceptor reads what a core closed at any
moment and decides on what it last read, and a core's pipe holds one connection until the core
takes it. Over every sequence of events the cores never hold more than `connections_max`, and
the sequences reach each kind of refusal.
-/

namespace Tests.Accept

open Lanes.Http

def connections_max : Nat := 3
def pipe_max : Nat := 1
def cores : Nat := 2

structure World where
  dealt : Array Nat := Array.replicate cores 0
  left : Array Nat := Array.replicate cores 0
  /-- What the acceptor last read of `left`. -/
  seen : Array Nat := Array.replicate cores 0
  /-- The connections in each core's pipe. -/
  piped : Array Nat := Array.replicate cores 0

inductive Event where
  | accept
  | read (core : Nat)
  | take (core : Nat)
  | close (core : Nat)

def events : List Event :=
  .accept :: (List.range cores).flatMap fun c => [.read c, .take c, .close c]

def World.held (w : World) : Nat :=
  ((w.dealt.zip w.left).map fun (dealt, left) => dealt - left).sum

def atMax : Nat := 1
def pipeFull : Nat := 2
def staleCount : Nat := 4

/-- The world after an event, and which kind of refusal it was. -/
def step (w : World) : Event → World × Nat
  | .accept =>
    let held := (w.dealt.zip w.seen).map fun (dealt, seen) => Acceptor.held dealt seen
    match Acceptor.decide connections_max held.toList with
    | .refuse => (w, if w.held < connections_max then staleCount else atMax)
    | .hand core =>
      let full := pipe_max ≤ w.piped.getD core 0
      let (dealt, refused) := Acceptor.handed w.dealt core (if full then .full else .taken)
      if refused then ({ w with dealt }, pipeFull)
      else ({ w with dealt, piped := w.piped.modify core (· + 1) }, 0)
  | .read core => ({ w with seen := w.seen.setIfInBounds core (w.left.getD core 0) }, 0)
  | .take core => ({ w with piped := w.piped.modify core (· - 1) }, 0)
  | .close core =>
    if w.left.getD core 0 + w.piped.getD core 0 < w.dealt.getD core 0 then
      ({ w with left := w.left.modify core (· + 1) }, 0)
    else (w, 0)

/-- Whether the cores hold at most `connections_max` after every sequence of `depth` events, and
the kinds of refusal the sequences reach. -/
def explore : Nat → World → Bool × Nat
  | 0, w => (w.held ≤ connections_max, 0)
  | depth + 1, w =>
    events.foldl (init := (w.held ≤ connections_max, 0)) fun (ok, reached) event =>
      let (w', refusal) := step w event
      let (ok', reached') := explore depth w'
      (ok && ok', reached ||| refusal ||| reached')

def tests : List (String × Bool) :=
  let (bounded, reached) := explore 7 {}
  [ ("acceptor: over every 7 events of 2 cores with room for 3 connections, closes at any "
      ++ "moment, stale counts and a pipe of one, the cores never hold more than the bound", bounded),
    ("acceptor: the sequences reach a refusal at the bound, one at a full pipe, and one "
      ++ "on a stale count while a core has room", reached == atMax ||| pipeFull ||| staleCount),
    ("acceptor: connections go to the first core that holds the fewest",
      Acceptor.decide 9 [2, 1, 1] == .hand 1 && Acceptor.decide 9 [0, 0] == .hand 0),
    ("acceptor: a connection at the bound, one past it, and one with no core are refused",
      Acceptor.decide 3 [2, 1] == .refuse && Acceptor.decide 3 [2, 2] == .refuse
        && Acceptor.decide 3 [1, 1] == .hand 0 && Acceptor.decide 3 [] == .refuse) ]

end Tests.Accept
