/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check
import Lanes.Model

/-!
The wall clock as the operating system reads it (`wall`, an `Rpc.Server` asked a question and
answering it with a time): each reading is within `skew_ms` of a true time that never goes back,
so NTP may step it back or forward between two readings, at most twice the skew. A monotonic
clock (`monotonic`) never gives a time earlier than one it gave. A clock is a platform model, not
a service: its jumps and skew are what NTP and the kernel document (`oracles/README.md`).

Against a token that expires `ttl_ms` after it is issued: Checked as the difference of two wall-clock readings, a token found
expired is found valid again after the clock is set back, and the checker finds it; checked
against the latest time seen (a floor, as `Clock.Wall` and the sessions' `seen_s` keep one), it
never comes back. The bug is not there against a monotonic clock.
-/

namespace LanesTests.WallClock

open Lanes Lanes.Model

inductive In where
  | issue
  | check (n : Nat)
  | time (question time_ms : Nat)
  deriving DecidableEq, Repr, Hashable

inductive Out where
  | ask (question : Nat)
  deriving DecidableEq, Repr, Hashable

abbrev TraceItem := Out ⊕ In

def ttl_ms : Nat := 2

def skew_ms : Nat := 1

/-- When the token was issued, the latest time seen, and the verdicts given, newest first. -/
structure Tokens where
  issued_ms : Option Nat := none
  seen_ms : Nat := 0
  verdicts : List Bool := []
  deriving DecidableEq, Repr, Hashable

/-- `floor` off seeds the bug: the time is the reading, which may go back. -/
def step (floor : Bool) (s : Tokens) : In → Tokens × List Out
  | .issue => (s, [.ask 0])
  | .check n => (s, [.ask (n + 1)])
  | .time question reading =>
    let now := if floor then max s.seen_ms reading else reading
    let s := { s with seen_ms := max s.seen_ms reading }
    match question, s.issued_ms with
    | 0, _ => ({ s with issued_ms := some now }, [])
    | _, some issued => ({ s with verdicts := decide (now - issued < ttl_ms) :: s.verdicts }, [])
    | _, none => (s, [])

/-- What a wall clock has said: the earliest the true time may now be, and the latest reading. -/
structure Readings where
  floor_ms : Nat := 0
  latest_ms : Nat := 0
  deriving DecidableEq, Repr, Hashable

def wall (skew_ms : Nat) : Rpc.Server Readings Unit Nat Empty where
  init := {}
  receive d _ := d
  answer d _ time_ms :=
    if d.floor_ms ≤ time_ms + skew_ms then
      some { floor_ms := max d.floor_ms (time_ms - skew_ms), latest_ms := max d.latest_ms time_ms }
    else none

def monotonic : Rpc.Server Nat Unit Nat Empty where
  init := 0
  receive last _ := last
  answer last _ time_ms := if last ≤ time_ms then some time_ms else none

def checks : Nat := 2

def times : List Nat := List.range 6

/-- The token is issued once and checked `checks` times; each question is asked once. -/
def asks (asked : List Nat) : In → Option (List Nat)
  | .issue => if 0 ∈ asked then none else some (0 :: asked)
  | .check n => if n + 1 ∈ asked ∨ checks ≤ n then none else some ((n + 1) :: asked)
  | .time .. => none

/-- The tokens' machine, the questions asked, and the clock `clock`. -/
abbrev World (D : Type) := Tokens × List Nat × Rpc.State D

def World.allow {D : Type} (clock : Rpc.Server D Unit Nat Empty) (w : World D) (x : In) :
    Option (World D) :=
  match x with
  | .time q t => (clock.step w.2.2 (.reply q (.answer t))).map fun c => (w.1, w.2.1, c)
  | _ => (asks w.2.1 x).map fun asked => (w.1, asked, w.2.2)

def World.see {D : Type} (clock : Rpc.Server D Unit Nat Empty) (w : World D) : Out → World D
  | .ask q => (w.1, w.2.1, (clock.step w.2.2 (.call ⟨q, 0, ()⟩)).getD w.2.2)

def model {D : Type} (floor : Bool) (clock : Rpc.Server D Unit Nat Empty) : Check.Model (World D) In where
  init := [({}, [], clock.start)]
  next w := (([.issue] : List In) ++ (List.range checks).map In.check
      ++ w.2.2.pending.flatMap fun q => times.map (In.time q)).filterMap fun (x : In) =>
    (World.allow clock w x).map fun w' =>
      let (s, outs) := step floor w'.1 x
      (x, outs.foldl (World.see clock) (s, w'.2))

def allows {D : Type} (clock : Rpc.Server D Unit Nat Empty) (events : List TraceItem) : Bool :=
  (events.foldlM (fun (w : World D) (e : TraceItem) => match e with
    | .inl out => some (World.see clock w out)
    | .inr x => World.allow clock w x) ({}, [], clock.start)).isSome

/-- A token found expired is not found valid after: the verdicts, oldest first, are some
`true`s and then only `false`s. -/
def expiryHolds (s : Tokens) : Bool :=
  (s.verdicts.reverse.dropWhile (· == true)).all (· == false)

def props {D : Type} : List (Check.Property (Tokens × D)) :=
  [ .always "an expired token is never valid again" fun w => expiryHolds w.1,
    .sometimes "a token is found expired" fun w => w.1.verdicts.contains false ]

def checkWall (floor : Bool) := Check.search (model floor (wall skew_ms)) props

def checkMonotonic (floor : Bool) := Check.search (model floor monotonic) props

def steps {S L : Type} : Option (Check.Failure S L) → Nat
  | some (.violated _ t) => t.steps.length
  | _ => 0

def ask (q : Nat) : TraceItem := .inl (.ask q)

def tell (q t : Nat) : TraceItem := .inr (.time q t)

set_option compiler.extract_closed false in
def tests (_ : Unit) : List (String × Bool) :=
  let buggy := checkWall false
  let fixed := checkWall true
  let againstMonotonic := checkMonotonic false
  [ (s!"wall clock: expiry worked out from wall-clock readings comes back after the clock is set back "
        ++ s!"({steps buggy.failure} steps)",
      match buggy.failure with
      | some (.violated "an expired token is never valid again" _) => true
      | _ => false),
    (s!"wall clock: worked out from the latest time seen, it never does ({fixed.states} states)",
      fixed.ok),
    (s!"wall clock: against a monotonic clock the first is not caught ({againstMonotonic.states} states)",
      againstMonotonic.ok),
    ("wall clock: a reading twice the skew before the latest is allowed, and no further",
      allows (wall 1) [.inr .issue, ask 0, tell 0 5, .inr (.check 0), ask 1, tell 1 3]
        && !allows (wall 1) [.inr .issue, ask 0, tell 0 5, .inr (.check 0), ask 1, tell 1 2]),
    ("wall clock: a monotonic clock allows no step back",
      !allows monotonic [.inr .issue, ask 0, tell 0 5, .inr (.check 0), ask 1, tell 1 4]) ]

end LanesTests.WallClock
