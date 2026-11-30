/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes
public import Lanes.Testing.FindActor

/-! The search for a counterexample to an actor's invariant, on actors that break theirs and on one that keeps it. -/

@[expose] public section

namespace Tests.FindActor

open Lanes Lanes.Find Lanes.Find.Actor

lanes_data inductive Msg where
  | add
  | read
  deriving DecidableEq, Repr, Sample

/-- What a step reads of its context, to break the count. -/
inductive Reads where
  | nothing
  | timer
  | clock

/-- A count that goes up by two: from zero, never odd. -/
def counter (init : Nat := 0) (restartAt : Option Nat := none) (reads : Reads := .nothing) :
    Lanes.Actor Nat Msg Unit Unit where
  init
  stepAt c s
    | .add =>
      let broken : Bool := match reads with
        | .nothing => false
        | .timer => c.src = .timer
        | .clock => c.now_ms > 0
      (if broken then 5 else s + 2, [])
    | .read => (s, [])
  recover _ := (restartAt.getD init, [])

def notFive : Clause Nat := { name := "the count is not five", holds := (· ≠ 5) }
def even : Clause Nat := { name := "the count is even", holds := (· % 2 = 0) }

def problem (A : Lanes.Actor Nat Msg Unit Unit) (cs : List (Clause Nat)) (harvest : Nat := 1)
    (states : List Nat := []) : Actor.Problem Nat Msg Unit Unit :=
  .of A cs (isQuery := (· matches .read)) (harvest := harvest) (states := states)

/-- The state before, the step and the clauses broken. -/
def summary (r : Report) : Option (List String × String × List String) :=
  r.found.map fun s => (s.before, (s.step.splitOn ",").headD "", s.broken)

def notInductive : Report := (problem (counter) [notFive]).run
def strengthened : Report := (problem (counter) [even, notFive]).run

def tests : List (String × Bool) := [
  ("find for an actor: a clause true of every reachable state but not inductive is broken from an unreachable state",
    summary notInductive == some (["3"], "add", ["the count is not five"])
      && notInductive.status == .failed && notInductive.verdict == "counterexample"),
  ("find for an actor: the state that breaks it is one a step reaches from the pools, and only when states are harvested",
    (problem (counter) [notFive] (harvest := 0)).run.found.isNone),
  ("find for an actor: none once the invariant is strengthened, each kind of message and the restart tried",
    strengthened.verdict == "none" && strengthened.status == .passed
      && strengthened.kinds.map (·.kind) == ["add", "read", "(restart)"]
      && strengthened.kinds.all (·.happened > 0)),
  ("find for an actor: the report counts the states tried, those that satisfied the invariant, and the steps",
    strengthened.states == 5 && strengthened.satisfied == 3 && strengthened.work == 3 * (2 * 8 + 2)),
  ("find for an actor: a state given to the search is tried",
    let r := (problem (counter) [notFive] (harvest := 0) (states := [3])).run
    summary r == some (["3"], "add", ["the count is not five"]) && r.bounds.lookup "states" == some "4"),
  ("find for an actor: a restart that leaves a state the invariant does not hold of",
    summary (problem (counter (restartAt := some 5)) [even, notFive]).run
      == some (["0"], "restart", ["the count is even", "the count is not five"])),
  ("find for an actor: an initial state the invariant does not hold of",
    summary (problem (counter (init := 5)) [notFive]).run == some ([], "start", ["the count is not five"])),
  ("find for an actor: a step that reads its sender or its clock is broken from the contexts tried by default, and only from a context tried",
    let broken (reads : Reads) := (summary (problem (counter (reads := reads)) [even, notFive]).run).map (·.2.2)
      == some ["the count is even", "the count is not five"]
    broken .timer && broken .clock
      && (Actor.Problem.run { problem (counter (reads := .clock)) [even, notFive] with
        contexts := [{}, { src := .timer }] }).found.isNone),
  ("find for an actor: a search that tries no restart fails, with no counterexample",
    let r := Actor.Problem.run { problem (counter) [even, notFive] with moments := [] }
    r.status == .failed && r.found.isNone && r.idle == ["(restart)"]),
  ("find for an actor: a bound on work hit is bounded, not a pass, and as many steps as it allows are tried",
    let r := Actor.Problem.run { problem (counter) [even, notFive] with work_max := 30 }
    r.stopped && r.status == .bounded && r.verdict == "bound hit" && r.work == 30
      && (r.kinds.map (·.tried)).sum == 30),
  ("find for an actor: a kind of message that never changes the state, and is not a query, fails the search",
    let r := Actor.Problem.run { problem (counter) [even, notFive] with isQuery := fun _ => false }
    r.status == .failed && r.found.isNone && r.idle == ["read"]),
  ("find for an actor: no state that satisfies the invariant past the initial one, no pass",
    let never : Clause Nat := { name := "the count is zero", holds := (· = 0) }
    let r := Actor.Problem.run { problem (counter) [never] with states := [1, 2] }
    r.status == .failed && r.found.isNone),
  ("find for an actor: no message, no pass",
    (Actor.Problem.run { problem (counter) [even, notFive] with messages := [] }).status == .failed),
  ("find for an actor: its search takes a bound on work, and refuses one on rows",
    let searches := [(problem (counter) [even, notFive]).toSearch "count"]
    Testing.exitCode (outcome ["--work", "30"] searches) == 2
      && (outcome ["--work", "30"] searches).any (fun r => (r.detail.splitOn "work 30,").length > 1)
      && Testing.exitCode (outcome [] searches) == 0
      && Testing.exitCode (outcome ["--rows", "2"] searches) == 1),
  ("find for an actor: the JSON has the report's fields",
    ((notInductive.result "count").toJson.compress.splitOn "\"verdict\":\"counterexample\"").length == 2) ]

end Tests.FindActor
