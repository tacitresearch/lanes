/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check
import LanesTests.Service

/-! # Tests of process memory (`Model.Mem`) in `Check.Service.model`

Each instance keeps its own memory, which starts at `Mem.init`, is changed only by the steps of
the tasks that run on it, and is lost when that instance restarts. -/

namespace LanesTests.ServiceMem

open Lanes Lanes.Db Lanes.Check
open LanesTests.ServiceModel (CounterDb)

/-- A count kept in memory: `incr` adds one and answers the new count. -/
inductive CountOp : Type → Type where
  | incr : CountOp Nat
  | get : CountOp Nat

def counter : Model.Mem CountOp Nat where
  init := 0
  step m op := match op with
    | .incr => (m + 1, m + 1)
    | .get => (m, m)

/-- Adds one to its instance's count, and finishes with the count it saw. -/
def incr : Service.Program CounterDb String Unit Unit Nat CountOp :=
  .offload (.mem .incr) .done

abbrev MemApp := Service.Setup Nat CounterDb String Unit Unit Nat Unit Empty CountOp Nat
abbrev St := Service.State Nat CounterDb Unit Nat Unit Nat

instance : BEq St := instBEqOfDecidableEq

def app (tasks instances : Nat) (faults : Service.Faults := {}) : MemApp where
  task _ := .done 0
  taskAt := some fun _ _ => incr
  db := CounterDb.empty
  todo := List.range tasks
  mem := counter
  instances
  faults

def idle (s : St) : Bool := s.todo.isEmpty && s.tasks.isEmpty && s.lost.isEmpty

def saw (s : St) : List Nat := (s.results.map (·.2)).mergeSort

def check (setup : MemApp) (props : List (Check.Property St)) :=
  Check.search (Service.model setup) props {} Service.Label.kind

def tests (_ : Unit) : List (String × Bool) :=
  let one := check (app 2 1)
    [ .always "one instance without restarts: its second task sees the first's step" fun s =>
        !idle s || saw s == [1, 2],
      .always "the memory counts the steps taken on it" fun s =>
        (app 2 1).memOf s 0 == s.results.length + (s.tasks.filter (!·.seen.isEmpty)).length ]
  let two := check (app 2 2)
    [ .always "every count is at most the tasks" fun s =>
        [0, 1].all fun k => (app 2 2).memOf s k ≤ 2,
      .sometimes "two instances each count one: they do not share memory" fun s =>
        idle s && saw s == [1, 1],
      .sometimes "two tasks on one instance count to two" fun s =>
        idle s && saw s == [1, 2] ]
  let restarted := check (app 2 1 { restarts := 1 })
    [ .sometimes "a restart forgets the memory: the next task counts from the start" fun s =>
        idle s && saw s == [1, 1] && s.faults.restarts == 0,
      .sometimes "a restart drops the tasks in flight on the instance" fun s =>
        idle s && s.results.length == 1 && s.faults.restarts == 0 ]
  let alone := check (app 3 2 { restarts := 1 })
    [ .sometimes "a restart forgets one instance's memory and keeps the other's" fun s =>
        idle s && saw s == [1, 1, 2] && s.faults.restarts == 0
          && (app 3 2).memOf s 0 + (app 3 2).memOf s 1 == 2 ]
  let both := Model.Mem.both counter counter
  let (a, m₁) := both.step both.init (.left .incr)
  let (b, m₂) := both.step m₁ (.right .incr)
  let (c, m₃) := both.step m₂ (.left .incr)
  [ ("Service.model: one instance keeps its memory between tasks", one.ok),
    ("Service.model: each of two instances keeps its own memory", two.ok),
    ("Service.model: a memory step is taken",
      (two.coverage.lookup "stepped").any (· > 0)),
    ("Service.model: a restart loses the memory of its instance", restarted.ok),
    ("Service.model: a restart loses the memory of its instance alone", alone.ok),
    ("Model.Mem.both: each side steps its own memory",
      a == 1 && b == 1 && c == 2 && m₃ == (2, 1)) ]

end LanesTests.ServiceMem
