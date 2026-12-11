/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check

/-! Unit checks for `Check.live` and its PASS/FAIL certificates (`Lanes/Check/Lasso.lean`). -/

namespace LanesTests.Lasso

open Lanes Lanes.Check

/-- State with an ignored tag to exercise `EquivBEq` (non-lawful `==`) in `Check.live`. -/
private structure Tagged where
  phase : Nat
  tag : Nat

private instance : BEq Tagged where
  beq a b := a.phase == b.phase

private instance : Hashable Tagged where
  hash a := hash a.phase

def tests : List (String × Bool) :=
  -- 1. Multi-SCC model with cycles where weak fairness forces progress: 0 -> 1 <-> 2 -> 3.
  let mPass : Machine Nat String :=
    { init := [0]
      next := fun
        | 0 => [("start", 1)]
        | 1 => [("spin", 2), ("finish", 3)]
        | 2 => [("back", 1)]
        | _ => [] }
  let fPass : Fairness Nat String String :=
    { due := fun
        | 1 | 2 => ["finish"]
        | _ => []
      takes := fun l o => l == o }
  let pPass : LivenessProp Nat := { name := "reaches done", p := (· == 1), q := (· == 3) }
  let rPass := Check.live mPass fPass [pPass]

  -- 2. Same graph, but `back` restarts `finish`, so 1 <-> 2 is a fair starving cycle.
  let fRestart : Fairness Nat String String :=
    { due := fPass.due
      takes := fPass.takes
      restarts := fun _ l o => l == "back" && o == "finish" }
  let rRestart := Check.live mPass fRestart [pPass]

  -- 3. Stuttering starvation: waiting state with no due obligations and no outgoing edges.
  let mStutter : Machine Nat String :=
    { init := [0]
      next := fun
        | 0 => [("start", 1)]
        | _ => [] }
  let rStutter := Check.live mStutter Fairness.none [pPass]

  -- 4. Multi-SCC pass across two distinct SCCs (1 <-> 2 -> 3 <-> 4 -> 5).
  let mTwoScc : Machine Nat String :=
    { init := [0]
      next := fun
        | 0 => [("go", 1)]
        | 1 => [("a", 2), ("step1", 3)]
        | 2 => [("b", 1)]
        | 3 => [("c", 4), ("step2", 5)]
        | 4 => [("d", 3)]
        | _ => [] }
  let fTwoScc : Fairness Nat String String :=
    { due := fun
        | 1 | 2 => ["step1"]
        | 3 | 4 => ["step2"]
        | _ => []
      takes := fun l o => l == o }
  let pTwoScc : LivenessProp Nat := { name := "two sccs", p := (· == 1), q := (· == 5) }
  let rTwoScc := Check.live mTwoScc fTwoScc [pTwoScc]

  -- 5. Non-lawful `EquivBEq` states collapsing ignored `tag` fields.
  let mEquiv : Machine Tagged String :=
    { init := [{ phase := 0, tag := 0 }]
      next := fun s => match s.phase with
        | 0 => [("go", { phase := 1, tag := 1 })]
        | 1 => [("spin", { phase := 1, tag := s.tag + 1 }), ("done", { phase := 2, tag := 0 })]
        | _ => [] }
  let fEquiv : Fairness Tagged String String :=
    { due := fun s => if s.phase == 1 then ["done"] else []
      takes := fun l o => l == o }
  let pEquiv : LivenessProp Tagged := { name := "equiv done", p := (·.phase == 1), q := (·.phase == 2) }
  let rEquiv := Check.live mEquiv fEquiv [pEquiv]

  [ ("lasso: cyclic model with weak fairness passes with complete certificate",
      rPass.ok && rPass.failure.isNone && rPass.complete),
    ("lasso: obligation restarted in cycle reports a checked starving lasso",
      match rRestart.failure with | some (.starved "reaches done" x) => !x.loop.isEmpty | _ => false),
    ("lasso: waiting state with nothing due reports a stuttering starving lasso",
      match rStutter.failure with | some (.starved "reaches done" x) => x.loop.isEmpty | _ => false),
    ("lasso: multi-SCC chain passes with complete certificate",
      rTwoScc.ok && rTwoScc.failure.isNone && rTwoScc.complete),
    ("lasso: non-lawful EquivBEq model collapses tags and passes with complete certificate",
      rEquiv.ok && rEquiv.states == 3) ]

private inductive ClientIn where
  | start
  | reply
  | ping
  | retry
  deriving DecidableEq, Repr, Hashable

private inductive ClientPhase where
  | idle
  | waiting
  | done
  deriving DecidableEq, Repr, Hashable

private inductive Mode where
  | ok
  | dropReply
  | spinTimer
  deriving DecidableEq

private def clientModel (mode : Mode) : Machine ClientPhase ClientIn where
  init := [.idle]
  next
    | .idle => [(.start, .waiting)]
    | .waiting =>
      match mode with
      | .ok => [(.retry, .waiting), (.reply, .done)]
      | .dropReply => []
      | .spinTimer => [(.ping, .waiting), (.retry, .done)]
    | .done => []

private def clientFairness (mode : Mode) : Fairness ClientPhase ClientIn ClientIn where
  due
    | .waiting =>
      match mode with
      | .ok => [.reply]
      | .spinTimer => [.retry]
      | .dropReply => []
    | _ => []
  takes ev o := ev == o
  restarts _ ev o := mode == .spinTimer && ev == .ping && o == .retry

private def clientProp : LivenessProp ClientPhase where
  name := "client reaches done"
  p st := st == .waiting
  q st := st == .done

set_option compiler.extract_closed false in
def systemTests (_ : Unit) : List (String × Bool) :=
  let rOk := Check.live (clientModel .ok) (clientFairness .ok) [clientProp]
  let rDrop := Check.live (clientModel .dropReply) (clientFairness .dropReply) [clientProp]
  let rSpin := Check.live (clientModel .spinTimer) (clientFairness .spinTimer) [clientProp]
  [ ("live: request/reply model with weak fairness passes with complete certificate",
      rOk.ok && rOk.failure.isNone && rOk.complete && rOk.states == 3),
    ("live: dropped reply model reports a checked stuttering starving lasso",
      match rDrop.failure with | some (.starved "client reaches done" x) => x.loop.isEmpty | _ => false),
    ("live: timer-restarting ping cycle model reports a checked non-empty starving lasso",
      match rSpin.failure with | some (.starved "client reaches done" x) => !x.loop.isEmpty | _ => false) ]

end LanesTests.Lasso
