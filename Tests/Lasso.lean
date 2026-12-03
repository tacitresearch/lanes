/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-! Unit checks for `Check.live` and its PASS/FAIL certificates (`Lanes/Check/Lasso.lean`). -/

namespace Tests.Lasso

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
  let mPass : Model Nat String :=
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
  let pPass : LeadsTo Nat := { name := "reaches done", p := (· == 1), q := (· == 3) }
  let rPass := Check.live mPass fPass [pPass]

  -- 2. Same graph, but `back` restarts `finish`, so 1 <-> 2 is a fair starving cycle.
  let fRestart : Fairness Nat String String :=
    { due := fPass.due
      takes := fPass.takes
      restarts := fun _ l o => l == "back" && o == "finish" }
  let rRestart := Check.live mPass fRestart [pPass]

  -- 3. Stuttering starvation: waiting state with no due obligations and no outgoing edges.
  let mStutter : Model Nat String :=
    { init := [0]
      next := fun
        | 0 => [("start", 1)]
        | _ => [] }
  let rStutter := Check.live mStutter Fairness.none [pPass]

  -- 4. Multi-SCC pass across two distinct SCCs (1 <-> 2 -> 3 <-> 4 -> 5).
  let mTwoScc : Model Nat String :=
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
  let pTwoScc : LeadsTo Nat := { name := "two sccs", p := (· == 1), q := (· == 5) }
  let rTwoScc := Check.live mTwoScc fTwoScc [pTwoScc]

  -- 5. Non-lawful `EquivBEq` states collapsing ignored `tag` fields.
  let mEquiv : Model Tagged String :=
    { init := [{ phase := 0, tag := 0 }]
      next := fun s => match s.phase with
        | 0 => [("go", { phase := 1, tag := 1 })]
        | 1 => [("spin", { phase := 1, tag := s.tag + 1 }), ("done", { phase := 2, tag := 0 })]
        | _ => [] }
  let fEquiv : Fairness Tagged String String :=
    { due := fun s => if s.phase == 1 then ["done"] else []
      takes := fun l o => l == o }
  let pEquiv : LeadsTo Tagged := { name := "equiv done", p := (·.phase == 1), q := (·.phase == 2) }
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

end Tests.Lasso
