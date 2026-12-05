/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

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

lanes_data inductive MachineId where
  | client
  | worker
  deriving DecidableEq, Repr, Hashable, Enum

inductive ClientMsg where
  | start
  | reply
  | ping
  | retry
  deriving DecidableEq, Repr, Hashable

inductive WorkerMsg where
  | req
  | heartbeat
  deriving DecidableEq, Repr, Hashable

inductive ClientPhase where
  | idle
  | waiting
  | done
  deriving DecidableEq, Repr, Hashable

inductive Mode where
  | ok
  | dropReply
  | spinTimer
  deriving DecidableEq

abbrev sysSig : Signature where
  Id := MachineId
  Msg
    | .client => ClientMsg
    | .worker => WorkerMsg
  In := Unit
  Out := Unit
  decEqMsg
    | .client => inferInstance
    | .worker => inferInstance

instance : sysSig.Inspect where
  reprMsg
    | .client => inferInstance
    | .worker => inferInstance
  hashMsg
    | .client => inferInstance
    | .worker => inferInstance

private def clientMachine (mode : Mode) : sysSig.Machine .client ClientPhase where
  init := .idle
  step st msg :=
    match mode, st, msg with
    | .ok, .idle, .start => (.waiting, [.send .worker .req, .after 100 .retry])
    | .ok, .waiting, .retry => (.waiting, [.send .worker .req, .after 100 .retry])
    | .ok, .waiting, .reply => (.done, [.cancel .retry, .emit ()])
    | .dropReply, .idle, .start => (.waiting, [.send .worker .req])
    | .dropReply, .waiting, .reply => (.done, [.emit ()])
    | .spinTimer, .idle, .start => (.waiting, [.send .worker .heartbeat, .after 100 .retry])
    | .spinTimer, .waiting, .ping => (.waiting, [.send .worker .heartbeat, .after 100 .retry])
    | .spinTimer, .waiting, .retry => (.done, [.emit ()])
    | _, _, _ => (st, [])

private def workerMachine (mode : Mode) : sysSig.Machine .worker Unit where
  init := ()
  step _ msg :=
    match mode, msg with
    | .ok, .req => ((), [.send .client .reply])
    | .dropReply, .req => ((), [])
    | .spinTimer, .heartbeat => ((), [.send .client .ping])
    | _, _ => ((), [])

abbrev reqSystem (mode : Mode) : System sysSig where
  State
    | .client => ClientPhase
    | .worker => Unit
  machine
    | .client => clientMachine mode
    | .worker => workerMachine mode
  accept _ := ⟨.client, .start⟩

instance (mode : Mode) : (reqSystem mode).Inspect where
  beqState
    | .client => inferInstance
    | .worker => inferInstance
  reprState
    | .client => inferInstance
    | .worker => inferInstance
  hashState
    | .client => inferInstance
    | .worker => inferInstance

private def unorderedEnv : EnvModel sysSig where
  link _ _ := Link.unordered

private def clientProp (mode : Mode) : LeadsTo (World (reqSystem mode) (List Unit)) :=
  LeadsTo.quiet "client reaches done"
    (fun w => w.state.state .client == .waiting)
    (fun w => w.state.state .client == .done)

set_option compiler.extract_closed false in
def systemTests (_ : Unit) : List (String × Bool) :=
  let sc : Scenario sysSig (List Unit) := { env := unorderedEnv, driver := Driver.script [()] }
  let rOk := Check.liveSystem (reqSystem .ok) sc [clientProp .ok]
    { constraint := fun w => w.state.net.length ≤ 3 }
  let rDrop := Check.liveSystem (reqSystem .dropReply) sc [clientProp .dropReply]
  let rSpin := Check.liveSystem (reqSystem .spinTimer) sc [clientProp .spinTimer]
    { constraint := fun w => w.state.net.length ≤ 2 }
  [ ("liveSystem: two-machine request/reply with unordered links passes with complete certificate",
      rOk.ok && rOk.failure.isNone && rOk.complete && rOk.states > 3),
    ("liveSystem: dropped reply reports a checked stuttering starving lasso",
      match rDrop.failure with | some (.starved "client reaches done" x) => x.loop.isEmpty | _ => false),
    ("liveSystem: timer-restarting ping/heartbeat cycle reports a checked non-empty starving lasso",
      match rSpin.failure with | some (.starved "client reaches done" x) => !x.loop.isEmpty | _ => false) ]

end LanesTests.Lasso
