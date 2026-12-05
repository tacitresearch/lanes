/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-! Runtime and differential tests for `Check.fingerprint`, `Check.systemFingerprinted`,
`Options.tasks` (`runBatches` / `runParallel`), and `World.Equiv` property guards. -/

namespace LanesTests.Checker

open Lanes Lanes.Check

private def gridModel (side : Nat) : Model (Nat × Nat) String where
  init := [(0, 0)]
  next
    | (x, y) =>
      (if x + 1 < side then [("right", (x + 1, y))] else [])
      ++ (if y + 1 < side then [("down", (x, y + 1))] else [])

private def sameReport {S L : Type} [BEq S] [BEq L] (a b : Report S L) : Bool :=
  let sameTrace (t₁ t₂ : Trace S L) := t₁.init == t₂.init && t₁.steps == t₂.steps
  let sameFail := match a.failure, b.failure with
    | none, none => true
    | some (.violated n₁ t₁), some (.violated n₂ t₂) => n₁ == n₂ && sameTrace t₁ t₂
    | some (.deadlock t₁), some (.deadlock t₂) => sameTrace t₁ t₂
    | some (.unreached u₁), some (.unreached u₂) => u₁ == u₂
    | _, _ => false
  let sameWit := a.witnesses.length == b.witnesses.length &&
    (a.witnesses.zip b.witnesses).all fun ((n₁, t₁), (n₂, t₂)) => n₁ == n₂ && sameTrace t₁ t₂
  sameFail && sameWit && a.states == b.states && a.transitions == b.transitions
    && a.depth == b.depth && a.complete == b.complete && a.coverage == b.coverage

lanes_data inductive NodeId where
  | sender
  | receiver
  deriving DecidableEq, Repr, Hashable, Enum

inductive RecvMsg where
  | a
  | b
  deriving DecidableEq, Repr, Hashable

abbrev bagSig : Signature where
  Id := NodeId
  Msg
    | .sender => Unit
    | .receiver => RecvMsg
  In := Unit
  Out := Nat
  decEqMsg
    | .sender => inferInstance
    | .receiver => inferInstance

instance : bagSig.Inspect where
  reprMsg
    | .sender => inferInstance
    | .receiver => inferInstance
  hashMsg
    | .sender => inferInstance
    | .receiver => inferInstance

private def senderMachine (buggy : Bool) : bagSig.Machine .sender Nat where
  init := 0
  step st _ :=
    if st == 0 then
      (1, [.send .receiver .a, .send .receiver .b, .emit 1, .emit 2])
    else if buggy then (99, [])
    else (st, [])

private def receiverMachine (buggy : Bool) : bagSig.Machine .receiver Nat where
  init := 0
  step st
    | .a => (if buggy && st == 1 then 99 else st + 1, [])
    | .b => (st + 1, [])

abbrev bagSystem (buggy : Bool) : System bagSig where
  State
    | .sender => Nat
    | .receiver => Nat
  machine
    | .sender => senderMachine buggy
    | .receiver => receiverMachine buggy
  accept _ := ⟨.sender, ()⟩

instance (buggy : Bool) : (bagSystem buggy).Inspect where
  beqState
    | .sender => inferInstance
    | .receiver => inferInstance
  reprState
    | .sender => inferInstance
    | .receiver => inferInstance
  hashState
    | .sender => inferInstance
    | .receiver => inferInstance

private def bagEnv : EnvModel bagSig where
  link _ _ := Link.unordered

private def sameSystemReport {buggy : Bool}
    (a b : Report (World (bagSystem buggy) (List Unit)) (Event bagSig)) : Bool :=
  let sameFail := match a.failure, b.failure with
    | none, none => true
    | some (.violated n₁ t₁), some (.violated n₂ t₂) =>
      n₁ == n₂ && t₁.steps.length == t₂.steps.length
    | some (.deadlock t₁), some (.deadlock t₂) => t₁.steps.length == t₂.steps.length
    | some (.unreached u₁), some (.unreached u₂) => u₁ == u₂
    | _, _ => false
  sameFail && a.witnesses.length == b.witnesses.length && a.states == b.states
    && a.transitions == b.transitions && a.depth == b.depth && a.complete == b.complete
    && a.coverage == b.coverage

set_option compiler.extract_closed false in
def tests (_ : Unit) : List (String × Bool) :=
  -- 1. Fingerprint vs exact search parity across verdicts, deadlocks, witnesses and bounds.
  let small := gridModel 8
  let smallProps : List (Property (Nat × Nat)) :=
    [ .always "in bounds" fun (x, y) => x < 8 && y < 8,
      .sometimes "reaches corner" fun (x, y) => x == 7 && y == 7 ]
  let exactOk := Check.search small smallProps {} id ["right", "down"]
  let fpOk := Check.fingerprint small smallProps {} id ["right", "down"]

  let badProps : List (Property (Nat × Nat)) :=
    [ .always "sum below 10" fun (x, y) => x + y < 10 ]
  let exactFail := Check.search small badProps {} id ["right", "down"]
  let fpFail := Check.fingerprint small badProps {} id ["right", "down"]

  let deadOpts : Options (Nat × Nat) := { checkDeadlock := true }
  let exactDead := Check.search small [] deadOpts id ["right", "down"]
  let fpDead := Check.fingerprint small [] deadOpts id ["right", "down"]

  let termOpts : Options (Nat × Nat) :=
    { checkDeadlock := true, terminal := fun (x, y) => x == 7 && y == 7 }
  let exactTerm := Check.search small [] termOpts id ["right", "down"]
  let fpTerm := Check.fingerprint small [] termOpts id ["right", "down"]

  let unreachProps : List (Property (Nat × Nat)) :=
    [ .sometimes "impossible" fun (x, y) => x == 99 && y == 99 ]
  let exactUnreach := Check.search small unreachProps {} id ["right", "down"]
  let fpUnreach := Check.fingerprint small unreachProps {} id ["right", "down"]

  let depthOpts : Options (Nat × Nat) := { maxDepth := some 3 }
  let exactDepth := Check.search small [] depthOpts id ["right", "down"]
  let fpDepth := Check.fingerprint small [] depthOpts id ["right", "down"]

  let capOpts : Options (Nat × Nat) := { maxStates := 20 }
  let exactCap := Check.search small [] capOpts id ["right", "down"]
  let fpCap := Check.fingerprint small [] capOpts id ["right", "down"]

  -- 2. Parallel batching (`Options.tasks := true`) over > batchSize (4096) states.
  let big := gridModel 71 -- 71 * 71 = 5041 > Search.batchSize (4096)
  let bigProps : List (Property (Nat × Nat)) :=
    [ .always "in bounds" fun (x, y) => x < 71 && y < 71,
      .sometimes "reaches far corner" fun (x, y) => x == 70 && y == 70 ]
  let exactSeq := Check.search big bigProps { tasks := false } id ["right", "down"]
  let exactPar := Check.search big bigProps { tasks := true } id ["right", "down"]
  let fpSeq := Check.fingerprint big bigProps { tasks := false } id ["right", "down"]
  let fpPar := Check.fingerprint big bigProps { tasks := true } id ["right", "down"]

  let midBatchFailProps : List (Property (Nat × Nat)) :=
    [ .always "below diagonal 115" fun (x, y) => x + y < 115 ]
  let exactFailSeq := Check.search big midBatchFailProps { tasks := false } id ["right", "down"]
  let exactFailPar := Check.search big midBatchFailProps { tasks := true } id ["right", "down"]
  let fpFailSeq := Check.fingerprint big midBatchFailProps { tasks := false } id ["right", "down"]
  let fpFailPar := Check.fingerprint big midBatchFailProps { tasks := true } id ["right", "down"]

  -- 3. `Check.systemFingerprinted` vs `Check.system` on a real System (passing and buggy).
  let sc : Scenario bagSig (List Unit) := { env := bagEnv, driver := Driver.script [()] }
  let sysProps (buggy : Bool) : List (Property (World (bagSystem buggy) (List Unit))) :=
    [ Property.alwaysQuiet "receiver bounded" fun w => w.state.state .receiver ≤ 2,
      Property.sometimesQuiet "receiver processed both" fun w => w.state.state .receiver == 2 ]
  let sysExactOk := Check.system (bagSystem false) sc (sysProps false)
  let sysFpOk := Check.systemFingerprinted (bagSystem false) sc (sysProps false)
  let sysExactBug := Check.system (bagSystem true) sc (sysProps true)
  let sysFpBug := Check.systemFingerprinted (bagSystem true) sc (sysProps true)
  let fpBugReplays := match sysFpBug.failure with
    | some (.violated "receiver bounded" t) =>
      match (SysState.init (bagSystem true) sc.env).run sc.env t.labels with
      | some final => final.state .receiver == 99
      | none => false
    | _ => false

  -- 4. Quiet properties and `Check.withEquivChecks` (`World.flipUnordered`).
  let orderSensitive : Property (World (bagSystem false) (List Unit)) :=
    .always "first message is not b" fun w =>
      match w.state.net.head? with
      | some e => !(e == ⟨some .sender, .receiver, .b⟩)
      | none => true
  let orderInsensitive : Property (World (bagSystem false) (List Unit)) :=
    .always "at most two messages in flight" fun w => w.state.net.length ≤ 2
  let rCaught := Check.system (bagSystem false) sc (Check.withEquivChecks sc.env [orderSensitive])
  let rSafe := Check.system (bagSystem false) sc
    (Check.withEquivChecks sc.env (orderInsensitive :: sysProps false))

  [ ("fingerprint: matches exact search on passing model, marked fingerprinted (verdict bounded, exitCode 2)",
      exactOk.ok && !fpOk.ok && fpOk.passed && fpOk.fingerprinted
        && fpOk.verdict == .bounded && fpOk.verdict.exitCode == 2
        && sameReport exactOk fpOk),
    ("fingerprint: matches exact search on invariant violation with identical shortest trace",
      (exactFail.failure matches some (.violated "sum below 10" _)) && sameReport exactFail fpFail),
    ("fingerprint: matches exact search on deadlock detection and terminal states",
      (exactDead.failure matches some (.deadlock _)) && sameReport exactDead fpDead
        && exactTerm.ok && fpTerm.passed && fpTerm.fingerprinted && sameReport exactTerm fpTerm),
    ("fingerprint: matches exact search on unreached witness and depth/state bounds",
      (exactUnreach.failure matches some (.unreached ["impossible"]))
        && sameReport exactUnreach fpUnreach
        && !exactDepth.complete && sameReport exactDepth fpDepth
        && !exactCap.complete && exactCap.states == 20 && sameReport exactCap fpCap),
    ("tasks: Check.search with tasks := true matches sequential on > batchSize (5041) states",
      exactSeq.ok && exactSeq.states == 5041 && exactPar.ok && sameReport exactSeq exactPar),
    ("tasks: Check.fingerprint with tasks := true matches sequential on > batchSize (5041) states",
      fpSeq.passed && fpSeq.states == 5041 && fpPar.passed && sameReport fpSeq fpPar),
    ("tasks: mid-batch violation matches sequential trace for both Check.search and Check.fingerprint",
      (exactFailSeq.failure matches some (.violated "below diagonal 115" _))
        && sameReport exactFailSeq exactFailPar
        && sameReport exactFailSeq fpFailSeq
        && sameReport fpFailSeq fpFailPar),
    ("systemFingerprinted: matches Check.system on passing and buggy systems, and violation replays",
      sysExactOk.ok && sysFpOk.passed && sysFpOk.fingerprinted && sameSystemReport sysExactOk sysFpOk
        && (sysExactBug.failure matches some (.violated "receiver bounded" _))
        && sameSystemReport sysExactBug sysFpBug && fpBugReplays),
    ("withEquivChecks: catches a property that inspects list order on an unordered link",
      match rCaught.failure with
      | some (.violated name _) => name == "first message is not b (respects World.Equiv)"
      | _ => false),
    ("withEquivChecks: passes quiet properties and order-insensitive net properties",
      rSafe.ok && rSafe.failure.isNone) ]

end LanesTests.Checker
