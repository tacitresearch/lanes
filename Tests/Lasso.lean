/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Tests.Fixtures.Bank
import Tests.Fixtures.Watchdog

/-! The lasso search (`Check.systemLive`) on a planted starvation, its fix, a system with only unfair cycles, the watchdog and the bank. -/

namespace Tests.Lasso

open Lanes

/-- The stem, then the loop twice, through `SysState.run`. -/
def replay {σ : Signature} {sys : System σ} {D : Type} (env : EnvModel σ)
    (x : Check.Lasso (World sys D) (Event σ)) : Option (SysState sys) :=
  (SysState.init sys env).run env (x.stem.labels ++ (x.loop ++ x.loop).map (·.1))

namespace Serve

lanes_data inductive Who where
  | server
  | a
  | b
  deriving DecidableEq, Repr, Hashable, Enum

inductive Msg where
  | request (client : Who)
  | serve
  | reply
  deriving DecidableEq, Repr, Hashable

abbrev sig : Signature where
  Id := Who
  Msg _ := Msg
  In := Unit
  Out := Unit

instance : sig.Inspect := {}

structure St where
  waiting : List Who := []
  asked : Bool := false
  answered : Bool := false
  deriving DecidableEq, Repr, Hashable

inductive Policy where
  /-- Serve `a` whenever it waits: the planted bug. -/
  | favourite
  | inTurn
  /-- Answer each request as it arrives. -/
  | atOnce

def pick : Policy → List Who → Option Who
  | .favourite, waiting => if waiting.contains .a then some .a else waiting.head?
  | _, waiting => waiting.head?

def serverStep (policy : Policy) (s : St) : Msg → St × List (Effect sig .server)
  | .request c =>
    match policy with
    | .atOnce => (s, [.send c .reply])
    | _ =>
      if s.waiting.contains c then (s, [])
      else ({ s with waiting := s.waiting ++ [c] }, if s.waiting.isEmpty then [.after 1 .serve] else [])
  | .serve =>
    match pick policy s.waiting with
    | none => (s, [])
    | some c =>
      let waiting := s.waiting.erase c
      ({ s with waiting }, .send c .reply :: if waiting.isEmpty then [] else [.after 1 .serve])
  | .reply => (s, [])

/-- `a` asks again as soon as it is answered; `b` asks once. -/
def clientStep (me : Who) (s : St) : Msg → St × List (Effect sig me)
  | .reply => ({ s with answered := true }, if me == .a then [.send .server (.request me)] else [])
  | _ => (s, [])

abbrev system (policy : Policy) : System sig where
  State _ := St
  actor
    | .server => { init := {}, step := serverStep policy }
    | me =>
      { init := {}, step := clientStep me,
        recover := fun s => ({ s with asked := true }, [.send .server (.request me)]) }
  accept _ := ⟨.server, .reply⟩
  boot := [.server, .a, .b]

instance (policy : Policy) : (system policy).Inspect := by instance_by_cases

abbrev W (policy : Policy) := World (system policy) Unit

def answersB (policy : Policy) : Check.LeadsTo (W policy) :=
  { name := "b's request is answered", p := fun w => (w.state.state .b).asked
    q := fun w => (w.state.state .b).answered }

def crashing : EnvModel sig := { mayCrash := fun _ => true }

def check (policy : Policy) (fair : Bool := true) (env : EnvModel sig := {}) (maxCrashes := 0)
    (opts : Check.Options (W policy) := {}) :=
  Check.systemLive (system policy) { driver := Driver.silent, env, maxCrashes } [answersB policy]
    opts (fair := fair)

def replays {policy : Policy} (env : EnvModel sig) (x : Check.Lasso (W policy) (Event sig)) : Bool :=
  match Tests.Lasso.replay env x with
  | some c => (c.state .b).asked && !(c.state .b).answered
  | none => false

def starved {S L : Type} : Option (Check.LiveFailure S L) → Option (Check.Lasso S L)
  | some (.starved _ x) => some x
  | _ => none

end Serve

/-! ## The watchdog -/

namespace Dog

open Tests.Fixtures.Watchdog

instance : sig.Inspect := by instance_by_cases
instance : (system {}).Inspect := by instance_by_cases

abbrev D := Bool × Bool

def driver (rest : Bool) : Driver sig D where
  init := (rest, false)
  inputs | (true, barked) => [((), (false, barked))] | (false, _) => []
  observe d _ := (d.1, true)

abbrev W := World (system {}) D

/-- At most two messages in flight and one bark waiting: the keeper may tick again and again
before a ping lands, and the dog bark again and again before a bark is handed over. -/
def opts : Check.Options W :=
  { constraint := fun w => w.state.net.length ≤ 2 && w.state.outbox.length ≤ 1 }

def barks : Check.LeadsTo W :=
  { name := "the dog barks", p := fun _ => true, q := fun w => w.driver.2 }

def barksAfterRest : Check.LeadsTo W :=
  { name := "once the keeper is told to rest, the dog barks", p := fun w => !w.driver.1
    q := fun w => w.driver.2 }

def pinging (_ : Unit) := Check.systemLive (system {}) { driver := driver false } [barks] opts
def resting (_ : Unit) := Check.systemLive (system {}) { driver := driver true } [barksAfterRest] opts

/-- The keeper is offered `rest` until it takes it: a run that never takes it is fair only when
the input is not owed. -/
def offered (owed : Bool) := Check.systemLive (system {}) { driver := driver true } [barks] opts
  (owed := fun _ => owed)

/-- `rest` offered at every state, as a repeating clock tick is: an unreachable goal still has a
fair lasso, whose loop must take `.input ()`. -/
def repeatDriver : Driver sig D where
  init := (true, false)
  inputs d := [((), d)]
  observe d _ := (d.1, true)

def repeating (_ : Unit) :=
  Check.systemLive (system {}) { driver := repeatDriver }
    [{ name := "never", p := fun _ => true, q := fun _ => false }] opts (owed := fun _ => true)

def takesRepeatingInput (x : Check.Lasso W (Event sig)) : Bool :=
  x.loop.any (·.1 == .input ()) && (replay {} x).isSome

def neverRests (x : Check.Lasso W (Event sig)) : Bool :=
  !x.stem.steps.any (·.1 == .input ()) && !x.loop.any (·.1 == .input ()) && (replay {} x).isSome

def pingsForever (x : Check.Lasso W (Event sig)) : Bool :=
  x.loop.any (·.1 == .deliver ping) && !x.loop.any (·.1 == bark)
    && x.loop.any (fun (l, _) => l == .timeout .keeper .tick) && (replay {} x).isSome

end Dog

/-! ## The bank -/

namespace Bank

open Tests.Fixtures.Bank

instance : (sig (Fin 2)).Inspect := {}
instance : (bank (Fin 2) 2).Inspect := {}

abbrev W := World (bank (Fin 2) 2) (List (Request (Fin 2)))

def inFlight (w : W) : Bool :=
  w.state.net.any fun e => e.msg matches .credit _

def lands : Check.LeadsTo W :=
  { name := "a credit in flight lands", p := inFlight, q := (!inFlight ·) }

def smallTransfers : Nat := 3
def largeTransfers : Nat := 5

def transfers (count : Nat) : List (Request (Fin 2)) :=
  ([.transfer ⟨1, 0, 1, 1⟩, .transfer ⟨2, 1, 0, 3⟩, .transfer ⟨3, 0, 1, 2⟩, .transfer ⟨4, 1, 0, 1⟩,
    .transfer ⟨5, 0, 1, 1⟩]).take count

def reliable (count : Nat := smallTransfers) :=
  Check.systemLive (bank (Fin 2) 2) { driver := Driver.anyOrder (transfers count) } [lands]

end Bank

set_option compiler.extract_closed false in
open Serve in
def tests (_ : Unit) : List (String × Bool) :=
  let pinging := Dog.pinging ()
  let resting := Dog.resting ()
  let unowed := Dog.offered false
  let owed := Dog.offered true
  let repeating := Dog.repeating ()
  let bank := Bank.reliable
  let favourite := check .favourite
  let inTurn := check .inTurn
  let atOnce := check .atOnce
  let unfair := check .atOnce (fair := false)
  let crashed := check .inTurn (env := crashing) (maxCrashes := 1)
  let shallow := check .inTurn (opts := { maxDepth := some 2 })
  [ (s!"lasso: with no faults, a server that serves its favourite first starves the other client "
        ++ s!"in a fair run ({favourite.states} states)",
      match starved favourite.failure with
      | some x => replays {} x && !x.loop.isEmpty
      | none => false),
    (s!"lasso: with no faults, served in turn, every request is answered in every fair run "
        ++ s!"({inTurn.states} states)",
      inTurn.ok),
    (s!"lasso: with no faults, a server that answers at once has only unfair runs that never "
        ++ s!"answer, and none is reported ({atOnce.states} states)",
      atOnce.ok),
    ("lasso: without fairness the same server has a run that never answers b",
      match starved unfair.failure with
      | some x => replays {} x
      | none => false),
    (s!"lasso: served in turn, a crash loses b's request in a fair run ({crashed.states} states)",
      match starved crashed.failure with
      | some x => replays crashing x && x.stem.labels.any (· matches .crash _)
      | none => false),
    ("lasso: a search cut short by its depth bound is bounded, not complete",
      shallow.verdict == .bounded),
    (s!"lasso: with no faults, the watchdog never barks while its keeper pings, a fair run since "
        ++ s!"each ping arms its timer again ({pinging.states} states)",
      (starved pinging.failure).any Dog.pingsForever),
    (s!"lasso: with no faults, once the keeper rests, the dog barks in every fair run "
        ++ s!"({resting.states} states)",
      resting.ok),
    (s!"lasso: with no faults, a keeper offered rest that never takes it pings forever in a fair "
        ++ s!"run when the input is not owed ({unowed.states} states)",
      (starved unowed.failure).any Dog.neverRests),
    (s!"lasso: with the input owed, as a clock's tick is, the dog offered rest barks in every fair "
        ++ s!"run ({owed.states} states)",
      owed.ok),
    (s!"lasso: a repeating owed input offered at every state is taken inside a fair lasso's loop "
        ++ s!"({repeating.states} states)",
      (starved repeating.failure).any Dog.takesRepeatingInput),
    (s!"lasso: in the bank with no faults every credit in flight lands "
        ++ s!"({bank.states} states)",
      bank.ok) ]

end Tests.Lasso
