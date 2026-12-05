/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Core.FairScheduler
public import Lanes.Core.Scheduler
public import Lanes.Check.Search
public import Lanes.Check.Fingerprint
public import Lanes.Check.Lasso
public import Lanes.Check.Dst

/-!
# Model checking state-machine systems

`Check.system` explores every interleaving of a small instance of a system: every order of
deliveries and timeouts, every input the driver may send, and every loss, duplication, crash and
restart the environment model allows. It runs the machines' own `step` functions through `SysState.step`,
so what is checked is the code that runs.

A counterexample is a list of events. It replays through `SysState.run` and in the deterministic
scheduler.

`Lanes.Check.SystemSound` proves what a complete PASS means.
-/

@[expose] public section

namespace Lanes

variable {σ : Signature} {sys : System σ} {D : Type}

/-- `w` with no messages in flight and no pending outputs. -/
def World.quiet (w : World sys D) : World sys D :=
  { w with state := { w.state with net := [], outbox := [] } }

/-- `w` with unordered-link messages and pending outputs reversed, preserving FIFO order on ordered
links: always `World.Equiv env` to `w` (`World.equiv_flipUnordered`). -/
def World.flipUnordered (env : EnvModel σ) (w : World sys D) : World sys D :=
  let ordered := w.state.net.filter fun e => (env.link e.src e.dst).ordered
  let unordered := w.state.net.filter fun e => !(env.link e.src e.dst).ordered
  { w with state := { w.state with net := ordered ++ unordered.reverse,
                                   outbox := w.state.outbox.reverse } }

end Lanes

namespace Lanes.Check

variable {σ : Signature}

/--
A world tagged with the environment model its equality is taken under.

`slots` is the part of the world held in functions, as a list: the machines' states, whether they
are up and their timers. Hashing and comparing walk it instead of looking each machine up in
three functions on either side. `Node.of` computes it once and reads the world's functions
from it, so a stored world is compact.
-/
structure Node (sys : System σ) (env : EnvModel σ) (D : Type) [Enum σ.Id] where
  world : World sys D
  slots : List (Slot sys)
  slots_eq : slots = (Enum.all (α := σ.Id)).map (Slot.of world.state)

variable {sys : System σ} {D : Type}

def Node.of [Enum σ.Id] {env : EnvModel σ} (world : World sys D) : Node sys env D :=
  let slots := Slots.of world.state
  { world := { world with state := world.state.compactWith slots }
    slots := slots.list
    slots_eq := by
      change (Slots.of world.state).list = List.map
        (Slot.of (world.state.compactWith (Slots.of world.state))) Enum.all
      rw [SysState.compactWith_of]
      rfl }

/-- The driver is compared last: a monitor's comparison costs the most, and worlds whose hashes
agree often differ only in the order of the messages in flight. -/
instance [σ.Inspect] [sys.Inspect] [BEq D] {env : EnvModel σ} : BEq (Node sys env D) where
  beq a b := a.world.crashes == b.world.crashes && a.world.restarts == b.world.restarts
    && a.world.state.clock == b.world.state.clock && Slot.allSame a.slots b.slots
    && SysState.netEquiv env a.world.state.net b.world.state.net
    && a.world.state.outbox.isPerm b.world.state.outbox
    && a.world.driver == b.world.driver

/-- The messages in flight, each with the number of messages before it on its link if `env`
orders the link, and `0` if it does not: what `World.Equiv` keeps of the traffic. `before` holds
the messages already passed. -/
def Node.tagged (env : EnvModel σ) :
    List (Envelope σ) → List (Envelope σ) → List (Envelope σ × Nat)
  | _, [] => []
  | before, e :: rest =>
    (e, if (env.link e.src e.dst).ordered then before.countP e.sameLink else 0)
      :: tagged env (e :: before) rest

/-- A hash of the messages in flight and the pending outputs that does not depend on the order
`env` cannot observe, and does on the order it can: states that differ only in the order of
the messages on an ordered link do not collide, as they do under `SysState.trafficHash`. -/
def Node.trafficHash [σ.Inspect] (env : EnvModel σ) (c : SysState sys) : UInt64 :=
  let net := (Node.tagged env [] c.net).foldl (init := 0) fun h p =>
    h + mixHash 11 (mixHash (Hashable.hash p.1) (Hashable.hash p.2))
  let outbox := c.outbox.foldl (init := 0) fun h o => h + mixHash 13 (Hashable.hash o)
  mixHash net outbox

instance [σ.Inspect] [sys.Inspect] [Hashable D] {env : EnvModel σ} :
    Hashable (Node sys env D) where
  hash a := mixHash
    (mixHash (a.slots.foldl Slot.hash 7) (Node.trafficHash env a.world.state))
    (mixHash (hash a.world.state.clock)
      (mixHash (hash a.world.driver) (mixHash (hash a.world.crashes) (hash a.world.restarts))))

/-- The transition system that `system` searches. -/
def model [Enum σ.Id] (sys : System σ) {D : Type} (sc : Scenario σ D) :
    Model (Node sys sc.env D) (Event σ) where
  init := [.of (World.init sys sc)]
  next n := (n.world.next sc).map fun (ev, w) => (ev, .of w)

/--
Properties are stated over the `World`: the system state and the driver's state. The result
covers exactly the instance given: this driver, these crash and restart budgets, these bounds.
-/
def system [σ.Inspect] (sys : System σ) [sys.Inspect] {D : Type} [BEq D] [Hashable D]
    (sc : Scenario σ D) (props : List (Property (World sys D)))
    (opts : Options (World sys D) := {}) : Report (World sys D) (Event σ) :=
  let props' : List (Property (Node sys sc.env D)) := props.map fun
    | .always name p => .always name fun n => p n.world
    | .sometimes name p => .sometimes name fun n => p n.world
  let opts' : Options (Node sys sc.env D) :=
    { constraint := fun n => opts.constraint n.world
      maxDepth := opts.maxDepth
      maxStates := opts.maxStates
      checkDeadlock := opts.checkDeadlock
      terminal := fun n => opts.terminal n.world }
  (search (model sys sc) props' opts' Event.kind Event.kinds).map (·.world)

/-- The properties of `system`, stated over its nodes. -/
def Node.props {env : EnvModel σ} [Enum σ.Id] (props : List (Property (World sys D))) :
    List (Property (Node sys env D)) :=
  props.map fun
    | .always name p => .always name fun n => p n.world
    | .sometimes name p => .sometimes name fun n => p n.world

/-- The options of `system`, stated over its nodes. -/
def Node.options {env : EnvModel σ} [Enum σ.Id] (opts : Options (World sys D)) :
    Options (Node sys env D) :=
  { constraint := fun n => opts.constraint n.world
    maxDepth := opts.maxDepth
    maxStates := opts.maxStates
    checkDeadlock := opts.checkDeadlock
    terminal := fun n => opts.terminal n.world }

/-- `system` with `Check.fingerprint`: each world seen is kept as its hash only, so far more fit
in memory, but a pass is not exhaustive, and the report says it was fingerprinted. A trace it
reports replays (`Check.systemFingerprinted_violated`). -/
def systemFingerprinted [σ.Inspect] (sys : System σ) [sys.Inspect] {D : Type} [Hashable D]
    (sc : Scenario σ D) (props : List (Property (World sys D)))
    (opts : Options (World sys D) := {}) : Report (World sys D) (Event σ) :=
  (fingerprint (model sys sc) (Node.props props) (Node.options opts) Event.kind
    Event.kinds).map (·.world)

/-- The report as the checker prints it: the verdict, which says whether a pass is complete or
bounded (`Report.verdict`), the trace to a failure and the state it reaches, the witnesses, the
counts, and how often each kind of transition was taken. -/
def Report.render {S L : Type} (showState : S → String) (showLabel : L → String)
    (r : Report S L) : String :=
  let verdict := match r.failure with
    | none =>
      if r.fingerprinted then
        [if r.complete then "PASS (bounded, fingerprinted): every state explored up to a hash \
            collision, so states whose hash collides with one seen were not"
         else "PASS (bounded, fingerprinted): the search hit a bound, and states whose hash \
            collides with one seen were not explored"]
      else if r.complete then ["PASS (complete): every reachable state explored"]
      else ["PASS (bounded): the search hit a bound, so only part of the state space is covered"]
    | some (.violated p t) =>
      [s!"FAIL: \"{p}\" is violated after {t.steps.length} steps",
       t.render showState showLabel]
    | some (.deadlock t) =>
      [s!"FAIL: deadlock after {t.steps.length} steps", t.render showState showLabel]
    | some (.unreached ps) =>
      [s!"FAIL: never reached: {", ".intercalate (ps.map fun p => s!"\"{p}\"")}",
       "  A `sometimes` property with no witness means the check is vacuous or the instance is "
         ++ "too small."]
  let witnesses := r.witnesses.map fun (n, t) => s!"reached \"{n}\" in {t.steps.length} steps"
  let coverage := r.coverage.map fun (name, count) =>
    if count == 0 then s!"{name} 0 (never fired)" else s!"{name} {count}"
  "\n".intercalate (verdict ++ witnesses ++
    [s!"states: {r.states}, transitions: {r.transitions}, depth: {r.depth}",
     s!"coverage: {", ".intercalate coverage}"])

/-- `render` for a report of `Check.system`, which prints states and events through
`Inspect`. -/
def Report.renderSystem [σ.Inspect] [sys.Inspect]
    (r : Report (World sys D) (Event σ)) : String :=
  r.render (fun w => w.state.render) Event.render

/-- An `always` property evaluated on `w.quiet`, so it ignores message order in `net` and `outbox`
and satisfies the `World.Equiv` invariance premise of `Check.system_sound` by construction. -/
def Property.alwaysQuiet (name : String) (p : World sys D → Bool) : Property (World sys D) :=
  .always name fun w => p w.quiet

/-- A `sometimes` property evaluated on `w.quiet`, ignoring message order in `net` and `outbox`. -/
def Property.sometimesQuiet (name : String) (p : World sys D → Bool) : Property (World sys D) :=
  .sometimes name fun w => p w.quiet

/-- A `LeadsTo` property evaluated on `w.quiet`, so both `p` and `q` ignore message order in `net`
and `outbox` and satisfy `Check.liveSystem_sound` by construction. -/
def LeadsTo.quiet (name : String) (p q : World sys D → Bool) : LeadsTo (World sys D) :=
  { name, p := fun w => p w.quiet, q := fun w => q w.quiet }

/-- Checks that `prop` returns the same value on `w` and `w.flipUnordered env`, catching
properties that accidentally depend on list order in unordered links or `outbox`. -/
def Property.equivCheck (env : EnvModel σ) (prop : Property (World sys D)) :
    Property (World sys D) :=
  .always s!"{prop.name} (respects World.Equiv)" fun w =>
    prop.holds w == prop.holds (w.flipUnordered env)

/-- Appends an `equivCheck` for each property in `props`. -/
def withEquivChecks (env : EnvModel σ) (props : List (Property (World sys D))) :
    List (Property (World sys D)) :=
  props ++ props.map (Property.equivCheck env)

/-- The leads-to properties of `liveSystem`, stated over its nodes. -/
def Node.leadsTo {env : EnvModel σ} [Enum σ.Id] (props : List (LeadsTo (World sys D))) :
    List (LeadsTo (Node sys env D)) :=
  props.map fun prop =>
    { name := prop.name, p := fun n => prop.p n.world, q := fun n => prop.q n.world }

/-- Weak fairness of a `System` under `env`: the obligations are the system's owed events
(`SysState.owed`), and a step restarts any timer it arms (`SysState.arms`), matching
`FairScheduler` and `System.Run.Fair`. -/
def systemFairness [Enum σ.Id] (env : EnvModel σ) :
    Fairness (Node sys env D) (Event σ) (Event σ) where
  due n := ((n.world.state.maybeOwed Enum.all).filter (n.world.state.owed env)).eraseDups
  takes ev o := ev == o
  restarts n ev o := (n.world.state.arms ev).contains o

/-- Search a `System` instance for weakly-fair liveness counterexamples (lassos) using
`Check.live` and `systemFairness`. A complete PASS rules out any constrained fair run violating
the checked `LeadsTo` properties (`Check.liveSystem_sound_of_respects`). -/
def liveSystem [σ.Inspect] (sys : System σ) [sys.Inspect] {D : Type} [BEq D] [Hashable D]
    (sc : Scenario σ D) (props : List (LeadsTo (World sys D)))
    (opts : Options (World sys D) := {}) : LiveReport (World sys D) (Event σ) :=
  (live (model sys sc) (systemFairness sc.env) (Node.leadsTo props) (Node.options opts)).map
    (·.world)

/-- `render` for a report of `Check.liveSystem`, which prints states and events through
`Inspect`. -/
def LiveReport.renderSystem [σ.Inspect] [sys.Inspect]
    (r : LiveReport (World sys D) (Event σ)) : String :=
  r.render (fun w => w.state.render) Event.render

def DstReport.renderSystem [σ.Inspect] [sys.Inspect]
    (r : DstReport (World sys D) (Event σ)) : String :=
  r.renderModel (fun w => w.state.render) Event.render

/-- Run deterministic simulation testing on a `System` and `Scenario` via semantic `Dst.Role`s
mapped from `Event.kind`. Any reported failure replays through `SysState.run`
(`Check.dstSystem_failure_valid`). -/
def dstSystem [σ.Inspect] (sys : System σ) [sys.Inspect] {D : Type}
    (sc : Scenario σ D) (props : List (Property (World sys D))) (cfg : Dst.Config := {}) :
    DstReport (World sys D) (Event σ) :=
  (dstWithRole (model sys sc) (Node.props props) (Dst.roleOfKind ∘ Event.kind) cfg).map (·.world)

end Lanes.Check
