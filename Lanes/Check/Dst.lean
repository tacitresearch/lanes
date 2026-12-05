/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.FuzzModel
public import Lanes.Check.System

/-!
# Lightweight deterministic simulation testing (DST)

Seeded simulation over `Check.Model` and `System` with per-event-kind weights, chaos-then-heal
phases, per-seed swarm fault profiles, and verified trace shrinking (`Check.shrinkTrace`).
Every reported or shrunk failure is proved to be a real execution of the model (`Lanes/Check/DstSound.lean`).
-/

@[expose] public section

namespace Lanes.Check

namespace Dst

/-- Relative selection weight for each event kind. Events with weight `0` are not chosen
(used in the heal phase to stop injecting faults while letting normal progress drain). -/
structure Weights where
  deliver : Nat := 10
  input : Nat := 8
  timeout : Nat := 5
  output : Nat := 8
  drop : Nat := 1
  duplicate : Nat := 1
  crash : Nat := 1
  restart : Nat := 1
  start : Nat := 6
  tick : Nat := 4
  other : Nat := 4
  deriving DecidableEq, Repr

namespace Weights

def forKind (w : Weights) : String → Nat
  | "deliver" => w.deliver
  | "input" => w.input
  | "timeout" => w.timeout
  | "output" => w.output
  | "drop" => w.drop
  | "duplicate" => w.duplicate
  | "crash" => w.crash
  | "restart" => w.restart
  | "start" => w.start
  | "tick" => w.tick
  | _ => w.other

/-- Recovery weights: all fault kinds disabled so in-flight work, timers, and restarts drain. -/
def heal : Weights where
  deliver := 12
  input := 4
  timeout := 6
  output := 10
  drop := 0
  duplicate := 0
  crash := 0
  restart := 0
  start := 10
  tick := 6
  other := 4

/-- Clean deep-run weights: no faults, heavy inputs and deliveries to reach deep workflows. -/
def clean : Weights where
  deliver := 12
  input := 12
  timeout := 4
  output := 10
  drop := 0
  duplicate := 0
  crash := 0
  restart := 0
  start := 8
  tick := 4
  other := 4

/-- Heavy message loss and duplication during chaos, modeling partitions and retries. -/
def partition : Weights where
  deliver := 4
  input := 8
  timeout := 6
  output := 6
  drop := 10
  duplicate := 6
  crash := 1
  restart := 0
  start := 6
  tick := 4
  other := 4

/-- Elevated crashes, process restarts, and recovery steps. -/
def crashStorm : Weights where
  deliver := 8
  input := 8
  timeout := 6
  output := 6
  drop := 2
  duplicate := 2
  crash := 6
  restart := 4
  start := 10
  tick := 4
  other := 4

/-- Heavy clock advancement and timeout pressure alongside concurrent inputs. -/
def clockSkew : Weights where
  deliver := 8
  input := 10
  timeout := 12
  output := 8
  drop := 2
  duplicate := 3
  crash := 1
  restart := 1
  start := 6
  tick := 12
  other := 4

end Weights

/-- A single run's phased schedule: `chaos` weights for the first `chaosSteps` steps, then
`heal` weights for the remaining steps so the system can recover and converge. -/
structure Profile where
  name : String := "default"
  chaos : Weights := {}
  heal : Weights := Weights.heal
  chaosSteps : Nat := 100
  deriving DecidableEq, Repr

/-- Configuration for `Check.dst` and `Check.dstSystem`. With `swarm := true`, each seed
samples a distinct fault regime (clean deep runs, partitions, crash storms, clock skew, and
combined jittered chaos) instead of using `profile` unchanged. -/
structure Config where
  runs : Nat := 200
  maxSteps : Nat := 200
  firstSeed : Nat := 0
  profile : Profile := {}
  swarm : Bool := true
  shrink : Bool := true
  shrinkBudget : Nat := 200
  deriving DecidableEq, Repr

/-- Deterministically derive a run's `Profile` from `cfg` and `seed`. Cycles evenly through all
six swarm regimes (`seed % 6`) so even small run counts cover clean deep runs, partitions,
crash storms, clock skew, balanced runs, and jittered combined chaos. -/
def profileFor (cfg : Config) (seed : Nat) : Profile :=
  if !cfg.swarm then cfg.profile
  else
    let mixed := (mixHash (UInt64.ofNat seed) 0x9e3779b97f4a7c15).toNat
    let gen0 := mkStdGen mixed
    let (frac, gen1) := randNat gen0 1 4
    let chaosSteps := (cfg.maxSteps * frac) / 5
    let (jDrop, gen2) := randNat gen1 1 8
    let (jDup, gen3) := randNat gen2 1 6
    let (jCrash, gen4) := randNat gen3 0 5
    let (jRestart, _) := randNat gen4 0 4
    match seed % 6 with
    | 0 => { name := "clean", chaos := Weights.clean, heal := cfg.profile.heal, chaosSteps := cfg.maxSteps }
    | 1 => { name := "partition", chaos := Weights.partition, heal := cfg.profile.heal, chaosSteps }
    | 2 => { name := "crash-storm", chaos := Weights.crashStorm, heal := cfg.profile.heal, chaosSteps }
    | 3 => { name := "clock-skew", chaos := Weights.clockSkew, heal := cfg.profile.heal, chaosSteps }
    | 4 => { name := "balanced", chaos := cfg.profile.chaos, heal := cfg.profile.heal, chaosSteps }
    | _ =>
      { name := "jittered"
        chaos :=
          { cfg.profile.chaos with
            drop := jDrop, duplicate := jDup, crash := jCrash, restart := jRestart }
        heal := cfg.profile.heal
        chaosSteps }

end Dst

/-- Select from a non-empty weighted list given `r < totalWeight`. -/
def pickFromWeighted {α : Type} : List (α × Nat) → Nat → Option α
  | [], _ => none
  | [(x, _)], _ => some x
  | (x, wt) :: rest, r => if r < wt then some x else pickFromWeighted rest (r - wt)

/-- Pick one transition from `choices` proportionally to `weight`, skipping weight-0 transitions.
Returns `none` if no choice has positive weight. -/
def pickWeighted {S L : Type} (weight : L → Nat) (gen : StdGen) (choices : List (L × S)) :
    Option (L × S) × StdGen :=
  let weighted := choices.filterMap fun c =>
    let wt := weight c.1
    if wt > 0 then some (c, wt) else none
  let total := weighted.foldl (fun acc p => acc + p.2) 0
  if total == 0 then (none, gen)
  else
    let (r, gen') := randNat gen 0 (total - 1)
    (pickFromWeighted weighted r, gen')

/-! ## Verified trace shrinking -/

/-- Replay a list of labels from `init` through `m.next`, recording the concrete states reached. -/
def replaySteps {S L : Type} [BEq L] (m : Model S L) : S → List L → Option (List (L × S))
  | _, [] => some []
  | cur, l :: rest =>
    match (m.next cur).find? fun step => step.1 == l with
    | none => none
    | some (l', next) => (replaySteps m next rest).map ((l', next) :: ·)

/-- Replay `ls` from `init` as a `Trace`. -/
def replayLabels {S L : Type} [BEq L] (m : Model S L) (init : S) (ls : List L) :
    Option (Trace S L) :=
  (replaySteps m init ls).map fun steps => { init, steps }

/-- Accept candidate labels `cand` only if they are strictly shorter, replay validly through `m`,
and still violate `p`. Every shrinking step goes through this gate. -/
def tryShrink {S L : Type} [BEq L] (m : Model S L) (p : S → Bool) (best : Trace S L)
    (cand : List L) : Trace S L :=
  if cand.length < best.steps.length then
    match replayLabels m best.init cand with
    | some t => if !p t.last then t else best
    | none => best
  else best

def removeSlice {α : Type} (xs : List α) (start len : Nat) : List α :=
  xs.take start ++ xs.drop (start + len)

/-- Sweep across `best`, deleting chunks of size `chunkSize` while budget remains. -/
def shrinkPass {S L : Type} [BEq L] (m : Model S L) (p : S → Bool) (chunkSize : Nat) :
    Nat → Nat → Trace S L → Nat × Trace S L
  | 0, _, best => (0, best)
  | budget + 1, idx, best =>
    if chunkSize == 0 || idx ≥ best.steps.length then (budget + 1, best)
    else
      let cand := removeSlice best.labels idx chunkSize
      let best' := tryShrink m p best cand
      if best'.steps.length < best.steps.length then
        shrinkPass m p chunkSize budget idx best'
      else
        shrinkPass m p chunkSize budget (idx + chunkSize) best

/-- Halve `chunkSize` down to `1`, running `shrinkPass` at each granularity. -/
def shrinkChunks {S L : Type} [BEq L] (m : Model S L) (p : S → Bool) :
    Nat → Nat → Nat → Trace S L → Nat × Trace S L
  | 0, budget, _, best => (budget, best)
  | rounds + 1, budget, chunkSize, best =>
    if budget == 0 || chunkSize == 0 || best.steps.isEmpty then (budget, best)
    else
      let (budget', best') := shrinkPass m p chunkSize budget 0 best
      let nextChunk := if chunkSize ≤ 1 then 0 else chunkSize / 2
      shrinkChunks m p rounds budget' nextChunk best'

/-- Shrink a failing trace `t` by delta-debugging chunks and single steps within `budget`
replays. Guaranteed to return a valid trace violating `p` no longer than `t`
(`Check.shrinkTrace_sound`). -/
def shrinkTrace {S L : Type} [BEq L] (m : Model S L) (p : S → Bool) (t : Trace S L)
    (budget : Nat := 200) : Trace S L :=
  let initChunk := max 1 (t.steps.length / 2)
  let rounds := t.steps.length + 2
  let (b1, t1) := shrinkChunks m p rounds budget initChunk t
  if t1.steps.length < t.steps.length && b1 > 0 then
    (shrinkChunks m p (t1.steps.length + 2) b1 (max 1 (t1.steps.length / 2)) t1).2
  else t1

/-! ## DST runner -/

/-- A property violation found by `Check.dst`, with its reproducing seed, regime name, original
step count, and (optionally shrunk) minimal trace. -/
structure DstFailure (S L : Type) where
  seed : Nat
  profile : String
  property : String
  rawSteps : Nat
  trace : Trace S L

/-- Result of `Check.dst` or `Check.dstSystem`. -/
structure DstReport (S L : Type) where
  runs : Nat
  steps : Nat
  failure : Option (DstFailure S L)
  unreached : List String

def DstReport.ok {S L : Type} (r : DstReport S L) : Bool :=
  r.failure.isNone && r.unreached.isEmpty

def DstReport.map {S S' L : Type} (f : S → S') (r : DstReport S L) : DstReport S' L :=
  { r with
    failure := r.failure.map fun fail =>
      { fail with trace := fail.trace.map f } }

def DstReport.renderModel {S L : Type} (showState : S → String) (showLabel : L → String)
    (r : DstReport S L) : String :=
  let verdict := match r.failure with
    | some f =>
      let shrunk :=
        if f.trace.steps.length < f.rawSteps then s!" (shrunk from {f.rawSteps})" else ""
      [s!"FAIL: \"{f.property}\" violated after {f.trace.steps.length} steps{shrunk} \
          (seed {f.seed}, profile {f.profile})",
       f.trace.render showState showLabel]
    | none =>
      if r.unreached.isEmpty then
        [s!"PASS (DST: {r.runs} seeded runs, not a proof)"]
      else
        [s!"FAIL: never reached: {", ".intercalate (r.unreached.map fun p => s!"\"{p}\"")}"]
  "\n".intercalate (verdict ++ [s!"runs: {r.runs}, steps: {r.steps}"])

def DstReport.renderSystem {σ : Signature} {sys : System σ} {D : Type} [σ.Inspect] [sys.Inspect]
    (r : DstReport (World sys D) (Event σ)) : String :=
  r.renderModel (fun w => w.state.render) Event.render

structure DstWalk (S L : Type) where
  steps : Nat := 0
  seen : List Bool
  failure : Option (DstFailure S L) := none

/-- Return the first `always` property violated in `s`, with its predicate. -/
def fuzzViolatedWith {S : Type} (props : List (Property S)) (s : S) : Option (String × (S → Bool)) :=
  props.findSome? fun
    | .always n p => if p s then none else some (n, p)
    | .sometimes .. => none

/-- Take up to `fuel` weighted transitions from `s`, switching from `profile.chaos` to
`profile.heal` once `taken ≥ profile.chaosSteps`. -/
def dstWalkSteps {S L : Type} [BEq L] (m : Model S L) (props : List (Property S))
    (labelKind : L → String) (cfg : Dst.Config) (profile : Dst.Profile) (seed : Nat)
    (init : S) : Nat → Nat → StdGen → S → List (L × S) → Nat → List Bool → DstWalk S L
  | 0, _, _, _, revPath, baseSteps, seen =>
    { steps := baseSteps + revPath.length, seen, failure := none }
  | fuel + 1, taken, gen, s, revPath, baseSteps, seen =>
    let weights := if taken < profile.chaosSteps then profile.chaos else profile.heal
    let (picked, gen') := pickWeighted (fun l => weights.forKind (labelKind l)) gen (m.next s)
    match picked with
    | none => { steps := baseSteps + revPath.length, seen, failure := none }
    | some (l, next) =>
      let revPath' := (l, next) :: revPath
      let seen' := fuzzReach props next seen
      match fuzzViolatedWith props next with
      | some (property, pred) =>
        let raw : Trace S L := ⟨init, revPath'.reverse⟩
        let trace := if cfg.shrink then shrinkTrace m pred raw cfg.shrinkBudget else raw
        { steps := baseSteps + revPath'.length, seen := seen'
          failure := some { seed, profile := profile.name, property,
                            rawSteps := revPath'.length, trace } }
      | none =>
        dstWalkSteps m props labelKind cfg profile seed init fuel (taken + 1) gen' next
          revPath' baseSteps seen'

def dstRunOne {S L : Type} [BEq L] (m : Model S L) (props : List (Property S))
    (labelKind : L → String) (cfg : Dst.Config) (seed : Nat) (walk : DstWalk S L) : DstWalk S L :=
  if m.init.isEmpty then walk
  else
    let profile := Dst.profileFor cfg seed
    let (i0, gen') := randNat (mkStdGen seed) 0 (m.init.length - 1)
    match m.init[i0]? with
    | none => walk
    | some init =>
      let seen := fuzzReach props init walk.seen
      match fuzzViolatedWith props init with
      | some (property, _) =>
        { walk with seen := seen
                    failure := some { seed, profile := profile.name, property,
                                      rawSteps := 0, trace := ⟨init, []⟩ } }
      | none =>
        dstWalkSteps m props labelKind cfg profile seed init cfg.maxSteps 0 gen' init []
          walk.steps seen

def dstRuns {S L : Type} [BEq L] (m : Model S L) (props : List (Property S))
    (labelKind : L → String) (cfg : Dst.Config) :
    Nat → Nat → Nat → DstWalk S L → Nat × DstWalk S L
  | 0, _, done, walk => (done, walk)
  | rem + 1, seed, done, walk =>
    let walk' := dstRunOne m props labelKind cfg seed walk
    let done' := done + 1
    if walk'.failure.isSome then (done', walk')
    else dstRuns m props labelKind cfg rem (seed + 1) done' walk'

/-- Run deterministic simulation testing on any `Check.Model`: `cfg.runs` seeded weighted runs
(with per-seed swarm fault regimes when `cfg.swarm := true`), stopping on the first `always`
violation and optionally shrinking its trace (`Check.dst_failure_valid`). -/
def dst {S L : Type} [BEq L] (m : Model S L) (props : List (Property S))
    (labelKind : L → String := fun _ => "step") (cfg : Dst.Config := {}) : DstReport S L :=
  let initWalk : DstWalk S L := { seen := props.map fun _ => false }
  let (done, walk) := dstRuns m props labelKind cfg cfg.runs cfg.firstSeed 0 initWalk
  let unreached := (props.zip walk.seen).filterMap fun (prop, seen) =>
    if seen then none else some prop.name
  { runs := done, steps := walk.steps, failure := walk.failure, unreached }

/-- Run deterministic simulation testing directly on a `System` and `Scenario` using
`Event.kind` for per-event-kind fault weighting and chaos/heal phases. Any reported failure
replays through `SysState.run` (`Check.dstSystem_failure_valid`). -/
def dstSystem {σ : Signature} [σ.Inspect] (sys : System σ) [sys.Inspect] {D : Type}
    (sc : Scenario σ D) (props : List (Property (World sys D))) (cfg : Dst.Config := {}) :
    DstReport (World sys D) (Event σ) :=
  (dst (model sys sc) (Node.props props) Event.kind cfg).map (·.world)

end Lanes.Check
