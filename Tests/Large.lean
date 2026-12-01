/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Bounds
import Tests.Cores
import Tests.Election
import Tests.Hub
import Tests.LiveWatch
import Tests.LiveServe
import Tests.Sequenced
import Tests.JobContract
import Tests.Lasso

/-! The large versions of the model checks, and the measurements at the bounds (rules 5.11 and
5.13): `lake exe lanesCheck --large`, run by `.github/workflows/large.yml`. -/

namespace Tests.Large

def timed {α : Type} (name : String) (run : Unit → α) : IO α := do
  let t0 ← IO.monoMsNow
  let result ← IO.lazyPure run
  IO.eprintln s!"large: {name}: {(← IO.monoMsNow) - t0} ms"
  return result

/-- `LANES_LARGE_SEED`, where the random runs start: a night that starts elsewhere runs others. -/
def seed : IO Nat := do
  match ← IO.getEnv "LANES_LARGE_SEED" with
  | none => return 0
  | some text => match text.toNat? with
    | some n => return n
    | none => throw (.userError s!"LANES_LARGE_SEED is not a number: {text}")

def tests : IO (List (String × Bool)) := do
  let seed ← seed
  let crashes ← (← IO.mkRef 2).get
  let inputs ← (← IO.mkRef 4).get
  let runs ← (← IO.mkRef 3000).get
  let bounds ← Tests.Bounds.tests
  let fuzz ← timed "election, random runs" fun _ =>
    let r := Tests.Election.fuzz5 {} runs seed
    [(s!"election: {r.runs} random runs from seed {seed} on five nodes keep one leader",
      r.ok && r.runs == runs)]
  let cores ← timed "cores" fun _ =>
    let (ok, states) := Tests.Cores.check inputs (maxStates := 40000000)
    [(s!"cores: every run of {inputs} inputs and a restart on 2 cores is a run of the semantics ({states} states)", ok)]
  let election ← timed "election" fun _ =>
    let r := Tests.Election.check {} crashes
    [(s!"election: at most one leader per term with {crashes} crashes, exact ({r.states} states)",
      r.ok && r.witnesses.length == 2)]
  let hub ← timed "hub" fun _ =>
    let r := Tests.Hub.explore Tests.Hub.largeDepth
    [(s!"hub: two instances over one store, to depth {Tests.Hub.largeDepth} ({r.states} states), as in lake test",
      r.bad.isNone && r.seen == Tests.Hub.everySeen)]
  let live ← timed "live" fun _ => Tests.LiveWatch.report " (large)" (Tests.LiveWatch.check Tests.LiveWatch.largeScenarios)
  let liveCost ← Tests.LiveServe.tickCost
  let jobs ← timed "jobs contract" Tests.JobContract.large
  let sequenced ← timed "sequenced" fun _ => Tests.Sequenced.report " (large)" Tests.Sequenced.large
  let lasso ← timed "lasso, bank" fun _ =>
    let transfers := Tests.Lasso.Bank.largeTransfers
    let r := Tests.Lasso.Bank.reliable transfers
    [(s!"lasso: in the bank with no faults and {transfers} transfers every credit in flight lands ({r.states} states)",
      r.ok)]
  return bounds ++ fuzz ++ cores ++ election ++ hub ++ live ++ liveCost ++ jobs ++ sequenced ++ lasso

end Tests.Large
