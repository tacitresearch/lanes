/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Bounds
import Tests.LiveWatch
import Tests.LiveServe
import Tests.Sequenced
import Tests.JobContract

/-! The large versions of the model checks, and the measurements at the bounds (rules 5.11 and
5.13): `lake exe lanesCheck --large`, run by `.github/workflows/large.yml`. -/

namespace Tests.Large

def timed {α : Type} (name : String) (run : Unit → α) : IO α := do
  let t0 ← IO.monoMsNow
  let result ← IO.lazyPure run
  IO.eprintln s!"large: {name}: {(← IO.monoMsNow) - t0} ms"
  return result

def tests : IO (List (String × Bool)) := do
  let bounds ← Tests.Bounds.tests
  let live ← timed "live" fun _ => Tests.LiveWatch.report " (large)" (Tests.LiveWatch.check Tests.LiveWatch.largeScenarios)
  let liveCost ← Tests.LiveServe.tickCost
  let jobs ← timed "jobs contract" Tests.JobContract.large
  let sequenced ← timed "sequenced" fun _ => Tests.Sequenced.report " (large)" Tests.Sequenced.large
  return bounds ++ live ++ liveCost ++ jobs ++ sequenced

end Tests.Large
