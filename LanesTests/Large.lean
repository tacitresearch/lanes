/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesTests.Bounds
import LanesTests.LiveWatch
import LanesTests.LiveServe
import LanesTests.Sequenced
import LanesTests.JobContract

/-! The large versions of the model checks, and the measurements at the bounds:
`lake exe lanesCheck --large`, run by `.github/workflows/large.yml`. -/

namespace LanesTests.Large

def timed {α : Type} (name : String) (run : Unit → α) : IO α := do
  let t0 ← IO.monoMsNow
  let result ← IO.lazyPure run
  IO.eprintln s!"large: {name}: {(← IO.monoMsNow) - t0} ms"
  return result

def tests : IO (List (String × Bool)) := do
  let bounds ← LanesTests.Bounds.tests
  let live ← timed "live" fun _ => LanesTests.LiveWatch.report " (large)" (LanesTests.LiveWatch.check LanesTests.LiveWatch.largeScenarios)
  let liveCost ← LanesTests.LiveServe.tickCost
  let jobs ← timed "jobs contract" LanesTests.JobContract.large
  let sequenced ← timed "sequenced" fun _ => LanesTests.Sequenced.report " (large)" LanesTests.Sequenced.large
  return bounds ++ live ++ liveCost ++ jobs ++ sequenced

end LanesTests.Large
