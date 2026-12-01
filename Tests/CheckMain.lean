/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Election
import Tests.Scale
import Tests.GatePending
import Tests.HttpStream
import Tests.HttpPieces
import Tests.Cache
import Tests.MonitorSpeed
import Tests.Cores
import Tests.Large
import Lanes.Testing

/-! The larger model checks (elections, connections that stream, a cache in front of a store, the cores of a process), the
checker's speed, the scale benchmark and the cost of a request received in pieces. Run once per
commit, never in a repeat loop. `--large` runs `Tests/Large.lean` in their place. `--json` prints the results as JSON. -/

def main (args : List String) : IO UInt32 := do
  if args.contains "--large" then
    return ← Lanes.Testing.report args (Lanes.Testing.Result.tests (← Tests.Large.tests) .check)
  let results := Tests.Election.tests ++ Tests.Election.fuzzTests ++ (← Tests.Election.speed)
    ++ (← Tests.Election.tasksTests) ++ (← Tests.Election.fingerprintTests) ++ (← Tests.Scale.tests) ++ (← Tests.GatePending.timeTests) ++ (← Tests.HttpPieces.tests)
    ++ (← Tests.HttpStream.checks)
    ++ (← Tests.Cache.checks) ++ (← Tests.MonitorSpeed.checks) ++ Tests.Cores.larger ()
  Lanes.Testing.report args (Lanes.Testing.Result.tests results .check) (passes := false)
