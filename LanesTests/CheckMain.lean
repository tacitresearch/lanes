/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesTests.GatePending
import LanesTests.HttpStream
import LanesTests.HttpPieces
import LanesTests.HeapScale
import LanesTests.Large
import Lanes.Testing

/-! The larger model checks (connections that stream), the cost
of a request received in pieces, and of the deadline heaps as they grow. Run once per commit, never in a repeat loop. `--large` runs
`LanesTests/Large.lean` in their place. `--json` prints the results as JSON. -/

def main (args : List String) : IO UInt32 := do
  if args.contains "--large" then
    return ← Lanes.Testing.report args (Lanes.Testing.Result.tests (← LanesTests.Large.tests) .check)
  let results := (← LanesTests.GatePending.timeTests) ++ (← LanesTests.HttpPieces.tests)
    ++ (← LanesTests.HeapScale.tests)
    ++ (← LanesTests.HttpStream.checks)
  Lanes.Testing.report args (Lanes.Testing.Result.tests results .check) (passes := false)
