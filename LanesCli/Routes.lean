/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# `lanes routes`

The routes of a built application are the "Routes" section of its receipt
(`LanesReach/Receipt.lean`), which reads each router's value from the compiled modules: every
endpoint's method, paths with their captures, name, access, CSRF check and cache policy. `lanes routes` prints
that section, so there is one reader of a router, and what it prints is what `SPEC.md` commits.
-/

namespace Lanes.Cli.Routes

/-- Print the receipt's route facts directly, without parsing Markdown. -/
def run (dir : String) : IO UInt32 := do
  let child ← IO.Process.spawn { cmd := "lake", args := #["exe", "lanesReach", "--routes", "--app", dir] }
  child.wait

end Lanes.Cli.Routes
