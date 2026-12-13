/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean

/-! Importing built modules with their environment extensions, which hold the notation a
statement prints with (`TRUST.md`, "Loading built modules with their extensions"). -/

namespace Lanes.Reach

open Lean

/-- The environment of `imports` with its extensions loaded. Lean runs the modules' initializers
first, as it does before it elaborates a file that imports them: this process imports on one
thread, and no module twice. -/
def importWithExtensions (imports : Array Import) : IO Environment := do
  unsafe enableInitializersExecution
  importModules imports {} (loadExts := true)

end Lanes.Reach
