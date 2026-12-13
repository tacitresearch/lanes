/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# `lanes routes`

The routes of a built application are the "Routes" section of its receipt
(`LanesReach/Receipt.lean`), which reads each router's value from the compiled modules: every
endpoint's method, paths with their captures, name, access, and CSRF check. `lanes routes` prints
that section, so there is one reader of a router, and what it prints is what `SPEC.md` commits.
-/

namespace Lanes.Cli.Routes

/-- The heading of the receipt's section of routes, which `LanesReach/Receipt.lean` writes. -/
def heading : String := "## 3. Routes"

/-- The lines of the receipt's section of routes, after its heading and up to the next heading:
`none` when the receipt has no such section. -/
def section? (receipt : String) : Option (List String) :=
  match (receipt.splitOn "\n").dropWhile (· != heading) with
  | [] => none
  | _ :: rest =>
    some ((rest.takeWhile (!·.startsWith "## ")).reverse.dropWhile (·.trimAscii.isEmpty)).reverse

/-- `lake exe lanesReach --receipt --app <dir>`, and its section of routes printed. -/
def run (dir : String) : IO UInt32 := do
  let out ← IO.Process.output
    { cmd := "lake", args := #["exe", "lanesReach", "--receipt", "--app", dir] }
  if out.exitCode != 0 then
    IO.eprint out.stderr
    IO.eprint out.stdout
    return out.exitCode
  let some lines := section? out.stdout | do
    IO.eprintln s!"lanes routes: the receipt of {dir} has no `{heading}` section"
    return 1
  for line in lines do IO.println line
  return 0

end Lanes.Cli.Routes
