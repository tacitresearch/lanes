/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesCli.Args
import LanesCli.Dev
import LanesCli.Lint
import LanesCli.New
import LanesCli.Routes
import LanesCli.Schema

/-! The `lanes` command. -/

open Lanes.Cli

def usage : String :=
  "lanes: build verified software in Lean

Usage:
  lanes new <name> [--dir <path>] [--lanes-path <path>] [--rev <rev>]
      Create a new application.
  lanes dev [--exe <name>] [-- <args>...]
      Build the application, serve it on `--memory` (with <args> after it), and build and serve
      it again when a file changes, until Ctrl-C. A failed build is printed, and nothing is
      served until the next change builds. <name> is the executable, the package's name if not
      given.
  lanes routes [--app <dir>]
      Print each route of the built application: method, paths with their captures, name,
      access (anonymous, login optional, login required) and, for a method that changes data,
      its CSRF check. It is the Routes section of the receipt.
  lanes lint [--fix] [--json] [<path>]
      Check a project against the rules of Lanes (AGENTS.md), and the files derived from others.
      --fix rewrites the derived files: the line counts of TRUST.md.
      --json prints the findings as JSON, each with its kind: proof for a `sorry`, build for
      a build that failed, else check.
  lanes check [--json]
      Run the project's checks and tests (`lake test`). It exits 0 when everything passed and
      every model check explored its whole instance, 1 when something failed, and 2 when a
      model check passed but hit a bound. --json prints the results as JSON, each with its
      kind (build, proof, check or test): the test driver's (`lake test -- --json`), or the
      build's failure when the driver did not build.
  lanes stats
      Print the total no committed file holds: unproved lines (IO, C and listed pure modules).
  lanes receipt [--app <dir>]
      Print the application's receipt, which its SPEC.md holds: commands, migrations, routes,
      gated theorem statements without proofs, and the TRUST.md sections reached
      (`lake exe lanesReach --app <dir> --receipt --write` writes SPEC.md, `--check` compares).
  lanes schema <ddl|diff|check|help> [args...]
      Generate canonical DDL for built-in framework tables, diff SQL files, or validate
      migrations (including `-- lanes: no-transaction` directives for CONCURRENTLY).
"

/-- The total no committed file holds, since it would change with every item. -/
def stats (root : System.FilePath) : IO UInt32 := do
  let (files, lines) ← Generated.trustedTotal root
  IO.println s!"- Unproved code (TRUST.md): {Generated.withCommas lines} lines in {files} files"
  return 0

/-- `lake test -- --json`, whose driver prints the results as JSON, on its last line that starts
with `{`; what else it printed is left out. If it printed none, the
driver did not build, or does not take `--json`: that is one failure, of kind build, with
what Lake printed. -/
def checkJson : IO UInt32 := do
  let out ← IO.Process.output { cmd := "lake", args := #["test", "--", "--json"] }
  let printed := (out.stdout.splitOn "\n").reverse.find? (·.startsWith "{")
  if let some json := printed then
    IO.println json
    return out.exitCode
  let messages := "\n".intercalate (((out.stderr ++ out.stdout).trimAscii.toString.splitOn "\n").filter
    (!·.startsWith "trace:"))
  IO.println ("{\"passed\":0,\"bounded\":0,\"skipped\":0,\"failed\":1,\"results\":[{\"name\":\"lake test\","
    ++ "\"kind\":\"build\",\"status\":\"failed\",\"detail\":" ++ Lint.jsonString messages ++ "}]}")
  return if out.exitCode == 0 then 1 else out.exitCode

def main (args : List String) : IO UInt32 := do
  match parseArgs args with
  | .error err =>
    IO.eprintln err
    IO.eprint usage
    return 1
  | .ok .help =>
    IO.print usage
    return 0
  | .ok (.new cfg) =>
    let source : New.Source ← match cfg.source with
      | .path path => pure (.path path)
      | .rev rev => pure (.git New.repository rev)
      | .checkout => do
        let some (source, warnings) ← New.ofCheckout | do
          IO.eprintln "lanes new: git cannot say which commit this checkout of Lanes is at, so \
            the app requires `main`; give `--rev` to pin it"
          pure (.git New.repository "main")
        for warning in warnings do IO.eprintln s!"lanes new: warning: {warning}"
        pure source
    New.run cfg.name cfg.dir source
  | .ok (.lint cfg) =>
    let options : Lint.Options := { fix := cfg.fix, json := cfg.json }
    return if (← Lint.run cfg.path options) == 0 then 0 else 1
  | .ok .stats => stats "."
  | .ok (.receipt dir) =>
    let child ← IO.Process.spawn { cmd := "lake", args := #["exe", "lanesReach", "--receipt", "--app", dir] }
    return (← child.wait)
  | .ok (.routes dir) => Routes.run dir
  | .ok (.dev cfg) =>
    let lakefile ← Generated.readIfExists "lakefile.toml"
    let some exe := cfg.exe <|> lakefile.bind New.packageName | do
      IO.eprintln "lanes dev: no `name` in ./lakefile.toml; give the executable with --exe"
      return 1
    -- A name Lake does not build is said now, not as a build that fails at every save.
    if let some text := lakefile then
      let exes := Dev.exeNames text
      unless exes.contains exe do
        IO.eprintln s!"lanes dev: ./lakefile.toml declares no executable `{exe}` (it declares \
          {", ".intercalate (exes.map (s!"`{·}`"))}); give one with --exe"
        return 1
    -- `lake exe` sets `LAKE` in the environment of what it runs (as does `lake env`).
    Dev.run {} "." exe cfg.appArgs (lakeEnv := (← IO.getEnv "LAKE").isSome)
  | .ok (.check false) =>
    let child ← IO.Process.spawn { cmd := "lake", args := #["test"] }
    return (← child.wait)
  | .ok (.check true) => checkJson
  | .ok (.schema cmd) => Schema.run cmd
