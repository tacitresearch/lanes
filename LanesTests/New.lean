/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesCli.Args
import LanesCli.New

/-!
`examples/counter` is exactly what `lanes new counter --lanes-path ../..` writes, so the template
and the example cannot drift apart: each file the template makes is compared with the example's.
Also tests `Lanes.Cli.parseArgs`, including rejecting unknown or typoed flags loudly.
-/

namespace LanesTests.New

open Lanes.Cli Lanes.Cli.New

def requires (source : Source) : String :=
  (fill "counter" source (include_str "../LanesCli/templates/app/lakefile.toml.tmpl")).splitOn
    "[[lean_lib]]" |>.head!

def isOk (r : Except String Command) (expected : Command) : Bool :=
  match r with
  | .ok got => got == expected
  | .error _ => false

def isErr (r : Except String Command) (needle : String) : Bool :=
  match r with
  | .error msg => (msg.splitOn needle).length > 1
  | .ok _ => false

def argTests : List (String × Bool) :=
  [ ("lanes cli: new parses --dir and --lanes-path",
      isOk (parseArgs ["new", "app", "--dir", "out", "--lanes-path", "../.."])
        (.new { name := "app", dir := "out", source := .path "../.." })),
    ("lanes cli: new parses --rev",
      isOk (parseArgs ["new", "app", "--rev", "v0.2.0"])
        (.new { name := "app", dir := "app", source := .rev "v0.2.0" })),
    ("lanes cli: new rejects typoed --lane-path flag",
      isErr (parseArgs ["new", "app", "--lane-path", "../.."]) "--lane-path"),
    ("lanes cli: new rejects missing value after --dir",
      isErr (parseArgs ["new", "app", "--dir"]) "--dir"),
    ("lanes cli: new rejects flag as value after --dir",
      isErr (parseArgs ["new", "app", "--dir", "--lanes-path", "../.."]) "--dir"),
    ("lanes cli: new rejects conflicting --lanes-path and --rev",
      isErr (parseArgs ["new", "app", "--lanes-path", "../..", "--rev", "main"]) "together"),
    ("lanes cli: new rejects duplicate --dir",
      isErr (parseArgs ["new", "app", "--dir", "a", "--dir", "b"]) "duplicate"),
    ("lanes cli: new rejects unexpected positional argument",
      isErr (parseArgs ["new", "app", "extra"]) "extra"),
    ("lanes cli: new rejects missing name or flag as name",
      isErr (parseArgs ["new"]) "missing" && isErr (parseArgs ["new", "--dir", "a"]) "--dir"),
    ("lanes cli: lint accepts --fix, --json, and one path",
      isOk (parseArgs ["lint", "--fix", "--json", "sub"])
        (.lint { path := "sub", fix := true, json := true })),
    ("lanes cli: lint rejects unknown -- and - flags and extra paths",
      isErr (parseArgs ["lint", "--bogus"]) "--bogus"
        && isErr (parseArgs ["lint", "-x"]) "-x"
        && isErr (parseArgs ["lint", "a", "b"]) "b"),
    ("lanes cli: check accepts --json and rejects unknown flags",
      isOk (parseArgs ["check"]) (.check false)
        && isOk (parseArgs ["check", "--json"]) (.check true)
        && isErr (parseArgs ["check", "--jso"]) "--jso"
        && isErr (parseArgs ["check", "extra"]) "extra"),
    ("lanes cli: stats rejects unknown flags and arguments",
      isOk (parseArgs ["stats"]) .stats
        && isErr (parseArgs ["stats", "--json"]) "--json"
        && isErr (parseArgs ["stats", "extra"]) "extra"),
    ("lanes cli: help and unknown commands/flags",
      isOk (parseArgs []) .help
        && isOk (parseArgs ["--help"]) .help
        && isOk (parseArgs ["-h"]) .help
        && isOk (parseArgs ["help"]) .help
        && isErr (parseArgs ["--bogus"]) "--bogus"
        && isErr (parseArgs ["bogus"]) "bogus") ]

/-- Each module the Lanes package's lakefile names as a library's or an executable's root, or
whose submodules a library globs: each is Lanes' by `lanesModule`, which `lanes new` reserves. -/
def lanesRoots (lakefile : String) : List String :=
  let modules := ["roots :=", "root :=", "globs :=", ".one ", ".submodules ", ".andSubmodules "]
  (lakefile.splitOn "\n").flatMap fun line =>
    let t := line.trimAscii.toString
    if !modules.any (t.startsWith ·) then [] else
    ((t.splitOn "`").drop 1).filterMap fun part =>
      let name := (part.takeWhile fun c => c.isAlphanum || c == '.').toString
      if name.isEmpty then none else (name.splitOn ".").head?

def tests : IO (List (String × Bool)) := do
  let source := Source.path "../.."
  let lakefileText ← IO.FS.readFile "lakefile.lean"
  let roots := lanesRoots lakefileText
  let written ← files.mapM fun (path, contents) => do
    let target := System.FilePath.mk "examples/counter" / fill "counter" source path
    let found ← try some <$> IO.FS.readFile target catch _ => pure none
    return (s!"lanes new: {target} is what the template writes",
      found == some (fill "counter" source contents))
  let released := requires (pinned (some "v0.2.0") "0123abc" true)
  let unreleased := requires (pinned none "0123abc" false)
  let untagged := requires (pinned none "0123abc" true)
  let standalone := requires (resolveSource .checkout .standalone).1
  let checkoutSrc := pinned (some "v0.2.0") "0123abc" true
  let checkoutStatus := CheckoutStatus.ok checkoutSrc ["dirty"]
  let gitUnavailableRes := resolveSource .checkout .gitUnavailable
  return written ++ argTests ++ [
    ("lanes new: every module the Lanes package declares is one `lanesModule` reserves",
      roots.contains "LanesCli" && roots.contains "LanesReach" && roots.contains "LanesTests"
        && roots.all lanesModule),
    ("lanes new: defaultRev matches version in lakefile.lean",
      let expected := s!"version := v!\"{defaultRev.drop 1}\""
      defaultRev.startsWith "v" && (lakefileText.splitOn expected).length == 2),
    ("lanes new: resolveSource prefers explicit --lanes-path and --rev, uses checkout when present, and distinguishes standalone from gitUnavailable",
      resolveSource (.path "../..") checkoutStatus == (.path "../..", [])
        && resolveSource (.rev "v0.3.0") checkoutStatus == (.git repository "v0.3.0", [])
        && resolveSource (.rev "v0.3.0") .standalone == (.git repository "v0.3.0", [])
        && resolveSource .checkout checkoutStatus == (checkoutSrc, ["dirty"])
        && resolveSource .checkout .standalone == (defaultSource, [])
        && gitUnavailableRes.1 == defaultSource
        && gitUnavailableRes.2.length == 1
        && (gitUnavailableRes.2.head!.splitOn "git cannot say").length == 2
        && (gitUnavailableRes.2.head!.splitOn defaultRev).length == 2
        && (standalone.splitOn s!"git = \"{repository}\"\nrev = \"{defaultRev}\"").length == 2),
    ("lanes new: an app made at a release requires its tag",
      released.endsWith "name = \"lanes\"\n# Lanes v0.2.0, the release this app was made from.\n\
        # To move to another version, change `rev` and run `lake update lanes`.\n\
        git = \"https://github.com/tacitresearch/lanes\"\nrev = \"v0.2.0\"\n\n"),
    ("lanes new: an app made before any release requires the commit, and says so",
      unreleased.endsWith "# Lanes has no release yet, so this is the commit of Lanes it was made from.\n\
        # To move to another version, change `rev` and run `lake update lanes`.\n\
        git = \"https://github.com/tacitresearch/lanes\"\nrev = \"0123abc\"\n\n"),
    ("lanes new: an app made between releases requires the commit",
      (untagged.splitOn "rev = \"0123abc\"").length == 2
        && (untagged.splitOn "No release tag of Lanes is at the commit").length == 2),
    ("lanes new: a commit on no remote, and changes not committed, are each warned of",
      (warnings "0123abc" true false).isEmpty
        && ((warnings "0123abc" false false).map (·.splitOn "0123abc" |>.length)) == [2]
        && (warnings "0123abc" true true).length == 1
        && (warnings "0123abc" false true).length == 2),
    ("lanes new: checkoutOf accepts only <checkout>/.lake/build/bin/<exe> and rejects installed PATH binaries",
      checkoutOf "/repo/.lake/build/bin/lanes" == some "/repo"
        && checkoutOf "/usr/local/bin/lanes" == none
        && checkoutOf "/home/user/.local/bin/lanes" == none
        && checkoutOf "/repo/build/bin/lanes" == none),
    ("lanes new: validName rejects reserved Lean/project names and malformed separators",
      validName "counter" && validName "demo-app" && validName "my_app2"
        && !validName "lanes" && !validName "main" && !validName "proofs" && !validName "tests"
        && !validName "std" && !validName "init" && !validName "lean" && !validName "lake"
        && !validName "type" && !validName "prop" && !validName "sort" && !validName "migrations"
        && !validName "bad-" && !validName "bad_" && !validName "bad--app"),
    ("lanes new: an application may not take a name the template's lakefile gives, or a module of Lanes",
      templateNames == ["Proofs", "Tests", "assets", "Main", "check", "Tests"]
        && ["check", "assets", "proofs", "tests", "lanes-cli", "lanes-reach", "lanes-tests", "lanes_web"].all
          (!validName ·)
        && validName "checker" && validName "lanesville" && validName "my-lanes"),
    ("lanes new: an application may not be named so that lint would skip its files",
      ["my-proofs", "testing", "check", "semantics", "examples", "test"].all (!validName ·)
        && ["my-proofs", "testing", "check", "semantics", "examples", "test"].all
          (lintSkips ∘ moduleName)
        && !lintSkips "Counter" && !lintSkips "LanesReach"),
    ("lanes new: an application may not be named after a slot, whose files would all be in it",
      ["config", "schema", "migrations", "services", "domain", "jobs", "web", "model", "serve"].all
        (!validName ·) && validName "models" && validName "webapp") ]

end LanesTests.New
