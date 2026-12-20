/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesCli.Args
import LanesCli.Dev

/-!
The pure parts of `lanes dev` (`LanesCli/Dev.lean`): which files are watched, what changed between
two looks, and its state machine run over a timeline, at and past each bound. That it builds and starts again at a change is run end to end by CI
(`scripts/dev_restart.py`).
-/

namespace LanesTests.Dev

open Lanes.Cli Lanes.Cli.Dev

def cfg : Config := {}

/-- The actions of `step` over a timeline of looks, from `s`. -/
def run (s : State) : List Seen → List Action
  | [] => []
  | seen :: rest =>
    let (s', action) := step cfg s seen
    action :: run s' rest

/-- The actions of a timeline that are not `nothing`, each with the time of its look. -/
def acts (s : State) (seen : List Seen) : List (Nat × Action) :=
  ((seen.map (·.now)).zip (run s seen)).filter (·.2 != .nothing)

def running : State := { phase := .running }

/-- Exits, each looked at once, then looks every 100 ms until `until_`. -/
def exitsThen (exitsAt : List Nat) (until_ : Nat) : List Seen :=
  let looks := (List.range (until_ / 100 + 1)).map (· * 100)
  looks.map fun now => { now, exited := if exitsAt.contains now then some 1 else none }

def tests : List (String × Bool) :=
  [ ("lanes dev: watches sources and assets, not dot directories or Markdown",
      watched "Main.lean" && watched "./Counter/Web.lean" && watched "assets/style.css"
        && watched "lakefile.toml" && !watched ".lake/build/bin/counter"
        && !watched "Counter/.hidden.lean" && !watched ".gitignore" && !watched "SPEC.md"),
    ("lanes dev: a file added, removed or modified is a change, and nothing else",
      changes [("a", 1), ("b", 2)] [("a", 1), ("b", 2)] == []
        && changes [("a", 1), ("b", 2)] [("a", 1), ("b", 3)] == ["b"]
        && changes [("a", 1)] [("a", 1), ("b", 2)] == ["b"]
        && changes [("a", 1), ("b", 2)] [("b", 2)] == ["a"]
        && changes [("a", 1), ("c", 2)] [("b", 1), ("c", 3)] == ["a", "b", "c"]
        && changes [] [] == []),
    ("lanes dev: a change is built once quiet for 300 ms, and not at 299",
      acts running [{ now := 1000, changed := true }, { now := 1299 }, { now := 1300 }]
        == [(1300, .build)]),
    ("lanes dev: a burst of changes is one build, after its last",
      acts running (((List.range 10).map fun i => ({ now := 1000 + 100 * i, changed := true } : Seen))
        ++ [{ now := 2200 }]) == [(2200, .build)]),
    ("lanes dev: changes that never stop are built 3000 ms after the first, and not at 2999",
      acts running [{ now := 0, changed := true }, { now := 2999, changed := true }]
          == []
        && acts running ((List.range 32).map fun i => ({ now := 100 * i, changed := true } : Seen))
          == [(3000, .build)]),
    ("lanes dev: a change is built whatever the application is doing",
      acts ({ phase := .waiting } : State) [{ now := 0, changed := true }, { now := 300 }] == [(300, .build)]
        && acts ({ phase := .startAt 200 } : State) [{ now := 0, changed := true }, { now := 300 }]
          == [(300, .build)]
),
    ("lanes dev: an exit while a change waits is said at once, and the change still builds",
      acts running [{ now := 0, changed := true }, { now := 100, exited := some 3 }, { now := 200 },
          { now := 300 }]
        == [(100, .exited 3 .withChange), (300, .build)]
      && acts running [{ now := 0, changed := true }, { now := 300, exited := some 3 },
          { now := 400 }]
        == [(300, .exited 3 .withChange), (400, .build)]
      && (step cfg running { now := 0, changed := true }).1.phase == .running
      && (step cfg { running with pending := some ⟨0, 0⟩ } { now := 100, exited := some 3 }).1.phase
        == .waiting),
    ("lanes dev: an exit is started again after 500 ms, doubled at each exit",
      acts running (exitsThen [1000, 1600, 2700] 5000)
        == [(1000, .exited 1 (.after 500)), (1500, .start), (1600, .exited 1 (.after 1000)),
            (2600, .start), (2700, .exited 1 (.after 2000)), (4700, .start)]),
    ("lanes dev: the backoff stops doubling at 8000 ms",
      backoff cfg 1 == 500 && backoff cfg 4 == 4000 && backoff cfg 5 == 8000
        && backoff cfg 100 == 8000),
    ("lanes dev: at the fifth exit with no change it is left stopped, and a change builds it",
      let exits := acts running (exitsThen [0, 600, 1700, 3800, 8000] 20000)
      exits.getLast? == some (8000, .exited 1 .atChange) && exits.length == 9
        && (let stopped : State := { phase := .waiting, exits := 5 }
            acts stopped (exitsThen [] 5000) == []
              && acts stopped [{ now := 6000, changed := true }, { now := 6300 }] == [(6300, .build)]
              && (step cfg stopped { now := 6300, changed := true }).1.exits == 5
              && (step cfg { stopped with pending := some ⟨6000, 6000⟩ } { now := 6300 }).1.exits == 0)),
    ("lanes dev: after a build it runs when the build succeeded, else waits for a change",
      built true == running && built false == { phase := .waiting }
        && acts (built false) (exitsThen [] 5000) == []),
    ("lanes dev: the executable is the last line `lake query` writes, its output",
      queried "/app/.lake/build/bin/demo\n" == some "/app/.lake/build/bin/demo"
        && queried "x\r\n  C:\\app\\demo.exe  \r\n\n" == some "C:\\app\\demo.exe"
        && queried "" == none && queried "\n \n" == none),
    ("lanes dev: the executables a lakefile.toml declares, and not its other tables' names",
      exeNames "name = \"demo\"\n[[require]]\nname = \"lanes\"\n[[lean_lib]]\nname = \"Demo\"\n\
          [[lean_exe]]\nname = \"demo\"\nroot = \"Main\"\n\n[[lean_exe]]\nroot = \"T\"\nname='check'\n"
        == ["demo", "check"]
        && exeNames "name = \"demo\"\n" == []),
    ("lanes dev: a lakefile's names are read past a comment, an `=` in the value, blanks and quoted keys",
      exeNames "[[lean_exe]] # the app\nname = \"demo\" # its name\n[ [ lean_exe ] ]\n\"name\"='a=b'\n\
          [[lean_exe]]\nname = \"has \\\"#\\\" in it\"\n[[lean_exe]]\n# name = \"no\"\nname = [\"not\"]\n\
          [[lean_exe]]\nexeName = \"bin\"\nname = \"target\"\n"
        == ["demo", "a=b", "has \"#\" in it", "target"]
        && New.packageName "name = \"demo\" # the package\n[[require]]\nname = \"lanes\"\n" == some "demo"
        && New.packageName "# name = \"no\"\nversion = \"0.1.0\"\n[[lean_exe]]\nname = \"x\"\n" == none
        && New.packageName "name = 'a=b'\n" == some "a=b"
        && New.packageName "name = \"bad\" trailing\n" == none
        && New.packageName "name = \"\"\"x\"\"\"\n" == none
        && New.packageName "moreLeanArgs = [\n  [\"-D\", \"x\"],\n]\nname = \"demo\"\n" == some "demo"),
    ("lanes dev: it watches its parent only when that is `lake`, and stops at once when run by `lake exe` and the parent is pid 1",
      parentWatch true 4242 (some "lake\n") == .watch 4242
        && parentWatch false 4242 (some "/home/u/.elan/toolchains/t/bin/lake\n") == .watch 4242
        && parentWatch true 1 (some "lake") == .watch 1
        && parentWatch true 1 (some "systemd\n") == .gone && parentWatch true 1 none == .gone
        && parentWatch true 300 (some "bash\n") == .none && parentWatch true 300 none == .none
        && parentWatch false 1 (some "init\n") == .none && parentWatch false 300 (some "lakeshore") == .none),
    ("lanes dev: the build's own write of lake-manifest.json is no change, and any other file's is",
      let before := [("Main.lean", 1), ("lakefile.toml", 1)]
      let after := [("Main.lean", 2), ("lake-manifest.json", 5), ("lakefile.toml", 1)]
      afterBuild before after == [("Main.lean", 1), ("lake-manifest.json", 5), ("lakefile.toml", 1)]
        && changes (afterBuild before after) after == ["Main.lean"]
        && afterBuild [("lake-manifest.json", 1), ("x", 1)] [("x", 1)] == [("x", 1)]
        && afterBuild before before == before),
    ("lanes dev: only the project .env is watched, including creation and removal",
      watched ".env" && watched "./.env" && !watched "App/.env" && !watched ".env.local"
        && !watched ".lake/.env" && changes [] [(".env", 2)] == [".env"]
        && changes [(".env", 2)] [] == [".env"]),
    ("lanes dev: the default store is in memory and configured storage requires an explicit flag",
      (parseDev ["--", "8040"]).toOption.map DevArgs.childArgs == some ["--memory", "8040"]
        && (parseDev ["--configured-store", "--exe", "app", "--", "8040"]).toOption.map
          DevArgs.childArgs == some ["8040"]
        && (parseDev ["--configured-store", "--", "--memory"]).toOption.isNone
        && (parseDev ["--configured-store", "--configured-store"]).toOption.isNone),
    ("lanes cli: dev takes --exe, and the application's arguments after --",
      (parseArgs ["dev"]).toOption == some (.dev {})
        && (parseArgs ["dev", "--exe", "app", "--", "8081", "--exe"]).toOption
          == some (.dev { exe := some "app", appArgs := ["8081", "--exe"] })
        && (parseArgs ["dev", "8081"]).toOption.isNone
        && (parseArgs ["dev", "--exe"]).toOption.isNone
        && (parseArgs ["dev", "--exe", "a", "--exe", "b"]).toOption.isNone
        && (parseArgs ["dev", "--memory"]).toOption.isNone),
    ("lanes cli: routes takes [--app] <dir>, `.` when none",
      (parseArgs ["routes"]).toOption == some (.routes ".")
        && (parseArgs ["routes", "--app", "examples/counter"]).toOption
          == some (.routes "examples/counter")
        && (parseArgs ["routes", "x"]).toOption == some (.routes "x")
        && (parseArgs ["routes", "--app"]).toOption.isNone
        && (parseArgs ["routes", "--json"]).toOption.isNone) ]

end LanesTests.Dev

namespace LanesTests.Dev

open Lanes.Cli Lanes.Cli.Dev

/-- `snapshot` on a directory made for it: what it watches, a link to a directory not followed (a
loop would never end), and the bounds of entries and depth, each with its own reason. -/
def walkTests : IO (List (String × Bool)) := do
  let root := System.FilePath.mk (← IO.FS.createTempDir).toString
  try
    IO.FS.createDirAll (root / "App" / "Deep")
    IO.FS.writeFile (root / ".env") ""
    IO.FS.writeFile (root / "Main.lean") ""
    IO.FS.writeFile (root / "App" / "Deep" / "A.lean") ""
    IO.FS.writeFile (root / "SPEC.md") ""
    IO.FS.createDirAll (root / ".lake" / "build")
    IO.FS.writeFile (root / ".lake" / "build" / "x") ""
    let out ← IO.Process.output { cmd := "ln", args := #["-s", "..", (root / "App" / "loop").toString] }
    let linked := out.exitCode == 0
    let paths := fun (r : Except String Snapshot) => match r with
      | .ok files => some (files.map (·.1))
      | .error _ => none
    let reason := fun (r : Except String Snapshot) => match r with
      | .ok _ => ""
      | .error why => why
    let all ← snapshot cfg root
    let few ← snapshot { filesMax := 3 } root
    let shallow ← snapshot { depthMax := 1 } root
    return [("lanes dev: a walk lists watched files, sorted, and follows no link to a directory",
        linked && paths all == some [".env", "App/Deep/A.lean", "Main.lean"]),
      ("lanes dev: a walk past its entries or its depth stops, saying which",
        (reason few).startsWith "more than 3 files"
          && (reason shallow).startsWith "directories nested more than 1 deep")]
  finally
    IO.FS.removeDirAll root

end LanesTests.Dev
