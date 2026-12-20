/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# The layers of Lanes (`Directory == Library == Layer`)

Lanes is built in one-way layers matching `lakefile.lean`'s libraries:

- Production layers (linked into serving binaries; zero model, checker, proof, or test imports):
  - `lib` (`LanesLib`: `Lanes/Data/`, `Lanes/Lib/`)
  - `runtime` (`LanesRuntime`: `Lanes/Runtime/`)
  - `db` (`LanesDb`: `Lanes/Db/`)
  - `web` (`LanesWeb`: `Lanes/Web/`)
  - `ext` (the extension modules of `Lanes/Db/` and `Lanes/Web/`, `extensionModules`)
  - `lanes` (`Lanes`: `Lanes.lean`, the lean production umbrella)
- Verification layers (never imported by production):
  - `model` (`LanesModel`: `Lanes/Model/`, `Lanes/Outside/`, plus `*Model.lean`)
  - `check` (`LanesCheck`: `Lanes/Check/`, plus `*Check.lean`)
  - `proofs` (`LanesProofs`: `Lanes/Proof/`, `Lanes/Proofs.lean`, plus `*Sound.lean`)
- Services & Testing:
  - `services` (`LanesServices` / `LanesSqlite`: `Lanes/Services/`)
  - `testing` (`LanesTesting`: `Lanes/Testing/`, plus service `*/Testing.lean` fakes)

Each module of `Lanes/` belongs to one of these packages (`home?`) and may import only modules of
its own package and packages it requires, directly or below (`Package.requires`). `lanes lint`
enforces both direct imports and that the transitive closure of `productionEntries` contains zero
verification or test modules (`isVerificationOrTest`). `scripts/layers.py` reads this file to
summarise each package's files, lines, and cross-package imports.
-/

namespace Lanes.Cli.Layers

inductive Package where
  | lib | runtime | db | web | ext | lanes | model | check | proofs | services | testing
  deriving DecidableEq, Repr, Inhabited

def Package.all : List Package :=
  [.lib, .runtime, .db, .web, .ext, .lanes, .model, .check, .proofs, .services, .testing]

def Package.name : Package → String
  | .lib => "lib"
  | .runtime => "runtime"
  | .db => "db"
  | .web => "web"
  | .ext => "ext"
  | .lanes => "lanes"
  | .model => "model"
  | .check => "check"
  | .proofs => "proofs"
  | .services => "services"
  | .testing => "testing"

/-- The packages each package requires directly. -/
def Package.requires : Package → List Package
  | .lib => []
  | .runtime => [.lib]
  | .db => [.lib, .runtime]
  | .web => [.lib, .runtime, .db]
  | .ext => [.lib, .runtime, .db, .web]
  | .lanes => [.web, .ext]
  | .model => [.web, .ext]
  | .check => [.model]
  | .proofs => [.lanes, .check]
  | .services => [.lanes, .model, .proofs]
  | .testing => [.lanes, .check, .proofs, .services]

/-- The packages `p` requires, directly or below. A chain of requirements is shorter than the
list of packages, so that many rounds reach all of them. -/
def Package.below (p : Package) : List Package := Id.run do
  let mut found := p.requires
  for _ in Package.all do
    for q in found do
      for r in q.requires do
        unless found.contains r do found := found ++ [r]
  return found

/-- Whether a module of `p` may import a module of `q`. -/
def Package.mayImport (p q : Package) : Bool :=
  p == q || p.below.contains q

/-- Directory-to-layer mapping matching `lakefile.lean` (`Directory == Library == Layer`). -/
def homes : List (String × Package) := [
  ("Lanes/Data/", .lib),
  ("Lanes/Lib/", .lib),
  ("Lanes/Runtime/", .runtime),
  ("Lanes/Db/", .db),
  ("Lanes/Web/", .web),
  ("Lanes.lean", .lanes),
  ("Lanes/Model/", .model),
  ("Lanes/Model.lean", .model),
  ("Lanes/Outside/", .model),
  ("Lanes/Check/", .check),
  ("Lanes/Check.lean", .check),
  ("Lanes/Proof/", .proofs),
  ("Lanes/Proofs.lean", .proofs),
  ("Lanes/Services/", .services),
  ("Lanes/Services.lean", .services),
  ("Lanes/Testing/", .testing),
  ("Lanes/Testing.lean", .testing)
]

/-- Production extension modules (Jobs, Lease, Once, Auth.Rows, OAuth/SignIn). Core (`lib`, `db`,
`web`) must never import any of these; `Lanes.lean` re-exports them so user imports stay flat. -/
def extensionModules : List String := [
  "Lanes/Db/AppWrites.lean",
  "Lanes/Db/Jobs.lean",
  "Lanes/Db/Lease.lean",
  "Lanes/Db/Idempotency.lean",
  "Lanes/Db/Prune.lean",
  "Lanes/Db/IO/Prune.lean",
  "Lanes/Web/Application.lean",
  "Lanes/Web/IO/App.lean",
  "Lanes/Web/Auth/Rows.lean",
  "Lanes/Web/Auth/OAuth.lean",
  "Lanes/Web/Auth/Refresh.lean",
  "Lanes/Web/Auth/Callback.lean",
  "Lanes/Web/Auth/IdToken.lean",
  "Lanes/Web/Auth/Jose.lean",
  "Lanes/Web/IO/Jobs.lean",
  "Lanes/Web/IO/Mail.lean",
  "Lanes/Web/IO/SignIn.lean",
  "Lanes/Web/Mail.lean"
]

/-- Base directory package of `path` by longest prefix in `homes`. -/
def baseHome? (path : String) : Option Package :=
  let found := homes.filter fun (start, _) => path.startsWith start
  (found.foldl (fun best (start, p) =>
    match best with
    | some (b, _) => if start.length > b.length then some (start, p) else best
    | none => some (start, p)) none).map (·.2)

/-- The package of the module at `path`, relative to the root of Lanes. Co-located verification
siblings (`*Sound.lean`, `*Model.lean`, `*Check.lean`, `*/Testing.lean`) are classified by role
without file-level production overrides. -/
def home? (path : String) : Option Package :=
  match baseHome? path with
  | none => none
  | some base =>
    if path.endsWith "/Testing.lean" then some .testing
    else if base == .services || base == .testing then some base
    else if path.endsWith "Sound.lean" then some .proofs
    else if path.endsWith "Check.lean" then some .check
    else if path.endsWith "Model.lean" then some .model
    else if extensionModules.contains path then some .ext
    else some base

/-- Production entrypoints whose transitive import closure must contain zero verification or test
modules (serving binaries import `Lanes` and optionally one or more `Lanes.Services.<Name>`). -/
def productionEntries : List String := [
  "Lanes.lean",
  "Lanes/Services/Postgres.lean",
  "Lanes/Services/Redis.lean",
  "Lanes/Services/S3.lean",
  "Lanes/Services/Oidc.lean",
  "Lanes/Services/Sqlite.lean"
]

/-- Whether `path` is a verification (`model`, `check`, `proofs`) or `testing` module that must
never enter the transitive import closure of a production entrypoint. -/
def isVerificationOrTest (path : String) : Bool :=
  match home? path with
  | some .model | some .check | some .proofs | some .testing => true
  | some .services =>
    path.endsWith "Sound.lean" || path.endsWith "Model.lean"
      || path.endsWith "/Testing.lean" || path == "Lanes/Services.lean"
  | _ => false

/-- The module an `import` line names, if the line is one: `public import all Lanes.X` names
`Lanes.X`. -/
def imported? (line : String) : Option String :=
  let words := (line.trimAscii.toString.split Char.isWhitespace).toList.map (·.toString)
    |>.filter (· != "")
  let lead := words.takeWhile fun w => ["public", "private", "meta"].contains w
  match words.drop lead.length with
  | "import" :: rest =>
    match rest.filter (· != "all") with
    | [module] => some module
    | _ => none
  | _ => none

/-- The path of a module of Lanes: `Lanes.Web.Http.Basic` is `Lanes/Web/Http/Basic.lean`. -/
def pathOf (module : String) : String :=
  "/".intercalate (module.splitOn ".") ++ ".lean"

end Lanes.Cli.Layers
