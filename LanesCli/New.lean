/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesCli.Args
import LanesCli.Lint
import LanesCli.Toml

/-!
# `lanes new`

Creates a new application from the template in `LanesCli/templates/app`. The template is a
starting point, not a convention: the files are yours to reshape.
-/

namespace Lanes.Cli.New

/-- Where a generated application gets Lanes from. -/
inductive Source where
  /-- `why` is written above it, as comments of the lakefile. -/
  | git (url rev : String) (why : List String := [])
  /-- A local checkout, for developing Lanes itself. -/
  | path (dir : String)
  deriving DecidableEq, Repr

def Source.toToml : Source → String
  | .git url rev why =>
    String.join (why.map (s!"# {·}\n")) ++ s!"git = \"{url}\"\nrev = \"{rev}\""
  | .path dir => s!"path = \"{dir}\""

def repository : String := "https://github.com/tacitresearch/lanes"

/-- The release tag compiled into this `lanes` binary, matching `version` in `lakefile.lean`.
Used when `lanes new` runs outside a Lanes git checkout (for example, as a standalone installed
binary) without `--rev` or `--lanes-path`. -/
def defaultRev : String := "v0.2.0"

/-- The source written to `lakefile.toml` when `lanes new` runs standalone (outside a Lanes git
checkout) without `--rev` or `--lanes-path`. -/
def defaultSource : Source :=
  .git repository defaultRev
    [ s!"Lanes {defaultRev}, the release this `lanes` binary was built for.",
      "To move to another version, change `rev` and run `lake update lanes`." ]

/-- Result of inspecting whether `lanes` is running from a Lanes git checkout. -/
inductive CheckoutStatus where
  /-- Installed standalone outside a Lanes checkout. -/
  | standalone
  /-- Running inside a Lanes git checkout, whose commit/tag was resolved by `git`. -/
  | ok (source : Source) (warnings : List String)
  /-- Running inside a recognized Lanes checkout, but `git` could not resolve `HEAD`. -/
  | gitUnavailable
  deriving DecidableEq, Repr

/-- Resolve the Lanes dependency source and any warnings for `lanes new`.
Explicit `--lanes-path` and `--rev` always win; otherwise uses the git checkout when
`status` is `.ok`, falls back cleanly to `defaultSource` when `.standalone`, and warns while
falling back to `defaultSource` when `.gitUnavailable` inside a recognized checkout. -/
def resolveSource (opt : NewSourceOpt) (status : CheckoutStatus) :
    Source × List String :=
  match opt with
  | .path p => (.path p, [])
  | .rev r => (.git repository r, [])
  | .checkout =>
    match status with
    | .ok source warns => (source, warns)
    | .standalone => (defaultSource, [])
    | .gitUnavailable =>
      (defaultSource,
        [s!"git cannot say which commit this checkout of Lanes is at, so the app requires \
          `{defaultRev}`; give `--rev` to pin another version"])

/-- What the lakefile requires when `lanes new` is given no `--rev`: the release tag of the
checkout it runs from, else that checkout's commit. Either way the app builds against the Lanes
it was made with, and a later `lake update` does not move it, as it would move `main`. -/
def pinned (tag? : Option String) (commit : String) (released : Bool) : Source :=
  let move := "To move to another version, change `rev` and run `lake update lanes`."
  match tag? with
  | some tag => .git repository tag [s!"Lanes {tag}, the release this app was made from.", move]
  | none =>
    let why := if released then "No release tag of Lanes is at the commit this app was made from"
      else "Lanes has no release yet"
    .git repository commit [s!"{why}, so this is the commit of Lanes it was made from.", move]

private def runGit (dir : System.FilePath) (args : List String) : IO (Option String) := do
  let out ← try
      IO.Process.output { cmd := "git", args := #["-C", dir.toString] ++ args.toArray }
    catch _ => return none
  if out.exitCode != 0 then return none
  let text := out.stdout.trimAscii.toString
  return if text.isEmpty then none else some text

/-- What to warn of when the pinned commit is on no branch of a remote, or the checkout has
changes not committed: an app made so may not build anywhere else, or may build against other
code than this `lanes` was built from. -/
def warnings (commit : String) (onRemote dirty : Bool) : List String :=
  (if onRemote then [] else
    [s!"the commit pinned, {commit}, is on no branch of a remote, so the app builds only where \
      that commit is; push it, or give --rev"])
  ++ (if dirty then
    ["the checkout of Lanes has changes not committed, which the app does not get: it builds \
      against the commit pinned"] else [])

/-- The Lanes checkout directory when `appPath` is `<checkout>/.lake/build/bin/<exe>`, or `none`
when `lanes` is installed elsewhere (such as `/usr/local/bin/lanes`). -/
def checkoutOf (appPath : System.FilePath) : Option System.FilePath := do
  let binDir ← appPath.parent
  let buildDir ← binDir.parent
  let lakeDir ← buildDir.parent
  let dir ← lakeDir.parent
  guard (binDir.fileName == some "bin" && buildDir.fileName == some "build"
    && lakeDir.fileName == some ".lake")
  return dir

/-- Inspect whether this executable was built inside a Lanes git checkout
(`<checkout>/.lake/build/bin/lanes`), returning `.standalone` when installed elsewhere,
`.gitUnavailable` when inside a recognized checkout whose `git` cannot resolve `HEAD`, or `.ok`
with the pinned source and any warnings. -/
def ofCheckout : IO CheckoutStatus := do
  let some dir := checkoutOf (← IO.appPath) | return .standalone
  for marker in ["Lanes.lean", "LanesCli/New.lean", ".git"] do
    unless ← (dir / marker).pathExists do return .standalone
  let some commit ← runGit dir ["rev-parse", "HEAD"] | return .gitUnavailable
  let tag? ← runGit dir ["describe", "--tags", "--exact-match", "--match", "v*", "HEAD"]
  let released := (← runGit dir ["tag", "--list", "v*"]).isSome
  let onRemote := (← runGit dir ["branch", "--remotes", "--contains", "HEAD"]).isSome
  let dirty := (← runGit dir ["status", "--porcelain", "--untracked-files=no"]).isSome
  return .ok (pinned tag? commit released) (warnings commit onRemote dirty)

/-- The package's name as a `lakefile.toml` gives it: its top-level key `name`, before the first
table (`[[require]]` has a `name` too). It is also the name of the application's executable that
`lanes new` writes. -/
def packageName (lakefile : String) : Option String :=
  (Toml.tables lakefile).head?.bind fun (header, keys) =>
    if header.isEmpty then keys.lookup "name" else none

/-- `my-app` becomes `MyApp`: the Lean module name of an application. -/
def moduleName (name : String) : String :=
  String.join ((name.split fun c => c == '-' || c == '_').toList.map fun part =>
    part.toString.capitalize)

/-- The names the template's lakefile gives that are not the application's: each target's
(`Proofs`, `Tests`, `assets`, `check`) and each module an executable starts from (`Main`,
`Tests`). An application named so would declare a target twice, or have its module be another's. -/
def templateNames : List String :=
  (Toml.tables (include_str "templates/app/lakefile.toml.tmpl")).flatMap fun (header, keys) =>
    if header == "[[require]]" then [] else
    keys.filterMap fun (key, value) =>
      if (value.splitOn "{{").length > 1 then none
      else if key == "name" then some value
      else if key == "root" then (value.splitOn ".").head?
      else none

/-- Whether the module `m` is Lanes': every module of the Lanes package is `Lanes` or starts with
it and a capital (`LanesCli`, `LanesReach`, `LanesTests`), and an application requires Lanes. -/
def lanesModule (m : String) : Bool :=
  match (m.drop "Lanes".length).toString.toList with
  | [] => m == "Lanes"
  | c :: _ => m.startsWith "Lanes" && c.isUpper

/-- Whether `lanes lint` would not check the module `m` of an application as one: `m` a slot, or
its files not in slots (`Lint.appLayerOf`) as Lanes', a proof's or a test's. -/
def lintSkips (m : String) : Bool :=
  (Lint.AppLayer.named? m).isSome || Lint.appLayerOf s!"{m}/Domain.lean" != some .domain
    || Lint.isProofFile s!"{m}.lean" || Lint.isTestFile s!"{m}.lean"

/-- The packages of the toolchain, whose module names an application's would collide with, and
the names of Lean's universes, which are no module's. -/
def toolchainNames : List String := ["Init", "Std", "Lean", "Lake", "Type", "Prop", "Sort"]

/-- Whether an application may not be named `name`: its module (`moduleName`) is the template's
(`templateNames`), Lanes' (`lanesModule`), the toolchain's, or one lint does not check as an
application's (`lintSkips`). -/
def isReservedName (name : String) : Bool :=
  let m := moduleName name
  (templateNames.map moduleName).contains m || lanesModule m || toolchainNames.contains m
    || lintSkips m

def validName (name : String) : Bool :=
  match name.toList with
  | c :: _ =>
    c.isLower
      && (name.all fun c => c.isLower || c.isDigit || c == '-' || c == '_')
      && !((name.split fun c => c == '-' || c == '_').toList.any (·.isEmpty))
      && !isReservedName name
  | [] => false

def files : List (String × String) :=
  [ ("lakefile.toml", include_str "templates/app/lakefile.toml.tmpl"),
    ("{{Name}}/Config.lean", include_str "templates/app/Config.lean.tmpl"),
    ("{{Name}}/Schema.lean", include_str "templates/app/Schema.lean.tmpl"),
    ("{{Name}}/Migrations.lean", include_str "templates/app/Migrations.lean.tmpl"),
    ("{{Name}}/Domain.lean", include_str "templates/app/Domain.lean.tmpl"),
    ("{{Name}}/Web.lean", include_str "templates/app/Web.lean.tmpl"),
    ("{{Name}}/Model.lean", include_str "templates/app/Model.lean.tmpl"),
    ("{{Name}}/Serve.lean", include_str "templates/app/Serve.lean.tmpl"),
    ("assets/style.css", include_str "templates/app/style.css.tmpl"),
    ("Proofs/Domain.lean", include_str "templates/app/Proofs.lean.tmpl"),
    ("Proofs/Web.lean", include_str "templates/app/ProofsWeb.lean.tmpl"),
    ("Proofs/Checked.lean", include_str "templates/app/Checked.lean.tmpl"),
    ("Proofs/Axioms.lean", include_str "templates/app/Axioms.lean.tmpl"),
    ("Tests/Main.lean", include_str "templates/app/Check.lean.tmpl"),
    ("Tests/Service.lean", include_str "templates/app/Service.lean.tmpl"),
    ("Main.lean", include_str "templates/app/Main.lean.tmpl"),
    ("README.md", include_str "templates/app/README.md.tmpl"),
    ("AGENTS.md", include_str "templates/app/AGENTS.md.tmpl"),
    ("TRUST.md", include_str "templates/app/TRUST.md.tmpl"),
    ("SPEC.md", include_str "templates/app/SPEC.md.tmpl"),
    ("Dockerfile", include_str "templates/app/Dockerfile.tmpl"),
    (".dockerignore", include_str "templates/app/dockerignore.tmpl"),
    (".gitignore", include_str "templates/app/gitignore.tmpl"),
    (".env.example", include_str "templates/app/env.example.tmpl"),
    ("lean-toolchain", include_str "../lean-toolchain") ]

/-- `my-app` becomes `MY_APP`: the prefix of the application's own environment variables. -/
def envName (name : String) : String :=
  String.map (fun c => if c == '-' then '_' else c.toUpper) name

def fill (name : String) (source : Source) (text : String) : String :=
  text.replace "{{name}}" name |>.replace "{{Name}}" (moduleName name)
    |>.replace "{{NAME}}" (envName name)
    |>.replace "{{lanes_source}}" source.toToml

def run (name : String) (dir : System.FilePath) (source : Source) : IO UInt32 := do
  if isReservedName name then
    IO.eprintln s!"lanes new: '{name}' is reserved (collides with `{moduleName name}`)"
    return 1
  if !validName name then
    IO.eprintln s!"lanes new: '{name}' is not a valid name; use lowercase letters, digits, - and _"
    return 1
  if ← dir.pathExists then
    IO.eprintln s!"lanes new: {dir} already exists"
    return 1
  for (path, contents) in files do
    let target := dir / fill name source path
    if let some parent := target.parent then IO.FS.createDirAll parent
    IO.FS.writeFile target (fill name source contents)
  IO.println s!"Created {dir}. Next:"
  IO.println s!"  cd {dir}"
  IO.println "  lake test"
  IO.println "  lake exe lanes dev"
  return 0

end Lanes.Cli.New
