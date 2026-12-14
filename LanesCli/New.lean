/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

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

def Source.toToml : Source → String
  | .git url rev why =>
    String.join (why.map (s!"# {·}\n")) ++ s!"git = \"{url}\"\nrev = \"{rev}\""
  | .path dir => s!"path = \"{dir}\""

def repository : String := "https://github.com/tacitresearch/lanes"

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

/-- What `pinned` gives for the checkout this executable was built in
(`<checkout>/.lake/build/bin/lanes`), and what to warn of, or `none` if git cannot say. -/
def ofCheckout : IO (Option (Source × List String)) := do
  let some dir := checkoutOf (← IO.appPath) | return none
  unless (← (dir / "Lanes.lean").pathExists) && (← (dir / "LanesCli" / "New.lean").pathExists)
      && (← (dir / ".git").pathExists) do
    return none
  let some commit ← runGit dir ["rev-parse", "HEAD"] | return none
  let tag? ← runGit dir ["describe", "--tags", "--exact-match", "--match", "v*", "HEAD"]
  let released := (← runGit dir ["tag", "--list", "v*"]).isSome
  let onRemote := (← runGit dir ["branch", "--remotes", "--contains", "HEAD"]).isSome
  let dirty := (← runGit dir ["status", "--porcelain", "--untracked-files=no"]).isSome
  return some (pinned tag? commit released, warnings commit onRemote dirty)

/-- The package's name as a `lakefile.toml` gives it: its top-level key `name`, before the first
table (`[[require]]` has a `name` too), quoted with `"` or `'`. It is also the name of the
application's executable that `lanes new` writes. -/
def packageName (lakefile : String) : Option String :=
  let top := (lakefile.splitOn "\n").map (·.trimAscii.toString) |>.takeWhile (!·.startsWith "[")
  top.findSome? fun line =>
    match line.splitOn "=" with
    | [key, value] =>
      let value := value.trimAscii.toString
      let quoted := value.length ≥ 2 && (value.startsWith "\"" && value.endsWith "\""
        || value.startsWith "'" && value.endsWith "'")
      if key.trimAscii.toString == "name" && quoted then
        some ((value.drop 1).dropEnd 1).toString
      else none
    | _ => none

/-- `my-app` becomes `MyApp`: the Lean module name of an application. -/
def moduleName (name : String) : String :=
  String.join ((name.split fun c => c == '-' || c == '_').toList.map fun part =>
    part.toString.capitalize)

/-- Module names reserved by Lean, Lake, Lanes, or the generated application layout: an
application named after a slot (`docs/APP_LAYOUT.md`) would have every file in that slot. -/
def reservedModuleNames : List String :=
  ["Lanes", "Main", "Proofs", "Tests", "Test", "Testing", "Examples", "Semantics",
    "Config", "Schema", "Migrations", "Services", "Domain", "Jobs", "Web", "Model", "Serve",
    "Init", "Std", "Lean", "Lake",
    "Type", "Prop", "Sort"]

def isReservedName (name : String) : Bool :=
  reservedModuleNames.contains (moduleName name)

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
    ("{{Name}}/Schema.lean", include_str "templates/app/Schema.lean.tmpl"),
    ("{{Name}}/Migrations.lean", include_str "templates/app/Migrations.lean.tmpl"),
    ("{{Name}}/Domain.lean", include_str "templates/app/Domain.lean.tmpl"),
    ("{{Name}}/Web.lean", include_str "templates/app/Web.lean.tmpl"),
    ("{{Name}}/Model.lean", include_str "templates/app/Model.lean.tmpl"),
    ("assets/style.css", include_str "templates/app/style.css.tmpl"),
    ("Proofs/Domain.lean", include_str "templates/app/Proofs.lean.tmpl"),
    ("Proofs/Axioms.lean", include_str "templates/app/Axioms.lean.tmpl"),
    ("Tests/Main.lean", include_str "templates/app/Check.lean.tmpl"),
    ("Main.lean", include_str "templates/app/Main.lean.tmpl"),
    ("AGENTS.md", include_str "templates/app/AGENTS.md.tmpl"),
    ("TRUST.md", include_str "templates/app/TRUST.md.tmpl"),
    ("SPEC.md", include_str "templates/app/SPEC.md.tmpl"),
    ("Dockerfile", include_str "templates/app/Dockerfile.tmpl"),
    (".dockerignore", include_str "templates/app/dockerignore.tmpl"),
    (".gitignore", include_str "templates/app/gitignore.tmpl"),
    (".env.example", include_str "templates/app/env.example.tmpl"),
    ("lean-toolchain", include_str "../lean-toolchain") ]

def fill (name : String) (source : Source) (text : String) : String :=
  text.replace "{{name}}" name |>.replace "{{Name}}" (moduleName name)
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
