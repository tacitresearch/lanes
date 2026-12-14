/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesCli.Lint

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

/-! ## Reading a `lakefile.toml`

As much of TOML as `lanes` reads in a lakefile, line by line: table headers, and keys whose values
are strings on one line. Any other line is passed over. -/

namespace Toml

/-- `line` without its comment: from a `#` that is in no string to the end. -/
def uncomment (line : String) : String :=
  String.ofList (go line.toList none [])
where
  /-- The characters left, the quote of the string they are in if any, and those kept. -/
  go : List Char → Option Char → List Char → List Char
    | [], _, acc => acc.reverse
    | '\\' :: c :: cs, some '"', acc => go cs (some '"') (c :: '\\' :: acc)
    | c :: cs, none, acc =>
      if c == '#' then acc.reverse
      else go cs (if c == '"' || c == '\'' then some c else none) (c :: acc)
    | c :: cs, some q, acc => go cs (if c == q then none else some q) (c :: acc)

/-- The text of the string `chars` starts with, a basic one (`"…"`, with `\"` and `\\`) or a
literal one (`'…'`), and the characters after it; `none` when `chars` starts with no string, or
one with another escape. -/
def string? (chars : List Char) : Option (String × List Char) :=
  match chars with
  | '\'' :: rest =>
    match rest.dropWhile (· != '\'') with
    | _ :: after => some (String.ofList (rest.takeWhile (· != '\'')), after)
    | [] => none
  | '"' :: rest => basic rest []
  | _ => none
where
  basic : List Char → List Char → Option (String × List Char)
    | [], _ => none
    | '"' :: after, acc => some (String.ofList acc.reverse, after)
    | '\\' :: '"' :: cs, acc => basic cs ('"' :: acc)
    | '\\' :: '\\' :: cs, acc => basic cs ('\\' :: acc)
    | '\\' :: _, _ => none
    | c :: cs, acc => basic cs (c :: acc)

def blank (c : Char) : Bool := c == ' ' || c == '\t'

/-- The key and value of a line `key = "value"`, the key bare or quoted, with a comment or not
after it; `none` for a header, a value that is not a string, or anything else. -/
def keyString? (line : String) : Option (String × String) := do
  let chars := (uncomment line).toList.dropWhile blank
  let (key, rest) ← match chars with
    | '"' :: _ | '\'' :: _ => string? chars
    | _ =>
      let key := chars.takeWhile fun c => c != '=' && !blank c
      some (String.ofList key, chars.drop key.length)
  let '=' :: rest := rest.dropWhile blank | none
  let (value, after) ← string? (rest.dropWhile blank)
  guard (!key.isEmpty && after.all blank)
  return (key, value)

/-- The header of a line that is a table's, `[name]` or `[[name]]`, without its blanks or comment
(`[[lean_exe]]`); a line of an array that starts with `[` is none. -/
def header? (line : String) : Option String :=
  let chars := ((uncomment line).toList.filter (!blank ·))
  let name := chars.filter (· != '[') |>.filter (· != ']')
  let brackets := chars.length - name.length
  let opens := chars.takeWhile (· == '[') |>.length
  if (opens == 1 || opens == 2) && brackets == 2 * opens && chars.drop (chars.length - opens) == List.replicate opens ']'
      && !name.isEmpty && name.all (fun c => c.isAlphanum || c == '_' || c == '-' || c == '.') then
    some (String.ofList chars)
  else none

/-- Each table of a lakefile, by its header (`""` for the keys before the first), with the keys
in it that have string values, in order. -/
def tables (lakefile : String) : List (String × List (String × String)) :=
  go (lakefile.splitOn "\n") "" [] []
where
  go : List String → String → List (String × String) → List (String × List (String × String)) →
      List (String × List (String × String))
    | [], header, keys, done => (done.reverse ++ [(header, keys.reverse)])
    | line :: rest, header, keys, done =>
      match header? line with
      | some next => go rest next [] ((header, keys.reverse) :: done)
      | none =>
        match keyString? line with
        | some kv => go rest header (kv :: keys) done
        | none => go rest header keys done

end Toml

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
