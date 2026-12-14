/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Std.Data.HashMap
import Std.Data.HashSet
import LanesCli.Generated
import LanesCli.Layers
import LanesCli.Seams
import LanesCli.Toml
import LanesCli.Twins

/-!
# `lanes lint`

Source-level checks of the rules in `AGENTS.md` that can be decided from the text of a project:

- `no-sorry`: no `sorry`, `admit` or `sorryAx`.
- `unproved-listed`: `partial`, `unsafe`, `axiom`, `panic!`, `unreachable!`,
  `@[implemented_by]`, `@[extern]`, `native_decide`, `bv_decide`, `+native` and `ofReduceBool`
  appear only in files `TRUST.md` lists with a line count, and so does every C file, all of
  which is trusted, but C vendored as released, which it lists as third-party with its version
  and checksum.
- `unproved-size`: a file that `TRUST.md` lists as `` `path`, N lines `` has `N`
  lines, so trusted code cannot grow without the list changing; `--fix` rewrites the counts.
- `unproved-total`: the number before `` lines as `lake exe lanes stats` prints it `` in
  `README.md` is the trusted lines `lanes stats` counts, to the nearest thousand; `--fix`
  rewrites it. A README that names
  `lake exe lanes stats` with no total before it, on one line, is a finding.
- `layering`: files that import Mathlib or CSLib (which an application may use for
  its own proofs, and Lanes does not) or a proof module (`Lanes.Proofs`,
  `App.Proofs`) live in a proof directory, one named `…Proofs` included, or are named
  `…Proofs.lean`, so executable code never links them. An application's tests (`Tests/`) import
  no proof module, so `lake test` builds no proof. An application's slots (`appLayerOf`) import
  only the slots below them (`AppLayer.mayImport`): `Schema` and `Migrations` no `Domain` or
  `Web`, `Domain` no `Web`, and nothing but `Model` (and proofs and tests) imports `Model`; a
  file in no slot is part of each slot that imports it (`throughNoSlot`), so no path around the
  rule is open. In
  Lanes itself, also: each module of `Lanes/` imports modules of Lanes only from its own package
  and the packages it requires (`LanesCli/Layers.lean`), so each layer builds without the ones
  above it, and the core never imports a service (`Lanes/Services/`).
- `links`: every repository path written in backquotes exists (`a/{b,c}.lean` names two), in a
  Markdown file at the root or under `docs/`, in every `README.md`, and in the comments of every
  Lean file. A file in a package of its own (an example) may also name paths from that package's
  directory.
- `quoted`: a code block of one of those Markdown files whose opening fence names a file after its
  language (```` ```lean examples/tutorial/Potluck/Schema.lean ````) is a run of consecutive lines
  of that file, so a doc that quotes code cannot drift from it.
- `claims`: every axiom gate (`#guard_msgs in #print axioms` outside comments and before any
  `#exit`, in a file named `Axioms.lean` or in a directory `Axioms`) expects, in the docstring
  `#guard_msgs` reads, Lean's answer about its name with only the three standard axioms, and its
  file is a root or under a glob of its package's lakefile. Where there is a `TRUST.md`,
  every name a line gives after `proved:` is in an axiom gate by its full name, and every quoted
  `TRUST.md` title after `rests on:` exists in `TRUST.md`.
- `seams`: no arm and no `catch` that takes every case in a seam, which is a file in a directory
  `IO`.
- `block-discarded`: no `.block` is made a `toBaseIO` or a `toIO'`, or sits in a `try` whose
  handler gives `()`: shapes whose wait the compiler can drop (issue #583).
- `twins`, in Lanes itself: under `Lanes/` and `examples/`, no declaration beside one of its
  namespace named as its replacement (`step` and `stepTyped`: `LanesCli/Twins.lean` has the
  affixes), and under `Lanes/` no comment with `legacy`, `deprecated` or `kept for`.
- `oracles`, where there is an `oracles/README.md`: its tables name a reference for each folder
  of `oracles/`, and an oracle, or why there is none, for each module of `Lanes/Lib/` and
  `Lanes/Web/`, each model of `Lanes/Outside/` and each module of `Lanes/Services/` that is not a
  proof or IO; every module and path they name exists.
- `pure-no-io`: in pure `Lanes/` modules (outside `**/IO/**`, `Testing`, and the 9-file handle/crypto
  allow-list) and pure downstream application layers (`Config`, `Schema`, `Migrations`, `Domain`,
  `Web`, `Model`), forbids `Std.Async` and `IO` imports and `IO` (other than `IO.Error`),
  `BaseIO`, `EIO`, `Async`, `Mutex`, `Promise`, `ST`, `runST`, and `assert!`.
- `concurrency-surface`: outside tests and the fixed allow-list of runtime and service `**/IO/**`
  modules (`concurrencySurfaceAllowed`), no module uses `CloseableChannel`, `Std.Sync.Channel`,
  `Std.Channel`, or `.dedicated`.
- `no-silent-adapter`, in Lanes itself: under `Lanes/` outside `Testing`, no declaration or field
  default (`:=`) silently returns `pure .unknown`.
- `no-env-lookup`: outside tests, benchmarks, CLI tools, downstream `Main.lean` entrypoints, and
  the 3 OS-boundary library files, no module calls `IO.getEnv` directly (use
  `Lanes.Environment.load`).
- `module-system`, in Lanes itself: every file in `Lanes.lean` and `Lanes/` begins with `module`.
- `include-str-tracked`: every `include_str` target exists and is covered by an `input_file` or
  `input_dir` plus `@/` `needs` in its enclosing `lakefile`.
- `vacuity-witness`: every proof or test file declaring a model-check `always` property also
  declares at least one `.sometimes` vacuity witness.
- `eager-lift`: no `(← …)` inside `do` in the right operand of `&&`/`||` or in a branch of a
  term-level `if`/`match`, where it is lifted to the start of the statement and runs before the
  guard on its left is checked (`eagerLifts`).
- `bounded-check-search`: downstream application test files calling `Check.search` pass an explicit
  `states_max` bound.

Comments and string literals are ignored where code is checked. `proved-runs` reads built modules via `lake exe lanesReach` (`LanesReach/Main.lean`).
-/

namespace Lanes.Cli.Lint

structure Finding where
  file : System.FilePath
  line : Nat
  rule : String
  message : String

private inductive ScanFrame where
  | interpString
  | interpBrace (depth : Nat)

/-- The text of `src` as its code and its comments, each with line breaks kept and spaces where
the other is. Of a string or character literal only the quotes are code; expressions inside
`s!"...{expr}..."` stay code; the delimiters of comments are in neither. -/
def splitComments (src : String) : String × String := Id.run do
  let mut code : Array Char := #[]
  let mut notes : Array Char := #[]
  let mut depth := 0          -- nesting depth of block comments
  let mut inLine := false     -- inside a line comment
  let mut inString := false
  let mut rawHashes : Option Nat := none  -- `some n` inside a Lean raw string literal `r###"..."###`
  let mut frames : Array ScanFrame := #[]
  let mut skip := 0           -- characters already handled
  let chars := src.toList.toArray
  for h : k in [0:chars.size] do
    let c := chars[k]
    let next := chars[k + 1]?
    let prev := if k > 0 then chars[k - 1]? else none
    let blank := if c == '\n' then '\n' else ' '
    let mut isCode := false
    let mut isNote := false
    let inInterpStr := match frames.back? with | some .interpString => true | _ => false
    if skip > 0 then
      skip := skip - 1
    else if inLine then
      if c == '\n' then inLine := false
      isNote := true
    else if depth > 0 then
      if c == '/' && next == some '-' then
        depth := depth + 1
        skip := 1
      else if c == '-' && next == some '/' then
        depth := depth - 1
        skip := 1
      else isNote := true
    else if let some hashes := rawHashes then
      if c == '"' then
        let mut closing := true
        for j in [0:hashes] do
          if chars[k + 1 + j]? != some '#' then closing := false
        if closing then
          skip := hashes
          rawHashes := none
          isCode := true
    else if inString then
      if c == '\\' then skip := 1
      else if c == '"' then
        inString := false
        isCode := true
    else if inInterpStr then
      if c == '\\' then skip := 1
      else if c == '"' then
        frames := frames.pop
        isCode := true
      else if c == '{' then
        frames := frames.push (.interpBrace 1)
        isCode := true
    else if c == '-' && next == some '-' then
      inLine := true
      skip := 1
    else if c == '/' && next == some '-' then
      depth := 1
      skip := 1
    else if c == 'r' && (next == some '#' || next == some '"')
        && prev.all (fun p => !(p.isAlphanum || p == '_' || p == '\'')) then
      let mut hashes := 0
      while chars[k + 1 + hashes]? == some '#' do
        hashes := hashes + 1
      if chars[k + 1 + hashes]? == some '"' then
        rawHashes := some hashes
        skip := hashes + 1
        isCode := true
      else
        isCode := true
    else if (c == 's' || c == 'm' || c == 'f') && next == some '!' && chars[k + 2]? == some '"'
        && prev.all (fun p => !(p.isAlphanum || p == '_' || p == '\'')) then
      frames := frames.push .interpString
      skip := 2
      isCode := true
    else if c == '"' then
      inString := true
      isCode := true
    else if c == '\'' && next == some '\\' && chars[k + 3]? == some '\'' then
      skip := 3
      isCode := true
    else if c == '\'' && chars[k + 2]? == some '\'' then
      skip := 2
      isCode := true
    else
      if c == '{' then
        if let some (.interpBrace d) := frames.back? then
          frames := frames.pop.push (.interpBrace (d + 1))
      else if c == '}' then
        if let some (.interpBrace d) := frames.back? then
          if d ≤ 1 then frames := frames.pop
          else frames := frames.pop.push (.interpBrace (d - 1))
      isCode := true
    code := code.push (if isCode then c else blank)
    notes := notes.push (if isNote then c else blank)
  return (String.ofList code.toList, String.ofList notes.toList)

/-- Replace comments and string literals by spaces, keeping line breaks, so that later checks
see only code. -/
def stripCommentsAndStrings (src : String) : String :=
  (splitComments src).1

def isWordChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '.' || c == '!' || c == '?' || c == '\''

def isStrictWordChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '!' || c == '?' || c == '\''

def hasWordWith (wordChar : Char → Bool) (line word : String) : Bool :=
  (line.splitOn word).length > 1 && Id.run do
    let parts := line.splitOn word
    let mut found := false
    for k in [0:parts.length - 1] do
      let before := parts[k]!.toList.getLast?
      let after := parts[k + 1]!.toList.head?
      let startsOk := before.all (!wordChar ·)
      -- `panic!` ends in `!`, so only letters and digits continue it; `panic` must not match `panic!`.
      let endsOk := after.all fun c =>
        !(c.isAlphanum || c == '_' || c == '\'' || (!word.endsWith "!" && (c == '!' || c == '?')))
      if startsOk && endsOk then found := true
    return found

def hasWord (line word : String) : Bool :=
  hasWordWith isWordChar line word

def hasStrictWord (line word : String) : Bool :=
  hasWordWith isStrictWordChar line word

def afterClosing (s : List Char) : List Char :=
  s.dropWhile fun c => c == ' ' || c == '\n' || c == ')'

def dropsCaught (s : List Char) : Bool :=
  let ws := fun c => c == ' ' || c == '\n' || c == '\t'
  let s := s.dropWhile ws
  let rest := (s.dropWhile fun c => c.isAlphanum || c == '_' || c == '\'').dropWhile ws
  match rest with
  | '=' :: '>' :: body =>
    let body := String.ofList (body.dropWhile ws)
    body.startsWith "pure ()" || body.startsWith "return ()"
  | _ => false

def skipGroup : Nat → List Char → List Char
  | _, [] => []
  | depth, '(' :: rest => skipGroup (depth + 1) rest
  | depth, ')' :: rest => if depth ≤ 1 then rest else skipGroup (depth - 1) rest
  | depth, _ :: rest => skipGroup depth rest

/-- `s` past a named argument `(prio := …)` it starts with, after spaces. -/
def afterNamed (s : List Char) : List Char :=
  let s := s.dropWhile (· == ' ')
  if s.take 5 == "(prio".toList then skipGroup 0 s else s

/-- `block-discarded`: the lines, from 1, of a `.block` whose wait the compiler can drop (issue
#583), and some that keep it: one made a `toBaseIO` or a `toIO'`, or one in a `try` on its line
or the line before whose handler gives `()`. -/
def discardedBlocks (code : String) : List Nat := Id.run do
  let pieces := (code.splitOn ".block").toArray
  let mut found := #[]
  let mut line := 1
  for k in [0:pieces.size - 1] do
    let before := pieces[k]!
    let after := pieces[k + 1]!.toList
    line := line + Seams.newlines before
    if after.head?.any fun c => c.isAlphanum || c == '_' || c == '\'' then continue
    let rest := afterClosing (afterNamed after)
    let rest := match rest with
      | '|' :: '>' :: r => afterClosing r
      | r => r
    let made := String.ofList (rest.take 9) == ".toBaseIO" || String.ofList (rest.take 6) == ".toIO'"
    let near := " ".intercalate ((before.splitOn "\n").reverse.take 2)
    let ahead := "\n".intercalate ((String.ofList after).splitOn "\n" |>.take 3)
    let handler := match ahead.splitOn "catch" with
      | _ :: h :: _ => dropsCaught h.toList
      | _ => false
    if made || (hasWord near "try" && handler) then found := found.push line
  return found.toList

def trustedWords : List String :=
  ["partial", "unsafe", "axiom", "panic!", "panic", "panicWithPos", "unreachable!", "implemented_by",
    "extern", "native_decide", "bv_decide", "+native", "dbg_trace", "dbgTrace", "debug.skipKernelTC"]

def strictTrustedWords : List String :=
  ["panic!", "panic", "panicWithPos", "unreachable!", "native_decide", "bv_decide", "ofReduceBool",
    "ofReduceNat", "trustCompiler", "dbg_trace", "dbgTrace", "debug.skipKernelTC"]

def occurs (line part : String) : Bool :=
  (line.splitOn part).length > 1

def proofDirs : List String :=
  ["Semantics", "Proofs", "Examples", "LanesTests", "Tests", "Test"]

def isProofFile (file : System.FilePath) : Bool :=
  file.components.any fun part =>
    proofDirs.contains part || part.endsWith "Proofs" || part.endsWith "Proofs.lean"
      || proofDirs.any fun dir => part == dir ++ ".lean"

/-- `file` relative to `root`, handling trailing `/` on `root`. -/
def relativeTo (root file : System.FilePath) : String :=
  let base := (root.toString.dropEndWhile (· == '/')).toString
  let stripped :=
    if base.isEmpty then file.toString
    else if file.toString.startsWith (base ++ "/") then
      (file.toString.dropPrefix (base ++ "/")).toString
    else file.toString
  (stripped.dropWhile (· == '/')).toString

def splitWords (s : String) : List String :=
  (s.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != "")

def isImportLine (t : String) : Bool :=
  let toks := splitWords t
  match toks with
  | "import" :: _ :: _ => true
  | "public" :: "import" :: _ :: _ => true
  | "private" :: "import" :: _ :: _ => true
  | "meta" :: "import" :: _ :: _ => true
  | "all" :: "import" :: _ :: _ => true
  | "public" :: "meta" :: "import" :: _ :: _ => true
  | "private" :: "meta" :: "import" :: _ :: _ => true
  | _ => false

def importedModule? (line : String) : Option String :=
  (splitWords line).getLast?

def importsForbidden (line : String) : Bool :=
  match importedModule? line with
  | some module =>
    module == "Mathlib" || module.startsWith "Mathlib."
      || module == "Cslib" || module.startsWith "Cslib."
  | none => false

def importsProofModule (downstream : Bool) (line : String) : Bool :=
  match importedModule? line with
  | some module =>
    let parts := module.splitOn "."
    parts.any (fun part => part == "Semantics" || part.endsWith "Proofs")
      || (downstream && (module == "Lanes.Proof" || module.startsWith "Lanes.Proof."
          || parts.any (·.endsWith "Sound")))
  | none => false

def isTestFile (file : System.FilePath) : Bool :=
  file.components.any fun part =>
    part == "Test" || part == "Tests" || part == "LanesTests" || part == "Testing" || part == "Examples"
      || part == "Check.lean" || part.endsWith "Testing.lean"

/-- Whether `relative` is a test of an application: a file under a `Test` or `Tests` directory
outside Lanes' own library and tests. -/
def isAppTestFile (relative : String) : Bool :=
  !(relative == "Lanes.lean" || relative.startsWith "Lanes/" || relative.startsWith "LanesTests/")
    && (relative.splitOn "/").dropLast.any fun part => part == "Test" || part == "Tests"

def importsTestModule (line : String) : Bool :=
  match importedModule? line with
  | some module =>
    module == "Test" || module.startsWith "Test."
      || module == "Tests" || module.startsWith "Tests."
      || module == "LanesTests" || module.startsWith "LanesTests."
      || module == "Lanes.Testing" || module.startsWith "Lanes.Testing."
  | none => false

inductive AppLayer where
  | config | schema | migrations | services | domain | jobs | web | model | serve
  deriving DecidableEq, Repr

def AppLayer.name : AppLayer → String
  | .config => "Config"
  | .schema => "Schema"
  | .migrations => "Migrations"
  | .services => "Services"
  | .domain => "Domain"
  | .jobs => "Jobs"
  | .web => "Web"
  | .model => "Model"
  | .serve => "Serve"

def isDbDriver (module : String) : Bool :=
  module == "Lanes.Services.Postgres" || module.startsWith "Lanes.Services.Postgres."
    || module == "Lanes.Services.Sqlite" || module.startsWith "Lanes.Services.Sqlite."

/-- The slot named `name`, a directory or a file without `.lean`. -/
def AppLayer.named? : String → Option AppLayer
  | "Config" => some .config
  | "Schema" => some .schema
  | "Migrations" => some .migrations
  | "Services" => some .services
  | "Domain" => some .domain
  | "Jobs" => some .jobs
  | "Web" => some .web
  | "Model" => some .model
  | "Serve" => some .serve
  | _ => none

/-- The `docs/APP_LAYOUT.md` slot of a file of an application, by its `path` inside its package:
the part right under the application's directory, a file (`MyApp/Domain.lean`) or a directory
(`MyApp/Web/Auth.lean`), so `MyApp/Web/Model/Form.lean` is of `Web`. None for Lanes itself,
proofs, tests, or a file at the package's top (`Main.lean`). -/
def appLayerOf (path : String) : Option AppLayer :=
  if path.startsWith "Lanes/" || path == "Lanes.lean" || path.startsWith "LanesCli/"
      || isProofFile path || isTestFile path then
    none
  else
    match path.splitOn "/" with
    | _ :: slot :: rest => AppLayer.named? (if rest.isEmpty then (slot.dropSuffix ".lean").toString else slot)
    | _ => none

/-- The path inside its package of the module `module`. -/
def modulePath (module : String) : String :=
  "/".intercalate (module.splitOn ".") ++ ".lean"

/-- The slot of an imported module, as of its file (`appLayerOf`), so a module is in one slot
whether it imports or is imported. Whether the module is the application's own is the caller's
to say (`checkFile` looks for its file in the package). -/
def importedAppLayer? (module : String) : Option AppLayer :=
  if module == "Lanes" || module.startsWith "Lanes." then none
  else appLayerOf (modulePath module)

/-- Whether a module of slot `p` may import one of slot `q`: `Schema` sees no commands,
`Domain` no routes, and nothing the binary links sees `Model`, which the proofs and the tests
import. -/
def AppLayer.mayImport : AppLayer → AppLayer → Bool
  | .config, .config => true
  | .config, _ => false
  | .schema, q => q == .config || q == .schema || q == .services
  | .migrations, q => q == .schema
  | .services, q => q == .config || q == .schema || q == .services
  | .domain, q => q == .config || q == .schema || q == .services || q == .domain
  | .jobs, q => q == .config || q == .schema || q == .services || q == .domain || q == .jobs
  | .web, q => q != .serve && q != .model
  | .model, q => q != .serve
  | .serve, q => q != .model

/-- What is wrong with an import `line` of a module of slot `src`; `dst` is the slot of the
imported module when it is the application's own. -/
def appLayerViolation (src : AppLayer) (dst : Option AppLayer) (line : String) : Option String :=
  match importedModule? line with
  | none => none
  | some module =>
    if isDbDriver module then
      some (s!"a `{src.name}` module must stay store-generic and may not import a database driver "
        ++ "(docs/APP_LAYOUT.md)")
    else if module == "Main" || module.startsWith "Main." then
      some s!"a `{src.name}` module may not import `Main` (docs/APP_LAYOUT.md)"
    else if (module == "Lanes.Web" || module.startsWith "Lanes.Web.")
        && (src == .config || src == .schema || src == .migrations || src == .domain
          || src == .jobs) then
      some s!"a `{src.name}` module may not import `Lanes.Web` (docs/APP_LAYOUT.md)"
    else
      match dst with
      | some dst =>
        if src.mayImport dst then none
        else some s!"a `{src.name}` module may not import `{dst.name}` (docs/APP_LAYOUT.md)"
      | none => none

/-- The import lines that a module of the package whose modules are under `base` reaches through
`module`, a module of that package in no slot, with the chain of modules to each: a file in no slot
(`MyApp/Util.lean`) is part of each slot that imports it, so its imports, and those of the
modules in no slot it imports, are checked as the importer's. Each module is read once, so an
import cycle ends. -/
def throughNoSlot (base : System.FilePath) (module : String) :
    IO (List (String × List String)) := do
  let mut visited : Std.HashSet String := {}
  let mut work : List (String × List String) := [(module, [module])]
  let mut found : Array (String × List String) := #[]
  repeat
    match work with
    | [] => break
    | (cur, chain) :: rest =>
      work := rest
      if visited.contains cur then continue
      visited := visited.insert cur
      let code := stripCommentsAndStrings (← IO.FS.readFile (base / modulePath cur))
      for text in code.splitOn "\n" do
        let t := text.trimAscii.toString
        unless isImportLine t do continue
        found := found.push (t, chain)
        if let some next ← ownNoSlot? base t then
          unless visited.contains next do work := work ++ [(next, chain ++ [next])]
  return found.toList
where
  /-- The module an import `line` names when it is of the package and in no slot, and not of
  Lanes, a proof or a test (each of which is checked at the import itself). -/
  ownNoSlot? (base : System.FilePath) (line : String) : IO (Option String) := do
    let some module := importedModule? line | return none
    let path := modulePath module
    if module == "Lanes" || module.startsWith "Lanes." || (importedAppLayer? module).isSome
        || isProofFile path || isTestFile path then
      return none
    return if ← (base / path).pathExists then some module else none

/-- The lines of `code`, the text of the file `path` without comments, where a catch-all is in a
seam (`**/IO/**`). -/
def seamCatchAlls (path code : String) : List Nat :=
  if Seams.inIO path then Seams.catchAlls code else []

/-- Shell-handle interfaces and OS crypto bindings allowed outside `IO/` directories under `Lanes/`. -/
def pureNoIoAllowed : List String := [
  "Lanes/Db/Backend.lean",
  "Lanes/Db/Store.lean",
  "Lanes/Lib/Crypto/Native.lean",
  "Lanes/Lib/Crypto/Random.lean",
  "Lanes/Lib/Log.lean",
  "Lanes/Runtime/LoopPlace.lean",
  "Lanes/Web/CoresTypes.lean",
  "Lanes/Web/Http/Ops.lean",
  "Lanes/Web/Http/SigV4.lean"
]

/-- Re-export umbrella modules under `Lanes/` allowed to `public import` `IO/` modules. -/
def ioReexportUmbrellas : List String :=
  "Lanes/Services.lean" :: Layers.productionEntries

/-- Whether `relative` is a pure `Lanes/` module subject to `pure-no-io`. -/
def isPureLanesModule (relative : String) : Bool :=
  relative.startsWith "Lanes/"
    && !Seams.inIO relative
    && !isTestFile relative
    && !pureNoIoAllowed.contains relative

def AppLayer.isPure : AppLayer → Bool
  | .config | .schema | .migrations | .domain | .web | .model => true
  | .services | .jobs | .serve => false

def isPureCheckedModule (relative : String) (layer : Option AppLayer) : Bool :=
  isPureLanesModule relative || (!Seams.inIO relative && layer.any AppLayer.isPure)

private def hasNonErrorIO (line : String) : Bool :=
  (line.splitOn "IO").length > 1 && Id.run do
    let parts := line.splitOn "IO"
    let mut found := false
    for k in [0:parts.length - 1] do
      let before := parts[k]!.toList.getLast?
      let afterStr := parts[k + 1]!
      let after := afterStr.toList.head?
      let startsOk := before.all (!isWordChar ·)
      let endsOk := after.all fun c =>
        !(c.isAlphanum || c == '_' || c == '\'' || c == '!' || c == '?')
      let isIoError := afterStr.startsWith ".Error"
        && (afterStr.drop 6).toString.toList.head?.all (!isStrictWordChar ·)
      if startsOk && endsOk && !isIoError then found := true
    return found

def pureIoViolation? (relative text : String) : Option String :=
  let scope := if relative.startsWith "Lanes/" then "pure `Lanes/` module" else "pure application module"
  let t := text.trimAscii.toString
  if isImportLine t then
    match importedModule? t with
    | some mod =>
      if mod == "Std.Async" || mod.startsWith "Std.Async." then
        some s!"import `{mod}` in {scope} (move IO/Async logic into `IO/`)"
      else if !ioReexportUmbrellas.contains relative && (mod.splitOn ".").contains "IO" then
        some s!"import `{mod}` in {scope} (pure modules may not import `IO/`)"
      else none
    | none => none
  else if hasStrictWord text "assert!" then
    some s!"`assert!` in {scope} (express invariants in types/theorems; keep `assert!` at `IO/` boundaries)"
  else
    match ["BaseIO", "EIO", "Async", "Mutex", "Promise", "ST", "runST"].find? (hasStrictWord text ·) with
    | some tok => some s!"`{tok}` in {scope} (move IO closures/handles into `IO/`)"
    | none =>
      if hasNonErrorIO text then
        some s!"`IO` in {scope} (move IO closures/handles into `IO/`)"
      else none

/-- Library `**/IO/**` files permitted to read process environment variables via `IO.getEnv`. -/
def envLookupAllowed : List String := [
  "Lanes/Runtime/IO/Environment.lean",
  "Lanes/Lib/Net/IO/Tls.lean",
  "Lanes/Services/Postgres/IO/Engine.lean"
]

def isEnvLookupChecked (relative : String) : Bool :=
  let isDownstreamMain :=
    !(relative == "Lanes.lean" || relative.startsWith "Lanes/")
      && (System.FilePath.mk relative).fileName == some "Main.lean"
  !isTestFile relative
    && !isDownstreamMain
    && !relative.startsWith "LanesTests/"
    && !relative.startsWith "LanesCli/"
    && !relative.startsWith "LanesReach/"
    && !relative.startsWith "bench/"
    && !envLookupAllowed.contains relative

/-- Library `**/IO/**` files permitted to spawn `.dedicated` OS threads or use `CloseableChannel` /
`Std.Channel` / `Std.Sync.Channel`. -/
def concurrencySurfaceAllowed : List String :=
  [ "Lanes/Runtime/IO/Runner.lean",
    "Lanes/Db/IO/Backend.lean",
    "Lanes/Db/IO/Prune.lean",
    "Lanes/Web/IO/Cores.lean",
    "Lanes/Web/IO/Cores/LogRing.lean",
    "Lanes/Web/IO/Cores/Offload.lean",
    "Lanes/Web/IO/Jobs.lean",
    "Lanes/Web/IO/Live.lean",
    "Lanes/Services/Postgres/IO/Database.lean",
    "Lanes/Services/Postgres/IO/Engine.lean",
    "Lanes/Services/Redis/IO/Subscriber.lean" ]

def isConcurrencyChecked (relative : String) : Bool :=
  !isTestFile relative
    && !relative.startsWith "LanesTests/"
    && !relative.startsWith "LanesCli/"
    && !relative.startsWith "LanesReach/"
    && !concurrencySurfaceAllowed.contains relative

private def hasQualifiedToken (line tok : String) : Bool :=
  (line.splitOn tok).length > 1 && Id.run do
    let parts := line.splitOn tok
    let mut found := false
    for k in [0:parts.length - 1] do
      let before := parts[k]!.toList.getLast?
      let after := parts[k + 1]!.toList.head?
      if before.all (!isWordChar ·) && after.all (!isStrictWordChar ·) then
        found := true
    return found

private def hasDotToken (line tok : String) : Bool :=
  (line.splitOn tok).length > 1 && Id.run do
    let parts := line.splitOn tok
    let mut found := false
    for k in [0:parts.length - 1] do
      let before := parts[k]!.toList.getLast?
      let after := parts[k + 1]!.toList.head?
      if before != some '.' && after.all (!isStrictWordChar ·) then
        found := true
    return found

def concurrencyViolation? (text : String) : Option String :=
  let hit :=
    if hasStrictWord text "CloseableChannel" then some "CloseableChannel"
    else if hasQualifiedToken text "Std.Sync.Channel" then some "Std.Sync.Channel"
    else if hasQualifiedToken text "Std.Channel" then some "Std.Channel"
    else if hasDotToken text ".dedicated" then some ".dedicated"
    else none
  hit.map fun tok =>
    s!"`{tok}` outside the runtime/service concurrency allowlist (`concurrencySurfaceAllowed`)"

def isSilentAdapterChecked (relative : String) : Bool :=
  (relative == "Lanes.lean" || relative.startsWith "Lanes/")
    && !isTestFile relative

private def hasPureUnknown (s : String) : Bool :=
  (s.splitOn "pure").length > 1 && Id.run do
    let parts := s.splitOn "pure"
    let mut found := false
    for k in [0:parts.length - 1] do
      let before := parts[k]!.toList.getLast?
      let rest := parts[k + 1]!.toList
      if before.all (!isStrictWordChar ·) && (rest.head?.any Char.isWhitespace) then
        let rest := rest.dropWhile fun c => c.isWhitespace || c == '('
        if String.ofList (rest.take 8) == ".unknown"
            && (rest.drop 8).head?.all (!isStrictWordChar ·) then
          found := true
    return found

def silentAdapterViolation? (prev? : Option String) (text : String) : Option String :=
  let trimmed := text.trimAscii.toString
  if trimmed.startsWith "|" then none
  else
    let hit :=
      match trimmed.splitOn ":=" with
      | _ :: rhs :: more => hasPureUnknown (":=".intercalate (rhs :: more))
      | _ =>
        match prev? with
        | some p =>
          let pt := p.trimAscii.toString
          !pt.startsWith "|" && pt.endsWith ":=" && hasPureUnknown trimmed
        | none => false
    if hit then
      some "silent `pure .unknown` default in `Lanes/` (require explicit adapter or dependent `Empty.elim` default)"
    else none

/-- The directory, relative to `root`, of the package `relative` is in: the nearest one with a
lakefile, or `root` (`""`). -/
def packageDir (root : System.FilePath) (relative : String) : IO String := do
  let parts := relative.splitOn "/"
  for k in (List.range parts.length).reverse do
    let dir := "/".intercalate (parts.take k)
    if ← (root / dir / "lakefile.toml").pathExists then return dir
    if ← (root / dir / "lakefile.lean").pathExists then return dir
  return ""

/-- The directory, relative to the package at `dir`, its modules are in: the `srcDir` its
`lakefile.toml` gives, `""` for none (and for a `lakefile.lean`, whose Lean `lanes` does not read). -/
def srcDirOf (dir : System.FilePath) : IO String := do
  let some text ← Generated.readIfExists (dir / "lakefile.toml") | return ""
  let given := (Toml.tables text).head?.bind fun (header, keys) =>
    if header.isEmpty then keys.lookup "srcDir" else none
  let parts := ((given.getD "").splitOn "/").filter fun p => !p.isEmpty && p != "."
  return "/".intercalate parts

/-- `trusted` is the files `TRUST.md` lists with a line count. With the findings, the lines of
the file's catch-alls at a seam. -/
def checkFile (root file : System.FilePath) (trusted : List String) (fullLanesRepo : Bool := false) :
    IO (List Finding × String × List Nat) := do
  let src ← IO.FS.readFile file
  let relative := relativeTo root file
  let listed := trusted.contains relative
  let code := stripCommentsAndStrings src
  let mut findings : List Finding := []
  let inLanesLib := relative == "Lanes.lean" || relative.startsWith "Lanes/"
  if fullLanesRepo && inLanesLib && (splitWords code).head? != some "module" then
    findings := ⟨relative, 1, "module-system",
      "library modules under `Lanes/` must begin with `module`"⟩ :: findings
  for line in discardedBlocks code do
    findings := ⟨relative, line, "block-discarded",
      "a `.block` made a `toBaseIO` or a `toIO'`, or in a `try` whose handler gives `()`, may not wait "
        ++ "(issue #583): wait with `IO.wait (← x.asTask)` and match on the `Except` it gives"⟩ :: findings
  let bytes := code.toUTF8
  let inFile := fun (words : List String) => words.filter (Generated.occursIn ·.toUTF8 bytes)
  let unproved := inFile ["sorry", "admit", "sorryAx"]
  let trustedHere := if listed then [] else inFile (trustedWords ++ ["ofReduceBool", "ofReduceNat", "trustCompiler"])
  let pkg ← packageDir root relative
  let src ← srcDirOf (root / pkg)
  -- The path of the file as a module's, under its package's `srcDir`.
  let inPackage := if pkg.isEmpty then relative else (relative.drop (pkg.length + 1)).toString
  let inPackage := if src.isEmpty then inPackage else (inPackage.dropPrefix s!"{src}/").toString
  let base := root / pkg / src
  let layer := appLayerOf inPackage
  -- The slot of an imported module of this package; a module of another package has none.
  let ownLayer := fun (t : String) => do
    match importedModule? t with
    | some module =>
      if ← (base / modulePath module).pathExists then return importedAppLayer? module
      else return none
    | none => return none
  let checkPureIo := isPureCheckedModule relative layer
  let checkEnvLookup := isEnvLookupChecked relative && Generated.occursIn "IO.getEnv".toUTF8 bytes
  let checkConcurrency := isConcurrencyChecked relative
    && ["CloseableChannel", "Std.Sync.Channel", "Std.Channel", ".dedicated"].any
        (Generated.occursIn ·.toUTF8 bytes)
  let checkSilentAdapter := isSilentAdapterChecked relative
    && Generated.occursIn ".unknown".toUTF8 bytes
  let codeLines := (code.splitOn "\n").toArray
  for h : k in [0:codeLines.size] do
    let text := codeLines[k]
    let line := k + 1
    for word in unproved do
      if (if word == "admit" then hasWord text word else hasStrictWord text word)
          || (word == "sorryAx" && occurs text word) then
        findings := ⟨relative, line, "no-sorry", s!"`{word}` is not allowed"⟩ :: findings
    for word in trustedHere do
      let hit := if strictTrustedWords.contains word then hasStrictWord text word else hasWord text word
      if hit || ((word == "ofReduceBool" || word == "ofReduceNat" || word == "trustCompiler") && occurs text word) then
        findings := ⟨relative, line, "unproved-listed",
          s!"`{word}` in a file that TRUST.md does not list with its line count"⟩
          :: findings
    if checkPureIo then
      if let some msg := pureIoViolation? relative text then
        findings := ⟨relative, line, "pure-no-io", msg⟩ :: findings
    if checkEnvLookup && hasQualifiedToken text "IO.getEnv" then
      findings := ⟨relative, line, "no-env-lookup",
        "`IO.getEnv` in production logic: load configuration once via `Lanes.Environment.load` and pass a typed `Config`"⟩
        :: findings
    if checkConcurrency then
      if let some msg := concurrencyViolation? text then
        findings := ⟨relative, line, "concurrency-surface", msg⟩ :: findings
    if checkSilentAdapter then
      let prev? := if k > 0 then codeLines[k - 1]? else none
      if let some msg := silentAdapterViolation? prev? text then
        findings := ⟨relative, line, "no-silent-adapter", msg⟩ :: findings
    if isAppTestFile relative then
      let t := text.trimAscii.toString
      if isImportLine t && importsProofModule true t then
        findings := ⟨relative, line, "layering",
          "a test may not import a proof module: `lake test` would build the proofs, and a broken "
            ++ "proof would stop the tests; import what both use from the application's `Model` "
            ++ "(docs/APP_LAYOUT.md)"⟩ :: findings
    if !isProofFile relative then
      let t := text.trimAscii.toString
      let downstream := !(relative == "Lanes.lean" || relative.startsWith "Lanes/")
      if isImportLine t then
        if importsForbidden t then
          findings := ⟨relative, line, "layering",
            "Mathlib and CSLib may only be imported from proof files"⟩ :: findings
        else if importsProofModule downstream t then
          findings := ⟨relative, line, "layering",
            "a proof module imported from executable code links the proofs into the binary"⟩
              :: findings
        else if !isTestFile relative && importsTestModule t then
          findings := ⟨relative, line, "layering",
            "a test module imported from executable code links tests into the binary"⟩
              :: findings
        else if let some src := layer then
          if let some msg := appLayerViolation src (← ownLayer t) t then
            findings := ⟨relative, line, "layering", msg⟩ :: findings
          else if let some module ← throughNoSlot.ownNoSlot? base t then
            -- The first import the module in no slot leads to that the slot may not make.
            for (reached, chain) in ← throughNoSlot base module do
              if let some msg := appLayerViolation src (← ownLayer reached) reached then
                findings := ⟨relative, line, "layering",
                  s!"through `{" → ".intercalate chain}`, in no slot: {msg}"⟩ :: findings
                break
        else if downstream && !isTestFile relative && !relative.startsWith "LanesCli/"
            && !relative.startsWith "LanesReach/" then
          if (← ownLayer t) == some .model then
            findings := ⟨relative, line, "layering",
              "only proofs and tests may import `Model`: the binary would link it (docs/APP_LAYOUT.md)"⟩
                :: findings
          else if !relative.startsWith "bench/"
              && (System.FilePath.mk relative).fileName != some "Main.lean"
              && (importedModule? t).any isDbDriver then
            findings := ⟨relative, line, "layering",
              "only `Main.lean` and `Tests/` may import a database driver (docs/APP_LAYOUT.md)"⟩
                :: findings
  return (findings.reverse, relative, seamCatchAlls relative code)

/-- Whether `root` is the Lanes repository itself (as opposed to a downstream application). -/
def isLanesRepo (root : System.FilePath) : IO Bool := do
  let lanes ← (root / "Lanes.lean").pathExists
  let layers ← (root / "LanesCli" / "Layers.lean").pathExists
  return lanes && layers

/-- `seams`: every catch-all at an `IO/` seam is a finding. -/
def checkSeams (found : List (String × List Nat)) : List Finding :=
  found.flatMap fun (path, lines) =>
    lines.map fun line => ⟨path, line, "seams", "a seam names every case, and this takes the rest"⟩

/-- `twins`: each pair of twins, at the second declaration, and each comment under `Lanes/` that
says code is kept though replaced. -/
def checkTwins (root : System.FilePath) (files : Array System.FilePath) : IO (List Finding) := do
  let mut declarations := #[]
  let mut kept : List (String × List Nat) := []
  for file in files do
    let relative := relativeTo root file
    let library := relative.startsWith "Lanes/" || relative == "Lanes.lean"
    unless library || relative.startsWith "examples/" do continue
    let (code, comments) := splitComments (← IO.FS.readFile file)
    for (name, line) in Twins.declarations code do
      declarations := declarations.push (name, relative, line)
    let lines := if library then Twins.keptLines comments else []
    unless lines.isEmpty do kept := (relative, lines) :: kept
  let found := Twins.pairs declarations.toList
  let mut findings : List Finding := []
  for (name, twin, file, line) in found do
    findings := findings ++ [⟨file, line, "twins",
      s!"`{twin}` beside `{name}`: a replacement lands with its predecessor's deletion, and "
        ++ "what is no replacement takes a name that says how it differs"⟩]
  for (file, lines) in kept.reverse do
    findings := findings ++ lines.map fun line => ⟨file, line, "twins",
      "a comment says code is kept though replaced (`legacy`, `deprecated`, `kept for`)"⟩
  return findings

def sourceFiles (root : System.FilePath) (extension : String := "lean") :
    IO (Array System.FilePath) := do
  let files ← root.walkDir fun dir =>
    let name := dir.fileName.getD ""
    return !(name.startsWith "." || dir == root / "LanesCli" / "templates")
  return (files.filter fun f => f.extension == some extension).qsort (·.toString < ·.toString)

def checkC (root file : System.FilePath) (trusted : List String) : List Finding :=
  let relative := relativeTo root file
  if trusted.contains relative then []
  else [⟨relative, 1, "unproved-listed",
    "C in a file that TRUST.md does not list with its line count, or as third-party with its checksum"⟩]

/-- `layering`, in Lanes itself (a project with `Lanes.lean` and `LanesCli/Layers.lean`): each
module of `Lanes/` is in a package of `Layers.homes`, imports modules of Lanes only from that
package and the packages it requires, and no production entrypoint (`Layers.productionEntries`)
transitively reaches a verification (`model`, `check`, `proofs`) or `testing` module. -/
def checkLayers (root : System.FilePath) (files : Array System.FilePath) : IO (List Finding) := do
  unless ← isLanesRepo root do return []
  let ours := files.toList.filterMap fun file =>
    let relative := relativeTo root file
    if relative == "Lanes.lean" || relative.startsWith "Lanes/" then some relative else none
  let mut findings : List Finding := []
  let mut edges : Std.HashMap String (List (Nat × String × String)) := {}
  for path in ours do
    let code := stripCommentsAndStrings (← IO.FS.readFile (root / path))
    let mut deps : List (Nat × String × String) := []
    for (text, k) in (code.splitOn "\n").zipIdx do
      if let some module := Layers.imported? text then
        let target := Layers.pathOf module
        if ours.contains target then
          deps := deps ++ [(k + 1, module, target)]
    edges := edges.insert path deps
    match Layers.home? path with
    | none =>
      findings := findings ++ [⟨path, 1, "layering",
        "in no package: give it one in `LanesCli/Layers.lean`"⟩]
    | some p =>
      for (line, module, target) in deps do
        if let some q := Layers.home? target then
          if (path.startsWith "Lanes/Services/Postgres/" || path.startsWith "Lanes/Services/Sqlite/")
              && (q == .web || q == .ext) then
            findings := findings ++ [⟨path, line, "layering",
              s!"`{module}` is in {q.name}; Postgres and SQLite services never import Web or Extensions"⟩]
          unless p.mayImport q do
            findings := findings ++ [⟨path, line, "layering",
              if q == .services then
                s!"`{module}` is a service, and the core never imports a service: move what "
                  ++ "the core needs into a shape of `Lanes/Outside/`, or pass it in"
              else
                s!"`{module}` is in {q.name}, which {p.name} does not require: move what it "
                  ++ "needs down, or what imports it up, or pass it in "
                  ++ "(`LanesCli/Layers.lean`)"⟩]
  -- Transitive production-closure gate: serving binaries importing `Lanes` or a production
  -- service entrypoint must never reach verification (`model`, `check`, `proofs`) or `testing`.
  for entry in Layers.productionEntries do
    if ours.contains entry then
      let mut visited : Std.HashSet String := {}
      let mut work : List (String × List String) := [(entry, [entry])]
      while !work.isEmpty do
        match work with
        | [] => break
        | (cur, chain) :: rest =>
          work := rest
          if visited.contains cur then continue
          visited := visited.insert cur
          for (line, module, target) in edges.getD cur [] do
            if Layers.isVerificationOrTest target then
              findings := findings ++ [⟨cur, line, "layering",
                s!"production entrypoint `{entry}` transitively reaches verification/test module "
                  ++ s!"`{module}` via `{" -> ".intercalate (chain ++ [target])}`"⟩]
            else unless visited.contains target do
              work := (target, chain ++ [target]) :: work
  return findings

/-! ## Paths that docs cite -/

/-- The inline code spans of Markdown text outside fenced blocks, each with the line it starts
on. A span that runs past the end of its line is kept open, so the spans after it stay paired. -/
def codeSpans (text : String) : List (Nat × String) := Id.run do
  let mut spans : Array (Nat × String) := #[]
  let mut fenced := false
  -- An open span: how many backquotes opened it, its line, and its text so far.
  let mut current : Option (Nat × Nat × Array Char) := none
  for (line, k) in (text.splitOn "\n").zipIdx do
    if line.trimAsciiStart.toString.startsWith "```" then
      fenced := !fenced
      continue
    if fenced then continue
    let chars := line.toList.toArray
    let mut i := 0
    while h : i < chars.size do
      if chars[i] == '`' then
        let mut j := i
        while j < chars.size && chars[j]! == '`' do j := j + 1
        let run := j - i
        match current with
        | none => current := some (run, k + 1, #[])
        | some (ticks, start, acc) =>
          if run == ticks then
            spans := spans.push (start, String.ofList acc.toList)
            current := none
          else current := some (ticks, start, acc ++ (Array.replicate run '`'))
        i := j
      else
        if let some (ticks, start, acc) := current then
          current := some (ticks, start, acc.push chars[i])
        i := i + 1
    if let some (ticks, start, acc) := current then
      current := some (ticks, start, acc.push ' ')
  return spans.toList

/-- The text before the first `{`, inside it up to the next `}`, and after that. -/
def firstBraces (path : String) : Option (String × String × String) :=
  match path.splitOn "{" with
  | before :: after :: rest =>
    match ("{".intercalate (after :: rest)).splitOn "}" with
    | inner :: tail :: more => some (before, inner, "}".intercalate (tail :: more))
    | _ => none
  | _ => none

/-- `a/{b,c}.lean` as `a/b.lean` and `a/c.lean`; a path without braces as itself. Each round
takes one group of braces out of every path, and a path has fewer groups than characters. -/
def expandBraces (path : String) : List String := Id.run do
  let mut done : List String := []
  let mut todo := [path]
  for _ in [0:path.length] do
    let mut next : List String := []
    for p in todo do
      match firstBraces p with
      | some (before, inner, after) => next := next ++ (inner.splitOn ",").map (before ++ · ++ after)
      | none => done := done ++ [p]
    todo := next
  return done ++ todo

def existsExactly (base : System.FilePath) (path : String) : IO Bool := do
  -- `pathExists` answers for a name in any case on a file system that ignores case.
  unless ← (base / path).pathExists do return false
  let mut dir := base
  for part in path.splitOn "/" do
    if part.isEmpty || part == "." then continue
    if part != ".." then
      unless (← dir.readDir).any (·.fileName == part) do return false
    dir := dir / part
  return true

/-- A code span that is written as a path: it has a `/`, no blanks and no placeholder (`<area>`,
`*`, `…`), and its first part is in one of `bases`, the directories it may be read from. Module
names (`Lanes.Http`), Go packages (`net/http`) and URLs are not, nor what a build writes under a
`.lake` at any depth, which a fresh checkout has not. -/
def citedPaths (bases : List System.FilePath) (span : String) : IO (List String) := do
  let bad := [' ', '\t', '<', '>', '*', '?', '$', '|', '…', '"', '\'', '(', ')', '#', ':', '=']
  if !span.contains '/' || span.any (bad.contains ·) || span.startsWith "/"
      || span.startsWith "~" || span.startsWith "-" || span.contains '\\' then
    return []
  let paths := expandBraces span
  let first := (span.splitOn "/").headD ""
  if first.isEmpty || first == "." || first == ".." || first == ".git"
      || (span.splitOn "/").contains ".lake" || first.contains '{'
      then
    return []
  unless ← bases.anyM (existsExactly · first) do
    return []
  return paths

/-- The Markdown files whose citations are checked: those at the root and under `docs/`, and
every `README.md`, `.github/`'s included; but not what a build keeps under a `.lake/`. -/
def citingDocs (root : System.FilePath) : IO (List String) := do
  let top ← Generated.markdownIn root
  let nested ← root.walkDir fun dir =>
    let name := dir.fileName.getD ""
    return !name.startsWith "." || name == ".github"
  let below := nested.toList.filterMap fun file =>
    let relative := relativeTo root file
    if file.extension == some "md" && relative.contains '/'
        && (relative.startsWith "docs/" || file.fileName == some "README.md") then
      some relative
    else none
  return top ++ Generated.sortStrings below

/-- The directories a path that `file` cites may be read from: the root; and, for a file in a
package of its own (an example), the package's directory, where the nearest lakefile above
`file` is, so that an example's README and comments may name its files as its package does. -/
def citationBases (root : System.FilePath) (file : String) : IO (List System.FilePath) := do
  let rootLen := (root.toString.dropEndWhile (· == '/')).toString.length
  let mut dir := (root / file).parent.getD root
  for _ in [0:(file.splitOn "/").length] do
    if dir.toString.length ≤ rootLen then break
    let lean ← (dir / "lakefile.lean").pathExists
    let toml ← (dir / "lakefile.toml").pathExists
    if lean || toml then
      return [root, dir]
    dir := dir.parent.getD root
  return [root]

/-- `links`: every repository path cited in backquotes exists, in a doc of `citingDocs` or in a
comment of a Lean file of `files`. -/
def checkLinks (root : System.FilePath) (files : Array System.FilePath) : IO (List Finding) := do
  let mut texts : Array (String × String) := #[]
  for doc in ← citingDocs root do
    texts := texts.push (doc, ← IO.FS.readFile (root / doc))
  for file in files do
    texts := texts.push (relativeTo root file, (splitComments (← IO.FS.readFile file)).2)
  let mut findings : List Finding := []
  for (file, text) in texts do
    let bases ← citationBases root file
    for (line, span) in codeSpans text do
      for path in ← citedPaths bases span do
        unless ← bases.anyM (existsExactly · path) do
          findings := ⟨file, line, "links", s!"`{path}` does not exist"⟩ :: findings
  return findings.reverse

/-! ## Code blocks that docs quote -/

/-- The fenced blocks of Markdown text whose opening fence names, after the block's language, the
file they quote (```` ```lean examples/tutorial/Potluck/Domain.lean ````): each with the line of
its fence, the path, and the block's lines. A block whose fence names no file is not one. -/
def quotedBlocks (text : String) : List (Nat × String × List String) := Id.run do
  let mut blocks : Array (Nat × String × List String) := #[]
  -- The block open: its fence's line and path, if it names one, and its lines so far.
  let mut current : Option (Nat × Option String × Array String) := none
  for (line, k) in (text.splitOn "\n").zipIdx do
    let fence := line.trimAsciiStart.toString
    match current with
    | none =>
      if fence.startsWith "```" then
        let path := match ((fence.drop 3).toString.splitOn " ").filter (!·.isEmpty) with
          | [_, path] => some path
          | _ => none
        current := some (k + 1, path, #[])
    | some (start, path, acc) =>
      if fence.startsWith "```" then
        if let some path := path then blocks := blocks.push (start, path, acc.toList)
        current := none
      else current := some (start, path, acc.push line)
  return blocks.toList

/-- Whether `part` is a run of consecutive lines of `whole`. -/
def isRunOf (part whole : List String) : Bool :=
  (List.range (whole.length + 1)).any fun i => (whole.drop i).take part.length == part

/-- `quoted`: every code block of a doc of `citingDocs` that names the file it quotes is a run of
consecutive lines of that file, read from the doc's `citationBases`, so the doc cannot drift from
the code it shows. -/
def checkQuoted (root : System.FilePath) : IO (List Finding) := do
  let mut findings : List Finding := []
  for doc in ← citingDocs root do
    let bases ← citationBases root doc
    for (line, path, lines) in quotedBlocks (← IO.FS.readFile (root / doc)) do
      match ← bases.findM? (existsExactly · path) with
      | none => findings := ⟨doc, line, "quoted", s!"`{path}` does not exist"⟩ :: findings
      | some base =>
        unless isRunOf lines ((← IO.FS.readFile (base / path)).splitOn "\n") do
          findings := ⟨doc, line, "quoted",
            s!"the block is not a run of lines of `{path}`: copy it from the file again"⟩ :: findings
  return findings.reverse

/-! ## The claims -/

def standardAxioms : List String :=
  ["propext", "Classical.choice", "Quot.sound"]

/-- The docstring that ends just before a command on line `k` of `lines`, with `before` on its
line before it; its white space is made single spaces. -/
def docstringBefore (lines : Array String) (k : Nat) (before : String) : Option String := Id.run do
  let mut text := before
  for back in [0:k + 1] do
    unless text.trimAsciiEnd.toString.endsWith "-/" || text.trimAscii.isEmpty do return none
    match text.splitOn "/--" with
    | outside :: doc :: more =>
      unless more.isEmpty && outside.trimAscii.isEmpty && (doc.splitOn "-/").length == 2 do
        return none
      let words := (doc.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != "")
      return some (" ".intercalate words)
    | _ => text := lines[k - back - 1]! ++ "\n" ++ text
  return none

/-- The gates of a file, `#guard_msgs in #print axioms X` in its code before any `#exit`: each
name with the axioms beyond the standard three that its docstring expects, or with `none` when
the docstring is not Lean's answer about that name. -/
def gates (text : String) : List (String × Option (List String)) :=
  let raw := (text.splitOn "\n").toArray
  let live := (((splitComments text).1.splitOn "#exit").headD "").splitOn "\n"
  live.zipIdx.flatMap fun (code, k) =>
    match code.splitOn "#guard_msgs in #print axioms " with
    | [before, rest] =>
      let name := String.ofList (rest.toList.takeWhile fun c => !c.isWhitespace)
      let doc := (docstringBefore raw k (raw[k]!.take before.length).toString).getD ""
      let expects := s!"info: '{name}' depends on axioms: ["
      let answer :=
        if doc.startsWith s!"info: '{name}' does not depend on any axioms" then some []
        else if doc.startsWith expects then
          let axioms := ((doc.drop expects.length).toString.splitOn "]").headD ""
          some ((axioms.splitOn ",").map (·.trimAscii.toString) |>.filter
            (!standardAxioms.contains ·))
        else none
      [(name, answer)]
    | _ => []

/-- The lines, from 1, whose code prints axioms or guards a message in another form than a gate. -/
def otherForms (text : String) : List Nat :=
  ((splitComments text).1.splitOn "\n").zipIdx.filterMap fun (code, k) =>
    if (occurs code "#print" || occurs code "#guard_msgs")
        && !code.startsWith "#guard_msgs in #print axioms " then some (k + 1) else none

/-- Strip Lean `--` line comments and nested `/- ... -/` block comments while keeping string and
character literals intact (so quoted module and glob names in lakefiles remain visible). -/
def stripLeanComments (src : String) : String := Id.run do
  let mut out : Array Char := #[]
  let mut depth := 0
  let mut inLine := false
  let mut inString := false
  let mut rawHashes : Option Nat := none
  let mut skip := 0
  let mut skipKeep := false
  let chars := src.toList.toArray
  for h : k in [0:chars.size] do
    let c := chars[k]
    let next := chars[k + 1]?
    let prev := if k > 0 then chars[k - 1]? else none
    let blank := if c == '\n' then '\n' else ' '
    let mut keep := false
    if skip > 0 then
      skip := skip - 1
      keep := skipKeep
    else if inLine then
      if c == '\n' then inLine := false
    else if depth > 0 then
      if c == '/' && next == some '-' then
        depth := depth + 1
        skip := 1
        skipKeep := false
      else if c == '-' && next == some '/' then
        depth := depth - 1
        skip := 1
        skipKeep := false
    else if let some hashes := rawHashes then
      keep := true
      if c == '"' then
        let mut closing := true
        for j in [0:hashes] do
          if chars[k + 1 + j]? != some '#' then closing := false
        if closing then
          skip := hashes
          skipKeep := true
          rawHashes := none
    else if inString then
      keep := true
      if c == '\\' then
        skip := 1
        skipKeep := true
      else if c == '"' then inString := false
    else if c == '-' && next == some '-' then
      inLine := true
      skip := 1
      skipKeep := false
    else if c == '/' && next == some '-' then
      depth := 1
      skip := 1
      skipKeep := false
    else if c == 'r' && (next == some '#' || next == some '"')
        && prev.all (fun p => !(p.isAlphanum || p == '_' || p == '\'')) then
      let mut hashes := 0
      while chars[k + 1 + hashes]? == some '#' do
        hashes := hashes + 1
      keep := true
      if chars[k + 1 + hashes]? == some '"' then
        rawHashes := some hashes
        skip := hashes + 1
        skipKeep := true
    else if c == '"' then
      inString := true
      keep := true
    else if c == '\'' && next == some '\\' && chars[k + 3]? == some '\'' then
      skip := 3
      skipKeep := true
      keep := true
    else if c == '\'' && chars[k + 2]? == some '\'' then
      skip := 2
      skipKeep := true
      keep := true
    else
      keep := true
    out := out.push (if keep then c else blank)
  return String.ofList out.toList

/-- Strip TOML `#` line comments while keeping quoted strings intact. -/
def stripTomlComments (src : String) : String := Id.run do
  let mut out : Array Char := #[]
  let mut inLine := false
  let mut inDouble := false
  let mut inSingle := false
  let mut skip := 0
  let chars := src.toList.toArray
  for h : k in [0:chars.size] do
    let c := chars[k]
    let blank := if c == '\n' then '\n' else ' '
    let mut keep := false
    if skip > 0 then
      skip := skip - 1
      keep := true
    else if inLine then
      if c == '\n' then inLine := false
    else if inDouble then
      keep := true
      if c == '\\' then skip := 1
      else if c == '"' then inDouble := false
    else if inSingle then
      keep := true
      if c == '\'' then inSingle := false
    else if c == '#' then
      inLine := true
    else if c == '"' then
      inDouble := true
      keep := true
    else if c == '\'' then
      inSingle := true
      keep := true
    else
      keep := true
    out := out.push (if keep then c else blank)
  return String.ofList out.toList

/-- Whether the lakefile `lakefile` builds `module`: it is a root, or under a glob. -/
def builds (lakefile module : String) (isToml : Bool := false) : Bool :=
  let lakefile := if isToml then stripTomlComments lakefile else stripLeanComments lakefile
  let parts := module.splitOn "."
  let named := fun (name : String) => ["\"", "`"].any fun quote =>
    ((lakefile.splitOn (quote ++ name)).drop 1).any fun after =>
      !(after.toList.head?.any fun c => c.isAlphanum || c == '_' || c == '.')
  named module || (List.range parts.length).any fun k =>
    let «prefix» := ".".intercalate (parts.take (k + 1))
    ["\"" ++ «prefix» ++ ".+\"", "\"" ++ «prefix» ++ ".*\"", "ubmodules `" ++ «prefix» ++ ")",
      "ubmodules `" ++ «prefix» ++ "]", "ubmodules `" ++ «prefix» ++ ","].any (occurs lakefile)

/-- The lakefile nearest above `file`, `file`'s module name in its package, and whether the
lakefile is TOML. -/
def packageOf (root : System.FilePath) (file : String) : IO (Option (String × String × Bool)) := do
  let parts := file.splitOn "/"
  for k in (List.range parts.length).reverse do
    let dir := "/".intercalate (parts.take k)
    for name in ["lakefile.lean", "lakefile.toml"] do
      if let some text ← Generated.readIfExists (root / dir / name) then
        let module := ".".intercalate (parts.drop k)
        return some (text, (module.dropSuffix ".lean").toString, name == "lakefile.toml")
  return none

private def claimStopTags : List String :=
  ["proved:", "tested:", "differentially tested:", "model-checked:", "enforced:", "rests on:", "measured:",
   "limit:", "not proved"]

private def startsWithAt (chars : Array Char) (idx : Nat) (s : String) : Bool := Id.run do
  let target := s.toList.toArray
  if idx + target.size > chars.size then return false
  for h : j in [0:target.size] do
    if chars[idx + j]! != target[j] then return false
  return true

/-- Backquoted theorem names after a `proved:` marker (with 0-based line offsets from the marker),
scanning across continuation lines until a sentence-ending `.`, another status tag, a blank line,
or a new Markdown bullet/heading. -/
private def extractProvedAfter (after : String) : List (Nat × String) := Id.run do
  let chars := after.toList.toArray
  let mut names : Array (Nat × String) := #[]
  let mut inTick := false
  let mut cur : Array Char := #[]
  let mut lineOff := 0
  let mut tickLine := 0
  let mut i := 0
  let atStopTag (pos : Nat) : Bool :=
    claimStopTags.any (startsWithAt chars pos)
  let skipHSpace (pos : Nat) : Nat := Id.run do
    let mut j := pos
    while j < chars.size && (chars[j]! == ' ' || chars[j]! == '\t') do
      j := j + 1
    return j
  if atStopTag (skipHSpace 0) then return []
  while h : i < chars.size do
    let c := chars[i]
    if inTick then
      if c == '`' then
        names := names.push (tickLine, String.ofList cur.toList)
        cur := #[]
        inTick := false
      else if c == '\n' then
        break
      else
        cur := cur.push c
      i := i + 1
    else if c == '`' then
      inTick := true
      tickLine := lineOff
      cur := #[]
      i := i + 1
    else if c == '.' then
      let next := chars[i + 1]?
      if next.isNone || next.any Char.isWhitespace then break
      i := i + 1
    else if c == '\n' then
      lineOff := lineOff + 1
      let nextPos := skipHSpace (i + 1)
      if nextPos >= chars.size then break
      let nc := chars[nextPos]!
      if nc == '\n' || nc == '#' || atStopTag nextPos
          || ((nc == '-' || nc == '*') && chars[nextPos + 1]? == some ' ') then
        break
      i := nextPos
    else if c == ' ' || c == '\t' then
      let nextPos := skipHSpace (i + 1)
      if atStopTag nextPos then break
      i := i + 1
    else
      i := i + 1
  return names.toList

/-- The backquoted names a claim gives as proved: those after each `proved:`, continuing across
lines until the next status word, sentence end, blank line, or new bullet/heading. -/
def provedNames (text : String) : List String :=
  let pieces := text.splitOn "proved:"
  (pieces.zip (pieces.drop 1)).flatMap fun (before, after) =>
    if before.toList.getLast?.any Char.isAlpha || before.endsWith "not " then [] else
    (extractProvedAfter after).map (·.2)

/-- `proved` or `Proved`, then a backquoted name with no colon between: ``proved `X` ``,
``proved by `X` ``. -/
def provedWithoutColon (line : String) : Bool :=
  let pieces := line.splitOn "roved"
  (pieces.zip (pieces.drop 1)).any fun (before, after) =>
    let word := (before.toList.reverse.takeWhile (·.isAlpha))
    let rest := after.trimAsciiStart.toString
    (word == ['p'] || word == ['P']) && ((rest.dropPrefix "by ").toString.trimAsciiStart.toString).startsWith "`"

def claimsDoc : String := "TRUST.md"

/-- The section headings (`### Name`) and assumption entries (`- **Name.**`) in `TRUST.md`. -/
def trustedSections (trusted : String) : List String :=
  (trusted.splitOn "\n").filterMap fun line =>
    if line.startsWith "### " then
      some ((line.drop 4).toString.trimAscii.toString)
    else if line.startsWith "- **" then
      match ((line.drop 4).toString.splitOn "**") with
      | title :: _ :: _ =>
        let t := title.trimAscii.toString
        some (if t.endsWith "." then (t.dropSuffix ".").toString else t)
      | _ => none
    else none

/-- The double-quoted `TRUST.md` titles a claim line cites after `rests on:`, outside
inline backtick spans and up to the next status word. -/
def trustedRefs (line : String) : List String :=
  ["rests on:"].flatMap fun marker =>
    let pieces := line.splitOn marker
    (pieces.zip (pieces.drop 1)).flatMap fun (before, after) =>
      if before.toList.getLast?.any Char.isAlpha then [] else
      let cut := [" proved:", " tested:", " differentially tested:", " model-checked:", " enforced:", " rests on:",
        " measured:"].foldl
        (fun s m => (s.splitOn m).headD s) after
      let outsideCode := "".intercalate
        (((cut.splitOn "`").zipIdx.filter fun (_, k) => k % 2 == 0).map (·.1))
      ((outsideCode.splitOn "\"").zipIdx.filter fun (_, k) => k % 2 == 1).map (·.1)

/-- `claims`: every gate in `Axioms.lean` or `Axioms/` expects Lean's answer with only the three
standard axioms and is built by its package's lakefile; where `TRUST.md` exists, every
theorem it gives as proved is in an axiom gate by its full name, and every quoted `TRUST.md`
entry after `rests on:` exists in `TRUST.md`. -/
def checkClaims (root : System.FilePath) (files : Array System.FilePath) : IO (List Finding) := do
  let mut gated : Array String := #[]
  let mut findings : List Finding := []
  for file in files do
    let relative := relativeTo root file
    if relative.endsWith "Axioms.lean" || (relative.splitOn "/").contains "Axioms" then
      let text ← IO.FS.readFile file
      let found := gates text
      let mut answered := #[]
      for (name, answer) in found do
        match answer with
        | none =>
          findings := ⟨relative, 1, "claims",
            s!"the gate of `{name}` expects no answer about its axioms, so it gates nothing"⟩
            :: findings
        | some others =>
          answered := answered.push name
          unless others.isEmpty do
            findings := ⟨relative, 1, "claims",
              s!"the gate of `{name}` expects {", ".intercalate others}"⟩ :: findings
      for line in otherForms text do
        findings := ⟨relative, line, "claims",
          "a gate is the one line `#guard_msgs in #print axioms X`"⟩ :: findings
      if answered.isEmpty then continue
      match ← packageOf root relative with
      | some (lakefile, module, isToml) =>
        if builds lakefile module isToml then gated := gated ++ answered
        else findings := ⟨relative, 1, "claims",
          s!"`{module}` is neither a root nor under a glob of its lakefile, so no build checks "
            ++ "its gates"⟩ :: findings
      | none => findings := ⟨relative, 1, "claims", "a gate in no package"⟩ :: findings
  if let some claims ← Generated.readIfExists (root / claimsDoc) then
    let trustedHeadings := (← Generated.readIfExists (root / "TRUST.md")).map trustedSections
    let claimLines := claims.splitOn "\n"
    for (text, k) in claimLines.zipIdx do
      if provedWithoutColon text then
        findings := ⟨claimsDoc, k + 1, "claims", "write `proved:` before a theorem's name"⟩
          :: findings
      let pieces := text.splitOn "proved:"
      if pieces.length > 1 then
        let rest := "\n".intercalate (claimLines.drop (k + 1))
        let pairs := (pieces.zip (pieces.drop 1)).zipIdx
        let lastIdx := pairs.length - 1
        let mut anyValid := false
        let mut entries : List (Nat × String) := []
        for ((before, after), idx) in pairs do
          if !(before.toList.getLast?.any Char.isAlpha || before.endsWith "not ") then
            anyValid := true
            let fullAfter := if idx == lastIdx && !rest.isEmpty then after ++ "\n" ++ rest else after
            entries := entries ++ extractProvedAfter fullAfter
        if anyValid then
          if entries.isEmpty then
            findings := ⟨claimsDoc, k + 1, "claims", "`proved:` names no theorem"⟩ :: findings
          for (lineOff, name) in entries do
            unless gated.contains name do
              let message := match gated.find? (·.endsWith ("." ++ name)) with
                | some full => s!"`{name}` is in no axiom gate (`{full}` is)"
                | none => s!"`{name}` is in no axiom gate"
              findings := ⟨claimsDoc, k + 1 + lineOff, "claims", message⟩ :: findings
      if let some headings := trustedHeadings then
        for ref in trustedRefs text do
          unless headings.contains ref do
            findings := ⟨claimsDoc, k + 1, "claims",
              s!"`\"{ref}\"` is not a heading or assumption in `TRUST.md`"⟩ :: findings
  return findings.reverse

/-! ## The oracles' manifest -/

/-- The cells of a Markdown table's row: `| a | b |` is `["a", "b"]`. -/
def cells (line : String) : List String :=
  ((line.trimAscii.toString.splitOn "|").drop 1).dropLast.map (·.trimAscii.toString)

/-- The rows of the table under `heading`, each with its line, without its head and rule. -/
def tableRows (text heading : String) : List (Nat × List String) :=
  let lines := (text.splitOn "\n").zipIdx
  let after := (lines.dropWhile (·.1 != heading)).drop 1
  let section_ := after.takeWhile fun (l, _) => !l.startsWith "#"
  let rows := section_.filter (·.1.startsWith "|")
  (rows.drop 2).map fun (l, i) => (i + 1, cells l)

def spans (cell : String) : List String := (codeSpans cell).map (·.2)

/-- The modules under `dirs` that must have a row: neither proofs (`…Sound.lean`) nor IO. -/
def inScope (root : System.FilePath) (dirs : List String) : IO (List String) := do
  let mut out := []
  for dir in dirs do
    if ← (root / dir).isDir then
      for file in ← sourceFiles (root / dir) do
        let relative := relativeTo root file
        unless relative.endsWith "Sound.lean" || (relative.splitOn "/").contains "IO" do
          out := out ++ [relative]
  return out

/-- `oracles`: `oracles/README.md` has a row for each folder of `oracles/`, for each module of
`Lanes/Lib/` and `Lanes/Web/`, each model of `Lanes/Outside/` and each module of
`Lanes/Services/`, but proofs and IO; a module's
row names an oracle or says why there is none; and every module and path the rows name exists. -/
def checkOracles (root : System.FilePath) : IO (List Finding) := do
  let doc := "oracles/README.md"
  unless ← (root / doc).pathExists do return []
  let text ← IO.FS.readFile (root / doc)
  let mut findings : List Finding := []
  let refs := tableRows text "## References"
  for (line, row) in refs do
    for path in spans (row.headD "") do
      unless ← (root / path).isDir do
        findings := findings ++ [⟨doc, line, "oracles", s!"`{path}` is not a folder"⟩]
  for entry in ← (root / "oracles").readDir do
    if ← entry.path.isDir then
      let folder := s!"oracles/{entry.fileName}"
      unless refs.any (fun (_, row) => (spans (row.headD "")).contains folder) do
        findings := findings ++ [⟨doc, 1, "oracles",
          s!"`{folder}` has no row under References: its reference, version and pin"⟩]
  for (heading, dirs) in [("## Protocol modules", ["Lanes/Lib", "Lanes/Web"]),
      ("## Outside models", ["Lanes/Outside"]), ("## Services", ["Lanes/Services"])] do
    let rows := tableRows text heading
    for (line, row) in rows do
      match row with
      | first :: oracle :: rest =>
        let oracles ← (spans oracle).flatMapM (citedPaths [root])
        let cited ← (rest.flatMap spans).flatMapM (citedPaths [root])
        for path in spans first ++ oracles ++ cited do
          unless ← existsExactly root path do
            findings := findings ++ [⟨doc, line, "oracles", s!"`{path}` does not exist"⟩]
        if oracles.isEmpty && (rest.headD "").isEmpty then
          findings := findings ++ [⟨doc, line, "oracles",
            s!"{", ".intercalate (spans first)} names no oracle and gives no reason"⟩]
      | _ => findings := findings ++ [⟨doc, line, "oracles", "a row of fewer than three cells"⟩]
    let listed := rows.flatMap fun (_, row) => spans (row.headD "")
    for module in ← inScope root dirs do
      unless listed.contains module do
        findings := findings ++ [⟨doc, 1, "oracles",
          s!"`{module}` has no row under {heading.drop 3}: name its oracle, or why it has none"⟩]
  return findings

private def normalizeRelPath (parts : List String) : Option String := Id.run do
  let mut stack : Array String := #[]
  for p in parts do
    if p.isEmpty || p == "." then continue
    else if p == ".." then
      if stack.isEmpty then return none
      stack := stack.pop
    else stack := stack.push p
  return some ("/".intercalate stack.toList)

/-- Enclosing package directory (relative to `root`), its lakefile contents, and whether TOML. -/
private def packageDirAndFile (root : System.FilePath) (file : String) :
    IO (Option (String × String × Bool)) := do
  let parts := file.splitOn "/"
  for k in (List.range parts.length).reverse do
    let dir := "/".intercalate (parts.take k)
    for name in ["lakefile.lean", "lakefile.toml"] do
      if let some text ← Generated.readIfExists (root / dir / name) then
        return some (dir, text, name == "lakefile.toml")
  return none

private def extractIncludeStrs (uncommented code : String) : List (Nat × String) := Id.run do
  let uLines := (uncommented.splitOn "\n").toArray
  let cLines := (code.splitOn "\n").toArray
  let mut out : Array (Nat × String) := #[]
  for h : k in [0:uLines.size] do
    let cLine := cLines[k]?.getD ""
    unless hasStrictWord cLine "include_str" do continue
    let pieces := uLines[k].splitOn "include_str"
    for after in pieces.drop 1 do
      let rest := after.trimAsciiStart.toString
      if rest.startsWith "\"" then
        let inner := ((rest.drop 1).toString.splitOn "\"").headD ""
        if !inner.isEmpty then out := out.push (k + 1, inner)
  return out.toList

/-! ### `eager-lift`

Inside `do`, Lean lifts `(← a)` out to just before the statement it sits in, so `a` runs before
anything in that statement is checked: in the right operand of `&&`/`||` or in a branch of a
term-level `if`/`match` it runs whatever the operand on the left or the condition says. The check
reads tokens of code (comments and strings stripped), walking back from each `(←` through the
groups around it to the start of its statement. A lift in a nested `do`, a statement-level `if`
or `match` (whose branches are statements of their own), or the left operand is not lifted past
a guard and is not found. Text, not Lean's syntax tree: parsing a file needs the environment of
its imports (the HTML and SQL syntax), that is a build, and `lanes lint` runs without one. -/

/-- A token of code: a word, a bracket, or a run of other symbols. -/
structure LiftTok where
  text : String
  /-- Its line, from 0. -/
  line : Nat
  /-- Whether it is the first token of its line. -/
  first : Bool
  deriving Inhabited

private def liftOpener (s : String) : Bool := s == "(" || s == "[" || s == "{" || s == "⟨"
private def liftCloser (s : String) : Bool := s == ")" || s == "]" || s == "}" || s == "⟩"
private def liftBracket (c : Char) : Bool := "([{⟨)]}⟩".contains c
/-- A word, a quote of a string literal (which stands for a value) among them. -/
private def liftWordChar (c : Char) : Bool := isWordChar c || c == '"'
private def liftWord (s : String) : Bool := liftWordChar s.front

/-- The tokens of `code`, and the indentation of each of its lines. -/
def liftTokens (code : String) : Array LiftTok × Array Nat := Id.run do
  let lines := (code.splitOn "\n").toArray
  let mut toks : Array LiftTok := #[]
  let mut indents : Array Nat := #[]
  for h : n in [0:lines.size] do
    let cs := lines[n].toList
    indents := indents.push (cs.takeWhile (· == ' ')).length
    let mut rest := cs
    let mut first := true
    for _ in [0:cs.length] do
      match rest with
      | [] => break
      | c :: more =>
        if c.isWhitespace then rest := more
        else
          let (tok, after) :=
            if liftBracket c then ([c], more)
            else if liftWordChar c then (rest.takeWhile liftWordChar, rest.dropWhile liftWordChar)
            else
              let sym := fun d => !(d.isWhitespace || liftWordChar d || liftBracket d)
              (rest.takeWhile sym, rest.dropWhile sym)
          toks := toks.push { text := String.ofList tok, line := n, first }
          first := false
          rest := after
  return (toks, indents)

/-- The indentation of the line of token `k`. -/
private def liftIndent (toks : Array LiftTok) (indents : Array Nat) (k : Nat) : Nat :=
  indents[toks[k]!.line]!

/-- Whether walking back from token `k` (the first of its line) into the line before stays in one
statement: that line ends in a symbol or an opener, or this one starts with a symbol (an `|`
starts a match arm) or is indented deeper. -/
private def liftContinues (toks : Array LiftTok) (indents : Array Nat) (k : Nat) : Bool :=
  let here := toks[k]!
  let prev := toks[k - 1]!
  (!liftWord prev.text && !liftCloser prev.text)
    || ["then", "else", "do", "with"].contains prev.text
    || (!liftWord here.text && !liftOpener here.text && !liftCloser here.text && here.text != "|")
    || here.text == "then" || here.text == "else"
    || liftIndent toks indents k > liftIndent toks indents (k - 1)

/-- The `if` that the `then` or `else` at `k` belongs to: the nearest one back at its level, past
the ones each nearer `then`/`else` of the same word takes; when the word starts its line, only
ones on lines indented no deeper. -/
def liftIfOf (toks : Array LiftTok) (indents : Array Nat) (k : Nat) : Option Nat := Id.run do
  let word := toks[k]!.text
  let guard := if toks[k]!.first then some (liftIndent toks indents k) else none
  let mut depth := 0
  let mut pending := 0
  for step in [0:k] do
    let j := k - 1 - step
    let t := toks[j]!.text
    let within := guard.all (liftIndent toks indents j ≤ ·)
    if liftCloser t then depth := depth + 1
    else if liftOpener t then
      if depth == 0 then return none
      depth := depth - 1
    else if depth == 0 && within then
      if t == word then pending := pending + 1
      else if t == "if" then
        if pending == 0 then return some j
        pending := pending - 1
  return none

/-- The `match` that the arm `=>` at `k` belongs to, or none for a `fun`'s `=>`: back at its level
past the arm's `|`, the nearest `match` on a line indented no deeper than that `|`'s. -/
def liftMatchOf (toks : Array LiftTok) (indents : Array Nat) (k : Nat) : Option Nat := Id.run do
  let mut depth := 0
  let mut guard : Option (Option Nat) := none
  for step in [0:k] do
    let j := k - 1 - step
    let t := toks[j]!.text
    if liftCloser t then depth := depth + 1
    else if liftOpener t then
      if depth == 0 then return none
      depth := depth - 1
    else if depth == 0 then
      match guard with
      | none =>
        if t == "fun" || t == "λ" || t == "catch" then return none
        else if t == "|" then
          guard := some (if toks[j]!.first then some (liftIndent toks indents j) else none)
        else if t == "match" then return some j
      | some g =>
        if t == "match" && g.all (liftIndent toks indents j ≤ ·) then return some j
  return none

/-- Whether the `if` or `match` at `k` is a term (its arms are terms, whose lifts leave them),
not a statement of a `do` (whose arms are statements): what is before it is an operator, an
opener, `return` on its line, the `←` of a lift (`(← if …)`, a term), or a term's branch. One at
the start of a statement is a statement: after a line that ends one, `do`, `;`, an arm's `|`,
the `←` of a statement (`let x ← if …`), or a statement's branch. -/
def liftTermAt (toks : Array LiftTok) (indents : Array Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, k =>
    if k == 0 then false
    else
      let p := toks[k - 1]!.text
      if p == "then" || p == "else" then
        match liftIfOf toks indents (k - 1) with
        | some i => liftTermAt toks indents fuel i
        | none => false
      else if p == "=>" then
        match liftMatchOf toks indents (k - 1) with
        | some i => liftTermAt toks indents fuel i
        | none => false
      -- The `←` of a lift `(← if …)` takes a term; one of a statement (`let x ←`) a statement.
      else if p == "←" || p == "<-" then k ≥ 2 && toks[k - 2]!.text == "("
      else if p == "do" || p == "|" || p == ";" then false
      else if p == "return" then
        !toks[k]!.first || liftIndent toks indents k > liftIndent toks indents (k - 1)
      else !liftWord p && !liftCloser p

/-- Whether the lift whose `(` is token `k` runs past a guard: walking back to the start of its
statement through the groups around it, a `&&`/`||` on its left at its level, or a `then`,
`else` or `=>` of a term-level `if`/`match`. -/
def liftGuarded (toks : Array LiftTok) (indents : Array Nat) (k : Nat) : Bool := Id.run do
  let mut depth := 0
  -- Past a `,` or `:=` at this level, what is left of it is a sibling, not an operand.
  let mut sibling := false
  for step in [0:k] do
    let j := k - 1 - step
    if toks[j + 1]!.first && depth == 0 && !liftContinues toks indents (j + 1) then return false
    let t := toks[j]!.text
    if liftCloser t then depth := depth + 1
    else if liftOpener t then
      if depth > 0 then depth := depth - 1
      else
        sibling := false
        if t == "(" && (toks[j + 1]!.text == "←" || toks[j + 1]!.text == "<-") then return false
    else if depth == 0 then
      if sibling then
        pure ()
      else if ["&&", "||", "<|>", "<&&>", "<||>"].contains t then return true
      else if t == "then" || t == "else" then
        return (liftIfOf toks indents j).any (liftTermAt toks indents (k + 1))
      else if t == "=>" then
        return (liftMatchOf toks indents j).any (liftTermAt toks indents (k + 1))
      -- `return` starts a statement, or, as a term, a `do` of its own (`do return …`).
      if ["do", "←", "<-", "fun", "λ", "return"].contains t then return false
      else if [",", ":=", "|", ";", "with"].contains t then sibling := true
  return false

/-- `eager-lift`: the lines, from 1, of each `(← …)` in `code` (comments and strings stripped)
that runs before a guard on its left is checked. -/
def eagerLifts (code : String) : List Nat := Id.run do
  let (toks, indents) := liftTokens code
  let mut found := #[]
  for k in [0:toks.size] do
    let next := toks[k + 1]?.map (·.text)
    if toks[k]!.text == "(" && (next == some "←" || next == some "<-")
        && liftGuarded toks indents k then
      found := found.push (toks[k]!.line + 1)
  return found.toList

/-- Per-file checks for `eager-lift`, `include-str-tracked`, `vacuity-witness`, and
`bounded-check-search`. -/
def checkFileExtras (root file : System.FilePath) : IO (List Finding) := do
  let src ← IO.FS.readFile file
  let relative := relativeTo root file
  let srcBytes := src.toUTF8
  let mut findings : List Finding := []
  if Generated.occursIn "(←".toUTF8 srcBytes || Generated.occursIn "(<-".toUTF8 srcBytes then
    for line in eagerLifts (stripCommentsAndStrings src) do
      findings := findings ++ [⟨relative, line, "eager-lift",
        "`(← …)` here runs before the guard on its left is checked (it is lifted to the start "
          ++ "of the statement): bind it with `let x ← …` on the line before and use `x`"⟩]
  if Generated.occursIn "include_str".toUTF8 srcBytes then
    let uncommented := stripLeanComments src
    let code := stripCommentsAndStrings src
    let pkg? ← packageDirAndFile root relative
    for (line, rel) in extractIncludeStrs uncommented code do
      match normalizeRelPath ((relative.splitOn "/").dropLast ++ rel.splitOn "/") with
      | none =>
        findings := findings ++ [⟨relative, line, "include-str-tracked",
          s!"`include_str \"{rel}\"` escapes repository root"⟩]
      | some resolved =>
        if !(← (root / resolved).pathExists) then
          findings := findings ++ [⟨relative, line, "include-str-tracked",
            s!"`include_str \"{rel}\"` target `{resolved}` does not exist"⟩]
        else if let some (pkgDir, lakefileRaw, isToml) := pkg? then
          let lf := if isToml then stripTomlComments lakefileRaw else stripLeanComments lakefileRaw
          let pkgRel :=
            if pkgDir.isEmpty then resolved
            else if resolved.startsWith (pkgDir ++ "/") then
              (resolved.dropPrefix (pkgDir ++ "/")).toString
            else resolved
          let quoted := (((lf.splitOn "\"").zipIdx.filter fun (_, i) => i % 2 == 1).map (·.1))
          let covered := (occurs lf "input_file" || occurs lf "input_dir") && occurs lf "@/"
            && quoted.any fun q =>
              !q.isEmpty && (q == pkgRel || pkgRel.startsWith (if q.endsWith "/" then q else q ++ "/"))
          unless covered do
            findings := findings ++ [⟨relative, line, "include-str-tracked",
              s!"`include_str \"{rel}\"` (`{pkgRel}`) must be declared as `input_file` or `input_dir` and added to `needs` via `@/`"⟩]
  let isFramework := relative == "Lanes.lean" || relative.startsWith "Lanes/"
    || relative.startsWith "LanesCli/" || relative.startsWith "LanesReach/"
  let isGate := relative.endsWith "Axioms.lean" || (relative.splitOn "/").contains "Axioms"
  if (isProofFile relative || isTestFile relative) && !isFramework && !isGate
      && relative != "LanesTests/Testing.lean" && Generated.occursIn "always".toUTF8 srcBytes then
    let uncommented := stripLeanComments src
    let isAlwaysLine (l : String) : Bool :=
      occurs l "Property.always" || occurs l ".always \"" || occurs l ".always (·."
    if isAlwaysLine uncommented
        && !(occurs uncommented "Property.sometimes" || occurs uncommented ".sometimes") then
      let line := ((uncommented.splitOn "\n").zipIdx.find? fun (l, _) => isAlwaysLine l).map
        (·.2 + 1) |>.getD 1
      findings := findings ++ [⟨relative, line, "vacuity-witness",
        "model-check `always` invariant has no `.sometimes` vacuity witness in this file"⟩]
  if isTestFile relative && !isFramework && !relative.startsWith "LanesTests/"
      && !relative.startsWith "bench/" && Generated.occursIn "Check.search".toUTF8 srcBytes then
    let code := stripCommentsAndStrings src
    if hasQualifiedToken code "Check.search" && !occurs code "states_max" then
      let line := ((code.splitOn "\n").zipIdx.find? fun (l, _) => hasQualifiedToken l "Check.search").map
        (·.2 + 1) |>.getD 1
      findings := findings ++ [⟨relative, line, "bounded-check-search",
        "pass an explicit `states_max` option to `Check.search` in application tests so state-space blowups fail fast"⟩]
  return findings

structure Options where
  /-- Rewrite the generated files instead of reporting them. -/
  fix : Bool := false
  /-- Print the report as JSON (`Report.json`). -/
  json : Bool := false

structure Report where
  findings : List Finding
  fixed : List Generated.Edit
  files : Nat

def lint (root : System.FilePath) (options : Options := {}) : IO Report := do
  let root : System.FilePath :=
    let s := (root.toString.dropEndWhile (· == '/')).toString
    if s.isEmpty then "/" else s
  let lanesRepo ← isLanesRepo root
  let fullLanesRepo ← if lanesRepo then (root / "lean-toolchain").pathExists else pure false
  let makePlan : IO Generated.Plan := do
    let tp ← Generated.trustedPlan root
    if lanesRepo then return tp ++ (← Generated.readmePlan root) else return tp
  let mut fixed : List Generated.Edit := []
  if options.fix then
    let p ← makePlan
    for e in p.edits do Generated.apply root e
    fixed := p.edits
  let plan ← makePlan
  let mut findings : List Finding :=
    plan.problems.map
      (fun (file, line, rule, message) => ⟨file, line, rule, message⟩)
      ++ plan.edits.map fun e => ⟨e.path, 1, e.rule, e.message⟩
  let trustedFile := root / "TRUST.md"
  let trusted := (Generated.trustedSizes
    (← if ← trustedFile.pathExists then IO.FS.readFile trustedFile else pure "")).map (·.1)
  let files ← sourceFiles root
  let vendored := (Generated.thirdParty
    (← if ← trustedFile.pathExists then IO.FS.readFile trustedFile else pure "")).map (·.1)
  findings := findings ++ (← sourceFiles root "c").toList.flatMap (checkC root · (trusted ++ vendored))
  findings := findings ++ (← sourceFiles root "h").toList.flatMap (checkC root · (trusted ++ vendored))
  let mut seams : List (String × List Nat) := []
  for file in files do
    let (found, path, catchAlls) ← checkFile root file trusted fullLanesRepo
    let extras ← checkFileExtras root file
    findings := findings ++ found ++ extras
    unless catchAlls.isEmpty do seams := (path, catchAlls) :: seams
  findings := findings ++ checkSeams seams.reverse
  if lanesRepo then
    findings := findings ++ (← checkTwins root files)
  findings := findings ++ (← checkLayers root files)
  findings := findings ++ (← checkLinks root files)
  findings := findings ++ (← checkQuoted root)
  findings := findings ++ (← checkClaims root files)
  findings := findings ++ (← checkOracles root)
  return ⟨findings, fixed, files.size⟩

/-- A JSON string: `s` quoted, with the characters JSON must escape escaped. -/
def jsonString (s : String) : String :=
  let body := s.foldl (init := "") fun acc c =>
    match c with
    | '"' => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | c =>
      if c.toNat < 0x20 then
        let hex := String.ofList (Nat.toDigits 16 c.toNat)
        acc ++ "\\u" ++ String.ofList (List.replicate (4 - hex.length) '0') ++ hex
      else acc.push c
  "\"" ++ body ++ "\""

/-- What a finding is a failure of, in the kinds `lanes check` and the test runner give: a
`sorry` is a proof that does not hold, and every other finding is a check of the text. -/
def Finding.kind (f : Finding) : String :=
  if f.rule == "no-sorry" then "proof"
  else "check"

def Finding.json (f : Finding) : String :=
  "{" ++ ",".intercalate [s!"\"name\":{jsonString f.rule}", s!"\"kind\":{jsonString f.kind}",
    "\"status\":\"failed\"", s!"\"path\":{jsonString f.file.toString}", s!"\"line\":{f.line}",
    s!"\"detail\":{jsonString f.message}"] ++ "}"

/-- The report as one JSON object: the files read, what `--fix` rewrote, the number of findings
and each finding with its kind. -/
def Report.json (r : Report) : String :=
  "{" ++ ",".intercalate [s!"\"files\":{r.files}",
    "\"fixed\":[" ++ ",".intercalate (r.fixed.map (jsonString ·.describe)) ++ "]",
    s!"\"failed\":{r.findings.length}",
    "\"results\":[" ++ ",".intercalate (r.findings.map (·.json)) ++ "]"] ++ "}"

def run (root : System.FilePath) (options : Options := {}) : IO Nat := do
  let report ← lint root options
  if options.json then
    IO.println report.json
    return report.findings.length
  for e in report.fixed do
    IO.println s!"fixed {e.describe}"
  for f in report.findings do
    IO.println s!"{f.file}:{f.line}: [{f.rule}] {f.message}"
  let count := report.findings.length
  if count == 0 then
    IO.println s!"lanes lint: {report.files} files, no findings"
  else
    IO.println s!"lanes lint: {count} findings in {report.files} files"
  return count

end Lanes.Cli.Lint
