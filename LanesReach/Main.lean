/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean
import LanesCli.Lint
import LanesReach.Baseline
import LanesReach.Graph

/-!
# `lanesReach`

`proved-runs` and `unused` (`AGENTS.md`, "What `lanes lint` checks"), decided on the built
modules: the library's from the repository root, an example's with `--app examples/<name>`.
-/

open Lean Lanes.Cli

namespace Lanes.Reach

structure Args where
  app : Option String := none
  fix : Bool := false
  json : Bool := false
  /-- Print every violation, the baselined too. -/
  all : Bool := false
  /-- Run on `LanesReach/Fixture/` and compare with what is expected. -/
  fixture : Bool := false
  /-- Print how each of these names is reached. -/
  why : List String := []
  /-- Print the subjects of each of these theorems. -/
  subjects : List String := []

def usage : String :=
  "lanesReach [--app <dir>] [--fix] [--json] [--all] [--why <name>]... [--subjects <theorem>]...\n           | --fixture\n"

def parseArgs : List String → Args → Except String Args
  | [], a => .ok a
  | "--app" :: dir :: rest, a => parseArgs rest { a with app := some dir }
  | "--fix" :: rest, a => parseArgs rest { a with fix := true }
  | "--json" :: rest, a => parseArgs rest { a with json := true }
  | "--all" :: rest, a => parseArgs rest { a with all := true }
  | "--fixture" :: rest, a => parseArgs rest { a with fixture := true }
  | "--why" :: name :: rest, a => parseArgs rest { a with why := a.why ++ [name] }
  | "--subjects" :: name :: rest, a => parseArgs rest { a with subjects := a.subjects ++ [name] }
  | other :: _, _ => .error s!"lanesReach: unknown argument `{other}`"

/-- What one run checks. -/
structure Package where
  name : String
  searchPath : List System.FilePath
  /-- Where the sources of its modules are: the application's directory before the library's. -/
  sources : List System.FilePath
  imports : List Name
  roots : List Name
  gated : List Name
  scope : Scope

def moduleName (relative : String) : Name :=
  ((relative.dropSuffix ".lean").toString.splitOn "/").foldl (fun n part => .str n part) .anonymous

def modulePath (module : Name) : String :=
  Layers.pathOf (module.toString (escape := false))

/-- A production module of the library, by `LanesCli/Layers.lean`. -/
def libraryProduction (module : Name) : Bool :=
  let path := modulePath module
  match Layers.home? path with
  | some .lib | some .db | some .web | some .lanes => true
  | some .services => !Layers.isVerificationOrTest path
  | _ => false

def libraryOwn (module : Name) : Bool :=
  module.getRoot == `Lanes || module.getRoot == `LanesTests

/-- The modules whose theorems are about models, the checker, proof helpers and the test kit. -/
def libraryToolkit (module : Name) : Bool :=
  let path := modulePath module
  module.getRoot == `LanesTests
    || ["Lanes/Model", "Lanes/Check", "Lanes/Proof/", "Lanes/Testing", "Lanes/Outside/"].any
      (path.startsWith ·)

def leanFiles (root : System.FilePath) (dir : String) : IO (List String) := do
  unless ← (root / dir).isDir do return []
  let files ← (root / dir).walkDir fun d => return !(d.fileName.getD "").startsWith "."
  return Generated.sortStrings <| files.toList.filterMap fun file =>
    if file.extension == some "lean" then some (Lint.relativeTo root file) else none

def gatesOf (root : System.FilePath) (files : List String) : IO (List Name) := do
  let mut names := #[]
  for file in files do
    for (name, _) in Lint.gates (← IO.FS.readFile (root / file)) do
      names := names.push name.toName
  return names.toList

/-- The library's server: with the public API, its roots. -/
def server : Name := `Lanes.Http.serve

def library (root : System.FilePath) (publicApi : List String) : IO Package := do
  let gateFiles ← leanFiles root "LanesTests/Axioms"
  let sources := (← leanFiles root "Lanes") ++ ["Lanes.lean"] ++ gateFiles
  return {
    name := "lanes"
    searchPath := [root / ".lake" / "build" / "lib" / "lean"]
    sources := [root]
    imports := sources.map moduleName
    roots := server :: publicApi.map (·.toName)
    gated := ← gatesOf root gateFiles
    scope := { production := libraryProduction, own := libraryOwn, toolkit := libraryToolkit
               judged := libraryProduction } }

/-- An application in `dir`: served from its `main`, with its gates in `Proofs/Axioms.lean`, and
every module outside its proofs and tests production. -/
def application (root : System.FilePath) (dir : String) : IO Package := do
  let appRoot := root / dir
  let sources := (← leanFiles appRoot "").filter fun f => !Lint.isTestFile (System.FilePath.mk f)
  let modules := sources.map moduleName
  let production := (sources.filter fun f => !Lint.isProofFile (System.FilePath.mk f)).map moduleName
  let gateFiles := sources.filter (·.endsWith "Axioms.lean")
  return {
    name := (System.FilePath.mk dir).fileName.getD dir
    searchPath := [appRoot / ".lake" / "build" / "lib" / "lean", root / ".lake" / "build" / "lib" / "lean"]
    sources := [appRoot, root]
    imports := modules
    roots := [`main]
    gated := ← gatesOf appRoot gateFiles
    scope := {
      production := fun m => production.contains m || libraryProduction m
      own := fun m => modules.contains m || libraryOwn m
      toolkit := fun _ => false
      judged := production.contains } }

/-- A library: `serve` is its server and `client` its public API, which nothing calls. -/
def fixture (root : System.FilePath) : Package :=
  let ns := `LanesReach.Fixture
  { name := "fixture"
    searchPath := [root / ".lake" / "build" / "lib" / "lean"]
    sources := [root]
    imports := [ns ++ `App, ns ++ `Proofs]
    roots := [ns ++ `serve, ns ++ `client]
    gated := [`stepTyped_count, `step_count, `viaModel_eq, `small_zero, `modelStep_comm, `run_eq,
      `runSql_eq_run, `client_sent].map (ns ++ ·)
    scope := { production := (· == ns ++ `App), own := (ns.isPrefixOf ·), toolkit := fun _ => false
               judged := (· == ns ++ `App) } }

/-- An application of that library: `start` is its `main`. -/
def fixtureSite (root : System.FilePath) : Package :=
  let ns := `LanesReach.Fixture
  { fixture root with
    name := "site"
    imports := [ns ++ `Site, ns ++ `SiteProofs]
    roots := [ns ++ `start]
    gated := [`page_serve, `orphan_eq, `step_zero].map (ns ++ ·)
    scope := { production := fun m => m == ns ++ `App || m == ns ++ `Site
               own := (ns.isPrefixOf ·), toolkit := fun _ => false
               judged := (· == ns ++ `Site) } }

/-- What the type of a definition says of it. -/
structure Shape where
  /-- It ends in a sort or is a proposition: the definition does not run. -/
  specOnly : Bool := false
  /-- That sort is `Prop`, or it is a proposition. -/
  proposition : Bool := false
  /-- It ends in a class. -/
  isInstance : Bool := false

def sortOf (classes : Std.HashSet Name) (c : Name) : MetaM Shape := do
  let some info := (← getEnv).find? c | return {}
  try
    Meta.forallTelescopeReducing info.type fun _ body => do
      let isInstance := body.getAppFn.constName?.any classes.contains
      let body ← Meta.whnf body
      if body.isProp then return { specOnly := true, proposition := true }
      if body.isSort then return { specOnly := true }
      let proof ← Meta.isProp body
      return { specOnly := proof, proposition := proof, isInstance }
  catch _ => return {}

/-- Whether the source has the declaration's own name where Lean says it is declared: a
declaration a macro made of another's text (a column of a `lanes_data` table) has not. -/
def typed (lines : Array String) (c : Name) (ranges : DeclarationRanges) : Bool :=
  let at_ := ranges.selectionRange
  let line := lines[at_.pos.line - 1]?.getD ""
  let text := String.ofList ((line.toList.drop at_.pos.column).take (at_.endPos.column - at_.pos.column))
  let text := (text.replace "«" "").replace "»" ""
  let text := if text.startsWith "_root_." then (text.drop 7).toString else text
  at_.pos.line == at_.endPos.line && !text.isEmpty
    && (((privateToUserName? c).getD c).toString (escape := false)).endsWith text

/-- The facts of the built modules. Nothing of them is run: the extensions a search reads
without their initializers (classes, declaration ranges, projections, `implemented_by`) are
read, and the others are left empty. -/
def load (package : Package) : IO Facts := do
  initSearchPath (← findSysroot) package.searchPath
  let env ← importModules (package.imports.toArray.map ({ module := · })) {}
  let mut classes : Std.HashSet Name := {}
  for idx in [0:env.header.moduleNames.size] do
    for entry in classExtension.getModuleEntries env idx do classes := classes.insert entry.name
  let context : Core.Context := { fileName := "<lanesReach>", fileMap := default, maxHeartbeats := 0 }
  let sorts : MetaM (Std.HashMap Name Shape) := do
    let mut found : Std.HashMap Name Shape := {}
    for (c, info) in env.constants.map₁ do
      unless (moduleOf env c).any package.scope.own do continue
      unless info matches .defnInfo _ | .opaqueInfo _ | .inductInfo _ do continue
      found := found.insert c (← sortOf classes c)
    return found
  let (sorts, _) ← (sorts.run' {}).toIO context { env }
  let mut files : Std.HashMap Name (Array String) := {}
  let mut typedAt : Std.HashMap (Name × Nat × Nat) (List Name) := {}
  for (c, _) in sorts do
    let some module := moduleOf env c | continue
    let some ranges := (declRangeExt.find? (level := .server) env c).orElse fun _ =>
      declRangeExt.find? (level := .exported) env c | continue
    unless files.contains module do
      let mut lines := #[]
      for dir in package.sources do
        if let some text ← Generated.readIfExists (dir / modulePath module) then
          lines := (text.splitOn "\n").toArray
          break
      files := files.insert module lines
    if typed (files[module]?.getD #[]) c ranges then
      let place := (module, ranges.selectionRange.pos.line, ranges.selectionRange.pos.column)
      typedAt := typedAt.insert place (c :: (typedAt[place]?.getD []))
  -- Declarations that share a place were made from one name: a field and a table's column.
  let typedNames : Std.HashSet Name := typedAt.fold (init := {}) fun acc _ names =>
    match names with
    | [c] => acc.insert c
    | _ => acc
  return {
    env, scope := package.scope
    ranges := typedNames.contains
    isInstance := fun c => (sorts[c]?.map (·.isInstance)).getD false
    specOnly := fun c => (sorts[c]?.map (·.specOnly)).getD false
    proposition := fun c => (sorts[c]?.map (·.proposition)).getD false }

def Violation.describe : Violation → String
  | .notRun claim definition nearest =>
    s!"{claim}: `{definition}` is in its statement and nothing served reaches it"
      ++ (match nearest with | some n => s!" (`{n}` is reached)" | none => "")
  | .aboutNothing claim => s!"{claim}: its statement names no executable production definition"
  | .unused definition => s!"{definition}: nothing served reaches it"

def Violation.json (package : String) (module : Option Name) (v : Violation) : String :=
  let fields := match v with
    | .notRun claim definition nearest =>
      [("claim", claim.toString), ("definition", definition.toString)]
        ++ (nearest.map fun n => ("nearest", n.toString)).toList
    | .aboutNothing claim => [("claim", claim.toString)]
    | .unused definition => [("definition", definition.toString)]
  let file := (module.map fun m => ("file", modulePath m)).toList
  let data := ",".intercalate ((("package", package) :: fields ++ file).map fun (k, x) =>
    s!"{Lint.jsonString k}:{Lint.jsonString x}")
  "{" ++ s!"\"name\":{Lint.jsonString v.rule},\"kind\":\"check\",\"status\":\"failed\","
    ++ s!"\"detail\":{Lint.jsonString v.describe},\"data\":\{{data}}" ++ "}"

/-- A finding that is no violation of a rule but of a list: a line no one can read, a public
API entry or a link that names nothing, a baseline line that allows nothing. -/
structure ListFinding where
  path : String
  message : String

def ListFinding.json (f : ListFinding) : String :=
  "{" ++ s!"\"name\":\"reach-lists\",\"kind\":\"check\",\"status\":\"failed\","
    ++ s!"\"detail\":{Lint.jsonString s!"{f.path}: {f.message}"}" ++ "}"

structure Lists where
  publicApi : List String
  links : List Entry
  provedRuns : List String × List Entry
  unused : List String × List Entry
  findings : List ListFinding

def readLists (root : System.FilePath) : IO Lists := do
  let read := fun (path : String) => do
    let (comments, entries, unreadable) := parse ((← Generated.readIfExists (root / path)).getD "")
    return (comments, entries, unreadable.map fun line =>
      (⟨path, s!"line {line} is not `package name reason`, or gives a name again"⟩ : ListFinding))
  let (publicApi, unreadable) := parseApi ((← Generated.readIfExists (root / publicApiPath)).getD "")
  let f1 := unreadable.map fun line => (⟨publicApiPath, s!"line {line} is not `name reason`, gives "
    ++ "a name again, or gives an example for the reason"⟩ : ListFinding)
  let (_, links, f2) ← read linksPath
  let (c3, provedRuns, f3) ← read provedRunsPath
  let (c4, unused, f4) ← read unusedPath
  return ⟨publicApi, links, (c3, provedRuns), (c4, unused), f1 ++ f2 ++ f3 ++ f4⟩

def expectedOfFixture : List Violation :=
  let ns := `LanesReach.Fixture
  [.notRun (ns ++ `step_count) (ns ++ `step) (some (ns ++ `stepTyped)),
   .aboutNothing (ns ++ `small_zero), .aboutNothing (ns ++ `modelStep_comm),
   .unused (ns ++ `forgotten)]

/-- `twins` on text: the affixes of a replacement, in one namespace, and what is none. -/
def twinsFixture : List (String × Bool) :=
  let code := "namespace A\ndef step := 1\n@[inline] private def stepTyped := 2\nstructure TypedStore\n"
    ++ "structure TypedStoreE\nabbrev QueryM := Nat\nabbrev QueryME := Nat\nnamespace Config\n"
    ++ "def claimed := 1\ndef claimedSafe := 2\nend Config\nstructure Route\nstructure TypedRoute\n"
    ++ "def get := 1\ndef getMany := 2\ndef insert := 1\ndef insertOp := 2\nstructure Db\n"
    ++ "structure DbM\ndef url := 1\ndef rawUrl := 2\ntheorem run : True := trivial\n"
    ++ "theorem run' : True := trivial\nend A\nnamespace B\ndef stepTyped := 3\ndef run := 1\n"
    ++ "def run' := 2\nend B\n"
  let found := (Twins.pairs ((Twins.declarations code).map fun (name, line) => (name, "A.lean", line))).map
    fun (name, twin, _, line) => (name, twin, line)
  [("twins: a suffix or a prefix of a replacement in the same namespace, at the second's line",
      found == [("A.step", "A.stepTyped", 3), ("A.TypedStore", "A.TypedStoreE", 5),
        ("A.QueryM", "A.QueryME", 7), ("A.Config.claimed", "A.Config.claimedSafe", 10),
        ("A.Route", "A.TypedRoute", 13), ("B.run", "B.run'", 28)]),
   ("twins: a comment that says code is kept, by line",
      Twins.keptLines "a\nLegacy fallback\nkept for existing tests\n\nDeprecated: use b\nkeeps" == [2, 3, 5])]

/-- `lanes lint` on a small copy of this repository's shape: a pair outside the baseline and a
comment over its count are findings, the baselines allow them, and `--fix` only removes. -/
def lintFixture : IO (List (String × Bool)) := do
  IO.FS.withTempDir fun root => do
    let write := fun (path text : String) => do
      if let some dir := (root / path).parent then IO.FS.createDirAll dir
      IO.FS.writeFile (root / path) text
    let twins := fun (options : Lint.Options) => do
      return ((← Lint.lint root options).findings.filter (·.rule == "twins")).map fun f =>
        (f.file.toString, f.line)
    write "Lanes.lean" ""
    write "LanesCli/Layers.lean" ""
    write "Lanes/A.lean" "namespace A\n/-- Legacy. -/\ndef step := 1\ndef stepTyped := 2\nend A\n"
    let bare ← twins {}
    write Twins.baselinePath "A.step A.stepTyped\nA.gone A.goneE\n"
    write Twins.keptBaselinePath "Lanes/A.lean 3\n"
    let stale ← twins {}
    let fixed ← twins { fix := true }
    let pairs ← IO.FS.readFile (root / Twins.baselinePath)
    let counts ← IO.FS.readFile (root / Twins.keptBaselinePath)
    write "Lanes/A.lean" "namespace A\n/-- Legacy. -/\ndef step := 1\ndef stepTyped := 2\ndef stepNew := 3\nend A\n"
    let grown ← twins { fix := true }
    return [
      ("lint twins: with no baseline the pair and the comment are findings",
        bare == [("Lanes/A.lean", 4), ("Lanes/A.lean", 2)]),
      ("lint twins: a baseline allows them, and one above the code is a finding of each list",
        stale == [(Twins.baselinePath, 1), (Twins.keptBaselinePath, 1)]),
      ("lint twins: --fix drops the pair that is gone and lowers the count",
        fixed.isEmpty && pairs == "A.step A.stepTyped\n" && counts == "Lanes/A.lean 1\n"),
      ("lint twins: --fix adds no pair",
        grown == [("Lanes/A.lean", 5)])]

/-- The fixture, with the link that holds and then with one that does not: the violations are
exactly the expected ones, and without a link each theorem about `run` is one more. -/
def runFixture (root : System.FilePath) : IO UInt32 := do
  let package := fixture root
  let facts ← load package
  let ns := `LanesReach.Fixture
  let linked := analyse facts package.roots package.gated [⟨ns ++ `run, ns ++ `runSql_eq_run⟩]
  let unlinked := analyse facts package.roots package.gated [⟨ns ++ `run, ns ++ `run_eq⟩]
  let unlisted := analyse facts [ns ++ `serve] package.gated [⟨ns ++ `run, ns ++ `runSql_eq_run⟩]
  let site := fixtureSite root
  let ofSite := analyse (← load site) site.roots site.gated []
  let same := fun (a : Array Violation) (b : List Violation) =>
    a.size == b.length && b.all a.contains
  let results := [
    ("a theorem about what was replaced, one about nothing, and what nothing names; public "
      ++ "API no application calls, and what it calls, are run",
      same linked.violations expectedOfFixture && linked.badLinks.isEmpty),
    ("a link whose theorem relates nothing that runs is refused, and its definition is not run",
      unlinked.badLinks.length == 1 && same unlinked.violations (expectedOfFixture ++
        [.notRun (ns ++ `run_eq) (ns ++ `run) none,
         .notRun (ns ++ `runSql_eq_run) (ns ++ `run) none])),
    ("a library definition that is neither public API nor called is not run, though proved",
      same unlisted.violations (expectedOfFixture ++
        [.notRun (ns ++ `client_sent) (ns ++ `client) none,
         .notRun (ns ++ `client_sent) (ns ++ `sent) none])),
    ("an application's theorem about its own definition that `main` does not reach is a "
      ++ "violation; one about a library definition is not judged",
      same ofSite.violations [.notRun (ns ++ `orphan_eq) (ns ++ `orphan) none]
        && !ofSite.reached.contains (ns ++ `step)),
    ("what a recursive function calls is reached, and the body of a partial definition is what "
      ++ "runs in its place",
      linked.reached.contains (ns ++ `stepTyped)
        && (refs facts.env {} `IO.iterate).contains (Compiler.mkUnsafeRecName `IO.iterate)
        && (refs facts.env (csimpReplacements facts.env) `List.map).contains `List.mapTR)]
    ++ twinsFixture ++ (← lintFixture)
  for (name, ok) in results do
    IO.println s!"{if ok then "ok  " else "FAIL"} lanesReach fixture: {name}"
  unless results.all (·.2) do
    for v in linked.violations ++ unlinked.violations ++ unlisted.violations ++ ofSite.violations do IO.println s!"  {repr v}"
  return if results.all (·.2) then 0 else 1

def run (args : Args) : IO UInt32 := do
  let root : System.FilePath := "."
  if args.fixture then return ← runFixture root
  let lists ← readLists root
  let start ← IO.monoMsNow
  let package ← match args.app with
    | some dir => application root dir
    | none => library root lists.publicApi
  let facts ← load package
  let links := (lists.links.filter (·.package == package.name)).map fun e =>
    (⟨e.name.toName, (e.reason.splitOn " ").head!.toName⟩ : Link)
  let inApp := args.app.isSome
  let assumed := if inApp then (lists.links.filter (·.package == "lanes")).map (·.name.toName) else []
  let analysis := analyse facts package.roots package.gated links assumed.contains
  for name in args.why do
    let c := name.toName
    if analysis.reached.contains c then
      IO.println (" <- ".intercalate ((path analysis.reached c).reverse.map (·.toString)))
    else IO.println s!"{c}: not reached"
  for name in args.subjects do
    IO.println s!"{name}: {(facts.subjects name.toName).toList.map fun d =>
      (d, analysis.reached.contains d)}"
  let mut findings := lists.findings
  for r in package.roots do
    unless facts.env.contains r do
      findings := findings ++ [⟨args.app.getD publicApiPath, s!"`{r}` names no declaration"⟩]
    if !inApp && r != server && !facts.production r then
      findings := findings ++ [⟨publicApiPath, s!"`{r}` is no production definition"⟩]
  for t in package.gated do
    unless facts.env.contains t do
      findings := findings ++ [⟨"Axioms", s!"the gated `{t}` is in no module that was read"⟩]
  for l in analysis.badLinks do
    findings := findings ++ [⟨linksPath, s!"`{l.by_}` is not a gated theorem with `{l.definition}` "
      ++ "and a definition that runs in its statement"⟩]
  let allowed := fun (entries : List Entry) (v : Violation) =>
    entries.any fun e => e.name == v.key.toString && e.package == package.name
  let listOf := fun (v : Violation) =>
    if v.rule == "unused" then lists.unused.2 else lists.provedRuns.2
  let violations := analysis.violations.toList
  let open_ := if args.all then violations else violations.filter fun v => !allowed (listOf v) v
  let mut fixed := []
  for (path, rule, (comments, entries)) in
      [(provedRunsPath, "proved-runs", lists.provedRuns), (unusedPath, "unused", lists.unused)] do
    let needed := fun name => violations.any fun v => v.rule == rule && v.key.toString == name
    let gone := stale package.name entries needed
    if gone.isEmpty then continue
    if args.fix then
      IO.FS.writeFile (root / path) (render comments (entries.filter (!gone.contains ·)))
      fixed := fixed ++ [s!"{path}: {gone.length} lines that allow nothing now"]
    else
      findings := findings ++ gone.map fun e => ⟨path, s!"`{e.name}` allows nothing now: run "
        ++ "`lake exe lanesReach --fix`" ++ (if args.app.isSome then s!" --app {args.app.get!}" else "")⟩
  let failed := open_.length + findings.length
  let elapsed := (← IO.monoMsNow) - start
  if args.json then
    IO.println ("[" ++ ",".intercalate (open_.map (fun v => v.json package.name (moduleOf facts.env v.key)) ++ findings.map (·.json)) ++ "]")
  else
    for line in fixed do IO.println s!"fixed {line}"
    for v in open_ do IO.println s!"[{v.rule}] {v.describe}"
    for f in findings do IO.println s!"[reach-lists] {f.path}: {f.message}"
    let baselined := violations.length - (violations.filter fun v => !allowed (listOf v) v).length
    IO.println s!"lanesReach: {package.name}: {package.gated.length} gated theorems, \
      {analysis.reached.size} constants reached from {package.roots.length} roots, \
      {baselined} violations baselined, {failed} findings, {elapsed} ms"
  return if failed == 0 || args.all then 0 else 1

end Lanes.Reach

def main (args : List String) : IO UInt32 := do
  match Lanes.Reach.parseArgs args {} with
  | .error why =>
    IO.eprintln why
    IO.eprint Lanes.Reach.usage
    return 1
  | .ok parsed =>
    try Lanes.Reach.run parsed
    catch e =>
      IO.eprintln s!"lanesReach: {e}\nlanesReach reads built modules: run `lake build` first, in the application too with `--app`"
      return 1
