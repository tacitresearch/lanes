/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean
import LanesCli.Lint
import LanesReach.Baseline
import LanesReach.Graph
import LanesReach.Names

/-!
# `lanesReach`

`proved-runs` (`AGENTS.md`, "What `lanesReach` checks"), decided on the built modules: the gate
on an example with `--app examples/<name>`, and the library's report, which fails nothing, with
`--library`. `--names` is the check of `LanesReach/Names.lean`.
-/

open Lean Lanes.Cli

namespace Lanes.Reach

structure Args where
  app : Option String := none
  /-- Print the library's report. -/
  library : Bool := false
  /-- In the report, the roots are the server and what an importer can name. -/
  publicRoots : Bool := false
  /-- In the report, list only the definitions of the files under this path. -/
  only : Option String := none
  /-- In the report, list the unused definitions too. -/
  unused : Bool := false
  fix : Bool := false
  json : Bool := false
  /-- Run on `LanesReach/Fixture/` and compare with what is expected. -/
  fixture : Bool := false
  /-- Check the names the Markdown files write. -/
  names : Bool := false
  /-- Print how each of these names is reached. -/
  why : List String := []
  /-- Print the subjects of each of these theorems. -/
  subjects : List String := []

def usage : String :=
  "lanesReach --app <dir> [--fix] [--json] [--why <name>]... [--subjects <theorem>]...\n           | --library [--public-roots] [--only <path>] [--unused] [--why <name>]... [--subjects <theorem>]...\n           | --names\n           | --fixture\n"

def parseArgs : List String → Args → Except String Args
  | [], a =>
    if a.fixture || a.names || a.app.isSome != a.library then .ok a
    else .error "lanesReach: give one of `--app <dir>`, `--library`, `--names` and `--fixture`"
  | "--app" :: dir :: rest, a => parseArgs rest { a with app := some dir }
  | "--library" :: rest, a => parseArgs rest { a with library := true }
  | "--public-roots" :: rest, a => parseArgs rest { a with publicRoots := true }
  | "--only" :: path :: rest, a => parseArgs rest { a with only := some path }
  | "--unused" :: rest, a => parseArgs rest { a with unused := true }
  | "--fix" :: rest, a => parseArgs rest { a with fix := true }
  | "--json" :: rest, a => parseArgs rest { a with json := true }
  | "--fixture" :: rest, a => parseArgs rest { a with fixture := true }
  | "--names" :: rest, a => parseArgs rest { a with names := true }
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
  | some .lib | some .runtime | some .db | some .web | some .ext | some .lanes => true
  | some .services => !Layers.isVerificationOrTest path
  | _ => false

def libraryOwn (module : Name) : Bool :=
  module.getRoot == `Lanes || module.getRoot == `LanesTests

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

/-- The library, served from `Lanes.Http.serve`: nothing is checked in for its report. -/
def library (root : System.FilePath) : IO Package := do
  let gateFiles ← leanFiles root "LanesTests/Axioms"
  let sources := (← leanFiles root "Lanes") ++ ["Lanes.lean"] ++ gateFiles
  return {
    name := "lanes"
    searchPath := [root / ".lake" / "build" / "lib" / "lean"]
    sources := [root]
    imports := sources.map moduleName
    roots := [`Lanes.Http.serve]
    gated := ← gatesOf root gateFiles
    scope := { production := libraryProduction, own := libraryOwn, judged := libraryProduction } }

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
      judged := production.contains } }

/-- The directories of the examples: those of `examples/` with a lakefile. -/
def examples (root : System.FilePath) : IO (List String) := do
  let mut found := []
  for entry in ← (root / "examples").readDir do
    if ← (entry.path / "lakefile.toml").pathExists <||> (entry.path / "lakefile.lean").pathExists then
      found := s!"examples/{entry.fileName}" :: found
  return Generated.sortStrings found

/-- A library: `serve` is its server. -/
def fixture (root : System.FilePath) : Package :=
  let ns := `LanesReach.Fixture
  { name := "fixture"
    searchPath := [root / ".lake" / "build" / "lib" / "lean"]
    sources := [root]
    imports := [ns ++ `App, ns ++ `Proofs]
    roots := [ns ++ `serve]
    gated := [`stepTyped_count, `step_count, `viaModel_eq, `small_zero, `modelStep_comm, `run_eq,
      `runSql_eq_run, `client_sent, `behindPartial_eq].map (ns ++ ·)
    scope := { production := (· == ns ++ `App), own := (ns.isPrefixOf ·)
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
               own := (ns.isPrefixOf ·), judged := (· == ns ++ `Site) } }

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
  let env ← importModules (package.imports.toArray.map ({ module := ·, importAll := true })) {}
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

def Unrun.describe (v : Unrun) : String :=
  s!"{v.claim}: `{v.definition}` is in its statement and nothing served reaches it"
    ++ (match v.nearest with | some n => s!" (`{n}` is reached)" | none => "")

def Unrun.json (package : String) (module : Option Name) (v : Unrun) : String :=
  let fields := [("package", package), ("claim", v.claim.toString), ("definition", v.definition.toString)]
    ++ (v.nearest.map fun n => ("nearest", n.toString)).toList
    ++ (module.map fun m => ("file", modulePath m)).toList
  let data := ",".intercalate (fields.map fun (k, x) => s!"{Lint.jsonString k}:{Lint.jsonString x}")
  "{" ++ s!"\"name\":\"proved-runs\",\"kind\":\"check\",\"status\":\"failed\","
    ++ s!"\"detail\":{Lint.jsonString v.describe},\"data\":\{{data}}" ++ "}"

/-- A finding that is no violation of the rule: a baseline line no one can read or that allows
nothing, a gated theorem that was not read. -/
structure ListFinding where
  path : String
  message : String

def ListFinding.json (f : ListFinding) : String :=
  "{" ++ s!"\"name\":\"reach-lists\",\"kind\":\"check\",\"status\":\"failed\","
    ++ s!"\"detail\":{Lint.jsonString s!"{f.path}: {f.message}"}" ++ "}"

/-- The report's lines, and its two counts last. It fails nothing: `main` exits 0 with it. -/
def Report.lines (r : Report) (env : Environment) (roots : Nat) (args : Args)
    (rootsOnly : Array (Name × Array Name)) : List String :=
  let file := fun (c : Name) => ((moduleOf env c).map modulePath).getD "?"
  let listed := fun (c : Name) => args.only.all fun path => (file c).startsWith path
  let proved := (r.proved.toList.filter (listed ·.1.definition)).map fun (v, claims) =>
    s!"[proved, not reached] {v.definition} ({file v.definition}): in the statement of "
      ++ ", ".intercalate (claims.toList.map (·.toString))
      ++ (match v.nearest with | some n => s!" (`{n}` is reached)" | none => "")
  let alone := (rootsOnly.toList.filter (listed ·.1)).map fun (c, claims) =>
    s!"[public, called by nothing] {c} ({file c})"
      ++ (if claims.isEmpty then "" else ": in the statement of "
        ++ ", ".intercalate (claims.toList.map (·.toString)))
  let unused := r.unused.toList.filter listed
  let from_ := if args.publicRoots then "the server and what an importer can name"
    else "the server and what the examples call"
  proved ++ alone ++ (if args.unused then unused.map fun c => s!"[unused] {c} ({file c})" else [])
    ++ [s!"lanesReach: library report, advisory: from {roots} roots ({from_}), {proved.length} "
    ++ s!"executable definitions in gated statements are not reached"
    ++ (if args.publicRoots then s!", {alone.length} public definitions are called by nothing" else "")
    ++ s!", and {unused.length} definitions are unused"
    ++ (if args.unused then "" else " (`--unused` lists them)")]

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

def explain (args : Args) (facts : Facts) (analysis : Analysis) : IO Unit := do
  for name in args.why do
    let c := name.toName
    if analysis.reached.contains c then
      IO.println (" <- ".intercalate ((path analysis.reached c).reverse.map (·.toString)))
    else IO.println s!"{c}: not reached"
  for name in args.subjects do
    IO.println s!"{name}: {(facts.subjects name.toName).toList.map fun d =>
      (d, analysis.reached.contains d)}"

/-- The report on `package`, with what `apps` call of it for roots too, or with what an importer
can name: it fails nothing. -/
def report (package : Package) (apps : List Package) (args : Args) : IO UInt32 := do
  let mut uses : Std.HashSet Name := {}
  for app in apps do
    uses := uses.insertMany (← load app).uses
  let facts ← load package
  let roots := package.roots ++ (if args.publicRoots then facts.publicRoots.toList
    else uses.toList.filter facts.judged)
  let analysis := analyse facts roots package.gated
  explain args facts analysis
  let mut about : Std.HashMap Name (Array Name) := {}
  if args.publicRoots then
    for claim in package.gated do
      for d in facts.subjects claim do about := about.insert d ((about.getD d #[]).push claim)
  let rootsOnly := if args.publicRoots then
    (facts.rootsOnly analysis uses).map fun c => (c, about.getD c #[]) else #[]
  for line in (facts.report analysis).lines facts.env roots.length args rootsOnly do
    IO.println line
  return 0

/-- The fixture: the gate on its application, and the report on its library. -/
def runFixture (root : System.FilePath) : IO UInt32 := do
  let ns := `LanesReach.Fixture
  let site := fixtureSite root
  let siteFacts ← load site
  let ofSite := analyse siteFacts site.roots site.gated
  let package := fixture root
  let facts ← load package
  let served := analyse facts package.roots package.gated
  let withUses := analyse facts (package.roots ++ siteFacts.uses.toList) package.gated
  let listed := facts.report withUses
  let results := [
    ("an application's theorem about its own definition that `main` does not reach is a "
      ++ "violation; one about a library definition is not judged",
      ofSite.unrun == #[⟨ns ++ `orphan_eq, ns ++ `orphan, none⟩]
        && !ofSite.reached.contains (ns ++ `step)),
    ("what an application's production code calls of the library, its unreached code too",
      siteFacts.uses == #[ns ++ `client, ns ++ `serve]),
    ("the report: what is proved and neither served nor called by an application, with its "
      ++ "theorems, and what nothing names",
      listed.proved.map (fun (v, claims) => (v.definition, v.nearest, claims))
          == #[(ns ++ `run, none, #[ns ++ `run_eq, ns ++ `runSql_eq_run]),
               (ns ++ `step, some (ns ++ `stepTyped), #[ns ++ `step_count])]
        && listed.unused == #[ns ++ `forgotten]),
    ("the report: without what the application calls, that is not reached either",
      (facts.report served).proved.map (·.1.definition)
        == #[ns ++ `client, ns ++ `run, ns ++ `sent, ns ++ `step]),
    ("what a recursive function, a `@[no_expose]` or `private` helper in a `module`, or a partial "
      ++ "definition calls is reached",
      served.reached.contains (ns ++ `stepTyped)
        && served.reached.contains (ns ++ `hiddenStep)
        && served.reached.contains (ns ++ `behindPartial)
        && (refs facts.env {} `IO.iterate).contains (Compiler.mkUnsafeRecName `IO.iterate)
        && (refs facts.env (csimpReplacements facts.env) `List.map).contains `List.mapTR),
    ("libraryProduction includes `runtime` and `ext` and excludes verification and test modules",
      libraryProduction `Lanes.Runtime.IO.Runner
        && libraryProduction `Lanes.Web.IO.App
        && libraryProduction `Lanes.Db.Jobs
        && !libraryProduction `Lanes.Db.JobsSound
        && !libraryProduction `Lanes.Testing),
    ("write-set allow-list gate flags a guarded store/serving bypass in an `App.Spec`-gated app "
      ++ "and passes when only allow-listed entrypoints are called",
      siteFacts.writeBypasses site.gated (specPrefix := ns ++ `page) (guarded := [ns ++ `client])
        == #[⟨ns ++ `page, ns ++ `client⟩]
        && (siteFacts.writeBypasses site.gated (specPrefix := ns ++ `page) (guarded := [ns ++ `step])).isEmpty
        && (siteFacts.writeBypasses site.gated (guarded := [ns ++ `client])).isEmpty)]
    ++ [("the report exits 0 with what it lists", (← report package [site] {}) == 0)]
    ++ twinsFixture ++ (← lintFixture) ++ Names.fixture
  for (name, ok) in results do
    IO.println s!"{if ok then "ok  " else "FAIL"} lanesReach fixture: {name}"
  unless results.all (·.2) do
    IO.println s!"  {repr ofSite.unrun}\n  {siteFacts.uses}\n  {repr listed.proved}\n  {listed.unused}"
  return if results.all (·.2) then 0 else 1

/-- The gate on the application in `dir`. -/
def gate (root : System.FilePath) (dir : String) (args : Args) : IO UInt32 := do
  let start ← IO.monoMsNow
  let package ← application root dir
  let facts ← load package
  let analysis := analyse facts package.roots package.gated
  explain args facts analysis
  let (comments, entries, unreadable) :=
    parse ((← Generated.readIfExists (root / baselinePath)).getD "")
  let mut findings : List ListFinding := unreadable.map fun line =>
    ⟨baselinePath, s!"line {line} is not `package name reason`, or gives a name again"⟩
  unless facts.env.contains `main do findings := findings ++ [⟨dir, "it has no `main`"⟩]
  let docs ← (← Names.markdown (root / dir)).mapM fun (file : String) =>
    return (s!"{dir}/{file}", ← IO.FS.readFile (root / dir / file))
  -- The documents of an application name the test kit too, which its `main` does not import.
  let withKit ← importModules ((package.imports ++ [`Lanes.Testing]).toArray.map ({ module := · })) {}
  for (file, line, name) in Names.unnamed docs (Names.ofEnv withKit) do
    findings := findings ++ [⟨file, s!"line {line}: `{name}` names no declaration and no module"⟩]
  for t in package.gated do
    unless facts.env.contains t do
      findings := findings ++ [⟨"Axioms", s!"the gated `{t}` is in no module that was read"⟩]
  for b in facts.writeBypasses package.gated do
    let file := ((moduleOf facts.env b.caller).map fun m => s!"{dir}/{modulePath m}").getD dir
    findings := findings ++ [⟨file, s!"write-set bypass: `{b.caller}` directly references `{b.target}` "
      ++ "outside the allow-listed `App.run` / `App.withStore` surface of `App.Spec`"⟩]
  let unrun := analysis.unrun.toList
  let listed := fun (name : String) => entries.any fun e => e.package == package.name && e.name == name
  let open_ := unrun.filter fun v => !listed v.definition.toString
  let gone := stale package.name entries fun name => unrun.any (·.definition.toString == name)
  let mut fixed := []
  unless gone.isEmpty do
    if args.fix then
      IO.FS.writeFile (root / baselinePath) (render comments (entries.filter (!gone.contains ·)))
      fixed := [s!"{baselinePath}: {gone.length} lines that allow nothing now"]
    else
      findings := findings ++ gone.map fun e => ⟨baselinePath, s!"`{e.name}` allows nothing now: "
        ++ s!"run `lake exe lanesReach --fix --app {dir}`"⟩
  let failed := open_.length + findings.length
  if args.json then
    IO.println ("[" ++ ",".intercalate (open_.map (fun v =>
      v.json package.name (moduleOf facts.env v.definition)) ++ findings.map (·.json)) ++ "]")
  else
    for line in fixed do IO.println s!"fixed {line}"
    for v in open_ do IO.println s!"[proved-runs] {v.describe}"
    for f in findings do IO.println s!"[reach-lists] {f.path}: {f.message}"
    IO.println s!"lanesReach: {package.name}: {package.gated.length} gated theorems, \
      {analysis.reached.size} constants reached from `main`, \
      {unrun.length - open_.length} violations baselined, {failed} findings, \
      {(← IO.monoMsNow) - start} ms"
  return if failed == 0 then 0 else 1

/-- `names` on the Markdown files outside the examples, against every built module of `Lanes/`,
`LanesTests/` and `LanesCli/` that is not a program's root, which would declare a second `main`.
An example's own files are read by its gate. -/
def names (root : System.FilePath) : IO UInt32 := do
  let start ← IO.monoMsNow
  let sources := (← leanFiles root "Lanes") ++ ["Lanes.lean"] ++ (← leanFiles root "LanesTests")
    ++ (← leanFiles root "LanesCli")
  let modules := (sources.filter fun f => !f.endsWith "Main.lean").map moduleName
  initSearchPath (← findSysroot) [root / ".lake" / "build" / "lib" / "lean"]
  let env ← importModules (modules.toArray.map ({ module := · })) {}
  let dirs ← examples root
  let files := (← Names.markdown root).filter fun file => !dirs.any fun dir => file.startsWith s!"{dir}/"
  let docs ← files.mapM fun (file : String) => return (file, ← IO.FS.readFile (root / file))
  let written ← dirs.mapM fun (dir : String) => do
    let mut text := ""
    for file in ← leanFiles (root / dir) "" do text := text ++ (← IO.FS.readFile (root / dir / file)) ++ "\n"
    return Names.Example.ofText text
  let findings := Names.unnamed docs (Names.ofEnv env) written
  for (file, line, name) in findings do
    IO.println s!"[names] {file}:{line}: `{name}` names no declaration and no module"
  IO.println s!"lanesReach: names: {docs.length} files, {findings.length} findings, \
    {(← IO.monoMsNow) - start} ms"
  return if findings.isEmpty then 0 else 1

def run (args : Args) : IO UInt32 := do
  let root : System.FilePath := "."
  if args.fixture then return ← runFixture root
  if args.names then return ← names root
  match args.app with
  | some dir => gate root dir args
  | none => report (← library root) (← (← examples root).mapM (application root)) args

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
      IO.eprintln s!"lanesReach: {e}\nlanesReach reads built modules: run `lake build` first, in the application too with `--app`, and in every example with `--library`"
      return 1
