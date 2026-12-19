/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean
import LanesCli.Args
import LanesCli.Lint
import LanesCli.New
import LanesReach.Graph
import LanesReach.Import
import LanesReach.Names
import LanesReach.Receipt

/-!
# `lanesReach`

`proved-runs` (`AGENTS.md`, "Build & Checks"), decided on the built modules: the gate
on an example with `--app examples/<name>`, and the library's report, which fails nothing, with
`--library`. `--names` is the check of `LanesReach/Names.lean`.
-/

open Lean Lanes.Cli

namespace Lanes.Reach

structure Args where
  app : Option String := none
  /-- Print the receipt of `--app <dir>` (`LanesReach/Receipt.lean`). -/
  receipt : Bool := false
  /-- With `receipt`: write it to `<dir>/SPEC.md`, printing nothing. -/
  write : Bool := false
  /-- With `receipt`: fail when `<dir>/SPEC.md` is not it, printing the first line that differs. -/
  check : Bool := false
  /-- Print the library's report. -/
  library : Bool := false
  /-- In the report, the roots are the server and what an importer can name. -/
  publicRoots : Bool := false
  /-- In the report, list only the definitions of the files under this path. -/
  only : Option String := none
  /-- In the report, list the unused definitions too. -/
  unused : Bool := false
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
  "lanesReach --app <dir> [--receipt [--write | --check]] [--json] [--why <name>]... [--subjects <theorem>]...\n           | --library [--public-roots] [--only <path>] [--unused] [--why <name>]... [--subjects <theorem>]...\n           | --names\n           | --fixture\n"

def parseArgs : List String → Args → Except String Args
  | [], a =>
    if a.fixture || a.names || a.app.isSome != a.library then
      if a.receipt && a.app.isNone then
        .error "lanesReach: `--receipt` requires `--app <dir>`"
      else if (a.write || a.check) && !a.receipt then
        .error "lanesReach: `--write` and `--check` require `--receipt`"
      else if a.write && a.check then
        .error "lanesReach: give one of `--write` and `--check`"
      else .ok a
    else .error "lanesReach: give one of `--app <dir>`, `--library`, `--names` and `--fixture`"
  | "--app" :: dir :: rest, a => parseArgs rest { a with app := some dir }
  | "--receipt" :: rest, a => parseArgs rest { a with receipt := true }
  | "--write" :: rest, a => parseArgs rest { a with write := true }
  | "--check" :: rest, a => parseArgs rest { a with check := true }
  | "--library" :: rest, a => parseArgs rest { a with library := true }
  | "--public-roots" :: rest, a => parseArgs rest { a with publicRoots := true }
  | "--only" :: path :: rest, a => parseArgs rest { a with only := some path }
  | "--unused" :: rest, a => parseArgs rest { a with unused := true }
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

/-- Whether a file of an application is production: not a proof, not a test, and not in its `Model`
slot, which only its proofs and tests import (`docs/APP_LAYOUT.md`), like the library's models. -/
def appProduction (file : String) : Bool :=
  let path := System.FilePath.mk file
  !Lint.isTestFile path && !Lint.isProofFile path && Lint.appLayerOf file != some .model

/-- An application in `dir`: served from its `main`, with its gates in `Proofs/Axioms.lean`, and
every module outside its proofs, tests and `Model` production (`appProduction`). -/
def application (root : System.FilePath) (dir : String) : IO Package := do
  let appRoot := root / dir
  let sources := (← leanFiles appRoot "").filter fun f => !Lint.isTestFile (System.FilePath.mk f)
  let modules := sources.map moduleName
  let production := (sources.filter appProduction).map moduleName
  let gateFiles := sources.filter (·.endsWith "Axioms.lean")
  -- Its name is its package's, whatever path it was given by: `--app .` names no directory.
  let name := ((← Generated.readIfExists (appRoot / "lakefile.toml")).bind New.packageName).getD
    ((System.FilePath.mk dir).fileName.getD dir)
  return {
    name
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

/-- Whether the starts read are one `Mem.held` not applied in full, read as a start whose memory was
not read. -/
def partlyStarted (r : List (Option Name × Option Expr × Expr × Option Name)) : Bool :=
  r.length == 1 && r.all fun (n, st, e, d) => n.isNone && st.isNone && d.isSome
    && e.getAppFn.isConstOf `Lanes.Mem.held && e.getAppNumArgs < 3

/-- What `Receipt.concludesPreserves` makes of statements about the operations `Op`: whether each
says what a memory of them keeps within, and if so of which memory and of which memories its
binders range over. In order: a `Mem.Preserves` of one memory; of the memory a binder names; of it
under a hypothesis on the binder; of it under a subtype; under a binder its memory does not use;
one taken as a hypothesis; its negation; and one of other operations. -/
def preservesCases (env : Environment) : IO (List (Option Receipt.Kept)) := do
  let preserves (ops mem : Expr) := mkApp4 (mkConst `Lanes.Mem.Preserves) ops (mkConst `M) mem
    (mkConst `J)
  let ops := mkConst `Op
  let one := mkConst `one
  let arrow (a b : Expr) := Expr.forallE `h a b .default
  let overNat (body : Expr) := Expr.forallE `n (mkConst ``Nat) body .default
  let isZero := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Nat) (.bvar 0) (mkNatLit 0)
  let zeroes := mkApp2 (mkConst ``Subtype [Level.one]) (mkConst ``Nat)
    (.lam `m (mkConst ``Nat) isZero .default)
  let ofConfig (arg : Expr) := mkApp (mkConst `ofConfig) arg
  [ preserves ops one,
    overNat (preserves ops (ofConfig (.bvar 0))),
    overNat (arrow isZero (preserves ops (ofConfig (.bvar 1)))),
    Expr.forallE `n zeroes (preserves ops (ofConfig (mkApp3 (mkConst ``Subtype.val [Level.one])
      (mkConst ``Nat) (.lam `m (mkConst ``Nat) isZero .default) (.bvar 0)))) .default,
    overNat (preserves ops one),
    arrow (preserves ops one) (mkConst ``True),
    arrow (preserves ops one) (mkConst ``False),
    preserves (mkConst `Other) one,
    overNat (arrow (mkConst ``False) (preserves ops (ofConfig (.bvar 1)))),
    arrow (mkConst ``False) (preserves ops one),
    overNat (preserves ops (ofConfig (.app (.lam `m (mkConst ``Nat) (mkNatLit 0) .default) (.bvar 0)))),
    overNat (preserves ops (mkApp2 (mkConst `ofConfig) (.bvar 0) (.bvar 0))),
    overNat (preserves ops (ofConfig (mkApp (mkConst ``Nat.succ) (.bvar 0)))),
    overNat (arrow (mkConst ``Empty) (preserves ops (ofConfig (.bvar 1)))),
    arrow (mkConst ``Empty) (preserves ops one),
    Expr.forallE `f (arrow (mkConst ``Nat) (mkConst ``Nat)) (overNat (preserves ops
      (.app (.bvar 1) (.bvar 0)))) .default,
    Expr.forallE `m (mkConst ``Nat) (preserves ops (.bvar 0)) .default,
    overNat (mkApp4 (mkConst `Lanes.Mem.Preserves) ops (mkApp (mkConst ``Fin) (.bvar 0)) one
      (mkConst `J)),
    Expr.forallE `T (.sort (.succ .zero)) (Expr.forallE `m (mkConst ``Nat)
      (mkApp4 (mkConst `Lanes.Mem.Preserves) ops (.bvar 1) (.bvar 0) (mkConst `J)) .default)
      .default ].mapM fun t =>
    Receipt.concludesPreservesIn env ops t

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
    gated := [`page_serve, `add_zero_right, `orphan_eq, `keep_n, `step_zero].map (ns ++ ·)
    scope := { production := fun m => m == ns ++ `App || m == ns ++ `Site
               own := (ns.isPrefixOf ·), judged := (· == ns ++ `Site) } }

/-- An application whose routers keep process memory (`LanesReach/Fixture/Memory.lean`). -/
def fixtureMemory (root : System.FilePath) : Package :=
  let ns := `LanesReach.Fixture.Memory
  { fixture root with
    name := "memory"
    imports := [ns]
    roots := [ns ++ `start]
    gated := [`counter_preserves, `counter_one_preserves, `counter_alias_preserves,
      `counter_vacuous_preserves, `counter_dropped_preserves, `counter_through_preserves,
      `counter_empty_preserves, `counter_instance_preserves, `made_preserves, `doubled_preserves, `flag_preserves,
      `unit_preserves, `alias_state_preserves, `fin_preserves, `gauge_preserves, `level_preserves, `shade_unit_preserves, `tally_preserves, `tallyAlias_preserves, `pile_preserves,
      `clock_preserves].map (ns ++ ·)
    scope := { production := (· == ns), own := (ns.isPrefixOf ·), judged := (· == ns) } }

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

/-- The facts of the built modules, with their extensions loaded (`importWithExtensions`): the
receipt prints statements with the notation they hold. Of the modules' code, only their
initializers run here, and their unexpanders and delaborators when the receipt prints. -/
def load (package : Package) : IO Facts := do
  initSearchPath (← findSysroot) package.searchPath
  let env ← importWithExtensions (package.imports.toArray.map ({ module := ·, importAll := true }))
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

/-- A finding that is no violation of `proved-runs`: a missing `main`, an unnamed Markdown
reference, a gated theorem that was not read, a write-set bypass, or an unproved `App.Writes`. -/
structure ListFinding where
  path : String
  message : String
  name : String := "reach-lists"
  extraJson : String := ""

def ListFinding.json (f : ListFinding) : String :=
  "{" ++ s!"\"name\":{Lint.jsonString f.name},\"kind\":\"check\",\"status\":\"failed\","
    ++ s!"\"detail\":{Lint.jsonString s!"{f.path}: {f.message}"}" ++ f.extraJson ++ "}"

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

/-- `lanes lint` on a small copy of this repository's shape: every twin pair under `Lanes/` or
`examples/`, every kept-code comment under `Lanes/`, unlisted concurrency primitives, and silent
`pure .unknown` adapter defaults are findings. -/
def lintFixture : IO (List (String × Bool)) := do
  let twinResults ← IO.FS.withTempDir fun root => do
    let write := fun (path text : String) => do
      if let some dir := (root / path).parent then IO.FS.createDirAll dir
      IO.FS.writeFile (root / path) text
    let twins := fun (options : Lint.Options) => do
      return ((← Lint.lint root options).findings.filter (·.rule == "twins")).map fun f =>
        (f.file.toString, f.line)
    write "Lanes.lean" ""
    write "LanesCli/Layers.lean" ""
    write "Lanes/A.lean" "namespace A\n/-- Legacy. -/\ndef step := 1\ndef stepTyped := 2\nend A\n"
    write "examples/app/B.lean" "namespace B\n/-- Legacy. -/\ndef run := 1\ndef runNew := 2\nend B\n"
    let found ← twins {}
    let afterFix ← twins { fix := true }
    write "Lanes/A.lean" "namespace A\ndef step := 1\nend A\n"
    write "examples/app/B.lean" "namespace B\ndef run := 1\nend B\n"
    let clean ← twins {}
    return [
      ("lint twins: twin pairs under `Lanes/` and `examples/` and kept-code comments under `Lanes/` are findings",
        found == [("Lanes/A.lean", 4), ("examples/app/B.lean", 4), ("Lanes/A.lean", 2)]),
      ("lint twins: `--fix` suppresses nothing, and deleting the predecessor and comment clears findings",
        afterFix == found && clean.isEmpty)]
  let lockdownResults ← IO.FS.withTempDir fun root => do
    let write := fun (path text : String) => do
      if let some dir := (root / path).parent then IO.FS.createDirAll dir
      IO.FS.writeFile (root / path) text
    write "Lanes.lean" ""
    write "LanesCli/Layers.lean" ""
    write "Lanes/Web/IO/Live.lean"
      ("import Std.Sync.Channel\n"
        ++ "def ok (c : Std.CloseableChannel Nat) (d : Std.Channel Nat) := IO.asTask (prio := .dedicated) (pure (c, d))\n")
    write "Lanes/Web/IO/Extra.lean"
      ("import Std.Sync.Channel\n"
        ++ "def a (c : Std.CloseableChannel Nat) := c\n"
        ++ "def b (d : Std.Channel Nat) := d\n"
        ++ "def e := IO.asTask (prio := .dedicated) (pure ())\n"
        ++ "def safe := (Lanes.Channel, Channel.read, ChannelBinding)\n"
        ++ "-- .dedicated Std.CloseableChannel Std.Channel\n")
    write "examples/app/App.lean" "def f := IO.asTask (prio := .dedicated) (pure ())\n"
    write "examples/app/Tests/Live.lean" "def g := IO.asTask (prio := .dedicated) (pure ())\n"
    write "Lanes/Testing/Run.lean" "def h (c : Std.CloseableChannel Nat) := IO.asTask (prio := .dedicated) (pure c)\n"
    write "Lanes/Web/IO/Adapter.lean"
      ("structure Opts where\n"
        ++ "  call : Nat → IO Reply := fun _ => pure .unknown\n"
        ++ "  call2 : IO Reply :=\n"
        ++ "    pure .unknown\n"
        ++ "def handle : Except String Nat → IO Reply\n"
        ++ "  | .error _ => pure .unknown\n"
        ++ "  | .ok _ => pure .ok\n"
        ++ "def pureLoopback : Nat → Reply := fun _ => .unknown\n")
    write "Lanes/Testing/Fake.lean" "structure Fake where\n  call : IO Reply := pure .unknown\n"
    let report ← Lint.lint root
    let conc := (report.findings.filter (·.rule == "concurrency-surface")).map fun f =>
      (f.file.toString, f.line)
    let silent := (report.findings.filter (·.rule == "no-silent-adapter")).map fun f =>
      (f.file.toString, f.line)
    return [
      ("lint concurrency-surface: flags unlisted channels and `.dedicated` outside allowlist and tests, ignoring `Lanes.Channel`",
        conc == [("Lanes/Web/IO/Extra.lean", 1), ("Lanes/Web/IO/Extra.lean", 2),
          ("Lanes/Web/IO/Extra.lean", 3), ("Lanes/Web/IO/Extra.lean", 4),
          ("examples/app/App.lean", 1)]),
      ("lint no-silent-adapter: flags `:= ... pure .unknown` defaults in `Lanes/` outside `Testing`, ignoring match arms and pure `.unknown`",
        silent == [("Lanes/Web/IO/Adapter.lean", 2), ("Lanes/Web/IO/Adapter.lean", 4)])]
  let modelResults := [
    ("lanesReach application: its `Model` slot, proofs and tests are not production",
      appProduction "Shop/Domain.lean" && appProduction "Main.lean"
        && !appProduction "Shop/Model.lean" && !appProduction "Shop/Model/Stripe.lean"
        && !appProduction "Proofs/Domain.lean" && !appProduction "Tests/Main.lean")]
  return twinResults ++ lockdownResults ++ modelResults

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
  let trusted := "### The fixture's section\n`LanesReach/Fixture/App.lean`, 10 lines\n"
    ++ "### Not reached\n`LanesReach/Fixture/Nothing.lean`, 5 lines\n"
  let siteReceipt ← Receipt.render (some trusted) site.name site.gated siteFacts ofSite
  let siteReceiptAgain ← Receipt.render (some trusted) site.name site.gated siteFacts ofSite
  let memory := fixtureMemory root
  let memoryFacts ← load memory
  let memoryReceipt ← Receipt.render none memory.name memory.gated memoryFacts
    (analyse memoryFacts memory.roots memory.gated)
  let memoryLines := (memoryReceipt.splitOn "\n").filter (·.startsWith "  - ")
  let pileOp := mkConst `LanesReach.Fixture.Memory.PileOp
  let partlyStarts ← Receipt.startedMemories memoryFacts.env
    #[`LanesReach.Fixture.Memory.pileStarts] pileOp
  let bareStarts ← Receipt.startedMemories memoryFacts.env
    #[`LanesReach.Fixture.Memory.bareStarts] pileOp
  let writesTy := Expr.forallE `cfg (.const `Nat [])
    (.mdata {} (mkApp3 (.const `Lanes.App.Writes []) (.const `Nat []) (.const `Nat []) (.const `Nat [])))
    .default
  let kindsOfTerm ← Receipt.termKinds
    (.mdata (KVMap.empty.insert `k (.ofBool true)) (mkApp (.const `Nat.succ []) (.lit (.natVal 0))))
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
    ("write-set allow-list gate flags direct and transitive guarded store/serving bypasses in an "
      ++ "`App.Writes`-gated app and passes when only allow-listed entrypoints are called",
      siteFacts.writeBypasses site.gated (writesPrefix := ns ++ `page) (guarded := [ns ++ `client])
        == #[⟨ns ++ `page, ns ++ `client, none⟩]
        -- Indirect bypass: `page` -> `client` -> `sent` (caught transitively when `client` is not allowed).
        && siteFacts.writeBypasses site.gated (writesPrefix := ns ++ `page) (guarded := [ns ++ `sent])
            (allowed := []) (allowedExact := [])
            == #[⟨ns ++ `page, ns ++ `sent, some (ns ++ `client)⟩]
        -- Allow-listing `client` stops transitive traversal at `client`.
        && (siteFacts.writeBypasses site.gated (writesPrefix := ns ++ `page) (guarded := [ns ++ `sent])
            (allowed := [ns ++ `client]) (allowedExact := [])).isEmpty
        -- Indirect bypass through `@[no_expose]` + `private` helpers: `page` -> `serve` -> `hiddenStep` -> `pump` -> `behindPartial`.
        && siteFacts.writeBypasses site.gated (writesPrefix := ns ++ `page) (guarded := [ns ++ `behindPartial])
            (allowed := []) (allowedExact := [])
            == #[⟨ns ++ `page, ns ++ `behindPartial, some (ns ++ `serve)⟩]
        -- Allow-listing `serve` stops transitive traversal at `serve`.
        && (siteFacts.writeBypasses site.gated (writesPrefix := ns ++ `page) (guarded := [ns ++ `behindPartial])
            (allowed := [ns ++ `serve]) (allowedExact := [])).isEmpty
        && (siteFacts.writeBypasses site.gated (writesPrefix := ns ++ `page) (guarded := [ns ++ `step])).isEmpty
        && (siteFacts.writeBypasses site.gated (guarded := [ns ++ `client])).isEmpty),
    ("unproved-writes flags reached judged definitions returning `writesHead` that no gated theorem names",
      (siteFacts.unprovedWrites ofSite [] (writesHead := `Nat)).isEmpty
        && siteFacts.unprovedWrites ofSite site.gated (writesHead := `Nat) == #[ns ++ `start]
        && siteFacts.unprovedWrites ofSite [ns ++ `orphan_eq] (writesHead := `Nat)
            == #[ns ++ `page, ns ++ `start]
        && returnsHead siteFacts.env writesTy `Lanes.App.Writes
        && !returnsHead siteFacts.env (.const `Nat []) `Lanes.App.Writes),
    ("unproved-writes reads a write set's type through its definitions as the receipt does: one typed by "
      ++ "an `abbrev` or a `def` that no gated theorem names is flagged, and one a theorem names is not",
      -- `keep_n` names `keep : Kept`; `keepFive : Kept5` is past `unfoldFuel` and `Sealed` a structure.
      siteFacts.unprovedWrites ofSite site.gated (writesHead := ns ++ `Entry)
          == #[ns ++ `keepFour, ns ++ `keepNamed, ns ++ `keepPlain]
        && siteFacts.unprovedWrites ofSite [ns ++ `page_serve] (writesHead := ns ++ `Entry)
            == #[ns ++ `keep, ns ++ `keepFour, ns ++ `keepNamed, ns ++ `keepPlain]
        && (siteFacts.unprovedWrites ofSite [] (writesHead := ns ++ `Entry)).isEmpty),
    ("unkept-migration flags a reached definition naming a row-changing operation unless a gated "
      ++ "theorem naming `keeps` is about it, and nothing with no gate",
      (siteFacts.unkeptMigrations ofSite [] (keeps := ns ++ `page) (ops := [ns ++ `client])).isEmpty
        && (siteFacts.unkeptMigrations ofSite site.gated (keeps := ns ++ `orphan)
              (ops := [ns ++ `client])).map (·.definition) == #[ns ++ `page]
        && (siteFacts.unkeptMigrations ofSite site.gated (keeps := ns ++ `serve)
              (ops := [ns ++ `client])).isEmpty
        && (siteFacts.rowMigrations ofSite site.gated (keeps := ns ++ `serve)
              (ops := [ns ++ `client]))
            == #[⟨ns ++ `page, #[ns ++ `client], #[ns ++ `page_serve]⟩]
        && (siteFacts.unkeptMigrations ofSite site.gated (ops := [ns ++ `step])).isEmpty),
    ("unwitnessed-command flags a reached command no gated theorem naming a commit predicate is "
      ++ "about, and nothing with no gate; a write transaction is a command and a read is not",
      (siteFacts.unwitnessedCommands ofSite [] (isCommand := (returnsHead siteFacts.env · `Nat))
          (positive := [ns ++ `serve])).isEmpty
        -- `start` names `page`: `page` is a step of it, and only `start` is a command.
        && (siteFacts.unwitnessedCommands ofSite site.gated (isCommand := (returnsHead siteFacts.env · `Nat))
              (positive := [ns ++ `serve])).map (·.definition) == #[ns ++ `start]
        -- Of the functions alone, `page` is the command, and `page_serve` names `serve`.
        && (siteFacts.commands ofSite site.gated
              (isCommand := fun e => e.isForall && returnsHead siteFacts.env e `Nat)
              (positive := [ns ++ `serve])).map (fun c => (c.definition, c.commitsBy))
            == #[(ns ++ `page, #[ns ++ `page_serve])]
        && (siteFacts.unwitnessedCommands ofSite site.gated
              (isCommand := fun e => e.isForall && returnsHead siteFacts.env e `Nat)
              (positive := [ns ++ `orphan])).map (·.definition) == #[ns ++ `page]
        && returnsWrite siteFacts.env (mkApp4 (.const `Lanes.Db.DbM [])
              (.const `Lanes.Db.Effect.write []) (.const `Nat []) (.const `Nat []) (.const `Nat []))
        && returnsWrite siteFacts.env (.const `Lanes.Db.TxnM [])
        && !returnsWrite siteFacts.env (mkApp4 (.const `Lanes.Db.DbM [])
              (.const `Lanes.Db.Effect.read []) (.const `Nat []) (.const `Nat []) (.const `Nat []))),
    ("a command's type is seen through its definitions (`abbrev`, `def`, one applied to a type), "
      ++ "`unfoldFuel` of them and not one more, and not through a structure",
      let isEntry := fun (e : Expr) => e.getAppFn.constName? == some (ns ++ `Entry)
      let returnsEntry := returnsUnfolded siteFacts.env isEntry
      let kept := fun (name : Name) => Expr.const (ns ++ name) []
      -- `keepFive : Kept5` and `keepSealed : Sealed` are reached and are not commands.
      (siteFacts.commands ofSite site.gated (isCommand := returnsEntry)
            (positive := [ns ++ `Entry])).map (fun c => (c.definition, c.commitsBy))
          == #[(ns ++ `keep, #[ns ++ `keep_n]), (ns ++ `keepFour, #[]), (ns ++ `keepNamed, #[]),
               (ns ++ `keepPlain, #[])]
        && (siteFacts.unwitnessedCommands ofSite site.gated (isCommand := returnsEntry)
              (positive := [ns ++ `Entry])).map (·.definition)
            == #[ns ++ `keepFour, ns ++ `keepNamed, ns ++ `keepPlain]
        && (siteFacts.commands ofSite site.gated (isCommand := isEntry)).isEmpty
        && [`keepFive, `keepSealed].all (ofSite.reached.contains <| ns ++ ·)
        && unfoldFuel == 4
        && returnsEntry (kept `Kept4) && !returnsEntry (kept `Kept5)
        && returnsUnfolded siteFacts.env isEntry (kept `Kept5) (fuel := unfoldFuel + 1)
        && !returnsUnfolded siteFacts.env isEntry (kept `Kept) (fuel := 0)
        && returnsEntry (.app (kept `Named) (kept `Kept)) && returnsEntry (kept `Plain)
        && !returnsEntry (kept `Sealed))]
    ++ [("the report exits 0 with what it lists", (← report package [site] {}) == 0),
        ("receipt parses TRUST.md sections and CLI flags",
          let parsed := Receipt.parseTrustedSections
            "## Web\n### Foo\n`Lanes/A.lean`, 10 lines\\\n`native/a.c`, 20 lines\n### Bar\n`Lanes/B.lean`, 5 lines\n"
          parsed == [("Foo", [("Lanes/A.lean", 10), ("native/a.c", 20)]), ("Bar", [("Lanes/B.lean", 5)])] &&
            (Lanes.Cli.parseAppDir "receipt" []).toOption == some "." &&
            (Lanes.Cli.parseAppDir "receipt" ["--app", "examples/counter"]).toOption == some "examples/counter" &&
            (Lanes.Cli.parseAppDir "receipt" ["--app"]).toOption.isNone),
        ("receipt: `--write` and `--check` need `--receipt`, and are not given together",
          let parsed := fun (flags : List String) =>
            (parseArgs (["--app", "x"] ++ flags) {}).toOption.map fun a => (a.receipt, a.write, a.check)
          parsed ["--receipt"] == some (true, false, false)
            && parsed ["--receipt", "--write"] == some (true, true, false)
            && parsed ["--receipt", "--check"] == some (true, false, true)
            && parsed ["--write"] == none && parsed ["--check"] == none
            && parsed ["--receipt", "--write", "--check"] == none
            && (parseArgs ["--receipt"] {}).toOption.isNone),
        ("receipt: an application is named by its lakefile, not by the path it was given by",
          New.packageName "# An app\nname = \"counter\"\n\n[[lean_lib]]\nname = \"Counter\"\n" == some "counter"
            && New.packageName "[[lean_lib]]\n" == none
            && New.packageName "name='a-b'\n" == some "a-b"
            && New.packageName "version = \"1\"\n[[require]]\nname = \"lanes\"\n" == none),
        ("receipt: a delaborator from outside Lean and Lanes is listed for a kind of term the "
          ++ "statements have, and not for one they do not have",
          let kinds := [`app, `forallE]
          (Receipt.foreignNotation siteFacts.env [] (`mdata.fixtureUnused :: kinds)).map (·.1)
              == [`mdata.fixtureUnused]
            && (Receipt.foreignNotation siteFacts.env [] kinds).isEmpty),
        ("receipt: the kinds of a term are what Lean's delaborator is keyed on, with their roots",
          kindsOfTerm == #[`mdata.k, `mdata, `app.Nat.succ, `app, `lit]),
        ("undocumented-gate: a gated theorem with no docstring, or an empty one, and none with one",
          (← Receipt.undocumentedGates siteFacts.env site.gated)
            == [`orphan_eq, `keep_n, `step_zero].map (ns ++ ·)),
        ("receipt: a docstring's first paragraph on one line, wherever it was wrapped, and none of an empty one",
          Receipt.docFirstParagraph "\n  The count stays\n  in bounds.\n\nMore.\n" == some "The count stays in bounds."
            && Receipt.docFirstParagraph "The count stays in bounds." == some "The count stays in bounds."
            && Receipt.docFirstParagraph " \n" == none),
        ("receipt: a route's line has its method, paths under the mount, name, access (as its "
          ++ "definition wrote it) and, for a method that changes data, its CSRF check",
          Receipt.pathText [] == "/" && Receipt.pathText [] true == "/*"
            && Receipt.pathText [.lit "api", .lit "posts", .hole "int64"] == "/api/posts/:int64"
            && Receipt.pathText [.lit "files"] true == "/files/*"
            && ({ name := some "home", method := "GET", paths := ["/"], access := some .anon,
                  csrf := some .checked } : Receipt.RouteLine).text == "GET `/` (`home`): anonymous"
            && ({ name := some "hook", method := "POST", paths := ["/a", "/b"],
                  access := some .required, csrf := some .off } : Receipt.RouteLine).text
                == "POST `/a`, `/b` (`hook`): login required, CSRF check off"
            && ({ name := some "post", method := "DELETE", paths := ["/p/:int64"],
                  access := some .optional, csrf := some .checked } : Receipt.RouteLine).text
                == "DELETE `/p/:int64` (`post`): login optional, CSRF checked"
            && ({ name := none, method := "?", paths := ["?"], access := none }
                  : Receipt.RouteLine).text == "? `?`: access not read, CSRF not read"),
        ("receipt: a statement is laid out with the application's name as wide as `Counter`, so "
          ++ "another name moves no line break and a new application's receipt is the template's",
          -- The application's identifiers, and the library's and bound names that hold its name
          -- inside them, which keep their width.
          let idents := fun (name : String) =>
            (List.range 12).flatMap fun i => [s!"{name}.f{i}", s!"{name}.{name}Db.e{i}"]
          let statement := fun (name : String) =>
            Std.Format.group (behavior := .fill) <| Std.Format.joinSep
              ((idents name).flatMap fun i => [Std.Format.text s!"({i} a Lanes.Db.DbM)",
                Std.Format.text s!"Lanes.Web.Html Always List.map"])
              Std.Format.line
          let laid := fun (name : String) =>
            Receipt.prettyNamed name (fun n => (idents name).contains n.toString) (statement name)
          let counter := laid "Counter"
          (counter.splitOn "\n").length > 2
            && counter == (statement "Counter").pretty (width := 100)
            && ["MyApp", "Db", "Web", "A", "List", "InventoryService"].all (fun name =>
              laid name == counter.replace "Counter" name)
            && (statement "InventoryService").pretty (width := 100)
              != counter.replace "Counter" "InventoryService"),
        ("receipt: `SPEC.md` is stale at its first line that differs, past either end too, and "
          ++ "when there is none",
          Receipt.firstDifference "a\nb\n" "a\nb\n" == none
            && Receipt.firstDifference "a\nb\n" "a\nc\n" == some (2, some "b", some "c")
            && Receipt.firstDifference "a" "a\nb" == some (2, none, some "b")
            && Receipt.firstDifference "a\nb" "a" == some (2, some "b", none)
            && Receipt.staleHint "examples/x" (some "a\n") "a\n" == none
            && Receipt.staleHint "examples/x" (some "a\nold\n") "a\nnew\n" == some
                ("line 2 is not the receipt's\n  - old\n  + new\n  run `lake exe lanesReach "
                  ++ "--app examples/x --receipt --write` and commit it")
            && (Receipt.staleHint "examples/x" none "a\n").any (·.startsWith "there is no `SPEC.md`")),
        ("stale-env-example: the binary is the executable rooted at `Main`, and a committed "
          ++ "`.env.example` is stale at its first line that differs, or when there is none",
          Receipt.mainExe ("name = \"p\"\n[[lean_exe]]\nname = \"check\"\nroot = \"Tests.Main\"\n\n"
              ++ "[[lean_exe]]\nname = \"shop\"\nroot = \"Main\"\n") == some "shop"
            && Receipt.mainExe "[[lean_exe]]\nname = 'app'  # the binary\nroot = 'Main'\n" == some "app"
            && Receipt.mainExe "[[lean_lib]]\nname = \"A\"\n" == none
            && Receipt.envExampleHint "shop" (some "a\n") "a\n" == none
            && Receipt.envExampleHint "shop" (some "a\nold\n") "a\nnew\n" == some
                ("line 2 is not what `shop --env-example` prints\n  - old\n  + new\n  run "
                  ++ "`lake exe shop --env-example > .env.example` in it and commit it")
            && (Receipt.envExampleHint "shop" none "a\n").any (·.startsWith "there is no `.env.example`")),
        ("receipt: a memory is kept within by a theorem that concludes a `Mem.Preserves` of its "
          ++ "operations, under any binders, of every configuration only when its memory, "
          ++ "beta-reduced, applies its constant to binders only, each once, with any hypothesis "
          ++ "(one no configuration meets too, and a value of a type not shown inhabited) marked, "
          ++ "and not by one that takes it as a "
          ++ "hypothesis, denies it, or is of other operations",
          let m := Receipt.HeldState.closed (mkConst `M)
          (← preservesCases siteFacts.env) == [some ⟨some `one, .one, false, m⟩,
            some ⟨some `ofConfig, .every, false, m⟩, some ⟨some `ofConfig, .every, true, m⟩,
            some ⟨some `ofConfig, .part, true, m⟩, some ⟨some `one, .one, false, m⟩, none, none, none,
            some ⟨some `ofConfig, .every, true, m⟩, some ⟨some `one, .one, true, m⟩,
            some ⟨some `ofConfig, .one, false, m⟩, some ⟨some `ofConfig, .part, false, m⟩,
            some ⟨some `ofConfig, .part, false, m⟩, some ⟨some `ofConfig, .every, true, m⟩,
            some ⟨some `one, .one, true, m⟩, some ⟨none, .part, false, m⟩,
            some ⟨none, .every, false, m⟩, some ⟨some `one, .one, false, .picked⟩,
            some ⟨none, .every, false, .any⟩]),
        ("receipt: each router's process memory: its operations, stores, and the state of the memory "
          ++ "`main` starts, kept within by a theorem of every configuration, only where its "
          ++ "hypotheses hold (one no configuration meets too, or a subtype's or an empty type's "
          ++ "value), of the configurations a subtype's "
          ++ "value or a function allows, of a memory `main` does not start, of one memory only (a "
          ++ "configuration a beta-redex drops too), of memories holding a state `main` starts "
          ++ "none of (compared as Lean does) or whose state was not read or its binders pick, of "
          ++ "a memory when `main` starts two (operations compared as Lean does; of two "
          ++ "constants, or of one at two configurations) or which one it starts was not read (one "
          ++ "passed to a function too), or by "
          ++ "none, with which memory `main` starts marked as there too; operations under another "
          ++ "name read as those (`Mem.None` as none); none; or not read",
          let fx := "LanesReach.Fixture.Memory"
          let kept := ", each instance's own and lost when it restarts; kept within by "
          let one := "**of one memory only**, not of every configuration"
          let assumes := "**only where its hypotheses hold**"
          let part := "**of the configurations its memory's arguments allow**, not of every \
            configuration"
          memoryLines == [
            "  - It has no route.",
            s!"  - Process memory: `{fx}.CountOp`, its stores `incr`, holding `Nat`{kept}"
              ++ s!"`{fx}.counter_preserves`, `{fx}.counter_one_preserves` ({assumes}), "
              ++ s!"`{fx}.counter_alias_preserves` ({assumes}; {part}), "
              ++ s!"`{fx}.counter_vacuous_preserves` "
              ++ s!"({assumes}), `{fx}.counter_dropped_preserves` ({one}), "
              ++ s!"`{fx}.counter_through_preserves` ({part}), `{fx}.counter_empty_preserves` "
              ++ s!"({assumes}), `{fx}.counter_instance_preserves` ({assumes}), "
              ++ s!"`{fx}.made_preserves` ({assumes}; {part}), `{fx}.doubled_preserves` "
              ++ s!"(**of `{fx}.doubled`, which `main` does not start by that name**; {one}), "
              ++ s!"`{fx}.unit_preserves` (**of memories holding `Unit`: `main` starts none**), "
              ++ s!"`{fx}.alias_state_preserves`, `{fx}.fin_preserves` (**of memories holding a "
              ++ "state its binders pick: whether `main` starts one was not read**)",
            "  - It has no route.",
            s!"  - Process memory: `{fx}.FlagOp`, its stores `set`, `read`, holding `Bool`{kept}"
              ++ s!"`{fx}.flag_preserves` ({one}); **`main` starts more than one memory of these "
              ++ "operations: which one this router is served with was not read**",
            "  - It has no route.",
            s!"  - Process memory: `{fx}.GaugeOp`, its stores `read`, holding `Nat`{kept}"
              ++ s!"`{fx}.gauge_preserves`; **`main` starts more than one memory of these "
              ++ "operations: which one this router is served with was not read**",
            "  - It has no route.",
            "  - Its process memory was not read: its type did not reduce.",
            "  - It has no route.",
            s!"  - Process memory: `{fx}.KnotOp`, its stores `pull`, holding `Nat`, each instance's "
              ++ "own and lost when it restarts; **no gated theorem says what it keeps within** "
              ++ "(`Mem.Preserves`); **`main` starts more than one memory of these operations: which "
              ++ "one this router is served with was not read**",
            "  - It has no route.",
            s!"  - Process memory: `{fx}.LevelOp`, its stores `read`, holding `Nat`{kept}"
              ++ s!"`{fx}.level_preserves`; **`main` starts more than one memory of these "
              ++ "operations: which one this router is served with was not read**",
            "  - It has no route.",
            s!"  - Process memory: `{fx}.PileOp`, its stores `read`, holding `Nat`{kept}"
              ++ s!"`{fx}.pile_preserves` ({one}); **which memory `main` starts was not read**",
            "  - It has no route.",
            "  - Process memory: none",
            "  - It has no route.",
            "  - Process memory: none",
            "  - It has no route.",
            s!"  - Process memory: `{fx}.TallyAlias`, its stores `read`, holding `Nat`{kept}"
              ++ s!"`{fx}.tally_preserves` ({one}), `{fx}.tallyAlias_preserves` ({one}); **`main` "
              ++ "starts more than one memory of these operations: which one this router is served "
              ++ "with was not read**",
            "  - It has no route.",
            s!"  - Process memory: `{fx}.ShadeOp`, its stores `read`, each instance's own and lost "
              ++ s!"when it restarts; kept within by `{fx}.shade_unit_preserves` (**of memories "
              ++ "holding `Unit`: whether `main` starts one was not read**); **which memory `main` "
              ++ "starts was not read**",
            "  - It has no route.",
            s!"  - Process memory: `{fx}.TallyOp`, its stores `read`, holding `Nat`{kept}"
              ++ s!"`{fx}.tally_preserves` ({one}), `{fx}.tallyAlias_preserves` ({one}); **`main` "
              ++ "starts more than one memory of these operations: which one this router is served "
              ++ "with was not read**",
            "  - It has no route.",
            s!"  - Process memory: `{fx}.TickOp`, its stores `tick`, each instance's own and lost when "
              ++ "it restarts; **no gated theorem says what it keeps within** (`Mem.Preserves`); "
              ++ "**which memory `main` starts was not read**",
            "  - It has no route.",
            s!"  - Process memory: `{fx}.TimeOp`, its stores `now`{kept}`{fx}.clock_preserves` "
              ++ s!"({one}); **which memory `main` starts was not read**"]),
        ("receipt: a `Mem.held` not applied in full, to fewer arguments or none (passed to a "
          ++ "function), is a start whose memory was not read, and reading it does not panic",
          partlyStarted partlyStarts && partlyStarted bareStarts),
        ("receipt: the same text on each run, with the gated statements and their docstrings, no "
          ++ "timing and no count of lines",
          siteReceipt == siteReceiptAgain
            && siteReceipt.startsWith ("\n".intercalate (Receipt.header "site"))
            && (siteReceipt.splitOn "- `LanesReach.Fixture.page_serve`: What `page` serves.\n").length == 2
            && (siteReceipt.splitOn ("LanesReach.Fixture.page n = LanesReach.Fixture.serve n + "
              ++ "LanesReach.Fixture.client n\n")).length == 2
            && (siteReceipt.splitOn "**Sections 4 and 5 print with notation from outside Lean and Lanes**").length == 2
            && (siteReceipt.splitOn "- `Nat.add`, by `LanesReach.Fixture.SiteProofs`\n").length == 2
            && (siteReceipt.splitOn "- The fixture's section\n").length == 2
            && (siteReceipt.splitOn " ms").length == 1
            && (siteReceipt.splitOn " lines").length == 1)]
    ++ twinsFixture ++ (← lintFixture) ++ Names.fixture
  for (name, ok) in results do
    IO.println s!"{if ok then "ok  " else "FAIL"} lanesReach fixture: {name}"
  unless results.all (·.2) do
    IO.println siteReceipt
    IO.println memoryReceipt
    IO.println s!"  {repr ofSite.unrun}\n  {siteFacts.uses}\n  {repr listed.proved}\n  {listed.unused}"
  return if results.all (·.2) then 0 else 1

/-- Where an application's receipt is committed, in its directory. -/
def receiptFile : String := "SPEC.md"

/-- The library's directory, from where its built `Lanes` module is
(`<library>/.lake/build/lib/lean/Lanes.olean`): the gate runs from a checkout of the library and
from an application that requires it. -/
def libraryDir : IO (Option System.FilePath) := do
  let olean ← try findOLean `Lanes catch _ => return none
  return olean.parent >>= (·.parent) >>= (·.parent) >>= (·.parent) >>= (·.parent)

/-- The receipt of a loaded application, with the library's `TRUST.md` for the sections reached. -/
def receiptText (package : Package) (facts : Facts) (analysis : Analysis) : IO String := do
  let trusted ← match ← libraryDir with
    | some dir => Generated.readIfExists (dir / "TRUST.md")
    | none => pure none
  Receipt.render trusted package.name package.gated facts analysis

/-- Where an application's example of its environment is committed, in its directory. -/
def envExampleFile : String := ".env.example"

/-- `stale-env-example`: when `main` reaches `Environment.load`, the built binary prints the
variables its reader asks for with `--env-example`, and `.env.example` must be that text; when it
does not, there must be no `.env.example`, which nothing would print. -/
def envExampleFindings (root : System.FilePath) (dir name : String) (analysis : Analysis) :
    IO (List ListFinding) := do
  let file := s!"{dir}/{envExampleFile}"
  let committed ← Generated.readIfExists (root / dir / envExampleFile)
  let finding (message : String) : ListFinding := ⟨file, message, "stale-env-example", ""⟩
  unless analysis.reached.contains `Lanes.Environment.load do
    return if committed.isSome then
      [finding "`main` does not reach `Environment.load`, so nothing prints this file: delete it"]
    else []
  -- The executable rooted at `Main`, else the package's name, which `lanes new` gives it.
  let exe := ((← Generated.readIfExists (root / dir / "lakefile.toml")).bind Receipt.mainExe).getD name
  let binary := root / dir / ".lake" / "build" / "bin" / exe
  unless ← binary.pathExists do
    return [finding s!"`{binary}` is not built: run `lake build` in `{dir}`"]
  -- A `main` that reaches `load` and reads its arguments first may take the flag for another:
  -- it is given no input and ten seconds.
  let child ← IO.Process.spawn
    { cmd := (← IO.FS.realPath binary).toString, args := #["--env-example"], cwd := some (root / dir)
      stdin := .null, stdout := .piped, stderr := .piped }
  -- Its output is read as it is written, so that a full pipe does not stop it.
  let out ← IO.asTask child.stdout.readToEnd
  let err ← IO.asTask child.stderr.readToEnd
  let mut exited : Option UInt32 := none
  for _ in [0:200] do
    exited ← child.tryWait
    if exited.isSome then break
    IO.sleep 50
  let some code := exited
    | child.kill
      discard child.wait
      return [finding s!"`{exe} --env-example` did not end in 10 s: `main` reads its arguments \
        before `Environment.load`"]
  let out ← IO.ofExcept out.get
  if code != 0 then
    return [finding s!"`{exe} --env-example` ended with {code}: {← IO.ofExcept err.get}"]
  return (Receipt.envExampleHint exe committed out).map finding |>.toList

/-- The gate on the application in `dir`. -/
def gate (root : System.FilePath) (dir : String) (args : Args) : IO UInt32 := do
  let start ← IO.monoMsNow
  let package ← application root dir
  let facts ← load package
  let analysis := analyse facts package.roots package.gated
  explain args facts analysis
  let mut findings : List ListFinding := []
  unless facts.env.contains `main do findings := findings ++ [⟨dir, "it has no `main`", "reach-lists", ""⟩]
  let docs ← (← Names.markdown (root / dir)).mapM fun (file : String) =>
    return (s!"{dir}/{file}", ← IO.FS.readFile (root / dir / file))
  -- The documents of an application name the test kit too, which its `main` does not import.
  let withKit ← importModules ((package.imports ++ [`Lanes.Testing]).toArray.map ({ module := · })) {}
  for (file, line, name) in Names.unnamed docs (Names.ofEnv withKit) do
    findings := findings ++ [⟨file, s!"line {line}: `{name}` names no declaration and no module", "reach-lists", ""⟩]
  for t in package.gated do
    unless facts.env.contains t do
      findings := findings ++ [⟨"Axioms", s!"the gated `{t}` is in no module that was read", "reach-lists", ""⟩]
  for b in facts.writeBypasses package.gated do
    let file := ((moduleOf facts.env b.caller).map fun m => s!"{dir}/{modulePath m}").getD dir
    let how := match b.via with
      | none => s!"directly references `{b.target}`"
      | some hop => s!"transitively reaches `{b.target}` via `{hop}`"
    findings := findings ++ [⟨file, s!"write-set bypass: `{b.caller}` {how} "
      ++ "outside the allow-listed `App.run` / `App.withStore` surface of `App.Writes`", "reach-lists", ""⟩]
  let unprovedWrites := facts.unprovedWrites analysis package.gated
  let writesJson := ",\"unprovedWrites\":["
    ++ ",".intercalate (unprovedWrites.toList.map fun s => Lint.jsonString s.toString) ++ "]"
  for c in unprovedWrites do
    let file := ((moduleOf facts.env c).map fun m => s!"{dir}/{modulePath m}").getD dir
    findings := findings ++ [⟨file,
      s!"unproved-writes: `{c}` is reached from `main`, and no gated theorem names it",
      "unproved-writes", writesJson⟩]
  for mig in facts.unkeptMigrations analysis package.gated do
    let file := ((moduleOf facts.env mig.definition).map fun m => s!"{dir}/{modulePath m}").getD dir
    let opNames := ", ".intercalate (mig.ops.toList.map fun o => s!"`{o}`")
    findings := findings ++ [⟨file,
      s!"unkept-migration: `{mig.definition}` names {opNames}, which changes rows outside \
        `App.Writes`, and no gated theorem states `Migration.Keeps` of it; define the migration on \
        its own and prove that it keeps the invariant", "unkept-migration", ""⟩]
  for t in ← Receipt.undocumentedGates facts.env package.gated do
    let file := ((moduleOf facts.env t).map fun m => s!"{dir}/{modulePath m}").getD dir
    findings := findings ++ [⟨file,
      s!"undocumented-gate: `{t}` is gated and has no docstring: the receipt prints the first \
        paragraph of its docstring as the claim its statement makes", "undocumented-gate", ""⟩]
  for cmd in facts.unwitnessedCommands analysis package.gated do
    let file := ((moduleOf facts.env cmd.definition).map fun m => s!"{dir}/{modulePath m}").getD dir
    findings := findings ++ [⟨file,
      s!"unwitnessed-command: `{cmd.definition}` is a write transaction reached from `main`, and \
        no gated theorem about it says that it commits (`DbM.wpTotal`, `DbM.wpTotalFresh` or `DbM.commits`): a \
        command that always aborts keeps every invariant", "unwitnessed-command", ""⟩]
  -- A committed receipt is what the build says: a guarantee does not change outside a diff.
  if let some committed ← Generated.readIfExists (root / dir / receiptFile) then
    let generated ← receiptText package facts analysis
    if let some hint := Receipt.staleHint dir (some committed) generated then
      findings := findings ++ [⟨s!"{dir}/{receiptFile}", hint, "stale-receipt", ""⟩]
  -- A committed `.env.example` is what the binary prints from its own reader.
  findings := findings ++ (← envExampleFindings root dir package.name analysis)
  let unrun := analysis.unrun.toList
  let failed := unrun.length + findings.length
  if args.json then
    IO.println ("[" ++ ",".intercalate (unrun.map (fun v =>
      v.json package.name (moduleOf facts.env v.definition)) ++ findings.map (·.json)) ++ "]")
  else
    for v in unrun do IO.println s!"[proved-runs] {v.describe}"
    for f in findings do IO.println s!"[{f.name}] {f.path}: {f.message}"
    IO.println s!"lanesReach: {package.name}: {package.gated.length} gated theorems, \
      {analysis.reached.size} constants reached from `main`, \
      {failed} findings, \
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

/-- The receipt of the application in `dir`: printed, written to its `SPEC.md` with `--write`, or
compared with it with `--check`, which fails when they differ or there is none. -/
def receipt (root : System.FilePath) (dir : String) (args : Args) : IO UInt32 := do
  let package ← application root dir
  let facts ← load package
  let text ← receiptText package facts (analyse facts package.roots package.gated)
  let file := root / dir / receiptFile
  if args.write then
    IO.FS.writeFile file text
    return 0
  if args.check then
    match Receipt.staleHint dir (← Generated.readIfExists file) text with
    | some hint =>
      IO.println s!"[stale-receipt] {dir}/{receiptFile}: {hint}"
      return 1
    | none => return 0
  IO.print text
  return 0

def run (args : Args) : IO UInt32 := do
  let root : System.FilePath := "."
  if args.fixture then return ← runFixture root
  if args.names then return ← names root
  match args.app with
  | some dir =>
    if args.receipt then receipt root dir args
    else gate root dir args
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
