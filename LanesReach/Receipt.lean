/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean
import LanesCli.Lint
import LanesReach.Graph

/-!
# Verification Receipt (`lanes receipt --app <dir>`)

Prints a concise, human-auditable summary of a built Lanes application directly from Lean's
compiled `Environment`:
1. Closed write alphabet (`App.Spec` values reached from `main` and write-set bypass status).
2. HTTP surface (routers, sub-routers, and endpoints reached from `main`, noting `.anon` / `.write`).
3. Every `#print axioms`-gated theorem's **actual kernel type** (hypotheses + conclusion, zero
   tactics) plus the local `Prop`-valued invariant definitions they reference.
4. The exact `TRUSTED.md` sections and line counts actually reached by `main`.
-/

open Lean Lanes.Cli

namespace Lanes.Reach.Receipt

private def modulePath (m : Name) : String :=
  Layers.pathOf (m.toString (escape := false))

/-- Parse `TRUSTED.md` into `(sectionHeading, list of (filePath, lineCount))`. -/
def parseTrustedSections (text : String) : List (String × List (String × Nat)) :=
  let rec go (lines : List String) (cur : Option String) (files : List (String × Nat))
      (acc : List (String × List (String × Nat))) : List (String × List (String × Nat)) :=
    match lines with
    | [] =>
      match cur with
      | some h => (acc ++ [(h, files)]).filter (!·.2.isEmpty)
      | none => acc.filter (!·.2.isEmpty)
    | line :: rest =>
      if line.startsWith "### " then
        let acc' := match cur with
          | some h => acc ++ [(h, files)]
          | none => acc
        go rest (some (line.drop 4).trimAscii.toString) [] acc'
      else if line.startsWith "## " then
        let acc' := match cur with
          | some h => acc ++ [(h, files)]
          | none => acc
        go rest none [] acc'
      else
        -- Match lines like: `Lanes/Web/IO/Cores.lean`, 256 lines
        let trimmed := line.trimAscii.toString
        if trimmed.startsWith "`" then
          let afterTick := (trimmed.drop 1).toString
          match afterTick.splitOn "`, " with
          | path :: restParts :: _ =>
            let words := restParts.splitOn " "
            match words.head?.bind String.toNat? with
            | some n => go rest cur (files ++ [(path, n)]) acc
            | none => go rest cur files acc
          | _ => go rest cur files acc
        else
          go rest cur files acc
  go (text.splitOn "\n") none [] []

/-- Format a kernel `Expr` cleanly as a single or compact string. -/
private def ppType (env : Environment) (e : Expr) : IO String := do
  let context : Core.Context := { fileName := "<lanesReceipt>", fileMap := default, maxHeartbeats := 0 }
  let act : MetaM String := do
    withOptions (fun o => (o.setBool `pp.explicit false).setBool `pp.unicode.fun true) do
      let fmt ← Meta.ppExpr e
      return fmt.pretty (width := 100)
  try
    let (s, _) ← (act.run' {}).toIO context { env }
    return s
  catch _ =>
    return toString e

/-- Check whether `e` returns an application of `target`, unfolding reducible `abbrev` heads up to 4 steps. -/
private def returnsHeadUnfolded (env : Environment) (e : Expr) (target : Name) : Bool :=
  let rec stripForall : Expr → Expr
    | .forallE _ _ body _ => stripForall body
    | .letE _ _ _ body _ => stripForall body
    | other => other
  let rec go (fuel : Nat) (ty : Expr) : Bool :=
    let ty := stripForall ty
    match ty.getAppFn with
    | .const c _ =>
      if c == target then true
      else match fuel with
        | 0 => false
        | fuel' + 1 =>
          match env.find? c with
          | some (.defnInfo d) => go fuel' d.value
          | _ => false
    | _ => false
  go 4 e

/-- Collect app-owned `Prop`-valued helper definitions referenced in a theorem's type (excluding
`Lanes.*` framework definitions so the human sees their own application invariants). -/
private def referencedInvariants (facts : Facts) (thmType : Expr) : List Name :=
  let consts := thmType.foldConsts (#[] : Array Name) fun c acc =>
    if acc.contains c then acc else acc.push c
  consts.toList.filter fun c =>
    match moduleOf facts.env c with
    | some m =>
      m.getRoot != `Lanes && m.getRoot != `LanesTests && facts.proposition c &&
        match facts.env.find? c with
        | some (.defnInfo _) => true
        | _ => false
    | none => false

/-- Check whether `e` or any app-owned definition it transitively references mentions `target`. -/
private def exprMentionsTransitive (env : Environment) (e : Expr) (target : Name) : Bool :=
  let rec go (fuel : Nat) (work : List Expr) (seen : Std.HashSet Name) : Bool :=
    match fuel, work with
    | 0, _ | _, [] => false
    | fuel' + 1, cur :: rest =>
      let found := cur.foldConsts false fun c acc => acc || c == target
      if found then true
      else
        let next := cur.foldConsts (#[] : Array Name) fun c acc =>
          if seen.contains c then acc else acc.push c
        let (seen', more) := next.foldl (init := (seen, rest)) fun (s, w) c =>
          let s := s.insert c
          match moduleOf env c with
          | some m =>
            if m.getRoot != `Lanes && m.getRoot != `LanesTests then
              match env.find? c with
              | some (.defnInfo d) => (s, d.value :: w)
              | _ => (s, w)
            else (s, w)
          | none => (s, w)
        go fuel' more seen'
  go 256 [e] {}

/-- Check whether `e` contains a `RoutePolicy.mk` constructor with `csrf := false`. -/
private def exprHasCsrfFalse (env : Environment) (e : Expr) : Bool :=
  let rec hasInExpr : Expr → Bool
    | cur@(.app f a) =>
      let fn := cur.getAppFn
      let args := cur.getAppArgs
      if fn.isConstOf `Lanes.Http.RoutePolicy.mk && args.size ≥ 1 && args[0]!.isConstOf `Bool.false then
        true
      else
        hasInExpr f || hasInExpr a
    | .lam _ d b _ => hasInExpr d || hasInExpr b
    | .forallE _ d b _ => hasInExpr d || hasInExpr b
    | .letE _ t v b _ => hasInExpr t || hasInExpr v || hasInExpr b
    | .mdata _ b => hasInExpr b
    | .proj _ _ b => hasInExpr b
    | _ => false
  let rec go (fuel : Nat) (work : List Expr) (seen : Std.HashSet Name) : Bool :=
    match fuel, work with
    | 0, _ | _, [] => false
    | fuel' + 1, cur :: rest =>
      if hasInExpr cur then true
      else
        let next := cur.foldConsts (#[] : Array Name) fun c acc =>
          if seen.contains c then acc else acc.push c
        let (seen', more) := next.foldl (init := (seen, rest)) fun (s, w) c =>
          let s := s.insert c
          match moduleOf env c with
          | some m =>
            if m.getRoot != `Lanes && m.getRoot != `LanesTests then
              match env.find? c with
              | some (.defnInfo d) => (s, d.value :: w)
              | _ => (s, w)
            else (s, w)
          | none => (s, w)
        go fuel' more seen'
  go 256 [e] {}

/-- Render the full human-auditable receipt for a built application, returning `(markdown, findings)`. -/
def render (root : System.FilePath) (dir : String) (appName : String) (gated : List Name)
    (facts : Facts) (analysis : Analysis) : IO (String × Nat) := do
  let mut out : Array String := #[]
  let hasSpecProof := gated.any (facts.mentionsPrefix `Lanes.App.Spec)
  let bypasses := facts.writeBypasses gated
  let unrun := analysis.unrun.toList
  let mut provedSubjects : Std.HashSet Name := {}
  for claim in gated do
    provedSubjects := provedSubjects.insertMany (facts.subjects claim)

  -- Collect reached App.Spec definitions and reached routers
  let mut specs : List (Name × String) := []
  let mut routers : List (Name × String × Bool × Bool × Bool × Bool) := []
  for (c, _) in analysis.reached do
    let some m := moduleOf facts.env c | continue
    unless facts.scope.judged m do continue
    let some info := facts.env.find? c | continue
    if facts.executable c && returnsHeadUnfolded facts.env info.type `Lanes.App.Spec then
      specs := (c, modulePath m) :: specs
    if returnsHeadUnfolded facts.env info.type `Lanes.Http.Router ||
       returnsHeadUnfolded facts.env info.type `Lanes.Http.SubRouter then
      let val? := match info with | .defnInfo d => some d.value | _ => none
      let hasAnon := val?.any fun v =>
        exprMentionsTransitive facts.env v `Lanes.Http.Access.anon ||
        exprMentionsTransitive facts.env v `Lanes.Http.Endpoint.readAnon ||
        exprMentionsTransitive facts.env v `Lanes.Http.Endpoint.writeAnon
      let hasOptional := val?.any fun v =>
        exprMentionsTransitive facts.env v `Lanes.Http.Access.optional
      let hasWrite := val?.any fun v =>
        exprMentionsTransitive facts.env v `Lanes.Http.Endpoint.write ||
        exprMentionsTransitive facts.env v `Lanes.Http.Endpoint.writeAnon ||
        exprMentionsTransitive facts.env v `Lanes.Http.Endpoint.writeGet
      let hasCsrfOff := val?.any fun v => exprHasCsrfFalse facts.env v
      routers := (c, modulePath m, hasAnon, hasOptional, hasWrite, hasCsrfOff) :: routers
  let specsSorted := specs.mergeSort (fun a b => a.1.toString < b.1.toString)
  let unprovedSpecs := specsSorted.filter fun (c, _) => !provedSubjects.contains c
  let missingGated := gated.filter fun t => (facts.env.find? t).isNone
  let findings := unrun.length + bypasses.size + unprovedSpecs.length + missingGated.length

  out := out.push s!"# Lanes Verification Receipt: `{appName}` (`{dir}`)"
  out := out.push ""
  out := out.push s!"- Gated theorems (`#print axioms`): **{gated.length}**"
  out := out.push s!"- Constants reached from `main`: **{analysis.reached.size}**"
  out := out.push s!"- `proved-runs` findings: **{unrun.length}**"
  out := out.push s!"- Write-set bypasses: **{bypasses.size}**"
  out := out.push s!"- Unproved `App.Spec`s: **{unprovedSpecs.length}**"
  out := out.push ""

  -- 1. Closed write alphabet (App.Spec definitions reached from main)
  out := out.push "## 1. Closed Write Alphabet (`App.Spec`)"
  if specsSorted.isEmpty then
    out := out.push "- *(no `App.Spec` reached from `main`)*"
  else
    for (c, path) in specsSorted do
      let provedTag := if provedSubjects.contains c then " [proved]" else " [UNPROVED]"
      out := out.push s!"- `{c}` (`{path}`){provedTag}"
  if !hasSpecProof then
    out := out.push "- Write-set bypass check: **NOT CHECKED** (no gated theorem proves an `App.Spec`)"
  else if bypasses.isEmpty then
    out := out.push "- Write-set bypass check: **PASS** (0 bypasses outside `App.Spec`)"
  else
    for b in bypasses do
      out := out.push s!"- **BYPASS**: `{b.caller}` directly references `{b.target}`"
  out := out.push ""

  -- 2. HTTP surface (routers / sub-routers reached from main)
  out := out.push "## 2. HTTP Surface (Reached Routers)"
  let routersSorted := routers.mergeSort (fun a b => a.1.toString < b.1.toString)
  if routersSorted.isEmpty then
    out := out.push "- *(no `Http.Router` or `Http.SubRouter` reached from `main`)*"
  else
    for (c, path, hasAnon, hasOptional, hasWrite, hasCsrfOff) in routersSorted do
      let flags :=
        (if hasAnon then ["uses `.anon`"] else ["no `.anon`"]) ++
        (if hasOptional then ["uses `.optional`"] else []) ++
        (if hasWrite then ["has mutating endpoints"] else ["read-only"]) ++
        (if hasCsrfOff then ["has `csrf := false`"] else [])
      out := out.push s!"- `{c}` (`{path}`) — {", ".intercalate flags}"
  out := out.push ""

  -- 3. Gated theorems (kernel types, zero tactics) + referenced local invariants
  out := out.push "## 3. Gated Theorems (Kernel Signatures — Zero Tactics)"
  let mut invSeen : Std.HashSet Name := {}
  let mut invList : List Name := []
  for t in gated do
    match facts.env.find? t with
    | none =>
      out := out.push s!"- `{t}`: *(MISSING from compiled environment)*"
    | some info =>
      let tyStr ← ppType facts.env info.type
      out := out.push s!"- **`{t}`**"
      out := out.push s!"  ```lean"
      out := out.push s!"  {tyStr}"
      out := out.push s!"  ```"
      for inv in referencedInvariants facts info.type do
        unless invSeen.contains inv do
          invSeen := invSeen.insert inv
          invList := invList ++ [inv]
  out := out.push ""

  if !invList.isEmpty then
    out := out.push "## 4. Referenced Application Invariant Definitions"
    for inv in invList do
      match facts.env.find? inv with
      | some (.defnInfo d) =>
        let bodyStr ← ppType facts.env d.value
        out := out.push s!"- **`{inv}`**"
        out := out.push s!"  ```lean"
        out := out.push s!"  {bodyStr}"
        out := out.push s!"  ```"
      | _ => pure ()
    out := out.push ""

  -- 5. Reachable TRUSTED.md footprint
  let sectionNum := if invList.isEmpty then "4" else "5"
  out := out.push s!"## {sectionNum}. Reachable Trusted Codebase (`TRUSTED.md`)"
  let mut reachedPaths : Std.HashSet String := {}
  for (c, _) in analysis.reached do
    if let some m := moduleOf facts.env c then
      reachedPaths := reachedPaths.insert (modulePath m)
  match ← Generated.readIfExists (root / "TRUSTED.md") with
  | none =>
    out := out.push "- *(TRUSTED.md not found in workspace root)*"
  | some text =>
    let sections := parseTrustedSections text
    let mut totalLines := 0
    let mut totalFiles := 0
    for (heading, files) in sections do
      -- A section is reached if any of its `.lean` files is in `reachedPaths`
      let leanReached := files.any fun (p, _) => p.endsWith ".lean" && reachedPaths.contains p
      if leanReached then
        let secLines := files.foldl (fun acc (_, n) => acc + n) 0
        totalLines := totalLines + secLines
        totalFiles := totalFiles + files.length
        out := out.push s!"- **{heading}**: {Generated.withCommas secLines} lines ({files.length} files)"
    out := out.push s!"- **Total reached from `main`**: {Generated.withCommas totalLines} lines across {totalFiles} trusted files"

  return ("\n".intercalate out.toList ++ "\n", findings)

end Lanes.Reach.Receipt
