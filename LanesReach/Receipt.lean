/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean
import LanesCli.Lint
import LanesCli.New
import LanesCli.Routes
import LanesCli.Toml
import LanesReach.Graph

/-!
# The receipt of an application (`lanesReach --app <dir> --receipt`)

What a person reads of a built application in place of its proofs, from Lean's compiled
`Environment`: its `App.Writes` values and commands with the theorems that say they commit, its
row-changing migrations with their `Migration.Keeps` theorems, each router with its routes, the
statement of every `lanes_gate`-gated theorem with the invariant definitions it names, and the
sections of `TRUST.md` that `main` reaches.

The text is the same on every run of one build: no timing, no path outside the application, no
count that an edit of the library alone changes, and every list in a fixed order. So it is
committed as `<dir>/SPEC.md` (`--write`) and compared (`--check`, and the gate of `--app <dir>`):
a change of what the application guarantees is a line of a reviewed diff. Nor does it depend on
the length of the application's name (`prettyNamed`): the receipt of an application `lanes new`
makes is the template's, which is `examples/counter`'s with its name taken out.

Of the application's code, only its modules' initializers run, which loading the notation that
statements print with needs (`importWithExtensions`), and the unexpanders and delaborators that
print them: sections 4 and 5 list any from outside Lean and Lanes. A router's routes are read by reducing its
value in the kernel's way (`Meta.whnf`) to its list of endpoints, with its arguments left as
variables.
-/

open Lean Lanes.Cli

namespace Lanes.Reach.Receipt

/-- The first paragraph of a docstring, on one line: where its author wrapped it does not cut
the claim. `none` of an empty one. -/
def docFirstParagraph (doc : String) : Option String :=
  match (((doc.splitOn "\n").map (·.trimAscii.toString)).dropWhile (·.isEmpty)).takeWhile
      (!·.isEmpty) with
  | [] => none
  | lines => some (" ".intercalate lines)

/-- The gated theorems in `env` whose docstring has no first paragraph, or that have none: a
receipt prints that paragraph as the claim each statement makes (`undocumented-gate`). -/
def undocumentedGates (env : Environment) (gated : List Name) : IO (List Name) :=
  gated.filterM fun t => do
    if !env.contains t then return false
    return ((← findDocString? env t).bind docFirstParagraph).isNone

/-- One segment of a route's path. -/
inductive Seg where
  | lit (text : String)
  /-- A segment that is parsed: a number, or any text. -/
  | hole (kind : String)
  deriving BEq, Repr

/-- `/api/posts/:int64`, with `/*` after it when the route takes every path under it. -/
def pathText (segs : List Seg) (wild : Bool := false) : String :=
  let parts := segs.map fun
    | .lit text => text
    | .hole kind => s!":{kind}"
  let path := "/" ++ "/".intercalate parts
  if !wild then path else if parts.isEmpty then "/*" else path ++ "/*"

/-- Who a route serves, as its definition wrote it. -/
inductive Access where
  /-- `Access.anon`: no login, and the handler sees none. -/
  | anon
  /-- `Access.optional`: no login required, and the handler sees one when there is. -/
  | optional
  /-- `Access.required`: the router refuses a request with no login. -/
  | required
  /-- `Access.role`: a login required, and its role checked. -/
  | role
  /-- Only the router's `AuthMode` was read: `.any`, no login required. -/
  | any
  deriving BEq, Repr

def Access.text : Access → String
  | .anon => "anonymous"
  | .optional => "login optional"
  | .required => "login required"
  | .role => "login required, role checked"
  | .any => "no login required"

/-- A route's CSRF check, as its policy sets it (`RoutePolicy.csrf`). -/
inductive Csrf where
  | checked
  | off
  deriving BEq, Repr

/-- One route of a router, read from the router's value. -/
structure RouteLine where
  /-- The endpoint's name, when it is written as a literal. -/
  name : Option String
  method : String
  paths : List String
  /-- Who the route serves; `none` when that was not read. -/
  access : Option Access
  /-- The route's CSRF check; `none` when that was not read. -/
  csrf : Option Csrf := none
  deriving BEq, Repr

/-- The line of a route, such as POST `/posts` (`create`): login required, CSRF checked. Its CSRF
check is said only for a method that changes data, the only one checked. -/
def RouteLine.text (r : RouteLine) : String :=
  let who := (r.access.map Access.text).getD "access not read"
  let paths := ", ".intercalate (r.paths.map fun p => s!"`{p}`")
  let name := match r.name with
    | some name => s!" (`{name}`)"
    | none => ""
  let csrf := if ["GET", "HEAD", "OPTIONS"].contains r.method then "" else match r.csrf with
    | some .checked => ", CSRF checked"
    | some .off => ", CSRF check off"
    | none => ", CSRF not read"
  s!"{r.method} {paths}{name}: {who}{csrf}"

/-- Where `committed` first differs from `generated`: the line's number from 1, and the line of
each, `none` past its end. -/
def firstDifference (committed generated : String) : Option (Nat × Option String × Option String) :=
  let rec go (n : Nat) : List String → List String → Option (Nat × Option String × Option String)
    | [], [] => none
    | a :: as, b :: bs => if a == b then go (n + 1) as bs else some (n, some a, some b)
    | a :: _, [] => some (n, some a, none)
    | [], b :: _ => some (n, none, some b)
  go 1 (committed.splitOn "\n") (generated.splitOn "\n")

/-- What to say when `SPEC.md` is not the receipt: the first line that differs, and the fix.
`none` when it is the receipt. -/
def staleHint (dir : String) (committed : Option String) (generated : String) : Option String :=
  let fix := s!"run `lake exe lanesReach --app {dir} --receipt --write` and commit it"
  match committed with
  | none => some s!"there is no `SPEC.md`: {fix}"
  | some text =>
    (firstDifference text generated).map fun (n, old, new) =>
      let side := fun (mark : String) (line : Option String) =>
        s!"\n  {mark} {line.getD "(no line)"}"
      s!"line {n} is not the receipt's{side "-" old}{side "+" new}\n  {fix}"

/-- The executable of a `lakefile.toml` whose root is `Main`: the application's binary, read by
the one lakefile reader (`Toml.tables`). -/
def mainExe (lakefile : String) : Option String :=
  (Toml.tables lakefile).findSome? fun (header, keys) =>
    if header == "[[lean_exe]]" && keys.lookup "root" == some "Main" then keys.lookup "name" else none

/-- What to say when an application's `.env.example` is not what its binary `exe` prints with
`--env-example`: the first line that differs, and the fix. `none` when it is. -/
def envExampleHint (exe : String) (committed : Option String) (generated : String) : Option String :=
  let fix := s!"run `lake exe {exe} --env-example > .env.example` in it and commit it"
  match committed with
  | none => some s!"there is no `.env.example`, and `main` reads its environment: {fix}"
  | some text =>
    (firstDifference text generated).map fun (n, old, new) =>
      let side := fun (mark : String) (line : Option String) =>
        s!"\n  {mark} {line.getD "(no line)"}"
      s!"line {n} is not what `{exe} --env-example` prints{side "-" old}{side "+" new}\n  {fix}"

private def modulePath (m : Name) : String :=
  Layers.pathOf (m.toString (escape := false))

/-- Parse `TRUST.md` into `(sectionHeading, list of (filePath, lineCount))`. -/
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

/-- Run `act` on the built modules: `none` when it fails or takes too long. -/
private def runMeta {α : Type} (env : Environment) (act : MetaM α) : IO (Option α) := do
  let context : Core.Context :=
    { fileName := "<lanesReceipt>", fileMap := default, maxHeartbeats := 400000000 }
  try
    let (a, _) ← (act.run' {}).toIO context { env }
    return some a
  catch _ => return none

/-- Each text of a layout, through `f`: where it may break is unchanged. -/
def mapText (f : String → String) : Format → Format
  | .text s => .text (f s)
  | .nest n x => .nest n (mapText f x)
  | .append a b => .append (mapText f a) (mapText f b)
  | .group x b => .group (mapText f x) b
  | .tag t x => .tag t (mapText f x)
  | other => other

/-- What the application's name stands as while a statement is laid out: as wide as `Counter`, of
a character no statement prints. -/
def nameMark : String := String.ofList (List.replicate 7 '\uE000')

/-- Whether `c` is in an identifier as a statement prints it. -/
def identChar (c : Char) : Bool :=
  c.isAlphanum || isLetterLike c || isSubScriptAlnum c || "_.'!?".contains c

/-- `token`, an identifier, with `name` at the start of each of its components (`Counter`,
`CounterDb`, but not `Counters`) as `nameMark`, when `own` says the identifier is the
application's. -/
def markToken (name : String) (own : Lean.Name → Bool) (token : String) : String :=
  if name.isEmpty || !own token.toName then token else
  ".".intercalate ((token.splitOn ".").map fun part =>
    match (part.dropPrefix? name).map (·.toString) with
    | some rest => if rest.isEmpty || (rest.front.isUpper) then nameMark ++ rest else part
    | none => part)

/-- `text` with each identifier in it through `markToken`. -/
def markText (name : String) (own : Lean.Name → Bool) (text : String) : String :=
  let flush := fun (out token : String) => out ++ markToken name own token
  let (out, token) := text.foldl (init := ("", "")) fun (out, token) c =>
    if identChar c then (out, token.push c) else (flush out token |>.push c, "")
  flush out token

/-- A layout as text, wrapped at 100 columns, with the application's name `name` (as its code writes
it) counted as wide as `Counter` in each identifier `own` says is the application's: an application
named otherwise has the same lines with its name in place, so the receipt of a new application is
the template's with its name filled in (`lanes new`). A longer name makes longer lines. -/
def prettyNamed (name : String) (own : Lean.Name → Bool) (f : Format) : String :=
  let marked := mapText (markText name own) f
  (marked.pretty (width := 100)).replace nameMark name

/-- Whether an identifier, or the longest part of it that names a declaration, is declared outside
Lean and Lanes: in the application. -/
def ownIdent (env : Environment) (n : Lean.Name) : Bool := Id.run do
  let mut cur := n
  for _ in [0:n.getNumParts] do
    if env.contains cur then
      return (moduleOf env cur).any fun m => ![`Init, `Std, `Lean, `Lake, `Lanes].contains m.getRoot
    cur := cur.getPrefix
  return false

/-- `e` with each implicit argument that equals its parameter's default value wrapped in empty
metadata. Lean's delaborator shows such an argument unless it is the last one (`f.x 3` for an
`f : Foo` of `structure Foo (n : Nat := 3)`); wrapped, it no longer equals the default, and is
hidden as every other implicit argument is. -/
def hideDefaultImplicits (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    let f := e.getAppFn
    unless f.isConst do return .continue
    let mut type ← Meta.inferType f
    let mut args := #[]
    for a in e.getAppArgs do
      unless type.isForall do type ← Meta.whnf type
      let .forallE _ t b bi := type | return .continue
      let hide := !bi.isExplicit && t.getOptParamDefault?.any (· == a)
      args := args.push (if hide then mkMData {} a else a)
      type := b.instantiate1 a
    return .done (mkAppN f args))

/-- A kernel term as text, laid out by `prettyNamed name`. -/
private def ppType (env : Environment) (name : String) (e : Expr) : IO String := do
  let act : MetaM String :=
    withOptions (fun o => (o.setBool `pp.explicit false).setBool `pp.unicode.fun true) do
      return prettyNamed name (ownIdent env) (← Meta.ppExpr (← hideDefaultImplicits e))
  return (← runMeta env act).getD (toString e)

/-- The keys a delaborator of a subterm of `e` may have: its kind as Lean's delaborator names it
(`app.c` for `c` or an application of it, `mdata.k` for one key of metadata, `forallE`), and the root of
that kind, which Lean falls back to. -/
def termKinds (e : Expr) : IO (Array Name) := do
  let found ← IO.mkRef (#[] : Array Name)
  e.forEach fun sub => do
    let kind := match sub with
      | .app .. => match sub.getAppFn.constName? with
        | some c => `app ++ c
        | none => `app
      | .mdata m _ => match m.entries with
        | [(key, _)] => `mdata ++ key
        | _ => `mdata
      | .bvar .. => `bvar | .fvar .. => `fvar | .mvar .. => `mvar | .sort .. => `sort
      | .const c .. => `app ++ c | .forallE .. => `forallE | .lam .. => `lam | .letE .. => `letE
      | .lit .. => `lit | .proj .. => `proj
    found.modify fun acc =>
      [kind, kind.getRoot].foldl (fun acc k => if acc.contains k then acc else acc.push k) acc
  return ← found.get

/-- What prints a statement other than Lean's and Lanes' notation: each unexpander of a constant
in `consts`, and each delaborator of a key in `kinds` (`termKinds`), that a module outside `Init`,
`Std`, `Lean` and `Lanes` declares, as the constant or kind it prints with the module that
declares it. An application's notation may print a term as something it is not, so a reader is
told where to read it. -/
def foreignNotation (env : Environment) (consts kinds : List Name) : List (Name × Name) :=
  let foreign := fun (declName : Name) => match moduleOf env declName with
    | some m => if [`Init, `Std, `Lean, `Lanes].contains m.getRoot then none else some m
    | none => none
  let unexpanders := consts.flatMap fun c =>
    (PrettyPrinter.Delaborator.appUnexpanderAttribute.getEntries env c).filterMap fun e =>
      (foreign e.declName).map (c, ·)
  -- A delaborator of `app.c` prints `c`; one of any other key prints every term of that kind.
  let delaborators := kinds.flatMap fun key =>
    let shown := if key.getRoot == `app && key != `app then key.replacePrefix `app .anonymous else key
    (PrettyPrinter.Delaborator.delabAttribute.getEntries env key).filterMap fun e =>
      (foreign e.declName).map (shown, ·)
  let sorted := delaborators.toArray.qsort (fun a b => a.1.toString < b.1.toString) |>.toList
  (unexpanders ++ sorted).foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- The library's statements a headline names in place of its whole text, which a receipt prints
as the application's propositions are: `App.Writes.Always` holds the SQL semantics and the empty
database the headline starts from. -/
def libraryStatements : List Name := [`Lanes.App.Writes.Always]

/-- Collect app-owned `Prop`-valued helper definitions referenced in a theorem's type, and any
definition of the application's own proofs (`Proofs.*`), such as a list a statement compares
with, whose body the receipt would otherwise not show (excluding `Lanes.*` framework definitions
so the human sees their own application invariants, but for `libraryStatements`). -/
private def referencedInvariants (facts : Facts) (thmType : Expr) : List Name :=
  let consts := thmType.foldConsts (#[] : Array Name) fun c acc =>
    if acc.contains c then acc else acc.push c
  consts.toList.filter fun c => libraryStatements.contains c ||
    match moduleOf facts.env c with
    | some m =>
      m.getRoot != `Lanes && m.getRoot != `LanesTests &&
        (facts.proposition c || (m.getRoot == `Proofs && !c.isInternalDetail)) &&
        match facts.env.find? c with
        | some (.defnInfo _) => true
        | _ => false
    | none => false

private def binderIndex (type : Expr) (field : Name) : Option Nat :=
  let rec go (i : Nat) : Expr → Option Nat
    | .forallE n _ body _ => if n == field then some i else go (i + 1) body
    | _ => none
  go 0 type

/-- The field `field` of a structure's value, reduced to its constructor. -/
private def field? (e : Expr) (field : Name) : MetaM (Option Expr) := do
  let e ← Meta.whnf e
  let some ctor := e.getAppFn.constName? | return none
  let some (.ctorInfo info) := (← getEnv).find? ctor | return none
  return (binderIndex info.type field).bind (e.getAppArgs[·]?)

/-- The elements of a list's value, at most `fuel` of them. -/
private def listOf (fuel : Nat) (e : Expr) : MetaM (Option (List Expr)) := do
  match fuel with
  | 0 => return none
  | fuel + 1 =>
    let e ← Meta.whnf e
    match e.getAppFn.constName?, e.getAppArgs with
    | some `List.nil, _ => return some []
    | some `List.cons, #[_, head, tail] => return (← listOf fuel tail).map (head :: ·)
    | _, _ => return none

private def stringOf (e : Expr) : MetaM (Option String) := do
  match ← Meta.whnf e with
  | .lit (.strVal s) => return some s
  | _ => return none

private def stringsOf (e : Expr) : MetaM (Option (List String)) := do
  let some elems ← listOf 256 e | return none
  return (← elems.mapM stringOf).mapM id

private def segOf (e : Expr) : MetaM (Option Seg) := do
  let e ← Meta.whnf e
  match e.getAppFn.constName?, e.getAppArgs with
  | some `Lanes.Http.SegPat.lit, #[text] => return (← stringOf text).map .lit
  | some (.str `Lanes.Http.SegPat kind), #[] => return some (.hole kind)
  | _, _ => return none

/-- The paths a mounted endpoint's `PathPat` takes: its sub-router's prefix is in it. -/
private def pathsOf (pattern : Expr) : MetaM (Option (List String)) := do
  let pattern ← Meta.whnf pattern
  let segments := fun (arg : Expr) (wild : Bool) => do
    let some elems ← listOf 256 arg | return none
    let some segs := (← elems.mapM segOf).mapM id | return none
    return some [pathText segs wild]
  match pattern.getAppFn.constName?, pattern.getAppArgs with
  | some `Lanes.Http.PathPat.exact, #[segs] => segments segs false
  | some `Lanes.Http.PathPat.prefixWild, #[segs] => segments segs true
  | some `Lanes.Http.PathPat.staticPaths, #[paths] =>
    let some elems ← listOf 4096 paths | return none
    let some each := (← elems.mapM stringsOf).mapM id | return none
    return some (each.map fun path => pathText (path.map .lit))
  | _, _ => return none

/-- The constructor of the `Access` an `auth` field was written with (`Access.authMode acc` or
`Access.readMode acc`),
found by unfolding it one step at a time before it reduces to an `AuthMode`: a static route's
`auth`, `.anon`, is read as the `AuthMode` itself. At most `fuel` steps. -/
private def accessOf (fuel : Nat) (e : Expr) : MetaM (Option Name) := do
  match fuel with
  | 0 => return none
  | fuel + 1 =>
    let e := e.consumeMData.headBeta
    if e.isAppOfArity `Lanes.Http.Access.authMode 2 || e.isAppOfArity `Lanes.Http.Access.readMode 2 then
      return (← Meta.whnf e.appArg!).getAppFn.constName?
    if let .proj _ i s := e then
      let s ← Meta.whnf s
      let some ctor := s.getAppFn.constName? | return none
      let some (.ctorInfo info) := (← getEnv).find? ctor | return none
      let some arg := s.getAppArgs[info.numParams + i]? | return none
      return ← accessOf fuel arg
    let next ← Meta.whnfCore e
    if next != e then return ← accessOf fuel next
    match ← Meta.unfoldDefinition? e with
    | some next => accessOf fuel next
    | none => return none

/-- One mounted endpoint's value as a line: what was not read is `?`. -/
private def routeOf (endpoint : Expr) : MetaM RouteLine := do
  let constOf := fun (field : Name) => do
    let some value ← field? endpoint field | return none
    return (← Meta.whnf value).constName?
  let name ← (← field? endpoint `name).bindM stringOf
  let method := match ← constOf `method with
    | some (.str `Lanes.Http.Method m) => m.toUpper
    | _ => "?"
  let written ← match ← field? endpoint `auth with
    | some auth => accessOf 64 auth
    | none => pure none
  let access ← match written with
    | some `Lanes.Http.Access.anon => pure (some .anon)
    | some `Lanes.Http.Access.optional => pure (some .optional)
    | some `Lanes.Http.Access.required => pure (some .required)
    | some `Lanes.Http.Access.role => pure (some .role)
    | _ => pure <| match ← constOf `auth with
      | some `Lanes.Http.AuthMode.required => some .required
      | some `Lanes.Http.AuthMode.any => some .any
      | some `Lanes.Http.AuthMode.anon => some .anon
      | some `Lanes.Http.AuthMode.anyRead => some .optional
      | _ => none
  let paths := (← (← field? endpoint `pathPattern).bindM pathsOf).getD ["?"]
  let csrf ← match ← field? endpoint `policy with
    | some policy => do
      match ← field? policy `csrf with
      | some value => pure <| match (← Meta.whnf value).constName? with
        | some `Bool.true => some .checked
        | some `Bool.false => some .off
        | _ => none
      | none => pure none
    | none => pure none
  return { name, method, paths, access, csrf }

/-- The routes of the router or sub-router `c`, in the order it tries them, with its arguments
left as variables: `none` when its value does not reduce to a list of endpoints. -/
private def routesOf (c : Name) (sub : Bool) : MetaM (Option (List RouteLine)) := do
  let info ← getConstInfo c
  Meta.forallTelescope info.type fun args _ => do
    let router := mkAppN (← mkConstWithLevelParams c) args
    if sub then
      let some endpoints ← field? (← Meta.mkAppM `Lanes.Http.SubRouter.mount #[router]) `endpoints
        | return none
      let some elems ← listOf 4096 endpoints | return none
      return some (← elems.mapM routeOf)
    else
      -- A router holds its sub-routers mounted: its routes are theirs, in the order listed.
      let some subs ← field? router `subs | return none
      let some subs ← listOf 4096 subs | return none
      let mut routes := []
      for mounted in subs do
        let some endpoints ← field? mounted `endpoints | return none
        let some elems ← listOf 4096 endpoints | return none
        routes := routes ++ (← elems.mapM routeOf)
      return some routes

/-- The auth scheme a router's definition gives where it builds a sub-router, by the head of the
term: a definition's name, or the default scheme, which logs no request in. -/
private def authSchemes (env : Environment) (value : Expr) : IO (List String) := do
  let found ← IO.mkRef (#[] : Array String)
  let builders := [`Lanes.Http.SubRouter.mk]
  let rec stripLambdas : Expr → Expr
    | .lam _ _ body _ => stripLambdas body
    | .mdata _ inner => stripLambdas inner
    | other => other
  value.forEach fun e => do
    let some head := e.getAppFn.constName? | return
    unless builders.contains head do return
    let some info := env.find? head | return
    let some auth := (binderIndex info.type `auth).bind (e.getAppArgs[·]?) | return
    let auth := auth.consumeMData
    let text := match auth.getAppFn.constName? with
      | some `Lanes.Http.AuthScheme.mk =>
        let verify := (env.find? `Lanes.Http.AuthScheme.mk).bind fun mk =>
          (binderIndex mk.type `verify).bind (auth.getAppArgs[·]?)
        if (verify.map stripLambdas).any (·.getAppFn.constName? == some `Option.none) then
          "none (no request is logged in)"
        else "written in the definition"
      | some scheme => s!"`{scheme}`"
      | none => "written in the definition"
    found.modify fun acc => if acc.contains text then acc else acc.push text
  return (← found.get).toList

/-- The definitions that return a sub-router and that `c` names, through the application's own
definitions, by name. `isSub` leaves out what is made of another sub-router (`SubRouter.mapCall`). -/
private def subRoutersOf (facts : Facts) (isSub : Name → Bool) (c : Name) : List Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut work := [c]
  let mut found : Array Name := #[]
  for _ in [0:4096] do
    let cur :: rest := work | break
    work := rest
    let some (.defnInfo d) := facts.env.find? cur | continue
    for n in d.value.getUsedConstants do
      if seen.contains n then continue
      seen := seen.insert n
      if isSub n then found := found.push n
      if (moduleOf facts.env n).any facts.scope.judged then work := n :: work
  return (found.qsort (·.toString < ·.toString)).toList

/-- Of which memories a gated theorem says `Mem.Preserves`. -/
inductive Coverage where
  /-- Of every memory its constant makes: its memory, beta-reduced, applies a constant to binders
  of its statement only, each once (a configuration read at startup), or is a binder. -/
  | every
  /-- Of the memories its memory's arguments allow: it names its binders otherwise, such as through
  a function of them, a field of one (a subtype's value), one twice, or a binder that makes it, so
  which configurations it covers was not read. -/
  | part
  /-- Of one memory only: its memory, beta-reduced, names none of its binders. -/
  | one
  deriving BEq, Repr

/-- The state the memories a gated theorem is of hold. -/
inductive HeldState where
  /-- Any: a binder of the theorem that no binder but those its memory takes names. -/
  | any
  /-- This one, which names none of its binders. -/
  | closed (state : Expr)
  /-- One its binders pick, such as `Fin n`, or a binder another restricts: which, was not read. -/
  | picked
  deriving BEq, Repr

/-- What a gated theorem that concludes `Mem.Preserves` says it of: the constant its memory applies
(`none` when the memory is a binder or applies none), of which memories, and whether it takes a
hypothesis, so that it holds only where they do and of nothing if none can: a binder whose type is
a proposition, or one whose type no `Nonempty` instance shows inhabited (such as `Empty`), unless
it is of every memory and its memory takes it: then a memory `main` starts inhabits it. -/
structure Kept where
  memory : Option Name
  coverage : Coverage
  assumes : Bool
  /-- The state its memory holds: a memory `main` starts that holds another is not one it is of. -/
  state : HeldState
  deriving BEq, Repr

/-- What a router keeps in process memory, read from its type and the gated theorems: the
operations its type names (`L`), the stores they name (the constructors of `L`, when it is an
inductive type), and the gated theorems that conclude a `Mem.Preserves` of a memory of those
operations, with what each says it of. -/
private structure MemLine where
  ops : Expr
  stores : List Name
  keptBy : List (Name × Kept)

/-- Whether a theorem of type `type` states `Mem.Preserves` of a memory of the operations `ops`:
its conclusion, under its binders, is that, and not a hypothesis it takes or a proposition that
names it otherwise (such as its negation). When it does, the constant the memory applies, whether
the statement holds of every memory the constant makes (a configuration read at startup), of those
its memory's arguments allow, or of one, and whether it takes a hypothesis. -/
def concludesPreserves (ops type : Expr) : MetaM (Option Kept) :=
  Meta.forallTelescope type fun xs concl => do
    unless concl.isAppOfArity `Lanes.Mem.Preserves 4 do return none
    -- Operations are compared as Lean does, so a name for the router's operations is them.
    unless ← Meta.isDefEq (concl.getArg! 0) ops do return none
    let mem ← Core.betaReduce (← instantiateMVars (concl.getArg! 2))
    let args := mem.getAppArgs
    -- A memory a binder makes (`f x`) is of the memories that binder can be: not every one.
    let made := mem.getAppFn.isConst || (args.isEmpty && xs.contains mem)
    let coverage :=
      if !xs.any (mem.containsFVar ·.fvarId!) then .one
      else if made && args.all xs.contains && args.toList.eraseDups.length == args.size then .every
      else .part
    let assumes ← xs.anyM fun x => do
      let ty ← Meta.inferType x
      if ← Meta.isProp ty then return true
      -- The memory `main` starts inhabits the binders of every memory a constant makes; it does
      -- not inhabit those of a memory some arguments allow (`f x`, with `x : Empty`).
      if coverage == .every && mem.containsFVar x.fvarId! then return false
      return !(← inhabited ty)
    let st := concl.getArg! 1
    let state ←
      if !xs.any (st.containsFVar ·.fvarId!) then pure (.closed st)
      else if st.isFVar && xs.contains st then do
        -- A bare binder is any state unless a binder its memory does not take names it.
        let named ← xs.anyM fun x => do
          if x == st || mem.containsFVar x.fvarId! then return false
          return (← Meta.inferType x).containsFVar st.fvarId!
        pure (if named then .picked else .any)
      else pure .picked
    return some { memory := mem.getAppFn.constName?, coverage, assumes, state }
where
  /-- Whether a `Nonempty` instance shows `ty` inhabited, found without the theorem's own instance
  binders (an `[Inhabited Empty]` it takes is a hypothesis, not evidence); not when none is found
  or `ty` has no level. -/
  inhabited (ty : Expr) : MetaM Bool := do
    try
      let level ← Meta.getLevel ty
      withReader ({ · with localInstances := #[] }) do
        return (← Meta.synthInstance? (mkApp (mkConst ``Nonempty [level]) ty)).isSome
    catch _ => return false

/-- `concludesPreserves`, run in `env`. -/
def concludesPreservesIn (env : Environment) (ops type : Expr) : IO (Option Kept) :=
  return (← runMeta env (concludesPreserves ops type)).join

/-- What the router or sub-router `c` keeps in process memory: from the operations its type names
(`L`, its last argument), none for `Mem.None` (under any name), else those operations, their
stores (the constructors of the inductive type they reduce to), and the
theorems of `gated` that conclude a `Mem.Preserves` of a memory of them (`concludesPreserves`).
`none` when its type was not read. -/
private def memoryOf (c : Name) (gated : List Name) : MetaM (Option (Option MemLine)) := do
  let info ← getConstInfo c
  Meta.forallTelescope info.type fun _ ty => do
    let mut ty := ty
    for _ in [0:16] do
      if ty.isAppOf `Lanes.Http.Router || ty.isAppOf `Lanes.Http.SubRouter then break
      let some unfolded ← Meta.unfoldDefinition? ty | return none
      ty := unfolded
    let some ops := ty.getAppArgs.back? | return none
    -- Operations are read as Lean reads them, so another name for none or for an inductive type is it.
    if ← Meta.isDefEq ops (mkConst `Lanes.Mem.None) then return some none
    let env ← getEnv
    let stores := match (← Meta.whnf ops).getAppFn.constName?.bind env.find? with
      | some (.inductInfo i) => i.ctors.map (·.componentsRev.head!)
      | _ => []
    let mut keptBy := []
    for t in gated do
      let some thm := env.find? t | continue
      let some kept ← concludesPreserves ops thm.type | continue
      keptBy := keptBy ++ [(t, kept)]
    return some (some { ops, stores, keptBy })

/-- Each `Mem.held` or `Mem.Held.mk` in `e`, applied in full or, as when passed to a function, to
fewer arguments; its arguments are read for more, `depth` deep, and past that a start is read as
one not applied. -/
private def heldIn (depth : Nat) (e : Expr) (acc : IO.Ref (Array Expr)) : IO Unit :=
  e.forEach' fun s => do
    let f := s.getAppFn
    unless f.isConstOf `Lanes.Mem.held || f.isConstOf `Lanes.Mem.Held.mk do return true
    match depth with
    | 0 => acc.modify (·.push f)
    | n + 1 =>
      acc.modify (·.push s)
      for a in s.getAppArgs do heldIn n a acc
    return false

/-- The memories of the operations `ops` that the definitions `defs` start: each `Mem.held` of one
(or `Mem.Held.mk`), by the constant the memory applies (`none` when it applies none), the state it
holds (`none` when that names a variable of the definition), and the memory as written, with the
definition it is written in when it names a variable of it. Operations are compared as Lean does, and
a start whose operations name a variable of the definition, or one not applied in full (passed to a
function), is one whose memory was not read. So two of one constant at two
configurations are two, and so are two at a variable in two definitions, whatever their names;
two written alike in one definition are one, since each subterm is read once. -/
def startedMemories (env : Environment) (defs : Array Name) (ops : Expr) :
    IO (List (Option Name × Option Expr × Expr × Option Name)) := do
  let found ← IO.mkRef (#[] : Array (Option Name × Option Expr × Expr × Option Name))
  for d in defs do
    let some (.defnInfo info) := env.find? d | continue
    let starts ← IO.mkRef (#[] : Array Expr)
    heldIn 16 info.value starts
    for e in ← starts.get do
      -- Operations not given, or that name a variable of the definition, may be these.
      let opened := e.getAppArgs[0]?.all fun o => o.hasLooseBVars || o.hasFVar
      let same : Option Bool ← match opened, e.getAppArgs[0]? with
        | false, some o => runMeta env (Meta.isDefEq o ops)
        | _, _ => pure none
      unless opened || same.getD false do continue
      -- A start not applied in full (passed to a function) starts a memory not read.
      let full := e.getAppNumArgs == if e.getAppFn.isConstOf `Lanes.Mem.held then 3 else 4
      let entry : Option Name × Option Expr × Expr × Option Name :=
        match full, e.getAppArgs[1]?, e.getAppArgs[2]? with
        | true, some state, some mem =>
          (if opened then none else mem.getAppFn.constName?,
            if opened || state.hasLooseBVars || state.hasFVar then none else some state, mem,
            if opened || mem.hasLooseBVars || mem.hasFVar then some d else none)
        | _, _, _ => (none, none, e, some d)
      found.modify fun acc => if acc.contains entry then acc else acc.push entry
  return (← found.get).toList

/-- The lines every receipt starts with: what it is, and what it does not show. -/
def header (appName : String) : List String :=
  [s!"# What is proved of `{appName}`",
   "",
   "The receipt of this application, written from its built modules by",
   "`lake exe lanesReach --app <dir> --receipt --write`. Do not edit it: `lake exe lanesReach --app <dir>`",
   "fails when it is not what that command writes.",
   "",
   "Of what the application does, only what the statements of section 4 say is proved. Anything",
   "else is at most model-checked or tested, and this file does not say which. Nor does it show the",
   "models of outside services the theorems are about, or the IO the application gives its routes",
   "and workers.",
   ""]

/-- A term in a `lean` block under a list item. -/
private def codeBlock (text : String) : List String :=
  ["  ```lean"] ++ (text.splitOn "\n").map (fun line => if line.isEmpty then "" else s!"  {line}")
    ++ ["  ```"]

/-- The receipt of a built application. `trusted` is the text of the library's `TRUST.md`. -/
def render (trusted : Option String) (appName : String) (gated : List Name)
    (facts : Facts) (analysis : Analysis) : IO String := do
  let env := facts.env
  let appModule := New.moduleName appName
  let mut out : Array String := (header appName).toArray
  let bypasses := facts.writeBypasses gated
  let unproved := facts.unprovedWrites analysis gated
  let migrations := facts.rowMigrations analysis gated
  let commands := facts.commands analysis gated
  let docOf := fun (c : Name) => do
    return match (← findDocString? env c).bind docFirstParagraph with
      | some line => s!": {line}"
      | none => ""

  -- The reached definitions of the application, by what they return, in the order of their names.
  let returning := fun (head : Name) =>
    (analysis.reached.fold (init := #[]) fun acc c _ =>
      if (moduleOf env c).any facts.scope.judged
          && (env.find? c).any (returnsHead env ·.type head) then acc.push c else acc)
      |>.qsort (·.toString < ·.toString)
  let fileOf := fun (c : Name) => ((moduleOf env c).map modulePath).getD "?"
  -- The application's own definitions that `main` reaches, in the order of their names.
  let reachedOwn := (analysis.reached.fold (init := #[]) fun acc c _ =>
      if (moduleOf env c).any facts.scope.judged then acc.push c else acc)
    |>.qsort (·.toString < ·.toString)

  out := out.push "## 1. Writes: `App.Writes` and its commands"
  let writeSets := returning `Lanes.App.Writes
  if writeSets.isEmpty then out := out.push "- No `App.Writes` is reached from `main`."
  for c in writeSets do
    let proved := if unproved.contains c then "**no gated theorem names it**"
      else "a gated theorem names it"
    out := out.push s!"- `{c}` (`{fileOf c}`): {proved}"
  if bypasses.isEmpty then
    out := out.push "- Nothing writes to the store outside an `App.Writes`."
  for b in bypasses do
    out := out.push s!"- **Write outside `App.Writes`**: `{b.caller}` names `{b.target}`"
  out := out.push ""
  out := out.push "Commands (the top-level write transactions):"
  if commands.isEmpty then
    out := out.push "- No reached definition of the application is a write transaction."
  for cmd in commands do
    let by_ := if cmd.commitsBy.isEmpty then "**no theorem says it commits**"
      else "commits by " ++ ", ".intercalate (cmd.commitsBy.toList.map fun t => s!"`{t}`")
    out := out.push s!"- `{cmd.definition}`: {by_}"
  out := out.push ""

  out := out.push "## 2. Migrations that change rows (run at start, outside `App.Writes`)"
  if migrations.isEmpty then
    out := out.push "- No reached definition changes or drops rows in a migration."
  for mig in migrations do
    let opNames := ", ".intercalate (mig.ops.toList.map fun o => s!"`{o}`")
    let raw := if mig.ops.any rawMigrations.contains then
      " (**raw SQL**: its text is compared with its Lean function by tests only)" else ""
    let kept := if mig.keptBy.isEmpty then "**no `Migration.Keeps`**"
      else "kept by " ++ ", ".intercalate (mig.keptBy.toList.map fun t => s!"`{t}`")
    out := out.push s!"- `{mig.definition}`: {opNames}; {kept}{raw}"
  out := out.push ""

  out := out.push Routes.heading
  let routers := returning `Lanes.Http.Router
  let isSub := fun (c : Name) =>
    !(`Lanes.Http.SubRouter).isPrefixOf c && (env.find? c).any (returnsHead env ·.type `Lanes.Http.SubRouter)
  let named := routers.toList.map fun c => (c, subRoutersOf facts isSub c)
  let mounted := named.flatMap (·.2)
  -- A sub-router no listed router names is listed like one.
  let alone := (returning `Lanes.Http.SubRouter).toList.filter (!mounted.contains ·)
  if routers.isEmpty && alone.isEmpty then
    out := out.push "- No `Http.Router` is reached from `main`."
  for (c, subs, sub) in named.map (fun (c, subs) => (c, subs, false)) ++ alone.map (·, [], true) do
    out := out.push s!"- `{c}` (`{fileOf c}`)"
    match (← runMeta env (routesOf c sub)).join with
    | some routes =>
      if routes.isEmpty then out := out.push "  - It has no route."
      for route in routes do out := out.push s!"  - {route.text}"
    | none =>
      out := out.push "  - Its routes were not read: its value does not reduce to a list of endpoints."
    for d in c :: subs do
      let some (.defnInfo def_) := env.find? d | continue
      for scheme in ← authSchemes env def_.value do
        out := out.push s!"  - Auth scheme in `{d}`: {scheme}"
    match (← runMeta env (memoryOf c gated)).join with
    | none => out := out.push "  - Its process memory was not read: its type did not reduce."
    | some none => out := out.push "  - Process memory: none"
    | some (some line) =>
      let stores := if line.stores.isEmpty then ""
        else ", its stores " ++ ", ".intercalate (line.stores.map fun n => s!"`{n}`")
      let started ← startedMemories env reachedOwn line.ops
      let mut states : Array String := #[]
      for st in started.filterMap (·.2.1) do
        let text := s!"`{← ppType env appModule st}`"
        unless states.contains text do states := states.push text
      let holding := if states.isEmpty then "" else ", holding " ++ ", ".intercalate states.toList
      -- Which memories `main` starts is read only when each it starts applies a constant.
      let read := !started.isEmpty && started.all (·.1.isSome)
      -- Two memories `main` starts are two when they differ as written (two constants, or one at
      -- two configurations), or name variables of two definitions.
      let several := (started.map (·.2.2)).eraseDups.length > 1
      let notes := fun (k : Kept) (held : List String) =>
        (match k.memory with
          | some m => if read && !started.any (·.1 == some m) then
              [s!"**of `{m}`, which `main` does not start by that name**"] else []
          | none => []) ++ held ++
        (if k.assumes then ["**only where its hypotheses hold**"] else []) ++
        (match k.coverage with
          | .every => []
          | .part => ["**of the configurations its memory's arguments allow**, not of every \
              configuration"]
          | .one => ["**of one memory only**, not of every configuration"])
      let mut keptBy : Array String := #[]
      for (t, k) in line.keptBy do
        -- A theorem of memories holding a state none that `main` starts holds is of none of them;
        -- when a state `main` starts was not read, which it holds is not known.
        let held ← match k.state with
          | .any => pure []
          | .picked =>
            pure (if started.isEmpty then [] else ["**of memories holding a state its binders \
              pick: whether `main` starts one was not read**"])
          | .closed st => do
            -- States are compared as Lean does, so a name for a type is that type.
            let same ← started.anyM fun s => match s.2.1 with
              | some t => return (← runMeta env (Meta.isDefEq st t)).getD false
              | none => return false
            if started.isEmpty || same then pure []
            else if started.all (·.2.1.isSome) then
              pure [s!"**of memories holding `{← ppType env appModule st}`: `main` starts none**"]
            else
              pure [s!"**of memories holding `{← ppType env appModule st}`: whether `main` starts \
                one was not read**"]
        keptBy := keptBy.push (match notes k held with
          | [] => s!"`{t}`"
          | ns => s!"`{t}` ({"; ".intercalate ns})")
      let kept := if line.keptBy.isEmpty then
          "**no gated theorem says what it keeps within** (`Mem.Preserves`)"
        else "kept within by " ++ ", ".intercalate keptBy.toList
      -- Which memory `main` starts is a gap whether or not a theorem keeps one.
      let unread := if !read then "; **which memory `main` starts was not read**"
        else if several then "; **`main` starts more than one memory of these operations: which \
          one this router is served with was not read**"
        else ""
      out := out.push s!"  - Process memory: `{← ppType env appModule line.ops}`{stores}{holding}, \
        each instance's own and lost when it restarts; {kept}{unread}"
  out := out.push ""

  out := out.push "## 4. Gated theorems (statements, without proofs)"
  if gated.isEmpty then out := out.push "- `Proofs/Axioms.lean` gates no theorem."
  let mut invariants : Array Name := #[]
  let mut printed : Array Name := #[]
  let mut kinds : Array Name := #[]
  for t in gated do
    match env.find? t with
    | none => out := out.push s!"- `{t}`: **in no module that was read**"
    | some info =>
      out := out.push s!"- `{t}`{← docOf t}"
      out := out ++ codeBlock (← ppType env appModule info.type)
      printed := info.type.foldConsts printed fun c acc => if acc.contains c then acc else acc.push c
      kinds := (← termKinds info.type).foldl (fun acc k => if acc.contains k then acc else acc.push k) kinds
      for inv in referencedInvariants facts info.type do
        unless invariants.contains inv do invariants := invariants.push inv
  out := out.push ""

  out := out.push "## 5. The propositions those statements name"
  if invariants.isEmpty then out := out.push "- None."
  -- Each is followed by the definitions its own body names: `invariants` grows as it is read.
  let mut next := 0
  for _ in [0:4096] do
    let some inv := invariants[next]? | break
    next := next + 1
    let some (.defnInfo d) := env.find? inv | continue
    out := out.push s!"- `{inv}`{← docOf inv}"
    out := out ++ codeBlock (← ppType env appModule d.value)
    printed := d.value.foldConsts printed fun c acc => if acc.contains c then acc else acc.push c
    kinds := (← termKinds d.value).foldl (fun acc k => if acc.contains k then acc else acc.push k) kinds
    for named in referencedInvariants facts d.value do
      unless invariants.contains named do invariants := invariants.push named
  out := out.push ""

  match foreignNotation env printed.toList kinds.toList with
  | [] => out := out.push "Sections 4 and 5 print with the notation of Lean and Lanes only."
  | found =>
    out := out.push "**Sections 4 and 5 print with notation from outside Lean and Lanes**, which can show a"
    out := out.push "term as something it is not: read where it is declared."
    for (c, m) in found do out := out.push s!"- `{c}`, by `{m}`"
  out := out.push ""

  -- The sections only: a count of lines changes with every edit of the library.
  out := out.push "## 6. Unproved library code `main` reaches (sections of Lanes' `TRUST.md`)"
  let reachedPaths : Std.HashSet String := analysis.reached.fold (init := {}) fun acc c _ =>
    match moduleOf env c with
    | some m => acc.insert (modulePath m)
    | none => acc
  match trusted with
  | none => out := out.push "- `TRUST.md` was not found beside the library."
  | some text =>
    for (heading, files) in parseTrustedSections text do
      if files.any fun (path, _) => path.endsWith ".lean" && reachedPaths.contains path then
        out := out.push s!"- {heading}"
  return "\n".intercalate out.toList ++ "\n"

end Lanes.Reach.Receipt
