/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean

/-!
# What is served, and what a theorem is about

The decisions of `lanesReach`, over a loaded `Environment` and a `Scope` that says which modules
are production. The spec, in five lines:

- `roots`: of an application, its `main`; of the library's report, its server and the library
  definitions the examples' production code names (`uses`), found when the report runs; with
  `--public-roots`, its server and every production declaration an importer can name
  (`publicRoots`): one that is not `private`.
- `reached`: the least set that holds the roots, the production syntax, macros and elaborators
  (they run when an application is compiled) and, with a constant that is no theorem, every
  constant its type and its body name (and what the compiler runs in its place).
- `subjects T`: the executable production definitions the statement of `T` names, looking through
  every definition of the checked code that is not one itself (a `Prop`, a type, a model).
- `proved-runs`: every judged subject of a gated theorem is reached. An application's run judges
  the application's own definitions: its theorems may name any library definition.
- `unproved-writes`: when an application has gated theorems, every reached judged executable
  `App.Writes` definition is a subject of at least one gated theorem (`unprovedWrites`).
- `unkept-migration`: when an application has gated theorems, every reached judged executable
  definition that names a migration operation that changes or drops rows (`rowChangingMigrations`)
  is a subject of a gated theorem whose statement names `Migration.Keeps` (`unkeptMigrations`).
- `unwitnessed-command`: when an application has gated theorems, every reached judged executable
  write transaction that no other one names (`commands`) is a subject of a gated theorem whose
  statement names `DbM.wpTotal`, `DbM.wpTotalFresh` or `DbM.commits` (`unwitnessedCommands`).
- `undocumented-gate` (`Receipt.undocumentedGates`): every gated theorem of an application has a
  docstring whose first paragraph says something, which its receipt prints as the claim.
- `returnsHead`: a definition is an `App.Writes`, or a write transaction, by what its type returns,
  seen through at most `unfoldFuel` nested definitions of it (`abbrev`, `def`) and no further.
- `unused`, in the report only: the definitions a person wrote in a judged module that nothing
  reaches and no gated theorem is about, propositions apart, which only theorems name.

What Lean makes is followed like what a person wrote and never reported: `match_1`, the
`_unsafe_rec` of a `partial def`, the target of `implemented_by` and the replacement a `csimp`
theorem names run in place of their definition, and equation lemmas (`eq_1`) are theorems. An
`extern` ends the search: C is `TRUST.md`'s.
-/

open Lean

namespace Lanes.Reach

/-- Which modules the checks are about. -/
structure Scope where
  /-- A module whose executable definitions are what is served. -/
  production : Name → Bool
  /-- A module of the checked code: the library or the application, proofs and models included. -/
  own : Name → Bool
  /-- A production module whose definitions the run judges: an application's run judges its
  own, not the library's. -/
  judged : Name → Bool

def moduleOf (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).bind fun idx => env.header.moduleNames[idx.toNat]?

/-- Each definition a `csimp` theorem has the compiler replace, with what replaces it. -/
def csimpReplacements (env : Environment) : Std.HashMap Name Name := Id.run do
  let mut found : Std.HashMap Name Name := {}
  for idx in [0:env.header.moduleNames.size] do
    for entry in Compiler.CSimp.ext.ext.getModuleEntries env idx do
      if let .global e := entry then found := found.insert e.fromDeclName e.toDeclName
  return found

/-- The definition the compiler runs in place of `c`, where it is another: the body of a
`partial def`, the target of `implemented_by` and the replacement of a `csimp` theorem. -/
def runsInstead (env : Environment) (replaced : Std.HashMap Name Name) (c : Name) : List Name :=
  let rec_ := Compiler.mkUnsafeRecName c
  (if env.contains rec_ then [rec_] else []) ++ (Compiler.getImplementedBy? env c).toList
    ++ replaced[c]?.toList

/-- The constants `c` names: none for a theorem, whose proof does not run. -/
def refs (env : Environment) (replaced : Std.HashMap Name Name) (c : Name) : Array Name :=
  match env.find? c with
  | none => #[]
  | some (.thmInfo _) | some (.axiomInfo _) | some (.quotInfo _) | some (.recInfo _) => #[]
  | some (.inductInfo v) => v.type.getUsedConstants ++ v.ctors.toArray
  | some (.ctorInfo v) => v.type.getUsedConstants.push v.induct
  | some info =>
    let value := (info.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[]
    info.type.getUsedConstants ++ value ++ (runsInstead env replaced c).toArray
      ++ (getInitFnNameFor? env c).toList.toArray

/-- The namespaces of what runs when Lean elaborates: syntax, macros and elaborators. -/
def compileTime : List Name :=
  [`Lean.Syntax, `Lean.TSyntax, `Lean.Macro, `Lean.MacroM, `Lean.ParserDescr,
    `Lean.TrailingParserDescr, `Lean.Elab, `Lean.Parser, `Lean.PrettyPrinter, `Lean.Meta,
    `Lean.Environment, `Lean.Name]

/-- Whether `c` runs when an application is compiled, not when it serves: its type names a
type of `compileTime`. -/
def runsAtCompileTime (env : Environment) (c : Name) : Bool :=
  match env.find? c with
  | some (.defnInfo v) => v.type.getUsedConstants.any fun d => compileTime.any (·.isPrefixOf d)
  | some (.opaqueInfo v) => v.type.getUsedConstants.any fun d => compileTime.any (·.isPrefixOf d)
  | _ => false

/-- Each constant reached from `roots`, with the constant it was first reached from. -/
def reach (env : Environment) (roots : List Name) : Std.HashMap Name Name := Id.run do
  let replaced := csimpReplacements env
  let mut seen : Std.HashMap Name Name := {}
  let mut work : Array Name := #[]
  for r in roots do
    if env.contains r && !seen.contains r then
      seen := seen.insert r r
      work := work.push r
  while !work.isEmpty do
    let c := work.back!
    work := work.pop
    for d in refs env replaced c do
      unless seen.contains d do
        seen := seen.insert d c
        work := work.push d
  return seen

/-- The path from a root to `c`, the root first. -/
def path (reached : Std.HashMap Name Name) (c : Name) : List Name := Id.run do
  let mut at_ := c
  let mut out := [c]
  for _ in [0:reached.size] do
    match reached[at_]? with
    | some from_ =>
      if from_ == at_ then return out
      out := from_ :: out
      at_ := from_
    | none => return out
  return out

/-- A component Lean or a macro made: `_private`, `_unsafe_rec`, `match_1`, `proof_2`. -/
def madeComponent (s : String) : Bool :=
  s.startsWith "_" || s.startsWith "match_" || s.startsWith "proof_" || s.startsWith "eq_"
    || s.startsWith "«_aux"

structure Facts where
  env : Environment
  scope : Scope
  /-- Whether the source has the declaration's name where it is declared. -/
  ranges : Name → Bool
  /-- Whether the definition's type is a class: an instance, declared one or not. -/
  isInstance : Name → Bool
  /-- Whether the type of the definition is a `Prop`, a proposition, or a type: it does not run. -/
  specOnly : Name → Bool
  /-- Whether it is a `Prop` or a proof: a statement about the code, which only theorems name. -/
  proposition : Name → Bool

def Facts.production (f : Facts) (c : Name) : Bool :=
  (moduleOf f.env c).any f.scope.production

def Facts.own (f : Facts) (c : Name) : Bool :=
  (moduleOf f.env c).any f.scope.own

def Facts.judged (f : Facts) (c : Name) : Bool :=
  (moduleOf f.env c).any f.scope.judged

/-- Whether a person wrote the declaration `c`: its name is in the source where it is declared,
and it is no constructor, field, instance or auxiliary of another declaration. -/
def Facts.written (f : Facts) (c : Name) : Bool :=
  let user := (privateToUserName? c).getD c
  !user.hasMacroScopes && !user.components.any (fun n => madeComponent n.toString || n.isNum)
    && !(f.env.isProjectionFn c) && !isAuxRecursor f.env c && !isNoConfusion f.env c
    && !f.isInstance c && !f.isInstance c.getPrefix && f.ranges c
    && match f.env.find? c with
      | some (.defnInfo _) | some (.opaqueInfo _) | some (.inductInfo _) => true
      | _ => false

/-- An executable definition of a production module that a person wrote. -/
def Facts.executable (f : Facts) (c : Name) : Bool :=
  f.production c && f.written c
    && (match f.env.find? c with
      | some (.defnInfo _) | some (.opaqueInfo _) => true
      | _ => false)
    && !f.specOnly c

/-- What `subjects` looks through: the body of a definition of the checked code that is not
executable production code, and the rules of an inductive proposition. -/
def Facts.through (f : Facts) (c : Name) : Array Name :=
  if !f.own c then #[] else
  match f.env.find? c with
  | some (.defnInfo v) => v.value.getUsedConstants
  | some (.inductInfo v) =>
    if f.specOnly c then
      v.ctors.toArray.flatMap fun k => ((f.env.find? k).map (·.type.getUsedConstants)).getD #[]
    else #[]
  | _ => #[]

/-- The executable production definitions the statement of `theorem_` is about. -/
def Facts.subjects (f : Facts) (theorem_ : Name) : Array Name := Id.run do
  let some info := f.env.find? theorem_ | return #[]
  let mut seen : Std.HashSet Name := {}
  let mut work := info.type.getUsedConstants
  let mut found := #[]
  while !work.isEmpty do
    let c := work.back!
    work := work.pop
    if seen.contains c then continue
    seen := seen.insert c
    if f.executable c then found := found.push c
    else work := work ++ f.through c
  return found.qsort (·.toString < ·.toString)

/-- A gated theorem is about a definition nothing served reaches. -/
structure Unrun where
  claim : Name
  definition : Name
  /-- A reached definition of a near name: what may have replaced it. -/
  nearest : Option Name
  deriving BEq, Repr

/-- The suffixes and prefixes a replacement is named with beside what it replaces. -/
def affixes : List String × List String :=
  (["E", "ME", "M", "Typed", "Safe", "With", "'", "2", "New", "Old", "Legacy", "Core", "Impl"],
   ["Effect", "Typed", "Raw", "effect", "typed"])

def capitalized (s : String) : String :=
  match s.toList with
  | c :: rest => String.ofList (c.toUpper :: rest)
  | [] => s

/-- Whether `b` is `a` with an affix of a replacement. -/
def affixed (a b : String) : Bool :=
  affixes.1.any (fun s => b == a ++ s)
    || affixes.2.any fun p => b == p ++ a || b == p ++ capitalized a

def commonPrefix (a b : String) : Nat :=
  ((a.toList.zip b.toList).takeWhile fun (x, y) => x == y).length

/-- The reached executable definition of the same namespace whose name is nearest: an affix
apart, or else sharing the longest start of four letters or more. -/
def nearest (candidates : Array Name) (c : Name) : Option Name :=
  let last := c.getString!
  let siblings := candidates.filter fun d => d != c && d.getPrefix == c.getPrefix && d.isStr
  match siblings.find? fun d => affixed last d.getString! || affixed d.getString! last with
  | some d => some d
  | none =>
    let best := siblings.foldl (init := (none : Option (Nat × Name))) fun best d =>
      let n := commonPrefix last d.getString!
      if n ≥ 4 && best.all (·.1 < n) then some (n, d) else best
    best.map (·.2)

structure Analysis where
  reached : Std.HashMap Name Name
  unrun : Array Unrun

def analyse (f : Facts) (roots gated : List Name) : Analysis := Id.run do
  let mut compiled := []
  for (c, _) in f.env.constants.map₁ do
    if f.production c && runsAtCompileTime f.env c then compiled := c :: compiled
  let reached := reach f.env (roots ++ compiled)
  let candidates := reached.fold (init := #[]) fun acc c _ =>
    if f.executable c then acc.push c else acc
  let mut unrun := #[]
  for claim in gated do
    for d in f.subjects claim do
      if f.judged d && !reached.contains d then
        unrun := unrun.push ⟨claim, d, nearest candidates d⟩
  return { reached, unrun }

/-- The production definitions of another package that the judged modules name: what an
application calls of the library. -/
def Facts.uses (f : Facts) : Array Name := Id.run do
  let replaced := csimpReplacements f.env
  let mut found : Std.HashSet Name := {}
  for (c, _) in f.env.constants.map₁ do
    if f.judged c then
      for d in refs f.env replaced c do
        if f.production d && !f.judged d then found := found.insert d
  return found.toArray.qsort (·.toString < ·.toString)

/-- Guarded store, driver, worker, pruner, and serving namespaces that an `App.Writes`-gated
application's production code may never reach directly or transitively outside `storeAndServeAllowed`:
every store write, worker, pruner, and server must enter through the allow-listed
`Lanes.App.{run, withStore}` (and `<Service>.App.store`) surface so `App.Writes.alphabet` covers
every write. -/
def storeAndServeGuarded : List Name :=
  [`Lanes.Db.Store, `Lanes.Db.Driver, `Lanes.Db.Memory.Database,
   `Lanes.Db.Worker, `Lanes.Db.Pruner,
   `Lanes.Http.Site, `Lanes.Http.serve, `Lanes.Http.Cores,
   `Lanes.Postgres.Database, `Lanes.Postgres.Pool, `Lanes.Postgres.Core, `Lanes.Postgres.Wire,
   `Lanes.Sqlite.Database, `Lanes.Sqlite.Session, `Lanes.Sqlite.Store,
   `Lanes.Sqlite.Conn, `Lanes.Sqlite.Stmt,
   `Lanes.App.LinkedStore.mk, `Lanes.App.LinkedStore.withOpened,
   `Lanes.App.start]

/-- Allow-listed entrypoints (prefix-matched) that an `App.Writes`-gated application's production
code may call and that legitimately reach `storeAndServeGuarded` internally. Transitive
write-set closure stops expanding at these declarations. -/
def storeAndServeAllowed : List Name :=
  [`Lanes.App.run, `Lanes.App.withStore, `Lanes.App.Config, `Lanes.App.StoreHandle,
   `Lanes.Postgres.App.store, `Lanes.Sqlite.App.store]

/-- Exact non-prefix-matched type names allowed in signatures while keeping their constructors and
projections guarded (`Lanes.App.LinkedStore` as a type, while `LinkedStore.mk` and
`LinkedStore.withOpened` stay guarded). -/
def storeAndServeAllowedExact : List Name :=
  [`Lanes.App.LinkedStore]

/-- A direct or transitive reference from an `App.Writes`-gated application's production code into
a guarded store, worker, or serving declaration outside the allow-listed `App.run` / `App.withStore`
surface. `via` is `none` for a direct reference and `some hop` for the first non-judged helper on
an indirect path to `target`. -/
structure WriteBypass where
  caller : Name
  target : Name
  via : Option Name := none
  deriving BEq, Repr

/-- Whether `theorem_`'s statement (looking through non-executable definitions and `Prop`s) names a
constant under `pre`. -/
def Facts.mentionsPrefix (f : Facts) (pre : Name) (theorem_ : Name) : Bool := Id.run do
  let some info := f.env.find? theorem_ | return false
  let mut seen : Std.HashSet Name := {}
  let mut work := info.type.getUsedConstants
  while !work.isEmpty do
    let c := work.back!
    work := work.pop
    if seen.contains c then continue
    seen := seen.insert c
    if pre == c || pre.isPrefixOf c then return true
    if !f.executable c then work := work ++ f.through c
  return false

/-- Transitive allow-list write-set closure gate: when any theorem in `gated` mentions
`writesPrefix` (`Lanes.App.Writes`), every production constant of the application (`f.judged c`)
is checked so that none reaches any declaration in `guarded` — neither directly nor transitively
through non-judged wrappers outside `allowed` / `allowedExact`. -/
def Facts.writeBypasses (f : Facts) (gated : List Name)
    (writesPrefix : Name := `Lanes.App.Writes)
    (guarded : List Name := storeAndServeGuarded)
    (allowed : List Name := storeAndServeAllowed)
    (allowedExact : List Name := storeAndServeAllowedExact) : Array WriteBypass := Id.run do
  unless gated.any (f.mentionsPrefix writesPrefix) do return #[]
  let replaced := csimpReplacements f.env
  let isGuarded (d : Name) : Bool :=
    guarded.any fun g => g == d || g.isPrefixOf d
  let isAllowed (d : Name) : Bool :=
    allowedExact.contains d || allowed.any fun a => a == d || a.isPrefixOf d
  -- Step 1: Collect direct non-judged, non-allowed references from judged code, and forward-reach
  -- through non-judged, non-allowed, non-guarded helpers while building a reverse adjacency map.
  let mut directRefs : Array (Name × Name) := #[]
  let mut visited : Std.HashSet Name := {}
  let mut work : Array Name := #[]
  let mut hitGuarded : Std.HashSet Name := {}
  for (c, _) in f.env.constants.map₁ do
    if f.judged c then
      for d in refs f.env replaced c do
        if !f.judged d && !isAllowed d then
          directRefs := directRefs.push (c, d)
          if isGuarded d then
            hitGuarded := hitGuarded.insert d
          else if !visited.contains d then
            visited := visited.insert d
            work := work.push d
  let mut rev : Std.HashMap Name (Array Name) := {}
  while !work.isEmpty do
    let u := work.back!
    work := work.pop
    for v in refs f.env replaced u do
      if !f.judged v && !isAllowed v then
        rev := rev.insert v ((rev[v]?.getD #[]).push u)
        if isGuarded v then
          hitGuarded := hitGuarded.insert v
        else if !visited.contains v then
          visited := visited.insert v
          work := work.push v
  -- Step 2: Reverse-BFS from all hit guarded symbols along `rev` to mark every non-judged helper
  -- that transitively reaches a guarded symbol without crossing `allowed`.
  let mut reaches : Std.HashMap Name Name := {}
  let mut rwork : Array Name := #[]
  for g in hitGuarded do
    reaches := reaches.insert g g
    rwork := rwork.push g
  while !rwork.isEmpty do
    let v := rwork.back!
    rwork := rwork.pop
    let target := reaches[v]?.getD v
    for u in rev[v]?.getD #[] do
      unless reaches.contains u do
        reaches := reaches.insert u target
        rwork := rwork.push u
  -- Step 3: Report direct and transitive bypasses for each judged caller.
  let mut seen : Std.HashSet (Name × Name × Option Name) := {}
  let mut found : Array WriteBypass := #[]
  for (c, d) in directRefs do
    if isGuarded d then
      unless seen.contains (c, d, none) do
        seen := seen.insert (c, d, none)
        found := found.push ⟨c, d, none⟩
    else if let some target := reaches[d]? then
      unless seen.contains (c, target, some d) do
        seen := seen.insert (c, target, some d)
        found := found.push ⟨c, target, some d⟩
  return found.qsort fun x y =>
    if x.caller.toString != y.caller.toString then x.caller.toString < y.caller.toString
    else if x.target.toString != y.target.toString then x.target.toString < y.target.toString
    else (x.via.map (·.toString)).getD "" < (y.via.map (·.toString)).getD ""

/-- `e` past its outer `∀` and `let` binders and metadata: what a definition of type `e` returns. -/
def returnType : Expr → Expr
  | .forallE _ _ body _ => returnType body
  | .letE _ _ _ body _ => returnType body
  | .mdata _ inner => returnType inner
  | e => e

/-- How many definitions, one inside the other, `returnsUnfolded` looks through. -/
def unfoldFuel : Nat := 4

/-- `e` with the definition at its head (an `abbrev` or a `def`: a name a person gave a type)
unfolded once and applied to the arguments of `e`. A structure, an inductive type and an `opaque`
are the types they name, and have nothing to unfold. -/
def unfoldHead? (env : Environment) (e : Expr) : Option Expr :=
  match e.getAppFn.consumeMData with
  | .const c levels =>
    match env.find? c with
    | some (.defnInfo d) =>
      some ((d.value.instantiateLevelParams d.levelParams levels).beta e.getAppArgs)
    | _ => none
  | _ => none

/-- Whether what a definition of type `e` returns (`returnType`) is accepted, as written or after
unfolding the definition at its head at most `fuel` times. Past `fuel` unfoldings the answer is
`false`: a type behind more than `unfoldFuel` nested definitions is not recognised. -/
def returnsUnfolded (env : Environment) (accept : Expr → Bool) (e : Expr)
    (fuel : Nat := unfoldFuel) : Bool :=
  let ty := returnType e
  accept ty ||
    match fuel with
    | 0 => false
    | fuel + 1 =>
      match unfoldHead? env ty with
      | some unfolded => returnsUnfolded env accept unfolded fuel
      | none => false

/-- Whether a definition of type `e` returns an application of `head`, named directly or by
definitions of it (`returnsUnfolded`): the one way the checks and the receipt read a return type. -/
def returnsHead (env : Environment) (e : Expr) (head : Name) : Bool :=
  returnsUnfolded env (·.getAppFn.consumeMData.constName? == some head) e

/-- Every reached executable definition of the application that returns a `writesHead`
(`Lanes.App.Writes`), by that name or a definition of it (`returnsHead`), and that no theorem in
`gated` names in its statement (`subjects`). Empty when `gated` is empty. -/
def Facts.unprovedWrites (f : Facts) (a : Analysis) (gated : List Name)
    (writesHead : Name := `Lanes.App.Writes) : Array Name := Id.run do
  if gated.isEmpty then return #[]
  let mut proved : Std.HashSet Name := {}
  for claim in gated do
    proved := proved.insertMany (f.subjects claim)
  let mut found := #[]
  for (c, _) in a.reached do
    if f.judged c && f.executable c && !proved.contains c then
      if let some info := f.env.find? c then
        if returnsHead f.env info.type writesHead then
          found := found.push c
  return found.qsort (·.toString < ·.toString)

/-- The migration operations, and the builders of one, that change or drop the rows a database
holds. A migration of none of them (`createTable`, `createSequence`, an index) leaves every row as
it was. -/
def rowChangingMigrations : List Name :=
  [`Lanes.Db.MigrationOp.dropTable, `Lanes.Db.MigrationOp.renameTable,
   `Lanes.Db.MigrationOp.addColumn, `Lanes.Db.MigrationOp.dropColumn,
   `Lanes.Db.MigrationOp.transformRows, `Lanes.Db.MigrationOp.rawSql,
   `Lanes.Db.Migration.addColumn, `Lanes.Db.Migration.ofRawSql]

/-- Those whose SQL text the application writes itself, beside a Lean function it says the text
computes: the two are compared by tests only. -/
def rawMigrations : List Name :=
  [`Lanes.Db.MigrationOp.transformRows, `Lanes.Db.MigrationOp.rawSql, `Lanes.Db.Migration.ofRawSql]

/-- A reached definition of the application that names a row-changing migration operation, with
the gated theorems that state `Migration.Keeps` of it. -/
structure RowMigration where
  definition : Name
  ops : Array Name
  keptBy : Array Name
  deriving BEq, Repr

/-- Each reached executable definition of the application that directly names one of `ops`, with
the theorems of `gated` whose statement names `keeps` and is about that definition. A migration
runs at start, outside `App.Writes`'s alphabet: only such a theorem carries an invariant across it
(`App.Writes.invariant_sql_after_migration`). -/
def Facts.rowMigrations (f : Facts) (a : Analysis) (gated : List Name)
    (keeps : Name := `Lanes.Db.Migration.Keeps) (ops : List Name := rowChangingMigrations) :
    Array RowMigration := Id.run do
  let replaced := csimpReplacements f.env
  let keepers := gated.filter (f.mentionsPrefix keeps)
  let mut found := #[]
  for (c, _) in a.reached do
    if f.judged c && f.executable c then
      let named := (refs f.env replaced c).filter ops.contains
      unless named.isEmpty do
        let named := named.foldl (fun acc n => if acc.contains n then acc else acc.push n) #[]
        let keptBy := keepers.filter fun t => (f.subjects t).contains c
        found := found.push ⟨c, named.qsort (·.toString < ·.toString), keptBy.toArray⟩
  return found.qsort (·.definition.toString < ·.definition.toString)

/-- The row-changing migrations no gated theorem states `Migration.Keeps` of. Empty when `gated`
is empty: an application that claims nothing claims nothing of its migrations. -/
def Facts.unkeptMigrations (f : Facts) (a : Analysis) (gated : List Name)
    (keeps : Name := `Lanes.Db.Migration.Keeps) (ops : List Name := rowChangingMigrations) :
    Array RowMigration :=
  if gated.isEmpty then #[] else (f.rowMigrations a gated keeps ops).filter (·.keptBy.isEmpty)

/-- Whether `e` is an application of a write transaction: `TxnM …`, or `DbM .write …`. -/
def isWrite (e : Expr) : Bool :=
  match e.getAppFn.consumeMData.constName? with
  | some `Lanes.Db.TxnM => true
  | some `Lanes.Db.DbM =>
    (e.getAppArgs[0]?.bind (·.consumeMData.constName?)) == some `Lanes.Db.Effect.write
  | _ => false

/-- Whether a definition of type `e` returns a write transaction (`isWrite`), named directly or
by definitions of it (`returnsUnfolded`): `abbrev AppTxn := TxnM Db String` is one. -/
def returnsWrite (env : Environment) (e : Expr) : Bool :=
  returnsUnfolded env isWrite e

/-- The predicates that say a transaction commits: a theorem naming one says what the transaction
does, where `DbM.wp` alone says only what holds if it commits. -/
def commitPredicates : List Name :=
  [`Lanes.Db.DbM.wpTotal, `Lanes.Db.DbM.wpTotalFresh, `Lanes.Db.DbM.commits]

/-- A reached write transaction of the application, with the gated theorems about it that say it
commits. -/
structure Command where
  definition : Name
  commitsBy : Array Name
  deriving BEq, Repr

/-- Each reached executable definition of the application that returns a write transaction and
that no other such definition names (a step of a larger transaction is covered by the theorem about
the whole), with the theorems of `gated` whose statement is about it and names one of `positive`.
A command that aborts on every input keeps every invariant: only such a theorem says it does its
work. -/
def Facts.commands (f : Facts) (a : Analysis) (gated : List Name)
    (isCommand : Expr → Bool := returnsWrite f.env) (positive : List Name := commitPredicates) :
    Array Command := Id.run do
  let witnesses := gated.filter fun t => positive.any (f.mentionsPrefix · t)
  let replaced := csimpReplacements f.env
  let mut all : Array Name := #[]
  for (c, _) in a.reached do
    if f.judged c && f.executable c then
      if let some info := f.env.find? c then
        if isCommand info.type then all := all.push c
  let mut steps : Std.HashSet Name := {}
  for c in all do
    for d in refs f.env replaced c do
      if d != c && all.contains d then steps := steps.insert d
  let mut found := #[]
  for c in all do
    unless steps.contains c do
      found := found.push ⟨c, (witnesses.filter fun t => (f.subjects t).contains c).toArray⟩
  return found.qsort (·.definition.toString < ·.definition.toString)

/-- The commands no gated theorem says commit. Empty when `gated` is empty. -/
def Facts.unwitnessedCommands (f : Facts) (a : Analysis) (gated : List Name)
    (isCommand : Expr → Bool := returnsWrite f.env) (positive : List Name := commitPredicates) :
    Array Command :=
  if gated.isEmpty then #[]
  else (f.commands a gated isCommand positive).filter (·.commitsBy.isEmpty)

/-- The production declarations of the judged modules that an importer can name: Lean gives a
declaration outside a `public section`, or marked `private`, a private name. -/
def Facts.publicRoots (f : Facts) : Array Name := Id.run do
  let mut found := #[]
  for (c, _) in f.env.constants.map₁ do
    if f.judged c && !isPrivateName c then found := found.push c
  return found.qsort (·.toString < ·.toString)

/-- The public executable definitions that are roots and nothing more: no other reached
definition and no application (`uses`) names them. API that only an application could call, or
code left beside what replaced it. -/
def Facts.rootsOnly (f : Facts) (a : Analysis) (uses : Std.HashSet Name) : Array Name := Id.run do
  let replaced := csimpReplacements f.env
  let mut named : Std.HashSet Name := uses
  for (c, _) in a.reached do
    for d in refs f.env replaced c do
      unless d.isPrefixOf ((privateToUserName? c).getD c) do named := named.insert d
  let mut found := #[]
  for (c, _) in f.env.constants.map₁ do
    if f.judged c && !isPrivateName c && f.executable c && !named.contains c then
      found := found.push c
  return found.qsort (·.toString < ·.toString)

/-- What the library's report lists. -/
structure Report where
  /-- Each unreached definition a gated theorem is about, with those theorems. -/
  proved : Array (Unrun × Array Name)
  unused : Array Name

def Facts.report (f : Facts) (a : Analysis) : Report := Id.run do
  let mut proved : Array (Unrun × Array Name) := #[]
  for v in a.unrun do
    match proved.findIdx? (·.1.definition == v.definition) with
    | some i => proved := proved.modify i fun (first, claims) => (first, claims.push v.claim)
    | none => proved := proved.push (v, #[v.claim])
  let mut unused := #[]
  for (c, _) in f.env.constants.map₁ do
    if f.judged c && f.written c && !a.reached.contains c && !f.proposition c
        && !proved.any (·.1.definition == c) then
      unused := unused.push c
  return { proved := proved.qsort (·.1.definition.toString < ·.1.definition.toString)
           unused := unused.qsort (·.toString < ·.toString) }

end Lanes.Reach
