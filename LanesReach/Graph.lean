/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean

/-!
# What is served, and what a theorem is about

The decisions of `lanesReach`, over a loaded `Environment` and a `Scope` that says which modules
are production. The spec, in six lines:

- `roots`: of the library, its server and its public API, a list that says of each entry why
  an application calls it; of an application, its `main`. No application has to call a library
  definition for it to be a root.
- `reached`: the least set that holds the roots, the production syntax, macros and elaborators
  (they run when an application is compiled) and, with a constant that is no theorem, every
  constant its type and its body name (and what the compiler runs in its place).
- `subjects T`: the executable production definitions the statement of `T` names, looking through
  every definition of the checked code that is not one itself (a `Prop`, a type, a model).
- `anchored`: `reached`, and a definition a declared link (a gated theorem with it and an
  anchored definition among its subjects) relates to it.
- `proved-runs`: every judged subject of a gated theorem is anchored; a gated theorem outside the
  toolkit has a subject. The library's run judges the library's definitions, and an
  application's run the application's own: its theorems may name any library definition.
- `unused`: every definition a person wrote in a judged module is reached or anchored,
  unless it is a proposition, which only theorems name, or a subject of a gated theorem, which
  `proved-runs` reports.

What Lean makes is followed like what a person wrote and never reported: `match_1`, the
`_unsafe_rec` of a `partial def`, the target of `implemented_by` and the replacement a `csimp`
theorem names run in place of their definition, and equation lemmas (`eq_1`) are theorems. An `extern` ends the search: C is
`TRUSTED.md`'s.
-/

open Lean

namespace Lanes.Reach

/-- Which modules the checks are about. -/
structure Scope where
  /-- A module whose executable definitions are what is served. -/
  production : Name → Bool
  /-- A module of the checked code: the library or the application, proofs and models included. -/
  own : Name → Bool
  /-- A module whose theorems are about the means of verification themselves. -/
  toolkit : Name → Bool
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

/-- A link: `definition` is a reference semantics, and the gated theorem `by_` relates it to
what runs. -/
structure Link where
  definition : Name
  by_ : Name
  deriving BEq, Repr

/-- The reached definitions and those a link relates to an anchored one, with the links that
relate nothing: their theorem is not gated, or does not name the definition with an anchored
one. -/
def anchor (reached : Name → Bool) (gated : Name → Bool) (subjects : Name → Array Name)
    (links : List Link) : Std.HashSet Name × List Link := Id.run do
  let mut anchored : Std.HashSet Name := {}
  let mut left := links
  for _ in [0:links.length + 1] do
    let (now, later) := left.partition fun l =>
      let about := subjects l.by_
      gated l.by_ && about.contains l.definition
        && about.any fun d => d != l.definition && (reached d || anchored.contains d)
    if now.isEmpty then break
    for l in now do anchored := anchored.insert l.definition
    left := later
  return (anchored, left)

inductive Violation where
  /-- A gated theorem is about a definition nothing served reaches. -/
  | notRun (claim definition : Name) (nearest : Option Name)
  /-- A gated theorem names no executable production definition. -/
  | aboutNothing (claim : Name)
  /-- A production definition nothing served reaches. -/
  | unused (definition : Name)
  deriving BEq, Repr

/-- The name a baseline lists to allow the violation. -/
def Violation.key : Violation → Name
  | .notRun _ d _ => d
  | .aboutNothing c => c
  | .unused d => d

def Violation.rule : Violation → String
  | .notRun .. | .aboutNothing _ => "proved-runs"
  | .unused _ => "unused"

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
  violations : Array Violation
  badLinks : List Link

/-- `assumed` holds of the definitions another run anchors: the library's links, in an
application's run. -/
def analyse (f : Facts) (roots gated : List Name) (links : List Link)
    (assumed : Name → Bool := fun _ => false) : Analysis := Id.run do
  let mut compiled := []
  for (c, _) in f.env.constants.map₁ do
    if f.production c && runsAtCompileTime f.env c then compiled := c :: compiled
  let reached := reach f.env (roots ++ compiled)
  let subjects := gated.toArray.map fun t => (t, f.subjects t)
  let subjectsOf := fun t => ((subjects.find? (·.1 == t)).map (·.2)).getD #[]
  let (anchored, badLinks) :=
    anchor (fun d => reached.contains d || assumed d) gated.contains subjectsOf links
  let runs := fun d => reached.contains d || anchored.contains d || assumed d
  let mut claimed : Std.HashSet Name := {}
  for (_, about) in subjects do
    for d in about do claimed := claimed.insert d
  let candidates := reached.fold (init := #[]) fun acc c _ =>
    if f.executable c then acc.push c else acc
  let mut violations := #[]
  for (claim, about) in subjects do
    for d in about do
      unless runs d || !(moduleOf f.env d).any f.scope.judged do
        violations := violations.push (.notRun claim d (nearest candidates d))
    if about.isEmpty && !(moduleOf f.env claim).any f.scope.toolkit then
      violations := violations.push (.aboutNothing claim)
  let mut unused := #[]
  for (c, _) in f.env.constants.map₁ do
    if (moduleOf f.env c).any f.scope.judged && f.written c && !runs c
        && !claimed.contains c && !f.proposition c then
      unused := unused.push c
  for c in unused.qsort (·.toString < ·.toString) do
    violations := violations.push (.unused c)
  return { reached, violations, badLinks }

end Lanes.Reach
