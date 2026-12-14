/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic.Simp
public meta import Lean.Elab.InfoTree.Util

/-!
# `proof-unfolds-library`

An application's proofs (`Proofs/`, its modules named `Proofs.…`) state what its code does through
the library's weakest-precondition and simp lemmas (`db_wp`, `@[db_wp_simps]`, the `…Sound`
modules), never through how the library is written: a proof that opens a library definition
breaks when its body changes, and hand-proves again what a lemma already says. So in a module
whose name starts with `Proofs`, `unfold d`, `delta d` (as tactics or in `conv`), and every `simp`
lemma or rewrite rule `d` whatever tactic holds it (`simp`, `dsimp`, `simp_all`, `simpa`, `rw`,
`erw`, `rwa`, `rw_mod_cast`, conv `simp`/`rewrite`, …), `d` written bare, in parentheses, with `@`
or applied, with `d` a definition of a `Lanes` module (or one of its
equation lemmas, `d.eq_1`, `d.eq_def`) are an error that names the lemmas to use.

A definition the library marks as meant to be unfolded is not reported: a `@[simp]` definition,
which `simp` unfolds unasked, and a reducible one (`abbrev`). Where no lemma says what the proof
needs, that is a gap of the library: add the lemma beside the definition. `unfoldExempt` is the short list of definitions meant
to be unfolded, each with why; an entry needs as strong a reason as a line of `TRUST.md`.

The check runs as a linter in every module that imports `Lanes.Proofs`, as each application's
proofs do, on every build, so `lake build` of the proofs is the check.
-/

public meta section

namespace Lanes.Proof.UnfoldsLibrary

open Lean Elab Command

/-- The library definitions an application's proofs may unfold, each with why: a definition
whose body is its specification, so that its unfolding is the lemma. -/
def unfoldExempt : List (Name × String) := []

/-- The tactics, and conv tactics, whose arguments are names they unfold. -/
def unfoldKinds : List (SyntaxNodeKind × String) :=
  [(``Lean.Parser.Tactic.unfold, "`unfold`"), (``Lean.Parser.Tactic.delta, "`delta`"),
   (``Lean.Parser.Tactic.Conv.unfold, "conv `unfold`"), (``Lean.Parser.Tactic.Conv.delta, "conv `delta`")]

/-- `d` for `d`, `d.eq_1` (any `eq_n`) and `d.eq_def`: an equation lemma is the definition. -/
def unfolded (n : Name) : Name :=
  match n with
  | .str p s => if s == "eq_def" || (s.startsWith "eq_" && (s.drop 3).all Char.isDigit && s.length > 3)
      then p else n
  | _ => n

/-- Whether `n` is a definition of a `Lanes` module. -/
def isLibraryDefinition (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.defnInfo _) | some (.opaqueInfo _) =>
    match env.getModuleIdxFor? n with
    | some idx => (env.header.moduleNames[idx.toNat]?.map (·.getRoot)) == some `Lanes
    | none => false
  | _ => false

/-- Whether the library marked `d` as meant to be unfolded: a `@[simp]` definition, which `simp`
unfolds unasked, or a reducible one (`abbrev`, `@[reducible]`). -/
def markedToUnfold (env : Environment) (d : Name) : Bool :=
  let simps := Meta.simpExtension.getState env
  simps.toUnfold.contains d || simps.toUnfoldThms.contains d
    || getReducibilityStatusCore env d == .reducible

/-- Whether `n` is declared in a module of `Lanes.Db`. -/
def isDbDefinition (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => (env.header.moduleNames[idx.toNat]?.map (`Lanes.Db).isPrefixOf) == some true
  | none => false

/-- The lemmas of the library that speak of `d`: those named `d_…`, `wp_d…` or `d.…` beside it,
at most `max`. -/
def lemmasAbout (env : Environment) (d : Name) (max : Nat := 4) : List Name := Id.run do
  let (ns, last) := match d with
    | .str p s => (p, s)
    | _ => (.anonymous, d.toString)
  let mut found : Array Name := #[]
  for h : idx in [0:env.header.moduleNames.size] do
    unless env.header.moduleNames[idx].getRoot == `Lanes do continue
    let some data := env.header.moduleData[idx]? | continue
    for n in data.constNames do
      let hit := match n with
        | .str p s => (p == ns && (s.startsWith s!"{last}_" || s.startsWith s!"wp_{last}"
              || s.startsWith s!"wpTotal_{last}" || s.startsWith s!"wpResult_{last}"))
            || (p == d && !(s.startsWith "eq_") && s != "eq_def" && s != "proof_1")
        | _ => false
      if hit && (env.find? n matches some (.thmInfo _)) then found := found.push n
  let rank (n : Name) : Nat :=
    let s := n.getString!
    if s.startsWith "wp" then 0 else if (Meta.simpExtension.getState env).isLemma (.decl n) then 1 else 2
  return ((found.qsort fun a b => rank a < rank b || (rank a == rank b && a.toString < b.toString)).toList.take max)

/-- The name a rule or argument term names, through parentheses, `@` and application:
`d`, `(d)`, `@d`, `d.eq_1 t`. A term of another shape names none. -/
def headIdent (t : Syntax) : Option Syntax := go 8 t
where
  go : Nat → Syntax → Option Syntax
    | 0, _ => none
    | n + 1, t =>
      if t.isIdent then some t
      else if t.getKind == ``Lean.Parser.Term.paren then go n t[1]
      else if t.getKind == ``Lean.Parser.Term.explicit then go n t[1]
      else if t.getKind == ``Lean.Parser.Term.app then go n t[0]
      else none

/-- Every name the syntax `stx` unfolds, with what the finding calls the place: each argument of
`unfold` and `delta` (as tactics or in `conv`), each `simp` lemma (`simpLemma`, whatever tactic
holds it: `simp`, `dsimp`, `simp_all`, `simpa`, `simp_arith`, conv `simp`, …) and each rewrite
rule (`rwRule`: `rw`, `rewrite`, `rwa`, `erw`, `rw_mod_cast`, conv `rewrite`, …). An erased lemma
(`-d`) is no unfolding, nor is the term of `simpa … using`. -/
def unfoldedNames (stx : Syntax) : Array (Syntax × String) := Id.run do
  let mut found := #[]
  for s in stx.topDown do
    if let some what := unfoldKinds.lookup s.getKind then
      for arg in s[1].getArgs do
        if let some i := headIdent arg then found := found.push (i, what)
    else if s.getKind == ``Lean.Parser.Tactic.simpLemma then
      if let some i := headIdent s[2] then found := found.push (i, "a `simp` lemma")
    else if s.getKind == ``Lean.Parser.Tactic.rwRule then
      if let some i := headIdent s[1] then found := found.push (i, "a rewrite rule")
  return found

/-- The constant the info trees resolve the identifier `ident` to. -/
def resolved (trees : PersistentArray InfoTree) (ident : Syntax) : Option Name :=
  match ident.getRange? with
  | none => none
  | some r =>
    trees.foldl (init := none) fun acc tree =>
      tree.foldInfo (init := acc) fun _ info acc =>
        if acc.isSome then acc else
        match info with
        | .ofTermInfo ti =>
          match ti.expr, ti.stx.getRange? with
          | .const n _, some r' => if r' == r then some n else none
          | _, _ => none
        | _ => none

/-- Read a module as an application's proofs though its name does not start with `Proofs`: the
check's own tests set it. It cannot turn the check off. -/
register_option lanes.applicationProofs : Bool := {
  defValue := false
  descr := "check this module as an application's proofs (`proof-unfolds-library`)"
}

/-- Whether the main module is an application's proof module: its name starts with `Proofs`. -/
def inApplicationProofs (mainModule : Name) (opts : Options) : Bool :=
  mainModule.getRoot == `Proofs || opts.getBool `lanes.applicationProofs

def message (tactic : String) (d : Name) (lemmas : List Name) (db : Bool) : MessageData :=
  let use := match lemmas with
    | [] => m!"no lemma of the library states what it does yet: add one beside the definition \
        rather than unfolding it here"
    | ls => m!"use what the library proves of it instead, such as \
        {", ".intercalate (ls.map fun l => s!"`{l}`")}"
  let wp := if db then m!" (`db_wp` applies the weakest-precondition lemmas of a transaction)" else m!""
  m!"proof-unfolds-library: {tactic} opens the library definition `{d}`, which an \
    application's proof uses through its lemmas: {use}{wp}. \
    `Lanes.Proof.UnfoldsLibrary.unfoldExempt` lists the definitions meant to be unfolded."

def linter : Linter where
  name := `lanes.proofUnfoldsLibrary
  run stx := do
    unless inApplicationProofs (← getMainModule) (← getOptions) do return
    let names := unfoldedNames stx
    if names.isEmpty then return
    let env ← getEnv
    let trees ← getInfoTrees
    -- A name is reported once, however many rules of nested tactics hold it.
    let mut seen : Std.HashSet String.Pos.Raw := {}
    for (ident, what) in names do
      let some pos := ident.getPos? | continue
      if seen.contains pos then continue
      seen := seen.insert pos
      let some n := resolved trees ident | continue
      let d := unfolded n
      unless isLibraryDefinition env d do continue
      if markedToUnfold env d then continue
      if (unfoldExempt.lookup d).isSome then continue
      logErrorAt ident (message what d (lemmasAbout env d) (isDbDefinition env d))

initialize addLinter linter

end Lanes.Proof.UnfoldsLibrary
