/-
Who names each declaration of a directory, read from the built modules.

Run by `scripts/visibility/uses.sh`, not by hand:

  lake env lean --run scripts/visibility/Uses.lean <module-prefix> <search-path> <module>...

For every declaration of a module under `<module-prefix>` (say `Lanes.Db`, or several joined by
commas) it prints one
tab-separated line: its name, its module, its kind (`def`, `abbrev`, `thm`, `ind`, ...), whether
its name is private, the line of its name in the source, whether Lean made it (`match_1`, ...),
whether it is a projection, whether importers may specialise or inline it (an instance or a
function among its arguments, or `@[inline]`, `@[specialize]`), and the declarations of the given modules that name it, each as
`name@module@s` (in its signature) or `name@module@b` (in its body).
-/
import Lean
open Lean

def moduleOf (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).bind fun idx => env.header.moduleNames[idx.toNat]?

def kindOf (env : Environment) (c : Name) : ConstantInfo → String
  | .defnInfo v => if v.hints.isAbbrev || (getReducibilityStatusCore env c) == .reducible then "abbrev" else "def"
  | .thmInfo _ => "thm" | .opaqueInfo _ => "opaque" | .inductInfo _ => "ind"
  | .ctorInfo _ => "ctor" | .axiomInfo _ => "axiom" | .recInfo _ => "rec" | .quotInfo _ => "quot"

def generic (env : Environment) (c : Name) (info : ConstantInfo) : Bool :=
  let rec go : Expr → Bool
    | .forallE _ d b bi => bi.isInstImplicit || d.isForall || go b
    | _ => false
  go info.type || Compiler.hasInlineAttribute env c || Compiler.hasSpecializeAttribute env c
    || Compiler.hasAlwaysInlineAttribute env c || Compiler.hasMacroInlineAttribute env c

def main (args : List String) : IO Unit := do
  let targets := (args[0]!.splitOn ",").map String.toName
  let sp := (args[1]!.splitOn ":").map System.FilePath.mk
  let mods := (args.drop 2).map String.toName
  initSearchPath (← findSysroot) sp
  let env ← importModules (mods.toArray.map ({ module := · })) {}
  let mut rev : Std.HashMap Name (Std.HashSet String) := {}
  for (c, info) in env.constants.map₁ do
    let some m := moduleOf env c | continue
    let r := m.getRoot
    if r == `Lean || r == `Std || r == `Init then continue
    let sig := info.type.getUsedConstants
    let sig := match info with
      | .inductInfo v => sig ++ v.ctors.toArray.flatMap fun k => ((env.find? k).map (fun (i : ConstantInfo) => i.type.getUsedConstants)).getD #[]
      | _ => sig
    let body := ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
    let cu := (privateToUserName? c).getD c
    for (ds, tag) in [(sig, "s"), (body, "b")] do
      for d in ds do
        let some dm := moduleOf env d | continue
        if targets.any (·.isPrefixOf dm) && d != c then
          rev := rev.insert d ((rev.getD d {}).insert s!"{cu}@{m}@{tag}")
  for (c, info) in env.constants.map₁ do
    let some m := moduleOf env c | continue
    unless targets.any (·.isPrefixOf m) do continue
    let user := (privateToUserName? c).getD c
    let range := (declRangeExt.find? (level := .server) env c).orElse fun _ => declRangeExt.find? (level := .exported) env c
    let line := (range.map (·.selectionRange.pos.line)).getD 0
    let aux := user.isInternalDetail || user.hasMacroScopes
    let users := (rev.getD c {}).toList
    IO.println s!"{user}\t{m}\t{kindOf env c info}\t{isPrivateName c}\t{line}\t{aux}\t{env.isProjectionFn c}\t{generic env c info}\t{",".intercalate users}"
