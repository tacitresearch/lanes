/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
public import Lanes.Lib.Unicode.CaseFolding

/-!
Unicode's full case folding (§3.13, `CaseFolding.txt`'s mappings of status C and F), so that
names compare without regard to case beyond ASCII: two strings match when `caseFold` gives the
same for both, as `ß` and `ss`, or `ΣΑΣ` and `σας`. It does not normalize: a name written with
a combining mark and one with a precomposed letter still differ.

The mappings are `Lanes/Lib/Unicode/CaseFolding.lean`, written by
`scripts/unicode-case-folding.py` from a pinned version of Unicode. The table is built the first
time a character outside ASCII is folded, not when a program starts.

Its own root: `import Lanes.Lib.Unicode.CaseFold`.
-/

@[expose] public section

namespace Lanes.Unicode

def hexNat (s : String) : Nat :=
  s.foldl (fun n c => n * 16 + if c ≤ '9' then c.toNat - '0'.toNat else c.toNat - 'A'.toNat + 10) 0

/-- Each code point that folds, and what it folds to. -/
@[never_extract] def buildFolds (_ : Unit) : Std.HashMap Nat String :=
  (caseFoldingText.splitOn "\n").foldl (init := {}) fun m line =>
    match line.splitOn " " with
    | code :: to => m.insert (hexNat code) (String.ofList (to.map fun h => Char.ofNat (hexNat h)))
    | [] => m

def folds : Thunk (Std.HashMap Nat String) := Thunk.mk buildFolds

def caseFold (s : String) : String :=
  s.foldl (init := "") fun out c =>
    if c.toNat < 128 then out.push c.toLower
    else match folds.get[c.toNat]? with
      | some f => out ++ f
      | none => out.push c

end Lanes.Unicode
