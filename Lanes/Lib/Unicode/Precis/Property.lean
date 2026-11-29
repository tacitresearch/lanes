/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Unicode.GeneralCategory
public import Lanes.Lib.Unicode.PrecisData

/-!
The PRECIS derived property of a code point (RFC 8264 §8): whether every string class allows it,
only the FreeformClass, only in a context, or none. `derivedProperty` is the RFC's cascade over
its categories (§9, and RFC 5892 §2 for those it takes from IDNA). The properties the categories
test are the general category and the marks of `Lanes/Lib/Unicode/PrecisData.lean`, written by
`scripts/unicode-tables.py` from a pinned version of Unicode.
-/

@[expose] public section

namespace Lanes.Unicode.Precis

@[never_extract] def markRuns (_ : Unit) : List (Nat × String) := readRuns id marksText

@[never_extract] def buildMarks (_ : Unit) : RunTable String := .ofRuns (markRuns ())

def marks : Thunk (RunTable String) := Thunk.mk buildMarks

/-- Whether the table gives the code point the mark, one of those `marksText` lists. -/
def hasMark (mark : Char) (codePoint : Nat) : Bool := (marks.get.get "" codePoint).contains mark

theorem marks_eq_runs (codePoint : Nat) :
    marks.get.get "" codePoint = runsGet "" (markRuns ()) codePoint :=
  RunTable.get_ofRuns _ _ _

/-- The values under the RFC's own names; it also writes FREE_PVAL as ID_DIS. -/
inductive Property where
  | pvalid | freePval | contextJ | contextO | disallowed | unassigned
  deriving DecidableEq

/-- Exceptions (F), RFC 5892 §2.6, each code point with its value. -/
def exceptions : List (Nat × Property) :=
  [(0x00DF, .pvalid), (0x03C2, .pvalid), (0x06FD, .pvalid), (0x06FE, .pvalid), (0x0F0B, .pvalid),
    (0x3007, .pvalid),
    (0x00B7, .contextO), (0x0375, .contextO), (0x05F3, .contextO),
    (0x05F4, .contextO), (0x30FB, .contextO)]
  ++ (List.range 10).flatMap (fun digit =>
    [(0x0660 + digit, .contextO), (0x06F0 + digit, .contextO)])
  ++ [(0x0640, .disallowed), (0x07FA, .disallowed), (0x302E, .disallowed), (0x302F, .disallowed),
    (0x3031, .disallowed), (0x3032, .disallowed), (0x3033, .disallowed), (0x3034, .disallowed),
    (0x3035, .disallowed), (0x303B, .disallowed)]

/-- Noncharacter_Code_Point: U+FDD0 to U+FDEF and the last two code points of each plane, which
Unicode's stability policy fixes. -/
def noncharacter (codePoint : Nat) : Bool :=
  (0xFDD0 ≤ codePoint && codePoint ≤ 0xFDEF) || 0xFFFE ≤ codePoint % 0x10000

/-- RFC 8264 §8's algorithm, a line per category in its order. BackwardCompatible (G) is empty.
Controls (L) and the noncharacters of PrecisIgnorableProperties (M) need no line: each is in no
category after its own, so the last line disallows it. -/
def derivedProperty (codePoint : Nat) : Property :=
  let category := generalCategoryOf codePoint
  match exceptions.lookup codePoint with
  | some property => property
  | none =>
    if category = .Cn && !noncharacter codePoint then .unassigned
    else if 0x21 ≤ codePoint && codePoint ≤ 0x7E then .pvalid
    else if codePoint = 0x200C || codePoint = 0x200D then .contextJ
    else if hasMark 'j' codePoint then .disallowed
    else if hasMark 'i' codePoint then .disallowed
    else if hasMark 'c' codePoint then .freePval
    else if category ∈ [.Ll, .Lu, .Lo, .Nd, .Lm, .Mn, .Mc] then .pvalid
    else if category ∈ [.Lt, .Nl, .No, .Me] then .freePval
    else if category = .Zs then .freePval
    else if category ∈ [.Sm, .Sc, .Sk, .So] then .freePval
    else if category ∈ [.Pc, .Pd, .Ps, .Pe, .Pi, .Pf, .Po] then .freePval
    else .disallowed

end Lanes.Unicode.Precis
