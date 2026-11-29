/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Unicode.BidiClass
public import Lanes.Lib.Unicode.Precis.Property

/-!
The PRECIS rules that read more than one code point: the string classes of RFC 8264 §4 with the
contextual rules of RFC 5892 appendix A, and the Bidi Rule of RFC 5893 §2. `refused` gives the
first character a class does not allow where it stands, in time linear in the string.
-/

@[expose] public section

namespace Lanes.Unicode.Precis

def arabicIndicDigit (c : Char) : Bool := 0x0660 ≤ c.toNat && c.toNat ≤ 0x0669

def extendedArabicIndicDigit (c : Char) : Bool := 0x06F0 ≤ c.toNat && c.toNat ≤ 0x06F9

/-- What the rules of appendix A.7 to A.9 ask of the whole string. -/
structure Whole where
  kanaOrHan : Bool
  arabicIndic : Bool
  extendedArabicIndic : Bool

def Whole.of (chars : List Char) : Whole where
  kanaOrHan := chars.any (hasMark 'k' ·.toNat)
  arabicIndic := chars.any arabicIndicDigit
  extendedArabicIndic := chars.any extendedArabicIndicDigit

/-- The first character of `chars` that is not transparent has one of the two joining types. -/
def joins (first second : Char) (chars : List Char) : Bool :=
  ((chars.dropWhile (hasMark 'T' ·.toNat)).head?).any fun c =>
    hasMark first c.toNat || hasMark second c.toNat

/-- RFC 5892 appendix A's rule for `c`, with `before` it nearest first and `after` it. A code
point with no rule fails, as RFC 8264 §8 has it. A.8 and A.9 are one line: a digit of either
kind fails in a string that has both. -/
def contextRule (whole : Whole) (before : List Char) (c : Char) (after : List Char) : Bool :=
  let afterVirama := before.head?.any (hasMark 'v' ·.toNat)
  match c.toNat with
  | 0x200C => afterVirama || (joins 'L' 'D' before && joins 'R' 'D' after)
  | 0x200D => afterVirama
  | 0x00B7 => before.head? = some 'l' && after.head? = some 'l'
  | 0x0375 => after.head?.any (hasMark 'g' ·.toNat)
  | 0x05F3 | 0x05F4 => before.head?.any (hasMark 'h' ·.toNat)
  | 0x30FB => whole.kanaOrHan
  | _ =>
    (arabicIndicDigit c || extendedArabicIndicDigit c)
      && !(whole.arabicIndic && whole.extendedArabicIndic)

inductive StringClass where
  | identifier | freeform
  deriving DecidableEq

def StringClass.allows (cls : StringClass) (whole : Whole) (before : List Char) (c : Char)
    (after : List Char) : Bool :=
  match derivedProperty c.toNat with
  | .pvalid => true
  | .freePval => cls = .freeform
  | .contextJ | .contextO => contextRule whole before c after
  | .disallowed | .unassigned => false

def refusedFrom (cls : StringClass) (whole : Whole) (before : List Char) : List Char → Option Char
  | [] => none
  | c :: after =>
    if cls.allows whole before c after then refusedFrom cls whole (c :: before) after else some c

/-- The first character the class does not allow where it stands. -/
def StringClass.refused (cls : StringClass) (chars : List Char) : Option Char :=
  refusedFrom cls (.of chars) [] chars

/-- RFC 5893 §1.4's RTL label: a character of class R, AL or AN. -/
def rightToLeft (chars : List Char) : Bool :=
  chars.any fun c => bidiClass c ∈ [some .R, some .AL, some .AN]

/-- RFC 5893 §2's six conditions. -/
def bidiRule (chars : List Char) : Bool :=
  let classes := chars.filterMap bidiClass
  let ending := (classes.reverse.dropWhile (· = .NSM)).head?
  classes.length = chars.length && match classes.head? with
    | some .L =>
      classes.all (· ∈ [.L, .EN, .ES, .CS, .ET, .ON, .BN, .NSM]) && ending.any (· ∈ [.L, .EN])
    | some .R | some .AL =>
      classes.all (· ∈ [.R, .AL, .AN, .EN, .ES, .CS, .ET, .ON, .BN, .NSM])
        && ending.any (· ∈ [.R, .AL, .EN, .AN]) && !(classes.contains .EN && classes.contains .AN)
    | _ => false

end Lanes.Unicode.Precis
