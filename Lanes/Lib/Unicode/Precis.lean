/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
public import Lanes.Lib.Unicode.Hex
public import Lanes.Lib.Unicode.Normalize
public import Lanes.Lib.Unicode.PrecisData
public import Lanes.Lib.Unicode.Precis.Context

/-!
The PRECIS profiles for user names and passwords (RFC 8265): `Profile.enforce` gives the one
spelling a name or a password is stored and compared under, or refuses it, so that `Ａlice`,
`ALICE` and `alice` are one account under `usernameCaseMapped`.

- A user name profile takes one userpart (RFC 8265 §3.1): it refuses a space. A name of several
  parts is the application's to split (§3.5).
- The rules run in RFC 8264 §7's order: width mapping, additional mapping, case mapping, NFC,
  then the Bidi Rule and the string class, both on the mapped string. RFC 8265 §3.3.2 checks the
  class before case mapping and NFC, which refuses a name §7's order accepts, as U+212B ANGSTROM
  SIGN.
- The mappings are applied until they change nothing, and a string still changing at the fourth
  application is refused (§7). So what `enforce` gives, it gives again: `Profile.enforce_enforce`.
- Case mapping is Unicode's Lowercase_Mapping of each code point, with no condition on its
  neighbours: U+03A3 GREEK CAPITAL LETTER SIGMA becomes U+03C3 wherever it stands.
- `maxBytes` bounds the UTF-8 of the input and of the result. Longer is refused before any
  mapping.

The mappings are `Lanes/Lib/Unicode/PrecisData.lean`, written by `scripts/unicode-tables.py` from a
pinned version of Unicode, and are built the first time a string is enforced.

Its own root: `import Lanes.Lib.Unicode.Precis`.
-/

@[expose] public section

namespace Lanes.Unicode.Precis

/-- A line per code point: the code point and what it maps to, in hex. -/
def readMapping (text : String) : Std.HashMap Nat String :=
  (text.splitOn "\n").foldl (init := {}) fun m line =>
    match (line.splitOn " ").map hexNat with
    | code :: to => m.insert code (String.ofList (to.map Char.ofNat))
    | [] => m

@[never_extract] def buildWidths (_ : Unit) : Std.HashMap Nat String := readMapping widthText

def widths : Thunk (Std.HashMap Nat String) := Thunk.mk buildWidths

@[never_extract] def buildLowercase (_ : Unit) : Std.HashMap Nat String :=
  readMapping lowercaseText

def lowercase : Thunk (Std.HashMap Nat String) := Thunk.mk buildLowercase

def mapChars (mapping : Std.HashMap Nat String) (s : String) : String :=
  s.foldl (init := "") fun out c =>
    match mapping[c.toNat]? with
    | some to => out ++ to
    | none => out.push c

/-- RFC 8265 §4.2.2's additional mapping: a space other than U+0020 becomes U+0020. -/
def mapSpaces (s : String) : String :=
  s.foldl (init := "") fun out c => out.push (if generalCategory c = .Zs then ' ' else c)

inductive Profile where
  | usernameCaseMapped | usernameCasePreserved | opaqueString
  deriving DecidableEq

namespace Profile

/-- The profile's width, additional, case and normalization rules, once. -/
def map : Profile → String → String
  | usernameCaseMapped, s => nfc (mapChars lowercase.get (mapChars widths.get s))
  | usernameCasePreserved, s => nfc (mapChars widths.get s)
  | opaqueString, s => nfc (mapSpaces s)

def stringClass : Profile → StringClass
  | usernameCaseMapped => .identifier
  | usernameCasePreserved => .identifier
  | opaqueString => .freeform

/-- Whether the profile's directionality rule is the Bidi Rule. -/
def bidi : Profile → Bool
  | usernameCaseMapped => true
  | usernameCasePreserved => true
  | opaqueString => false

end Profile

/-- `rule` applied until it changes nothing: none when it still does at application
`applications`. -/
def settle (rule : String → String) : (applications : Nat) → String → Option String
  | 0, _ => none
  | applications + 1, s => if rule s = s then some s else settle rule applications (rule s)

/-- RFC 8264 §7: the first application and three more. -/
def applications : Nat := 4

inductive Refusal where
  | tooLong
  | unsettled
  | empty
  | disallowed (c : Char)
  | bidiRule
  deriving DecidableEq

namespace Profile

/-- `t` is a string of the profile within `maxBytes`: the mappings leave it alone, it is not
empty, its class allows every character, and it meets the Bidi Rule if the profile has it and
`t` is right to left. -/
def Conforms (p : Profile) (maxBytes : Nat) (t : String) : Prop :=
  t.utf8ByteSize ≤ maxBytes ∧ p.map t = t ∧ t ≠ "" ∧ p.stringClass.refused t.toList = none
    ∧ (p.bidi && rightToLeft t.toList && !Precis.bidiRule t.toList) = false

def enforce (p : Profile) (maxBytes : Nat) (s : String) : Except Refusal String :=
  if maxBytes < s.utf8ByteSize then .error .tooLong
  else match settle p.map applications s with
    | none => .error .unsettled
    | some t =>
      if maxBytes < t.utf8ByteSize then .error .tooLong
      else if t = "" then .error .empty
      else match p.stringClass.refused t.toList with
        | some c => .error (.disallowed c)
        | none =>
          if p.bidi && rightToLeft t.toList && !Precis.bidiRule t.toList then .error .bidiRule
          else .ok t

/-- RFC 8265 §3.3.4 and §4.2.3: both strings are of the profile, and enforced they are equal. -/
def equivalent (p : Profile) (maxBytes : Nat) (a b : String) : Bool :=
  match p.enforce maxBytes a, p.enforce maxBytes b with
  | .ok x, .ok y => x = y
  | .ok _, .error _ => false
  | .error _, _ => false

end Profile

theorem settle_fixed {rule : String → String} {applications : Nat} {s t : String}
    (h : settle rule applications s = some t) : rule t = t := by
  induction applications generalizing s with
  | zero => simp [settle] at h
  | succ n ih =>
    rw [settle] at h
    split at h
    · next fixed => exact Option.some.inj h ▸ fixed
    · exact ih h

namespace Profile

theorem enforce_conforms {p : Profile} {maxBytes : Nat} {s t : String}
    (h : p.enforce maxBytes s = .ok t) : p.Conforms maxBytes t := by
  unfold enforce at h
  split at h
  · cases h
  · split at h
    · cases h
    · next u settled =>
      split at h
      · cases h
      · next fits =>
        split at h
        · cases h
        · next nonempty =>
          split at h
          · cases h
          · next allowed =>
            split at h
            · cases h
            · next direction =>
              cases h
              exact ⟨Nat.le_of_not_lt fits, settle_fixed settled, nonempty, allowed,
                Bool.eq_false_iff.mpr direction⟩

theorem enforce_of_conforms {p : Profile} {maxBytes : Nat} {t : String}
    (h : p.Conforms maxBytes t) : p.enforce maxBytes t = .ok t := by
  obtain ⟨fits, fixed, nonempty, allowed, direction⟩ := h
  simp [enforce, applications, settle, fixed, Nat.not_lt.mpr fits, nonempty, allowed, direction]

theorem settle_of_enforce {p : Profile} {maxBytes : Nat} {s t : String}
    (h : p.enforce maxBytes s = .ok t) : settle p.map applications s = some t := by
  unfold enforce at h
  split at h
  · cases h
  · split at h
    · cases h
    · next settled =>
      repeat' split at h
      all_goals cases h
      exact settled

theorem equivalent_iff {p : Profile} {maxBytes : Nat} {a b : String} :
    p.equivalent maxBytes a b = true
      ↔ ∃ t, p.enforce maxBytes a = .ok t ∧ p.enforce maxBytes b = .ok t := by
  cases left : p.enforce maxBytes a <;> cases right : p.enforce maxBytes b <;>
    simp [equivalent, left, right, eq_comm]

/-- What `enforce` gives, it gives again. -/
theorem enforce_enforce {p : Profile} {maxBytes : Nat} {s t : String}
    (h : p.enforce maxBytes s = .ok t) : p.enforce maxBytes t = .ok t :=
  enforce_of_conforms (enforce_conforms h)

end Profile

end Lanes.Unicode.Precis
