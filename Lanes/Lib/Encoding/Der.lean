/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Time.Civil
public import Lanes.Lib.Encoding.Digits

/-!
DER, the distinguished encoding of ASN.1 (X.690 §8, §10, §11): a tree of tags and contents
written to bytes (`Der.write`) and read back (`Der.read?`), and typed values to and from a node
of the tree: BOOLEAN, INTEGER, BIT STRING, OCTET STRING, NULL, OBJECT IDENTIFIER, SEQUENCE,
UTCTime and GeneralizedTime.

The grammar is the writer: the reader takes exactly the bytes `write` gives for some tree
(`Lanes/Lib/Encoding/DerSound.lean`, `Der.read?_eq_some_iff`), and each typed reader exactly the
node its writer gives. So a length is definite and in as few bytes as it takes, an INTEGER in as
few bytes as it takes, a subidentifier of an OBJECT IDENTIFIER without a leading `0x80`, the
unused bits of a BIT STRING zero, and nothing follows the outermost element.

Bounds, each refused past. `read?`: an input of `Limits.maxBytes`, `Limits.maxDepth` constructed
elements inside one another, a length written in four bytes, and a tag number of 30 (one tag
byte; the high tag numbers of X.690 §8.1.2.4 are not read). `int?`: an INTEGER of
`maxIntegerBytes`. `oid?`: an OBJECT IDENTIFIER of `maxOidBytes`. A time is in whole seconds and UTC, as RFC
5280 §4.1.2.5 writes it: UTCTime from 1950 to 2049, GeneralizedTime without a fraction.
-/

@[expose] public section

namespace Lanes

namespace Der

inductive Class where
  | universal
  | application
  | context
  | «private»
  deriving DecidableEq, Repr

def Class.bits : Class → Nat
  | .universal => 0
  | .application => 1
  | .context => 2
  | .private => 3

def Class.ofBits (n : Nat) : Class :=
  if n = 0 then .universal else if n = 1 then .application else if n = 2 then .context else .private

structure Tag where
  cls : Class := .universal
  number : Fin 31
  deriving DecidableEq, Repr

namespace Tag

def boolean : Tag := { number := 1 }
def integer : Tag := { number := 2 }
def bitString : Tag := { number := 3 }
def octetString : Tag := { number := 4 }
def null : Tag := { number := 5 }
def oid : Tag := { number := 6 }
def sequence : Tag := { number := 16 }
def set : Tag := { number := 17 }
def utcTime : Tag := { number := 23 }
def generalizedTime : Tag := { number := 24 }

def byte (tag : Tag) (constructed : Bool) : UInt8 :=
  (tag.cls.bits * 64 + (if constructed then 32 else 0) + tag.number.val).toUInt8

def ofByte? (b : UInt8) : Option (Tag × Bool) :=
  if h : b.toNat % 32 < 31 then some (⟨.ofBits (b.toNat / 64), ⟨b.toNat % 32, h⟩⟩, b.toNat / 32 % 2 = 1)
  else none

end Tag

end Der

inductive Der where
  | prim (tag : Der.Tag) (content : List UInt8)
  | cons (tag : Der.Tag) (children : List Der)
  deriving Repr

namespace Der

mutual
private def beq : Der → Der → Bool
  | .prim t c, .prim t' c' => t == t' && c == c'
  | .cons t cs, .cons t' cs' => t == t' && beqAll cs cs'
  | _, _ => false
private def beqAll : List Der → List Der → Bool
  | [], [] => true
  | a :: as, b :: bs => if beq a b then beqAll as bs else false
  | _, _ => false
end

mutual
private theorem beq_iff : ∀ (a b : Der), beq a b = true ↔ a = b
  | .prim t c, .prim t' c' => by simp [beq]
  | .cons t cs, .cons t' cs' => by
    simp only [beq, Bool.and_eq_true, beq_iff_eq, cons.injEq]
    exact and_congr Iff.rfl (beqAll_iff cs cs')
  | .prim .., .cons .. => by simp [beq]
  | .cons .., .prim .. => by simp [beq]
private theorem beqAll_iff : ∀ (as bs : List Der), beqAll as bs = true ↔ as = bs
  | [], [] => by simp [beqAll]
  | a :: as, b :: bs => by
    simp only [beqAll, List.cons.injEq]
    cases h : beq a b with
    | true =>
      simp only [↓reduceIte, (beq_iff a b).mp h, true_and]
      exact beqAll_iff as bs
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, false_iff, not_and]
      intro ha
      exact absurd ((beq_iff a b).mpr ha) (by simp [h])
  | [], _ :: _ => by simp [beqAll]
  | _ :: _, [] => by simp [beqAll]
end

@[no_expose] def decEq (a b : Der) : Decidable (a = b) :=
  if h : beq a b then isTrue ((beq_iff a b).mp h)
  else isFalse fun e => h ((beq_iff a b).mpr e)

@[no_expose] def decEqAll (as bs : List Der) : Decidable (as = bs) :=
  if h : beqAll as bs then isTrue ((beqAll_iff as bs).mp h)
  else isFalse fun e => h ((beqAll_iff as bs).mpr e)

instance : DecidableEq Der := decEq

mutual
def depth : Der → Nat
  | .prim .. => 0
  | .cons _ children => depthAllGo 0 children + 1
def depthAllGo (acc : Nat) : List Der → Nat
  | [] => acc
  | t :: ts => depthAllGo (max acc (depth t)) ts
end

def depthAll (ts : List Der) : Nat := depthAllGo 0 ts

theorem depthAllGo_acc (acc : Nat) (ts : List Der) :
    depthAllGo acc ts = max acc (depthAllGo 0 ts) := by
  induction ts generalizing acc with
  | nil => simp [depthAllGo]
  | cons t ts ih =>
    simp only [depthAllGo]
    rw [ih (max acc (depth t)), ih (max 0 (depth t))]
    omega

@[simp] theorem depthAll_nil : depthAll [] = 0 := rfl

theorem depthAll_cons (t : Der) (ts : List Der) :
    depthAll (t :: ts) = max (depth t) (depthAll ts) := by
  simp only [depthAll, depthAllGo, Nat.zero_max]
  exact depthAllGo_acc (depth t) ts

/-! ## The tree and its bytes -/

def lengthBytes (n : Nat) : List UInt8 :=
  if n < 128 then [n.toUInt8]
  else
    let digits := (Digits.digits 256 n).map Nat.toUInt8
    (128 + digits.length).toUInt8 :: digits

private def length? : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: rest =>
    let count := if b < 128 then 0 else b.toNat - 128
    let n := if b < 128 then b.toNat else Digits.join 256 ((rest.take count).map UInt8.toNat)
    if count ≤ 4 ∧ lengthBytes n = b :: rest.take count then some (n, rest.drop count) else none

mutual
def write : Der → List UInt8
  | .prim tag content => tag.byte false :: lengthBytes content.length ++ content
  | .cons tag children =>
    let body := writeAllGo [] children
    tag.byte true :: lengthBytes body.length ++ body
def writeAllGo (acc : List UInt8) : List Der → List UInt8
  | [] => acc.reverse
  | t :: ts => writeAllGo ((write t).reverseAux acc) ts
end

def writeAll (ts : List Der) : List UInt8 := writeAllGo [] ts

theorem writeAllGo_acc (acc : List UInt8) (ts : List Der) :
    writeAllGo acc ts = acc.reverse ++ writeAllGo [] ts := by
  induction ts generalizing acc with
  | nil => simp [writeAllGo]
  | cons t ts ih =>
    simp only [writeAllGo, List.reverseAux_eq]
    rw [ih ((write t).reverse ++ acc), ih ((write t).reverse ++ [])]
    simp [List.append_assoc]

@[simp] theorem writeAll_nil : writeAll [] = [] := rfl

theorem writeAll_cons (t : Der) (ts : List Der) :
    writeAll (t :: ts) = write t ++ writeAll ts := by
  simp only [writeAll, writeAllGo, List.reverseAux_eq, List.append_nil]
  rw [writeAllGo_acc]
  simp

/-- The tag, whether it is constructed, the content and what follows of the element at the
front. -/
@[no_expose] def element? : List UInt8 → Option (Tag × Bool × List UInt8 × List UInt8)
  | [] => none
  | b :: rest =>
    match Tag.ofByte? b, length? rest with
    | some (tag, constructed), some (n, rest) =>
      if (rest.take n).length = n then some (tag, constructed, rest.take n, rest.drop n) else none
    | _, _ => none

private theorem length_rest_length? {bytes rest : List UInt8} {n : Nat} (h : length? bytes = some (n, rest)) :
    rest.length < bytes.length := by
  cases bytes with
  | nil => simp [length?] at h
  | cons b tail =>
    simp only [length?, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    simp only [List.length_drop, List.length_cons]; omega

theorem length_rest_element? {bytes content rest : List UInt8} {tag : Tag} {constructed : Bool}
    (h : element? bytes = some (tag, constructed, content, rest)) : rest.length < bytes.length := by
  cases bytes with
  | nil => simp [element?] at h
  | cons b tail =>
    simp only [element?] at h
    split at h
    · rename_i hl
      have := length_rest_length? hl
      split at h
      · cases h; simp only [List.length_drop, List.length_cons]; omega
      · cases h
    · cases h

/-- The elements `bytes` is made of, after those of `done`, last first, with at most `depth`
constructed ones inside one another. -/
def trees? (depth : Nat) (bytes : List UInt8) (done : List Der) : Option (List Der) :=
  match h : element? bytes with
  | none => if bytes = [] then some done.reverse else none
  | some (tag, constructed, content, rest) =>
    have : rest.length < bytes.length := length_rest_element? h
    if constructed then
      if depth = 0 then none
      else match trees? (depth - 1) content [] with
        | none => none
        | some children => trees? depth rest (.cons tag children :: done)
    else trees? depth rest (.prim tag content :: done)
termination_by (depth, bytes.length)

structure Limits where
  maxBytes : Nat := 1048576
  maxDepth : Nat := 32

def readList? (bytes : List UInt8) (limits : Limits := {}) : Option Der :=
  if bytes.length ≤ limits.maxBytes then
    match trees? limits.maxDepth bytes [] with
    | some [t] => some t
    | _ => none
  else none

def read? (bytes : ByteArray) (limits : Limits := {}) : Option Der :=
  if bytes.size ≤ limits.maxBytes then readList? bytes.data.toList limits else none

def encode (t : Der) : ByteArray := ⟨(write t).toArray⟩

/-! ## Typed values -/

def prim? (tag : Tag) : Der → Option (List UInt8)
  | .prim t content => if t = tag then some content else none
  | .cons .. => none

def cons? (tag : Tag) : Der → Option (List Der)
  | .cons t children => if t = tag then some children else none
  | .prim .. => none

def sequence (parts : List Der) : Der := .cons .sequence parts

def sequence? (t : Der) : Option (List Der) := cons? .sequence t

def octets (bytes : List UInt8) : Der := .prim .octetString bytes

def octets? (t : Der) : Option (List UInt8) := prim? .octetString t

def null : Der := .prim .null []

def bool (b : Bool) : Der := .prim .boolean [if b then 0xff else 0]

def bool? (t : Der) : Option Bool :=
  match prim? .boolean t with
  | some [b] => if b = 0 then some false else if b = 0xff then some true else none
  | _ => none

/-- Two's complement, most significant byte first, in as few bytes as it takes (X.690 §8.3). -/
def intBytesOnto (n : Int) (low : List UInt8) : List UInt8 :=
  if -128 ≤ n ∧ n < 128 then (n % 256).toNat.toUInt8 :: low
  else intBytesOnto (n / 256) ((n % 256).toNat.toUInt8 :: low)
termination_by n.natAbs
decreasing_by omega

def intBytes (n : Int) : List UInt8 := intBytesOnto n []

def intOf : List UInt8 → Int
  | [] => 0
  | b :: rest =>
    rest.foldl (fun n b => n * 256 + b.toNat) (if b < 128 then b.toNat else (b.toNat : Int) - 256)

def int (n : Int) : Der := .prim .integer (intBytes n)

/-- In as few bytes as it takes: one at least, and the first not the sign of the second alone
(X.690 §8.3.2). -/
def intMinimal : List UInt8 → Bool
  | [] => false
  | [_] => true
  | a :: b :: _ => decide (¬(a.toNat = 0 ∧ b.toNat < 128) ∧ ¬(a.toNat = 255 ∧ 128 ≤ b.toNat))

/-- The modulus of an RSA key of 16,384 bits. -/
def maxIntegerBytes : Nat := 2049

def int? (t : Der) : Option Int :=
  (prim? .integer t).bind fun content =>
    if content.length ≤ maxIntegerBytes then
      if intMinimal content then some (intOf content) else none
    else none

def nat? (t : Der) : Option Nat :=
  (int? t).bind fun n => if 0 ≤ n then some n.toNat else none

/-- A string of bits as whole bytes, the last `unused` bits of the last byte not part of it. -/
structure BitString where
  bytes : List UInt8
  unused : Fin 8 := 0
  deriving DecidableEq, Repr

/-- The unused bits are zero, and there are none in no bytes (X.690 §11.2). -/
def BitString.valid (b : BitString) : Bool :=
  match b.bytes.getLast? with
  | none => b.unused.val == 0
  | some last => last.toNat % 2 ^ b.unused.val == 0

def bits (b : BitString) : Der := .prim .bitString (b.unused.val.toUInt8 :: b.bytes)

def bits? (t : Der) : Option BitString :=
  match prim? .bitString t with
  | some (unused :: bytes) =>
    if h : unused.toNat < 8 then
      if (BitString.mk bytes ⟨unused.toNat, h⟩).valid then some ⟨bytes, ⟨unused.toNat, h⟩⟩ else none
    else none
  | _ => none

/-- The bytes of `m` in base 128, each with its high bit set, before `low`. -/
def base128Onto (m : Nat) (low : List UInt8) : List UInt8 :=
  if m = 0 then low else base128Onto (m / 128) ((m % 128 + 128).toUInt8 :: low)
termination_by m
decreasing_by omega

def base128 (n : Nat) : List UInt8 := base128Onto (n / 128) [(n % 128).toUInt8]

def subidStep (state : List Nat × Nat) (b : UInt8) : List Nat × Nat :=
  if b < 128 then ((state.2 * 128 + b.toNat) :: state.1, 0) else (state.1, state.2 * 128 + (b.toNat - 128))

def subids (bytes : List UInt8) : List Nat := (bytes.foldl subidStep ([], 0)).1.reverse

/-- Two arcs or more, the first 0, 1 or 2, and the second below 40 under 0 and 1 (X.690
§8.19.4). -/
def oidValid : List Nat → Bool
  | a :: b :: _ => (a < 2 && b < 40) || a == 2
  | _ => false

def oidBytes : List Nat → List UInt8
  | a :: b :: rest => ((40 * a + b) :: rest).flatMap base128
  | _ => []

def oidArcs (content : List UInt8) : List Nat :=
  match subids content with
  | [] => []
  | first :: rest => (if first < 80 then [first / 40, first % 40] else [2, first - 80]) ++ rest

def oid (arcs : List Nat) : Der := .prim .oid (oidBytes arcs)

def maxOidBytes : Nat := 64

def oid? (t : Der) : Option (List Nat) :=
  (prim? .oid t).bind fun content =>
    if content.length ≤ maxOidBytes then
      if content ≠ [] ∧ oidBytes (oidArcs content) = content then some (oidArcs content) else none
    else none

open Civil

def twoDigits (n : Nat) : List UInt8 := [(48 + n / 10 % 10).toUInt8, (48 + n % 10).toUInt8]

def ofTwoDigits (a b : UInt8) : Nat := (a.toNat - 48) * 10 + (b.toNat - 48)

def clockBytes (t : DateTime) : List UInt8 :=
  twoDigits t.date.month ++ twoDigits t.date.day ++ twoDigits t.time.hour ++ twoDigits t.time.minute
    ++ twoDigits t.time.second ++ [0x5a]

def dateTime? (year : Int) (month day hour minute second : Nat) : Option DateTime :=
  if h : Valid year month day ∧ hour < 24 ∧ minute < 60 ∧ second < 60 then
    some ⟨⟨year, month, day, h.1⟩, ⟨⟨hour, h.2.1⟩, ⟨minute, h.2.2.1⟩, ⟨second, h.2.2.2⟩⟩⟩
  else none

def utcTimeBytes (t : DateTime) : List UInt8 := twoDigits (t.date.year % 100).toNat ++ clockBytes t

/-- `YYMMDDHHMMSSZ`, a year from 1950 to 2049 (RFC 5280 §4.1.2.5.1). -/
def utcTime (t : DateTime) : Der := .prim .utcTime (utcTimeBytes t)

def utcTime? (t : Der) : Option DateTime :=
  match prim? .utcTime t with
  | some [y1, y2, m1, m2, d1, d2, h1, h2, n1, n2, s1, s2, z] =>
    let yy := ofTwoDigits y1 y2
    (dateTime? (if yy < 50 then 2000 + yy else 1900 + yy) (ofTwoDigits m1 m2) (ofTwoDigits d1 d2)
      (ofTwoDigits h1 h2) (ofTwoDigits n1 n2) (ofTwoDigits s1 s2)).bind fun time =>
      if utcTimeBytes time = [y1, y2, m1, m2, d1, d2, h1, h2, n1, n2, s1, s2, z] then some time
      else none
  | _ => none

def generalizedTimeBytes (t : DateTime) : List UInt8 :=
  twoDigits (t.date.year / 100).toNat ++ twoDigits (t.date.year % 100).toNat ++ clockBytes t

/-- `YYYYMMDDHHMMSSZ`, a year from 0 to 9999 (RFC 5280 §4.1.2.5.2). -/
def generalizedTime (t : DateTime) : Der := .prim .generalizedTime (generalizedTimeBytes t)

def generalizedTime? (t : Der) : Option DateTime :=
  match prim? .generalizedTime t with
  | some [c1, c2, y1, y2, m1, m2, d1, d2, h1, h2, n1, n2, s1, s2, z] =>
    (dateTime? (ofTwoDigits c1 c2 * 100 + ofTwoDigits y1 y2 : Nat) (ofTwoDigits m1 m2)
      (ofTwoDigits d1 d2) (ofTwoDigits h1 h2) (ofTwoDigits n1 n2) (ofTwoDigits s1 s2)).bind fun time =>
      if generalizedTimeBytes time = [c1, c2, y1, y2, m1, m2, d1, d2, h1, h2, n1, n2, s1, s2, z]
      then some time else none
  | _ => none

end Der

end Lanes
