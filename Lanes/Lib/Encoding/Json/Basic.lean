/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Ported from Lean 4 core (`Lean.Data.Json.Basic`), Copyright (c) 2019 Gabriel Ebner, Microsoft
Corporation and Lean FRO, Apache 2.0.
Authors: Gabriel Ebner, Marc Huisinga
-/
module

/-!
# JSON values

`Json` is the type of JSON documents (RFC 8259), and `JsonNumber` the exact decimal numbers they
hold. It is defined here, not taken from `Lean.Data.Json`, because runtime modules import only
`Std`: any `import Lean` takes a compiled binary from about 5 MB to about 137 MB.

Values are kept canonical, so that `=` is the equality of JSON documents, and it is decidable:

- a `JsonNumber` carries a proof that it has no trailing zero after the decimal point, so `1.50`
  and `1.5` are the same value;
- the fields of an object built by `Json.mkObj` or by the parser are sorted by key and have
  distinct keys, so two objects with the same fields are equal whatever order they were given in.

Objects are sorted arrays, not the `Std.TreeMap.Raw` of the original: two trees with the same
entries can differ in shape, so a tree map gives neither `DecidableEq` nor a hash that agrees with
equality without a proof about its internals.
-/

@[expose] public section

namespace Lanes

/--
A decimal number `mantissa * 10 ^ -exponent` in lowest terms. Integers have exponent 0, so they
are stored in full; a fraction has no trailing zero.
-/
structure JsonNumber where
  mantissa : Int
  exponent : Nat
  /-- The last digit after the decimal point is not zero, so each number has one representation. -/
  normal : exponent = 0 ∨ mantissa % 10 ≠ 0
  deriving DecidableEq

namespace JsonNumber

def ofDecimal : (mantissa : Int) → (exponent : Nat) → JsonNumber
  | m, 0 => ⟨m, 0, .inl rfl⟩
  | m, e + 1 => if h : m % 10 = 0 then ofDecimal (m / 10) e else ⟨m, e + 1, .inr h⟩

protected def fromInt (n : Int) : JsonNumber := ⟨n, 0, .inl rfl⟩

protected def fromNat (n : Nat) : JsonNumber := .fromInt n

/-- The number `mantissa * 10 ^ exponent`, for an exponent of either sign. -/
def ofScientific (mantissa : Int) (exponent : Int) : JsonNumber :=
  if exponent < 0 then ofDecimal mantissa exponent.natAbs
  else .fromInt (mantissa * 10 ^ exponent.toNat)

instance : Coe Nat JsonNumber := ⟨JsonNumber.fromNat⟩
instance : Coe Int JsonNumber := ⟨JsonNumber.fromInt⟩
instance {n : Nat} : OfNat JsonNumber n := ⟨JsonNumber.fromNat n⟩
instance : Inhabited JsonNumber := ⟨0⟩

instance : OfScientific JsonNumber where
  ofScientific mantissa exponentSign decimalExponent :=
    ofScientific mantissa (if exponentSign then -(decimalExponent : Int) else decimalExponent)

instance : Neg JsonNumber where
  neg n := ⟨-n.mantissa, n.exponent, n.normal.imp id (by omega)⟩

instance : Hashable JsonNumber where
  hash n := mixHash (hash n.mantissa) (hash n.exponent)

def toInt? (n : JsonNumber) : Option Int :=
  if n.exponent = 0 then some n.mantissa else none

def toNat? (n : JsonNumber) : Option Nat :=
  if n.exponent = 0 ∧ 0 ≤ n.mantissa then some n.mantissa.toNat else none

/--
The most zeros `toString` writes between the decimal point and the first significant digit. A
smaller number is written in scientific notation, so the length of the text stays proportional to
the number of significant digits.
-/
def maxLeadingZeros : Nat := 9

protected def toString (n : JsonNumber) : String :=
  if n.exponent = 0 then toString n.mantissa
  else
    let sign := if n.mantissa < 0 then "-" else ""
    let digits := Nat.toDigits 10 n.mantissa.natAbs
    if n.exponent < digits.length then
      let whole := digits.length - n.exponent
      sign ++ String.ofList (digits.take whole ++ '.' :: digits.drop whole)
    else if n.exponent - digits.length ≤ maxLeadingZeros then
      let zeros := List.replicate (n.exponent - digits.length) '0'
      sign ++ String.ofList ('0' :: '.' :: zeros ++ digits)
    else
      let fraction := if digits.length = 1 then [] else '.' :: digits.drop 1
      let power : Int := (digits.length : Int) - 1 - n.exponent
      sign ++ String.ofList (digits.take 1 ++ fraction) ++ "e" ++ toString power

instance : ToString JsonNumber := ⟨JsonNumber.toString⟩

instance : Repr JsonNumber where
  reprPrec n prec := Repr.addAppParen ("Lanes.JsonNumber.ofDecimal " ++
    reprArg n.mantissa ++ " " ++ reprArg n.exponent) prec

@[simp] theorem toInt?_fromInt (n : Int) : (JsonNumber.fromInt n).toInt? = some n := rfl

@[simp] theorem toNat?_fromNat (n : Nat) : (JsonNumber.fromNat n).toNat? = some n := by
  simp [toNat?, JsonNumber.fromNat, JsonNumber.fromInt]

end JsonNumber

/--
The fields of an object are kept sorted by key, with no key twice: `Json.mkObj` and the parser
build them that way, and equality of objects relies on it. A hand-built `Json.obj` whose fields
are in another order still prints and is still looked up correctly, but is not equal to the
sorted object with the same fields.
-/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : JsonNumber)
  | str (s : String)
  | arr (elems : Array Json)
  | obj (fields : Array (String × Json))
  deriving Inhabited

namespace Json

/-!
### Equality, hashing and display

The deriving handlers do not cover a type that is nested through `Array` (`DecidableEq`) or
generate opaque `partial` definitions for it (`BEq`, `Hashable`, `Repr`), so the instances are
written out as total functions.
-/

mutual

private protected def beq : Json → Json → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => a == b
  | .str a, .str b => a == b
  | .arr a, .arr b => Json.beqList a.toList b.toList
  | .obj a, .obj b => Json.beqFieldList a.toList b.toList
  | _, _ => false
termination_by structural a => a

private protected def beqList : List Json → List Json → Bool
  | [], [] => true
  | a :: as, b :: bs => if Json.beq a b then Json.beqList as bs else false
  | _, _ => false
termination_by structural a => a

private protected def beqFieldList : List (String × Json) → List (String × Json) → Bool
  | [], [] => true
  | (ka, va) :: as, (kb, vb) :: bs =>
    if ka == kb && Json.beq va vb then Json.beqFieldList as bs else false
  | _, _ => false
termination_by structural a => a

end

mutual

private theorem beq_iff : ∀ (a b : Json), Json.beq a b = true ↔ a = b
  | .null, .null => by simp [Json.beq]
  | .bool a, .bool b => by simp [Json.beq]
  | .num a, .num b => by simp [Json.beq]
  | .str a, .str b => by simp [Json.beq]
  | .arr ⟨a⟩, .arr ⟨b⟩ => by
    simp only [Json.beq, Json.arr.injEq, Array.mk.injEq]
    exact beqList_iff a b
  | .obj ⟨a⟩, .obj ⟨b⟩ => by
    simp only [Json.beq, Json.obj.injEq, Array.mk.injEq]
    exact beqFieldList_iff a b
  | .null, .bool _ | .null, .num _ | .null, .str _ | .null, .arr _ | .null, .obj _
  | .bool _, .null | .bool _, .num _ | .bool _, .str _ | .bool _, .arr _ | .bool _, .obj _
  | .num _, .null | .num _, .bool _ | .num _, .str _ | .num _, .arr _ | .num _, .obj _
  | .str _, .null | .str _, .bool _ | .str _, .num _ | .str _, .arr _ | .str _, .obj _
  | .arr _, .null | .arr _, .bool _ | .arr _, .num _ | .arr _, .str _ | .arr _, .obj _
  | .obj _, .null | .obj _, .bool _ | .obj _, .num _ | .obj _, .str _ | .obj _, .arr _ =>
    by simp [Json.beq]
termination_by structural a => a

private theorem beqList_iff : ∀ (a b : List Json), Json.beqList a b = true ↔ a = b
  | [], [] => by simp [Json.beqList]
  | a :: as, b :: bs => by
    simp only [Json.beqList, List.cons.injEq]
    cases h : Json.beq a b with
    | true =>
      simp only [↓reduceIte, (beq_iff a b).mp h, true_and]
      exact beqList_iff as bs
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, false_iff, not_and]
      intro ha
      exact absurd ((beq_iff a b).mpr ha) (by simp [h])
  | [], _ :: _ | _ :: _, [] => by simp [Json.beqList]
termination_by structural a => a

private theorem beqFieldList_iff :
    ∀ (a b : List (String × Json)), Json.beqFieldList a b = true ↔ a = b
  | [], [] => by simp [Json.beqFieldList]
  | (ka, va) :: as, (kb, vb) :: bs => by
    simp only [Json.beqFieldList, List.cons.injEq, Prod.mk.injEq]
    cases h : (ka == kb && Json.beq va vb) with
    | true =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp only [↓reduceIte, h.1, (beq_iff va vb).mp h.2, and_self, true_and]
      exact beqFieldList_iff as bs
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, false_iff, not_and]
      rintro ⟨rfl, rfl⟩
      have hv := (beq_iff va va).mpr rfl
      simp [hv] at h
  | [], _ :: _ | _ :: _, [] => by simp [Json.beqFieldList]
termination_by structural a => a

end

@[no_expose] protected def decEq (a b : Json) : Decidable (a = b) :=
  if h : Json.beq a b then isTrue ((beq_iff a b).mp h)
  else isFalse fun e => h ((beq_iff a b).mpr e)

private protected def decEqList (a b : List Json) : Decidable (a = b) :=
  if h : Json.beqList a b then isTrue ((beqList_iff a b).mp h)
  else isFalse fun e => h ((beqList_iff a b).mpr e)

@[no_expose] protected def decEqArray (a b : Array Json) : Decidable (a = b) :=
  match a, b with
  | ⟨a⟩, ⟨b⟩ =>
    match Json.decEqList a b with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse fun e => h (Array.mk.inj e)

private protected def decEqFieldList (a b : List (String × Json)) : Decidable (a = b) :=
  if h : Json.beqFieldList a b then isTrue ((beqFieldList_iff a b).mp h)
  else isFalse fun e => h ((beqFieldList_iff a b).mpr e)

@[no_expose] protected def decEqFields (a b : Array (String × Json)) : Decidable (a = b) :=
  match a, b with
  | ⟨a⟩, ⟨b⟩ =>
    match Json.decEqFieldList a b with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse fun e => h (Array.mk.inj e)

protected def decEqField (a b : String × Json) : Decidable (a = b) :=
  match a, b with
  | (ka, va), (kb, vb) =>
    if hk : ka = kb then
      match Json.decEq va vb with
      | isTrue h => isTrue (hk ▸ h ▸ rfl)
      | isFalse h => isFalse fun e => h (Prod.mk.inj e).2
    else isFalse fun e => hk (Prod.mk.inj e).1

instance : DecidableEq Json := Json.decEq

theorem sizeOf_field_lt {fields : Array (String × Json)} {field : String × Json}
    (h : field ∈ fields) : sizeOf field.2 < sizeOf fields := by
  have := Array.sizeOf_lt_of_mem h
  obtain ⟨key, value⟩ := field
  simp only [Prod.mk.sizeOf_spec] at this
  show sizeOf value < _
  omega

protected def hash : Json → UInt64
  | .null => 11
  | .bool b => mixHash 13 (hash b)
  | .num n => mixHash 17 (hash n)
  | .str s => mixHash 19 (hash s)
  | .arr elems => mixHash 23 (elems.foldl (fun r elem => mixHash r elem.hash) 7)
  | .obj fields =>
    mixHash 29 (fields.foldl (fun r field => mixHash r (mixHash (hash field.1) field.2.hash)) 7)
decreasing_by
  · decreasing_tactic
  · have := sizeOf_field_lt ‹_›
    simp only [obj.sizeOf_spec]
    omega

instance : Hashable Json := ⟨Json.hash⟩

protected def reprPrec : Json → Nat → Std.Format
  | .null, _ => "Lanes.Json.null"
  | .bool b, prec => Repr.addAppParen ("Lanes.Json.bool " ++ reprArg b) prec
  | .num n, prec => Repr.addAppParen ("Lanes.Json.num " ++ reprArg n) prec
  | .str s, prec => Repr.addAppParen ("Lanes.Json.str " ++ reprArg s) prec
  | .arr elems, prec =>
    let items := elems.toList.map fun elem => elem.reprPrec 0
    Repr.addAppParen
      ("Lanes.Json.arr " ++ Std.Format.bracket "#[" (Std.Format.joinSep items ("," ++ .line)) "]")
      prec
  | .obj fields, prec =>
    let items := fields.toList.map fun field =>
      Std.Format.paren (repr field.1 ++ "," ++ .line ++ field.2.reprPrec 0)
    Repr.addAppParen
      ("Lanes.Json.obj " ++ Std.Format.bracket "#[" (Std.Format.joinSep items ("," ++ .line)) "]")
      prec
termination_by j => j
decreasing_by
  · have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp ‹_›)
    simp only [arr.sizeOf_spec]
    omega
  · have := sizeOf_field_lt (Array.mem_toList_iff.mp ‹_›)
    simp only [obj.sizeOf_spec]
    omega

instance : Repr Json := ⟨Json.reprPrec⟩

/-! ### Building values -/

instance : Coe Nat Json := ⟨fun n => .num n⟩
instance : Coe Int Json := ⟨fun n => .num n⟩
instance : Coe String Json := ⟨.str⟩
instance : Coe Bool Json := ⟨.bool⟩
instance {n : Nat} : OfNat Json n := ⟨.num (.fromNat n)⟩

/-- Fields with the same key keep their relative order. -/
def sortFields (fields : List (String × Json)) : List (String × Json) :=
  fields.mergeSort fun a b => a.1 ≤ b.1

def dedupFieldsGo (acc : List (String × Json)) : List (String × Json) → List (String × Json)
  | a :: b :: rest =>
    if a.1 = b.1 then dedupFieldsGo acc (b :: rest) else dedupFieldsGo (a :: acc) (b :: rest)
  | [a] => (a :: acc).reverse
  | [] => acc.reverse

def dedupFields (fields : List (String × Json)) : List (String × Json) :=
  dedupFieldsGo [] fields

theorem dedupFieldsGo_acc (acc l : List (String × Json)) :
    dedupFieldsGo acc l = acc.reverse ++ dedupFieldsGo [] l := by
  induction l generalizing acc with
  | nil => simp [dedupFieldsGo]
  | cons a rest ih =>
    cases rest with
    | nil => simp [dedupFieldsGo]
    | cons b tail =>
      simp only [dedupFieldsGo]
      split
      · exact ih acc
      · rw [ih (a :: acc), ih [a]]
        simp [List.append_assoc]

@[simp] theorem dedupFieldsGo_nil (acc : List (String × Json)) : dedupFieldsGo acc [] = acc.reverse := rfl

@[simp] theorem dedupFieldsGo_singleton (acc : List (String × Json)) (a : String × Json) :
    dedupFieldsGo acc [a] = (a :: acc).reverse := rfl

@[simp] theorem dedupFields_nil : dedupFields [] = [] := rfl

@[simp] theorem dedupFields_singleton (a : String × Json) : dedupFields [a] = [a] := rfl

theorem dedupFields_cons_cons (a b : String × Json) (rest : List (String × Json)) :
    dedupFields (a :: b :: rest) =
      if a.1 = b.1 then dedupFields (b :: rest) else a :: dedupFields (b :: rest) := by
  simp only [dedupFields, dedupFieldsGo]
  split
  · rfl
  · rw [dedupFieldsGo_acc]; simp

private def duplicateKey? : List (String × Json) → Option String
  | a :: b :: rest => if a.1 = b.1 then some a.1 else duplicateKey? (b :: rest)
  | _ => none

/-- If a key is given twice, its last value wins. -/
def mkObj (fields : List (String × Json)) : Json :=
  .obj (dedupFields (sortFields fields)).toArray

@[no_expose] def mkObj? (fields : List (String × Json)) : Except String Json :=
  let sorted := sortFields fields
  match duplicateKey? sorted with
  | some key => .error s!"duplicate object key {key.quote}"
  | none => .ok (.obj sorted.toArray)

/-! ### Reading values -/

def isNull : Json → Bool
  | .null => true
  | _ => false

def getObj? : Json → Except String (Array (String × Json))
  | .obj fields => .ok fields
  | _ => .error "object expected"

def getArr? : Json → Except String (Array Json)
  | .arr elems => .ok elems
  | _ => .error "array expected"

def getStr? : Json → Except String String
  | .str s => .ok s
  | _ => .error "string expected"

def getNum? : Json → Except String JsonNumber
  | .num n => .ok n
  | _ => .error "number expected"

def getNat? : Json → Except String Nat
  | .num n =>
    match n.toNat? with
    | some n => .ok n
    | none => .error "natural number expected"
  | _ => .error "natural number expected"

def getInt? : Json → Except String Int
  | .num n =>
    match n.toInt? with
    | some n => .ok n
    | none => .error "integer expected"
  | _ => .error "integer expected"

def getBool? : Json → Except String Bool
  | .bool b => .ok b
  | _ => .error "Boolean expected"

def getObjVal? : Json → String → Except String Json
  | .obj fields, key =>
    match fields.find? (·.1 == key) with
    | some field => .ok field.2
    | none => .error s!"property not found: {key}"
  | _, _ => .error "object expected"

def getArrVal? : Json → Nat → Except String Json
  | .arr elems, i =>
    match elems[i]? with
    | some elem => .ok elem
    | none => .error s!"index out of bounds: {i}"
  | _, _ => .error "array expected"

def getObjValD (j : Json) (key : String) : Json :=
  match j.getObjVal? key with
  | .ok value => value
  | .error _ => .null

/-- The value of the first field with the key. -/
theorem getObjVal?_eq_ok {j : Json} {key : String} {v : Json} :
    j.getObjVal? key = .ok v ↔
      ∃ fields, j = .obj fields ∧ (fields.find? (·.1 == key)).map (·.2) = some v := by
  cases j with
  | obj fields =>
    simp only [getObjVal?, obj.injEq, exists_eq_left']
    split
    · rename_i f hf
      simp [hf]
    · rename_i hf
      simp [hf]
  | _ => simp [getObjVal?]

theorem find?_dedupFields {key : String} : ∀ {l : List (String × Json)},
    l.Pairwise (fun a b => a.1 ≤ b.1) →
    (dedupFields l).find? (·.1 == key) = (l.filter (·.1 == key)).getLast?
  | [], _ => rfl
  | [a], _ => by
    by_cases hk : a.1 = key <;> simp [dedupFields, hk]
  | a :: b :: rest, h => by
    have ih := find?_dedupFields (key := key) (l := b :: rest) (List.pairwise_cons.mp h).2
    by_cases hab : a.1 = b.1
    · simp only [dedupFields_cons_cons, hab, ↓reduceIte]
      rw [ih]
      by_cases hk : b.1 = key <;> simp [hab, hk]
    · simp only [dedupFields_cons_cons, hab, ↓reduceIte, List.find?_cons]
      by_cases hk : a.1 = key
      · have hnone : (b :: rest).filter (·.1 == key) = [] := by
          rw [List.filter_eq_nil_iff]
          intro c hc hck
          simp only [beq_iff_eq] at hck
          have hab' : a.1 ≤ b.1 := (List.pairwise_cons.mp h).1 b (by simp)
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hab (hk.trans hck.symm)
          · have hbc : b.1 ≤ c.1 := (List.pairwise_cons.mp (List.pairwise_cons.mp h).2).1 c hc
            exact hab (Std.le_antisymm hab' (by rw [hk, ← hck]; exact hbc))
        have : (a :: b :: rest).filter (·.1 == key) = [a] := by
          rw [List.filter_cons, hnone]; simp [hk]
        simp [hk, this]
      · have hk' : (a.1 == key) = false := by simpa using hk
        simp [hk', ih, List.filter_cons]

theorem filter_sortFields (key : String) (l : List (String × Json)) :
    (sortFields l).filter (·.1 == key) = l.filter (·.1 == key) := by
  have trans : ∀ a b c : String × Json, decide (a.1 ≤ b.1) → decide (b.1 ≤ c.1) →
      decide (a.1 ≤ c.1) := by
    intro a b c h1 h2
    simp only [decide_eq_true_eq] at *
    exact Std.le_trans h1 h2
  have total : ∀ a b : String × Json, (decide (a.1 ≤ b.1) || decide (b.1 ≤ a.1)) := by
    intro a b
    rcases Std.le_total (a := a.1) (b := b.1) with h | h <;> simp [h]
  have hpw : (l.filter (·.1 == key)).Pairwise (fun a b => decide (a.1 ≤ b.1)) := by
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_of_forall (R := fun _ _ => True) (by simp))
    intro a b ha hb _
    simp only [List.mem_filter, beq_iff_eq] at ha hb
    rw [ha.2, hb.2]
    simp
  have hsub := (List.sublist_mergeSort trans total hpw List.filter_sublist).filter
    (fun a : String × Json => a.1 == key)
  rw [List.filter_filter] at hsub
  simp only [Bool.and_self] at hsub
  have hlen : ((sortFields l).filter (·.1 == key)).length = (l.filter (·.1 == key)).length :=
    ((List.mergeSort_perm l _).filter _).length_eq
  exact (hsub.eq_of_length hlen.symm).symm

/-- `mkObj` keeps, of the fields with one key, the last. -/
theorem getObjVal?_mkObj {fields : List (String × Json)} {key : String} {v : Json} :
    (mkObj fields).getObjVal? key = .ok v ↔
      ((fields.filter (·.1 == key)).getLast?).map (·.2) = some v := by
  have hpw : (sortFields fields).Pairwise (fun a b => a.1 ≤ b.1) := by
    have := List.pairwise_mergeSort (le := fun a b : String × Json => decide (a.1 ≤ b.1))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact Std.le_trans h1 h2)
      (fun a b => by rcases Std.le_total (a := a.1) (b := b.1) with h | h <;> simp [h]) fields
    exact this.imp (by simp)
  rw [mkObj, getObjVal?_eq_ok]
  simp only [obj.injEq, exists_eq_left', List.find?_toArray, find?_dedupFields hpw,
    filter_sortFields]

end Json

end Lanes
