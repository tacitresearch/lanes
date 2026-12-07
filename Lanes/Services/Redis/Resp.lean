/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Encoding.Digits

/-!
# RESP, the protocol of Redis and Valkey

The values of RESP3 and RESP2 (`Value`), their bytes (`Value.encode`), and a reader of a buffer
that answers a whole value, that more bytes are needed, or that the bytes are not RESP
(`Value.read`). A command is an array of bulk strings (`Command.encode`).

The reader bounds a value's nesting, its aggregates' elements and its bulk strings (`Limits`),
not the bytes it waits for: a line with no CR LF, or a value within the limits that is still
large, is `more` for as long as bytes come, so whoever holds the buffer bounds it. A reader
told `more` reads the value again from its start, which is quadratic in the pieces a value comes
in.

`Lanes/Services/Redis/RespSound.lean` proves that the reader reads back what the encoder writes
of a value within the limits (`Value.read_encode`).
-/

@[expose] public section

namespace Lanes.Redis

inductive Value where
  | simple (s : String)
  | error (s : String)
  | int (n : Int)
  | bulk (b : ByteArray)
  | null
  | array (xs : List Value)
  | double (text : String)
  | bool (b : Bool)
  | bigNumber (n : Int)
  /-- `format` is three bytes, such as `txt` or `mkd`. -/
  | verbatim (format : String) (text : ByteArray)
  | map (entries : List (Value × Value))
  | set (xs : List Value)
  | push (xs : List Value)
  deriving Inhabited, BEq

inductive Protocol where
  | resp2
  | resp3
  deriving DecidableEq, Repr

structure Limits where
  depth_max : Nat := 8
  elements_max : Nat := 1048576
  bulk_max_bytes : Nat := 536870912
  bigNumber_max_digits : Nat := 1024
  deriving Repr

/-! ## Bytes -/

def crlf : ByteArray := ⟨#[13, 10]⟩

def digitByte (d : Nat) : UInt8 := (48 + d).toUInt8

def natText (n : Nat) : List UInt8 := (Digits.digits 10 n).map digitByte

def intText (n : Int) : List UInt8 := if n < 0 then 45 :: natText n.natAbs else natText n.natAbs

def bytesOf (l : List UInt8) : ByteArray := ⟨l.toArray⟩

/-- A type byte, a line and CR LF. -/
def lineOf (t : UInt8) (l : List UInt8) : ByteArray := bytesOf (t :: l) ++ crlf

def headerOf (t : UInt8) (n : Nat) : ByteArray := lineOf t (natText n)

mutual
def Value.encode (p : Protocol) : Value → ByteArray
  | .simple s => lineOf 43 s.toByteArray.data.toList
  | .error s => lineOf 45 s.toByteArray.data.toList
  | .int n => lineOf 58 (intText n)
  | .bulk b => headerOf 36 b.size ++ b ++ crlf
  | .null => match p with
    | .resp2 => lineOf 36 [45, 49]
    | .resp3 => lineOf 95 []
  | .array xs => Value.encodeAll p (headerOf 42 xs.length) xs
  | .double t => match p with
    | .resp2 => headerOf 36 t.utf8ByteSize ++ t.toByteArray ++ crlf
    | .resp3 => lineOf 44 t.toByteArray.data.toList
  | .bool b => match p with
    | .resp2 => lineOf 58 [if b then 49 else 48]
    | .resp3 => lineOf 35 [if b then 116 else 102]
  | .bigNumber n => match p with
    | .resp2 => headerOf 36 (intText n).length ++ bytesOf (intText n) ++ crlf
    | .resp3 => lineOf 40 (intText n)
  | .verbatim f t => match p with
    | .resp2 => headerOf 36 t.size ++ t ++ crlf
    | .resp3 => headerOf 61 (t.size + 4) ++ f.toByteArray ++ bytesOf [58] ++ t ++ crlf
  | .map es => match p with
    | .resp2 => Value.encodeEntries p (headerOf 42 (2 * es.length)) es
    | .resp3 => Value.encodeEntries p (headerOf 37 es.length) es
  | .set xs => Value.encodeAll p (headerOf (match p with | .resp2 => 42 | .resp3 => 126) xs.length) xs
  | .push xs => Value.encodeAll p (headerOf (match p with | .resp2 => 42 | .resp3 => 62) xs.length) xs

def Value.encodeAll (p : Protocol) (acc : ByteArray) : List Value → ByteArray
  | [] => acc
  | x :: xs => Value.encodeAll p (acc ++ Value.encode p x) xs

def Value.encodeEntries (p : Protocol) (acc : ByteArray) : List (Value × Value) → ByteArray
  | [] => acc
  | (k, v) :: es => Value.encodeEntries p (acc ++ Value.encode p k ++ Value.encode p v) es
end

def Value.flattenEach : List (Value × Value) → List Value
  | [] => []
  | (k, v) :: es => k :: v :: Value.flattenEach es

/-- A command and its arguments, as a client sends them. -/
abbrev Command := List ByteArray

def Command.encode (c : Command) : ByteArray := (Value.array (c.map .bulk)).encode .resp3

/-! ## Reading -/

inductive Read (α : Type) where
  | done (a : α) (next : Nat)
  | more
  | refuse (why : String)
  deriving Repr

def digitValue? (b : UInt8) : Option Nat := if 48 ≤ b ∧ b ≤ 57 then some (b.toNat - 48) else none

/-- Decimal digits with no zero in front, as `natText` writes them, capped at `maxDigits` digits
before `Digits.join 10` bignum conversion. -/
def readNat? (l : List UInt8) (maxDigits : Nat := 1024) : Option Nat :=
  match l with
  | [] => none
  | d :: rest =>
    if maxDigits < l.length || (d = 48 ∧ rest ≠ []) then none
    else (l.mapM digitValue?).map (Digits.join 10)

/-- An integer as `intText` writes it, and as hiredis's `string2ll` reads one: no `+`, no `-0`,
capped at `maxDigits` magnitude digits. -/
def readInt? (l : List UInt8) (maxDigits : Nat := 1024) : Option Int :=
  match l with
  | 45 :: rest =>
    match readNat? rest maxDigits with
    | some (n + 1) => some (-((n + 1 : Nat) : Int))
    | _ => none
  | _ => (readNat? l maxDigits).map Int.ofNat

def Int64Range (n : Int) : Prop := -9223372036854775808 ≤ n ∧ n < 9223372036854775808

instance (n : Int) : Decidable (Int64Range n) := inferInstanceAs (Decidable (_ ∧ _))

private def isDigit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57

private def dropSign : List UInt8 → List UInt8
  | b :: rest => if b = 43 ∨ b = 45 then rest else b :: rest
  | [] => []

/-- One digit or more, and then nothing. -/
private def allDigits (l : List UInt8) : Bool := l ≠ [] && l.all isDigit

private def isExponent : List UInt8 → Bool
  | [] => true
  | e :: rest => (e = 101 || e = 69) && allDigits (dropSign rest)

private def isFraction : List UInt8 → Bool
  | 46 :: rest => (rest.takeWhile isDigit) ≠ [] && isExponent (rest.dropWhile isDigit)
  | l => isExponent l

/-- RESP3's double: `inf`, `-inf`, `nan`, or a sign, digits, a fraction and an exponent. -/
@[no_expose] def isDouble (l : List UInt8) : Bool :=
  l == [105, 110, 102] || l == [45, 105, 110, 102] || l == [110, 97, 110] ||
    (let l := dropSign l
     (l.takeWhile isDigit) ≠ [] && isFraction (l.dropWhile isDigit))

/-- The first CR LF at `p` or after it. -/
def findCrlf (b : ByteArray) (p : Nat) : Option Nat :=
  if h : p + 1 < b.size then
    if b[p] = 13 ∧ b[p + 1] = 10 then some p else findCrlf b (p + 1)
  else none
termination_by b.size - p

def line (b : ByteArray) (p : Nat) : Option (List UInt8 × Nat) :=
  (findCrlf b p).map fun q => ((b.extract p q).data.toList, q + 2)

def lineText? (l : List UInt8) : Option String :=
  if 13 ∈ l ∨ 10 ∈ l then none else String.fromUTF8? (bytesOf l)

/-- What a line after a type byte that is not a bulk or an aggregate means. -/
def lineValue (t : UInt8) (l : List UInt8) (maxBigDigits : Nat := 1024) : Except String Value :=
  if t = 43 then
    match lineText? l with
    | some s => .ok (.simple s)
    | none => .error "bad simple string"
  else if t = 45 then
    match lineText? l with
    | some s => .ok (.error s)
    | none => .error "bad error"
  else if t = 58 then
    match readInt? l 19 with
    | some n => if Int64Range n then .ok (.int n) else .error "integer out of range"
    | none => .error "bad integer"
  else if t = 95 then
    if l = [] then .ok .null else .error "bad null"
  else if t = 44 then
    if isDouble l then
      match String.fromUTF8? (bytesOf l) with
      | some s => .ok (.double s)
      | none => .error "bad double"
    else .error "bad double"
  else if t = 35 then
    -- hiredis also reads `T` and `F`.
    if l = [116] ∨ l = [84] then .ok (.bool true)
    else if l = [102] ∨ l = [70] then .ok (.bool false)
    else .error "bad boolean"
  else
    match readInt? l maxBigDigits with
    | some n => .ok (.bigNumber n)
    | none => .error "bad big number"

def isLineType (t : UInt8) : Bool :=
  t = 43 || t = 45 || t = 58 || t = 95 || t = 44 || t = 35 || t = 40

def isAggregateType (t : UInt8) : Bool := t = 42 || t = 37 || t = 126 || t = 62

def pairUp : List Value → List (Value × Value) → Option (List (Value × Value))
  | [], acc => some acc.reverse
  | k :: v :: rest, acc => pairUp rest ((k, v) :: acc)
  | [_], _ => none

def aggregate (t : UInt8) (xs : List Value) : Except String Value :=
  if t = 42 then .ok (.array xs)
  else if t = 37 then
    match pairUp xs [] with
    | some es => .ok (.map es)
    | none => .error "a map of an odd count"
  else if t = 126 then .ok (.set xs)
  else .ok (.push xs)

/-- The count of a bulk or an aggregate: `-1` for a null, which hiredis also reads after `%`,
`~`, `>` and `=`. -/
def readCount (l : List UInt8) (maxDigits : Nat := 19) : Except String (Option Nat) :=
  match readInt? l maxDigits with
  | some (.negSucc 0) => .ok none
  | some (.ofNat n) => .ok (some n)
  | _ => .error "bad length"

def bulkValue (t : UInt8) (data : ByteArray) : Except String Value :=
  if t = 36 then .ok (.bulk data)
  else if 4 ≤ data.size ∧ data[3]? = some 58 then
    match String.fromUTF8? (data.extract 0 3) with
    | some f => .ok (.verbatim f (data.extract 4 data.size))
    | none => .error "bad verbatim format"
  else .error "bad verbatim string"

mutual
def Value.readAt (lim : Limits) (b : ByteArray) (depth p : Nat) : Read Value :=
  match b[p]? with
  | none => .more
  | some t =>
    if isLineType t then
      match line b (p + 1) with
      | none => .more
      | some (l, q) =>
        match lineValue t l lim.bigNumber_max_digits with
        | .ok v => .done v q
        | .error e => .refuse e
    else if t = 36 ∨ t = 61 then
      match line b (p + 1) with
      | none => .more
      | some (l, q) =>
        match readCount l (Digits.digits 10 lim.bulk_max_bytes).length with
        | .error e => .refuse e
        | .ok none => .done .null q
        | .ok (some n) =>
          if lim.bulk_max_bytes < n then .refuse "bulk string too long"
          -- hiredis and Redis skip the two bytes after a bulk string's data without reading them.
          else if q + n + 2 ≤ b.size then
            match bulkValue t (b.extract q (q + n)) with
            | .ok v => .done v (q + n + 2)
            | .error e => .refuse e
          else .more
    else if isAggregateType t then
      match line b (p + 1) with
      | none => .more
      | some (l, q) =>
        match readCount l (Digits.digits 10 lim.elements_max).length with
        | .error e => .refuse e
        | .ok none => .done .null q
        | .ok (some n) =>
          if lim.elements_max < n then .refuse "too many elements"
          else
            match depth with
            | 0 => .refuse "nested too deeply"
            | d + 1 =>
              match Value.readMany lim b d (if t = 37 then 2 * n else n) q [] with
              | .done xs r =>
                match aggregate t xs with
                | .ok v => .done v r
                | .error e => .refuse e
              | .more => .more
              | .refuse e => .refuse e
    else .refuse "unknown type byte"
termination_by (depth, 0)

def Value.readMany (lim : Limits) (b : ByteArray) (depth : Nat) :
    Nat → Nat → List Value → Read (List Value)
  | 0, p, acc => .done acc.reverse p
  | n + 1, p, acc =>
    match Value.readAt lim b depth p with
    | .done v q => Value.readMany lim b depth n q (v :: acc)
    | .more => .more
    | .refuse e => .refuse e
termination_by n => (depth, n + 1)
end

def Value.read (lim : Limits) (b : ByteArray) (p : Nat) : Read Value :=
  Value.readAt lim b lim.depth_max p

end Lanes.Redis
