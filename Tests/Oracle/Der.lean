/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Oracle.Basic
import Lanes.Lib.Encoding.Der

/-! `Lanes.Der` against X.690's examples and against Go's `encoding/asn1`. -/

namespace Tests.Oracle.Der

open Lanes Lanes.Der Lanes.Civil

def hex (bytes : List UInt8) : String := Bytes.hex ⟨bytes.toArray⟩

def unhex (s : String) : List UInt8 := ((Bytes.unhex? s).map (·.data.toList)).getD []

mutual
def treeJson : Der → Json
  | .prim tag content => Json.mkObj [("class", Json.num tag.cls.bits), ("tag", Json.num tag.number.val),
      ("content", (hex content : Json))]
  | .cons tag children => Json.mkObj [("class", Json.num tag.cls.bits), ("tag", Json.num tag.number.val),
      ("children", .arr (treesJson children).toArray)]
def treesJson : List Der → List Json
  | [] => []
  | t :: ts => treeJson t :: treesJson ts
end

def nested : Nat → Der
  | 0 => null
  | n + 1 => sequence [nested n]

def dateTime (year : Int) (month day hour minute second : Nat) : Option DateTime :=
  dateTime? year month day hour minute second

def ascii (s : String) : List UInt8 := s.toUTF8.data.toList

def mostInteger (bytes : Nat) : Int := 2 ^ (8 * bytes - 1) - 1

def manyArcs (bytes : Nat) : List Nat := [1, 2] ++ List.replicate (bytes - 1) 1

def oneArc (bytes : Nat) : List Nat := [2, 2 ^ (7 * bytes) - 81]

def nulls (count : Nat) : ByteArray :=
  ⟨#[0x30, 0x83, (count / 32768).toUInt8, (count / 128 % 256).toUInt8, (count * 2 % 256).toUInt8]
    ++ (Array.range (2 * count)).map fun i => if i % 2 = 0 then 0x05 else 0x00⟩

-- A constant is computed on the stack of the module's initialisation, which is the smallest.
def nullsReadAtInitialisation : Option Nat := ((read? (nulls 500000)).bind sequence?).map List.length

def tests : List (String × Bool) :=
  [ ("der: X.690's examples of a boolean, integers, a bit string and an object identifier",
      write (bool true) == [0x01, 0x01, 0xff] && write (int 0) == [0x02, 0x01, 0x00]
        && write (int 127) == [0x02, 0x01, 0x7f] && write (int 128) == [0x02, 0x02, 0x00, 0x80]
        && write (int 256) == [0x02, 0x02, 0x01, 0x00] && write (int (-128)) == [0x02, 0x01, 0x80]
        && write (int (-129)) == [0x02, 0x02, 0xff, 0x7f]
        && write (bits { bytes := unhex "0a3b5f291cd0", unused := 4 }) == unhex "0307040a3b5f291cd0"
        && write (oid [2, 100, 3]) == unhex "0603813403" && write null == [0x05, 0x00]),
    ("der: a length of 127 takes one byte, of 128 two, of 256 three, and each reads back",
      [(127, [0x7f]), (128, [0x81, 0x80]), (255, [0x81, 0xff]), (256, [0x82, 0x01, 0x00]),
        (65536, [0x83, 0x01, 0x00, 0x00])].all fun (n, bytes) =>
        lengthBytes n == bytes
          && readList? (write (octets (List.replicate n 7))) == some (octets (List.replicate n 7))),
    ("der: refused: a length in more bytes than it takes, an indefinite one, a reserved one",
      [[0x04, 0x81, 0x01, 0x00], [0x04, 0x82, 0x00, 0x80] ++ List.replicate 128 0,
        [0x30, 0x80, 0x05, 0x00, 0x00, 0x00], [0x04, 0xff, 0x00], [0x04, 0x85, 0, 0, 0, 0, 1, 0]].all
        fun bytes => readList? bytes == none),
    ("der: refused: nothing, bytes after the element, an element cut short, a high tag number",
      [[], [0x05, 0x00, 0x00], [0x05], [0x04, 0x02, 0x00], [0x30, 0x03, 0x04, 0x02, 0x00],
        [0x1f, 0x1f, 0x00], [0x5f, 0x81, 0x00, 0x00]].all fun bytes => readList? bytes == none),
    ("der: 32 constructed elements inside one another are read, 33 are not, unless the limit is raised",
      readList? (write (nested 32)) == some (nested 32) && readList? (write (nested 33)) == none
        && readList? (write (nested 33)) { maxDepth := 33 } == some (nested 33)
        && readList? (write (nested 2)) { maxDepth := 1 } == none),
    ("der: an input past the limit of bytes is refused",
      readList? (write (octets [1, 2, 3])) { maxBytes := 5 } == some (octets [1, 2, 3])
        && readList? (write (octets [1, 2, 3])) { maxBytes := 4 } == none
        && (read? ⟨Array.replicate 1048577 0⟩).isNone),
    ("der: an integer in more bytes than it takes, or in none, is refused",
      [[0x00, 0x7f], [0xff, 0x80], [], [0x00, 0x00]].all (fun c => int? (.prim .integer c) == none)
        && int? (.prim .integer [0x00, 0x80]) == some 128 && int? (.prim .integer [0xff, 0x7f]) == some (-129)
        && int? (.prim .octetString [0x01]) == none && nat? (int (-1)) == none && nat? (int 7) == some 7),
    ("der: an INTEGER of the limit of bytes is read, and one of a byte more only under a higher limit",
      let limit := ({} : Limits).maxIntegerBytes
      let most := mostInteger limit
      (intBytes most).length == limit && (intBytes (most + 1)).length == limit + 1
        && int? (int most) == some most && int? (int (-most - 1)) == some (-most - 1)
        && int? (int (most + 1)) == none && int? (int (-most - 2)) == none && nat? (int (most + 1)) == none
        && int? (int (most + 1)) { maxIntegerBytes := limit + 1 } == some (most + 1)
        && int? (int 128) { maxIntegerBytes := 1 } == none && int? (int 127) { maxIntegerBytes := 1 } == some 127),
    ("der: an OBJECT IDENTIFIER of the limit of bytes is read, and one of a byte more only under a higher limit",
      let limit := ({} : Limits).maxOidBytes
      [manyArcs, oneArc].all fun arcs =>
        (oidBytes (arcs limit)).length == limit && (oidBytes (arcs (limit + 1))).length == limit + 1
          && oid? (oid (arcs limit)) == some (arcs limit) && oid? (oid (arcs (limit + 1))) == none
          && oid? (oid (arcs (limit + 1))) { maxOidBytes := limit + 1 } == some (arcs (limit + 1))),
    ("der: 500,000 elements beside one another are read on the stack of a module's initialisation",
      nullsReadAtInitialisation == some 500000),
    ("der: an object identifier with a leading 0x80, cut short or empty is refused",
      [[0x80, 0x01], [0x2a, 0x80, 0x01], [0x2a, 0x86], []].all (fun c => oid? (.prim .oid c) == none)
        && oid? (.prim .oid [0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0b])
          == some [1, 2, 840, 113549, 1, 1, 11]
        && oid? (.prim .oid [0x4f]) == some [1, 39] && oid? (.prim .oid [0x7f]) == some [2, 47] && oid? (.prim .oid [0x50]) == some [2, 0]
        && !oidValid [1, 40] && !oidValid [3, 1] && !oidValid [1] && oidValid [2, 999]),
    ("der: a bit string's unused bits are zero, at most seven, and none in no bytes",
      [[], [0x08, 0x00], [0x01], [0x01, 0x01], [0x04, 0x08]].all (fun c => bits? (.prim .bitString c) == none)
        && bits? (.prim .bitString [0x00]) == some { bytes := [] }
        && bits? (.prim .bitString [0x04, 0xf0]) == some { bytes := [0xf0], unused := 4 }),
    ("der: a boolean is 0x00 or 0xff", bool? (.prim .boolean [0x00]) == some false
        && bool? (.prim .boolean [0xff]) == some true && bool? (.prim .boolean [0x01]) == none
        && bool? (.prim .boolean []) == none && bool? (.prim .boolean [0, 0]) == none),
    ("der: UTCTime is of 1950 to 2049, with seconds and Z",
      utcTime? (.prim .utcTime (ascii "910506234540Z")) == dateTime 1991 5 6 23 45 40
        && utcTime? (.prim .utcTime (ascii "491231235959Z")) == dateTime 2049 12 31 23 59 59
        && utcTime? (.prim .utcTime (ascii "500101000000Z")) == dateTime 1950 1 1 0 0 0
        && ["9105062345Z", "910506234540+0100", "910506234540", "910230000000Z", "910506240000Z",
          "910506234560Z", "91050623454:Z", "910506234540z"].all
          fun s => utcTime? (.prim .utcTime (ascii s)) == none),
    ("der: GeneralizedTime is in whole seconds with Z, and 29 February only in a leap year",
      generalizedTime? (.prim .generalizedTime (ascii "20240229120000Z")) == dateTime 2024 2 29 12 0 0
        && generalizedTime? (.prim .generalizedTime (ascii "00000101000000Z")) == dateTime 0 1 1 0 0 0
        && ["20230229120000Z", "20240229120000.5Z", "20240229120000", "202402291200Z",
          "20240229120000+0000", "21000229000000Z"].all
          fun s => generalizedTime? (.prim .generalizedTime (ascii s)) == none),
    ("der: a time is written as it is read", (dateTime 2026 11 29 8 5 9).any fun t =>
        write (utcTime t) == 0x17 :: 13 :: ascii "261129080509Z"
          && write (generalizedTime t) == 0x18 :: 15 :: ascii "20261129080509Z") ]

def within (limit_ms : Nat) (work : Unit → Bool) : IO Bool := do
  let start ← IO.monoMsNow
  let done ← IO.lazyPure work
  return done && (← IO.monoMsNow) - start ≤ limit_ms

def limitTests : IO (List (String × Bool)) := do
  let limits : Limits := {}
  let beside := List.replicate 524285 null
  let integer := mostInteger limits.maxIntegerBytes
  let integers := encode (sequence (List.replicate 510 (int integer)))
  let arcs := oneArc limits.maxOidBytes
  let oids := encode (sequence (List.replicate 15887 (oid arcs)))
  let long := mostInteger 50000
  let far := List.replicate limits.maxBytes 0x7f
  return [
    ("der: an input a byte under the limit of bytes, all elements beside one another, is read within 10 s",
      ← within 10000 fun _ => (encode (sequence beside)).size == 1048575
        && read? (encode (sequence beside)) == some (sequence beside)),
    ("der: an input of the limit of bytes is read, and one of a byte more only under a higher limit",
      let most := encode (sequence (bool true :: beside.drop 1))
      let more := encode (sequence (int 128 :: beside.drop 1))
      most.size == limits.maxBytes && (read? most).isSome && more.size == limits.maxBytes + 1
        && (read? more).isNone && (read? more { maxBytes := limits.maxBytes + 1 }).isSome),
    ("der: 1 MiB of INTEGERs, each of the limit of bytes, is read within 10 s",
      ← within 10000 fun _ => limits.maxBytes - limits.maxIntegerBytes ≤ integers.size && integers.size ≤ limits.maxBytes
        && ((read? integers).bind sequence?).any (·.all fun t => int? t == some integer)),
    ("der: 1 MiB of OBJECT IDENTIFIERs, each one subidentifier of the limit of bytes, is read within 10 s",
      ← within 10000 fun _ => limits.maxBytes - limits.maxOidBytes ≤ oids.size && oids.size ≤ limits.maxBytes
        && ((read? oids).bind sequence?).any (·.all fun t => oid? t == some arcs)),
    ("der: under higher limits an INTEGER of 50,000 bytes and an OBJECT IDENTIFIER of 99,000 arcs are read within 3 s each",
      (← within 3000 fun _ =>
          int? (.prim .integer (0x7f :: List.replicate 49999 0xff)) { maxIntegerBytes := 50000 } == some long)
        && (← within 3000 fun _ =>
          oid? (oid (manyArcs 99000)) { maxOidBytes := 99000 } == some (manyArcs 99000))),
    ("der: an INTEGER and an OBJECT IDENTIFIER of 1 MiB are refused within 1 s",
      ← within 1000 fun _ => int? (.prim .integer far) == none && oid? (.prim .oid far) == none)]

/-! ## The cases -/

def timeOf (t : Der) : Option DateTime :=
  match utcTime? t with
  | some time => some time
  | none => generalizedTime? t

def putTime (seconds : Int) : Option Der :=
  let t := DateTime.ofUnix seconds
  if 1950 ≤ t.date.year ∧ t.date.year ≤ 2049 then some (utcTime t)
  else if 0 ≤ t.date.year ∧ t.date.year ≤ 9999 then some (generalizedTime t)
  else none

def arcsOf (s : String) : Option (List Nat) := (s.splitOn ".").mapM String.toNat?

def answer (c : Case) : Answer :=
  let node := read? c.input
  let text := String.fromUTF8? c.input
  match c.op with
  | "tree" => node.map treeJson
  | "int" => (node.bind int?).map fun n => .str (toString n)
  | "oid" => (node.bind oid?).map fun arcs => .arr (arcs.map fun (n : Nat) => Json.num n).toArray
  | "bits" => (node.bind bits?).map fun b =>
      Json.mkObj [("bytes", (hex b.bytes : Json)), ("unused", Json.num b.unused.val)]
  | "bool" => (node.bind bool?).map .bool
  | "time" => (node.bind timeOf).map fun t => .str (toString t.toUnix)
  | "put-int" => (text.bind String.toInt?).map fun n => .str (hex (write (int n)))
  | "put-oid" => (text.bind arcsOf).bind fun arcs =>
      if oidValid arcs then some (.str (hex (write (oid arcs)))) else none
  | "put-time" => ((text.bind String.toInt?).bind putTime).map fun t => .str (hex (write t))
  | _ => none

instance : Inhabited Tag := ⟨.null⟩

instance : Inhabited Class := ⟨.universal⟩

def byte : Gen UInt8 := return (← Gen.below 256).toUInt8

/-- A byte that a reader of DER branches on, or any. -/
def edgeByte : Gen UInt8 := do
  if ← Gen.chance 30 then byte
  else Gen.pick [0x00, 0x01, 0x7f, 0x80, 0x81, 0x82, 0xff, 0x1f, 0x30, 0x3f, 0x02, 0x06]

def tag : Gen Tag := do
  let cls ← Gen.pick [Class.universal, .universal, .application, .context, .private]
  let n ← Gen.below 31
  return ⟨cls, ⟨n % 31, Nat.mod_lt _ (by decide)⟩⟩

def content : Gen (List UInt8) := do
  let n ← if ← Gen.chance 90 then Gen.below 6 else Gen.pick [126, 127, 128, 129, 255, 256, 300]
  Gen.list n byte

def tree : Nat → Gen Der
  | 0 => return .prim (← tag) (← content)
  | depth + 1 => do
    if ← Gen.chance 40 then return .prim (← tag) (← content)
    else return .cons (← tag) (← Gen.list (← Gen.below 4) (tree depth))

def mutate (bytes : List UInt8) : Gen (List UInt8) := do
  let at_ ← Gen.below (bytes.length + 1)
  let b ← edgeByte
  match ← Gen.below 3 with
  | 0 => return bytes.eraseIdx at_
  | 1 => return bytes.insertIdx at_ b
  | _ => return bytes.set at_ b

/-- An element whose length is not as DER writes it: in more bytes than it takes, or indefinite. -/
def badLength : Gen (List UInt8) := do
  let body ← Gen.list (← Gen.pick [0, 1, 5, 127, 128, 200]) byte
  let n := body.length
  match ← Gen.below 4 with
  | 0 => return 0x04 :: 0x81 :: n.toUInt8 :: body
  | 1 => return 0x04 :: 0x82 :: 0x00 :: n.toUInt8 :: body
  | 2 => return 0x04 :: 0x83 :: 0x00 :: 0x00 :: n.toUInt8 :: body
  | _ => return [0x30, 0x80] ++ write (octets body) ++ [0x00, 0x00]

/-- Many elements beside one another, and a content of many bytes. -/
def wide : Gen Der := do
  let beside ← Gen.list (← Gen.pick [200, 1000, 5000]) (return .prim (← tag) (← Gen.list (← Gen.below 2) byte))
  return .cons (← tag) (.prim (← tag) (← Gen.list (← Gen.pick [300, 1000, 4000]) byte) :: beside)

def treeCase : Gen Case := do
  let bytes := write (← if ← Gen.chance 1 then wide else tree 4)
  let bytes ← match ← Gen.below 10 with
    | 0 | 1 | 2 => mutate bytes
    | 3 => pure (bytes ++ (← Gen.list (1 + (← Gen.below 2)) edgeByte))
    | 4 => pure (bytes.take (← Gen.below bytes.length))
    | 5 => badLength
    | 6 =>
      let inner := bytes ++ (← badLength)
      pure (0x30 :: lengthBytes inner.length ++ inner)
    | _ => pure bytes
  return ⟨"tree", ⟨bytes.toArray⟩⟩

def number : Gen Nat := do return (← Gen.below (2 ^ 72)) % 2 ^ (← Gen.below 73)

def integer : Gen Int := do
  let n ← number
  return if ← Gen.chance 50 then (n : Int) else -(n : Int) - 1

/-- A typed value's element: mostly under its own tag, sometimes mutated or followed by a byte. -/
def typed (op : String) (tag : Tag) (body : List UInt8) : Gen Case := do
  let tag ← if ← Gen.chance 95 then pure tag else Gen.pick [Tag.integer, .oid, .bitString, .utcTime]
  let bytes := write (.prim tag body)
  let bytes ← match ← Gen.below 20 with
    | 0 => mutate bytes
    | 1 => pure (bytes ++ [0x00])
    | _ => pure bytes
  return ⟨op, ⟨bytes.toArray⟩⟩

/-- An INTEGER of about the limit of bytes: at it, a byte under and a byte over. -/
def longInteger : Gen Int := do
  let bytes := ({} : Limits).maxIntegerBytes - 1 + (← Gen.below 3)
  let n := mostInteger bytes - (← Gen.pick [0, 1, 2 ^ 64])
  return if ← Gen.chance 50 then n else -n - 1

def intCase : Gen Case := do
  let body ← if ← Gen.chance 2 then pure (intBytes (← longInteger))
    else if ← Gen.chance 50 then pure (intBytes (← integer))
    else pure ((← Gen.list (← Gen.below 3) (Gen.pick [0x00, 0xff, 0x7f, 0x80])) ++ (← Gen.list (← Gen.below 4) byte))
  typed "int" .integer body

def arcs : Gen (List Nat) := do
  let first ← Gen.pick [0, 1, 2, 2, 3]
  let second ← if ← Gen.chance 70 then Gen.below 40 else Gen.pick [40, 47, 48, 175, 999, 2 ^ 31]
  let rest ← Gen.list (← Gen.below 5) do
    return (← Gen.below (2 ^ 40)) % 2 ^ (← Gen.pick [1, 7, 8, 14, 15, 31, 32, 40])
  return first :: second :: rest

/-- An OBJECT IDENTIFIER of about the limit of bytes, in subidentifiers of one byte, or of five. -/
def longArcs : Gen (List Nat) := do
  let bytes := ({} : Limits).maxOidBytes - 1 + (← Gen.below 3)
  if ← Gen.chance 50 then return manyArcs bytes
  else return [1, 2] ++ List.replicate ((bytes - 1) / 5) (2 ^ 28) ++ List.replicate ((bytes - 1) % 5) 1

def oidCase : Gen Case := do
  let body ← if ← Gen.chance 3 then pure (oidBytes (← longArcs))
    else if ← Gen.chance 50 then pure (oidBytes (← arcs))
    else Gen.list (← Gen.below 7) (Gen.pick [0x00, 0x01, 0x27, 0x28, 0x4f, 0x50, 0x7f, 0x80, 0x81, 0x86, 0xff])
  typed "oid" .oid body

def bitsCase : Gen Case := do
  let unused ← Gen.below 10
  let bytes ← Gen.list (← Gen.below 4) (Gen.pick [0x00, 0x01, 0x80, 0xf0, 0xf8, 0xff, 0x40])
  let body ← if ← Gen.chance 5 then pure [] else pure (unused.toUInt8 :: bytes)
  typed "bits" .bitString body

def boolCase : Gen Case := do
  typed "bool" .boolean (← Gen.pick [[0x00], [0xff], [0x01], [0x80], [], [0x00, 0x00], [0xff, 0xff]])

def two (n : Nat) : String := String.ofList (Digits.fixed 10 2 n)

def timeCase : Gen Case := do
  let general ← Gen.chance 50
  let field (low count spare : Nat) : Gen Nat := do
    if ← Gen.chance 95 then return low + (← Gen.below count) else return low + count + (← Gen.below spare)
  let year ← if general then Gen.pick [0, 1, 1900, 1949, 1950, 2000, 2024, 2049, 2050, 2100, 9999]
    else Gen.below 100
  let year := if general then String.ofList (Digits.fixed 10 4 year) else two year
  let seconds ← if ← Gen.chance 92 then pure (two (← field 0 60 2)) else pure ""
  let zone ← if ← Gen.chance 85 then pure "Z"
    else Gen.pick ["", "z", "+0000", "-0000", "+0100", "-0730", ".5Z", ".50Z", ".Z", ".123456789Z", "Z ", "ZZ"]
  let s := year ++ two (← field 1 12 2) ++ two (← field 1 28 5) ++ two (← field 0 24 2)
    ++ two (← field 0 60 2) ++ seconds ++ zone
  let s ← if ← Gen.chance 3 then Gen.mutate "0123456789Z.+-: ".toList s else pure s
  let tag ← if ← Gen.chance 3 then pure (if general then Tag.utcTime else Tag.generalizedTime)
    else pure (if general then Tag.generalizedTime else Tag.utcTime)
  typed "time" tag (ascii s)

def putCase : Gen Case := do
  match ← Gen.below 3 with
  | 0 => return text (toString (← integer)) "put-int"
  | 1 =>
    let arcs := (← arcs).map (· % 2 ^ 31)
    let arcs ← if ← Gen.chance 5 then pure (arcs.take 1) else pure arcs
    return text (".".intercalate (arcs.map toString)) "put-oid"
  | _ =>
    -- From a year before 0 to a year after 9999.
    let seconds : Int := (← Gen.below 320000000000 : Nat) - 63000000000
    let seconds ← if ← Gen.chance 30 then
        Gen.pick [-631152000, -631152001, 2524607999, 2524608000, -62167219200, -62167219201,
          253402300799, 253402300800, 0, 951782400, 4107542400]
      else pure seconds
    return text (toString seconds) "put-time"

def case : Gen Case := do
  match ← Gen.below 10 with
  | 0 | 1 | 2 | 3 => treeCase
  | 4 => intCase
  | 5 => oidCase
  | 6 => bitsCase
  | 7 => timeCase
  | 8 => if ← Gen.chance 30 then boolCase else timeCase
  | _ => putCase

def edges : List Case :=
  [⟨"tree", ⟨(write (nested 32)).toArray⟩⟩, ⟨"tree", ⟨(write (nested 33)).toArray⟩⟩,
    ⟨"tree", ⟨(write (octets (List.replicate 65536 7))).toArray⟩⟩,
    ⟨"tree", ⟨#[0x1f, 0x1f, 0x00]⟩⟩, ⟨"tree", ⟨#[0x1f, 0x1e, 0x00]⟩⟩, ⟨"tree", ⟨#[0x30, 0x80, 0x00, 0x00]⟩⟩,
    ⟨"tree", ⟨#[0x04, 0x81, 0x01, 0x00]⟩⟩, ⟨"tree", ⟨#[0x05, 0x00, 0x00]⟩⟩, ⟨"tree", ⟨#[]⟩⟩,
    ⟨"tree", ⟨#[0x00, 0x00]⟩⟩, ⟨"tree", ⟨#[0x04, 0x84, 0x00, 0x00, 0x00, 0x01, 0x00]⟩⟩,
    ⟨"tree", ⟨(write (sequence (List.replicate 1000 null))).toArray⟩⟩,
    ⟨"int", ⟨(write (int (mostInteger 2049))).toArray⟩⟩, ⟨"int", ⟨(write (int (mostInteger 2049 + 1))).toArray⟩⟩,
    ⟨"int", ⟨(write (int (-mostInteger 2049 - 1))).toArray⟩⟩, ⟨"int", ⟨(write (int (-mostInteger 2049 - 2))).toArray⟩⟩,
    ⟨"oid", ⟨(write (oid (manyArcs 64))).toArray⟩⟩, ⟨"oid", ⟨(write (oid (manyArcs 65))).toArray⟩⟩,
    ⟨"int", ⟨#[0x02, 0x00]⟩⟩, ⟨"int", ⟨#[0x02, 0x02, 0x00, 0x7f]⟩⟩, ⟨"int", ⟨#[0x02, 0x02, 0xff, 0x80]⟩⟩,
    ⟨"oid", ⟨#[0x06, 0x00]⟩⟩, ⟨"oid", ⟨#[0x06, 0x02, 0x80, 0x01]⟩⟩, ⟨"oid", ⟨#[0x06, 0x03, 0x81, 0x34, 0x03]⟩⟩,
    ⟨"oid", ⟨(write (oid [2, 2 ^ 31, 2 ^ 40])).toArray⟩⟩,
    ⟨"bits", ⟨#[0x03, 0x00]⟩⟩, ⟨"bits", ⟨#[0x03, 0x01, 0x01]⟩⟩, ⟨"bits", ⟨#[0x03, 0x02, 0x01, 0x01]⟩⟩,
    ⟨"bool", ⟨#[0x01, 0x01, 0x01]⟩⟩,
    ⟨"time", ⟨(write (.prim .utcTime (ascii "9105062345Z"))).toArray⟩⟩,
    ⟨"time", ⟨(write (.prim .utcTime (ascii "910506234540+0100"))).toArray⟩⟩,
    ⟨"time", ⟨(write (.prim .generalizedTime (ascii "20240229120000.5Z"))).toArray⟩⟩,
    ⟨"time", ⟨(write (.prim .generalizedTime (ascii "20240229120060Z"))).toArray⟩⟩,
    text "0" "put-int", text "-129" "put-int", text "2.999.3" "put-oid", text "1.40" "put-oid",
    text "2524607999" "put-time", text "2524608000" "put-time", text "-62167219201" "put-time"]

/-! ## Where ours departs from Go -/

def treeDepth : Nat → Json → Nat
  | 0, _ => 0
  | fuel + 1, j => match j.getObjValD "children" with
    | .arr children => 1 + (children.toList.map (treeDepth fuel)).foldl max 0
    | _ => 0

def highTag : Nat → Json → Bool
  | 0, _ => false
  | fuel + 1, j => (j.getObjValD "tag").getNat?.toOption.any (· ≥ 31)
    || match j.getObjValD "children" with
      | .arr children => children.toList.any (highTag fuel)
      | _ => false

def known (c : Case) (go : Answer) : Option String :=
  let content (tag : Tag) : Option String :=
    ((read? c.input).bind (prim? tag)).map fun bytes => String.ofList (bytes.map fun b => Char.ofNat b.toNat)
  match c.op, answer c, go with
  | "tree", none, some j =>
    if highTag c.input.size j then some "Go reads a tag number past 30 (X.690 §8.1.2.4); ours one tag byte"
    else if treeDepth c.input.size j > 32 then
      some "ours reads 32 constructed elements inside one another; Go any number"
    else none
  | "oid", some _, none =>
    if (((read? c.input).bind (prim? .oid)).map subids).any (·.any (· ≥ 2 ^ 31)) then
      some "Go refuses a subidentifier of 2^31 or more"
    else none
  | "int", none, some _ =>
    if ((read? c.input).bind (prim? .integer)).any (·.length > ({} : Limits).maxIntegerBytes) then
      some "ours reads an INTEGER of 2,049 bytes; Go of any length"
    else none
  | "oid", none, some _ =>
    if ((read? c.input).bind (prim? .oid)).any (·.length > ({} : Limits).maxOidBytes) then
      some "ours reads an OBJECT IDENTIFIER of 64 bytes; Go of any length"
    else none
  | "time", none, some _ =>
    match content .utcTime, content .generalizedTime with
    | some s, _ =>
      if s.contains '+' || s.contains '-' then
        some "Go reads a UTCTime with an offset from UTC, which DER forbids (X.690 §11.8)"
      else if s.length == 11 then some "Go reads a UTCTime without seconds, which DER forbids (X.690 §11.8)"
      else none
    | _, some s =>
      if s.contains '+' || s.contains '-' then
        some "Go reads a GeneralizedTime with an offset from UTC, which DER forbids (X.690 §11.7)"
      else if s.contains '.' then some "Go reads a fraction of a second; ours whole seconds (RFC 5280 §4.1.2.5.2)"
      else none
    | _, _ => none
  | _, _, _ => none

def package : Package where
  name := "der"
  edges := edges
  case := case
  answer := answer
  known := known

end Tests.Oracle.Der
