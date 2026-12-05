/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Services.Redis.Resp
import LanesTests.Oracle.Basic

/-!
RESP's reader and a command's bytes against hiredis's C library (`oracles/hiredis/main.py`), and
the reader's limits and waiting. A `read` case is one value or more, written in RESP3 or RESP2,
then sometimes cut short, with a byte changed, put in or taken out, or bytes from RESP's
alphabet; the answer is every whole value read from the front and whether the reader then waits
or refuses. A `command` case is an array of bulk strings, sometimes changed; the answer is the
command's bytes.
-/

namespace LanesTests.Redis.Resp

open Lanes Lanes.Redis LanesTests.Oracle

def hex (b : ByteArray) : Json := .str (Bytes.hex b)

/-- The description `oracles/hiredis/main.py` writes; `fuel` bounds the nesting. -/
def describe : (fuel : Nat) → Value → Json
  | 0, _ => .null
  | _ + 1, .simple s => .arr #["+", hex s.toByteArray]
  | _ + 1, .error s => .arr #["-", hex s.toByteArray]
  | _ + 1, .int n => .arr #[":", .str (toString n)]
  | _ + 1, .bulk b => .arr #["$", hex b]
  | _ + 1, .null => .arr #["_"]
  | _ + 1, .double t => .arr #[",", .str t]
  | _ + 1, .bool b => .arr #["#", .bool b]
  | _ + 1, .bigNumber n => .arr #["(", .str (toString n)]
  | _ + 1, .verbatim f t => .arr #["=", hex f.toByteArray, hex t]
  | fuel + 1, .array xs => .arr #["*", .arr (xs.map (describe fuel)).toArray]
  | fuel + 1, .set xs => .arr #["~", .arr (xs.map (describe fuel)).toArray]
  | fuel + 1, .push xs => .arr #[">", .arr (xs.map (describe fuel)).toArray]
  | fuel + 1, .map es =>
    .arr #["%", .arr (es.map fun (k, v) => Json.arr #[describe fuel k, describe fuel v]).toArray]

/-- Limits no generated case reaches but those past `elements_max` and `bulk_max_bytes`. -/
def lim : Limits := { depth_max := 64 }

/-- Every whole value from the front of `b`, and how the reader stops. -/
def readAll (b : ByteArray) : List Value × Read Unit :=
  go (b.size + 1) 0 []
where
  go : Nat → Nat → List Value → List Value × Read Unit
    | 0, _, acc => (acc.reverse, .refuse "no progress")
    | fuel + 1, p, acc =>
      match Value.read lim b p with
      | .done v q => go fuel q (v :: acc)
      | .more => (acc.reverse, .more)
      | .refuse e => (acc.reverse, .refuse e)

def thenText : Read Unit → String
  | .more => "more"
  | _ => "error"

def answer (c : Case) : Answer :=
  if c.op == "read" then
    let (vs, stop) := readAll c.input
    some (Json.mkObj [("replies", .arr (vs.map (describe 100)).toArray),
      ("then", .str (thenText stop))])
  else
    match readAll c.input with
    | ([.array xs], .more) =>
      let args := xs.filterMap fun | .bulk b => some b | _ => none
      if args.length == xs.length then some (hex (Command.encode args)) else none
    | _ => none

/-- Some node of `j` is one `p` holds of. -/
def anyNode (p : Json → Bool) : (fuel : Nat) → Json → Bool
  | 0, _ => false
  | fuel + 1, j => p j || match j with
    | .arr xs => xs.any (anyNode p fuel)
    | _ => false

/-- The forms of a double C's `strtod` reads and RESP3's grammar has not, written apart from
`Redis.isDouble`: `-nan`, `inf` and `nan` in another case, C's blanks in front, hex, and a point
without a digit on each side. -/
def strtodOnly (t : String) : Bool :=
  let l := t.map Char.toLower
  let cs := t.toList
  let digit (c : Option Char) := c.any Char.isDigit
  let bareDot := (List.range cs.length).any fun i =>
    cs[i]? == some '.' && (!digit (cs[i - 1]?) || i == 0 || !digit cs[i + 1]?)
  let space := cs.head?.any fun c => c ∈ [' ', '\t', '\n', '\x0b', '\x0c', '\r']
  l == "-nan" || ((l == "inf" || l == "-inf" || l == "nan") && t != l) || space
    || l.startsWith "0x" || l.startsWith "-0x" || l.startsWith "+0x" || bareDot

/-- The forms of a big number hiredis takes and Lanes does not, written apart from `readInt?`:
none, a lone `-`, `-0`, and zeros in front. -/
def looseBig (t : String) : Bool :=
  t == "" || t == "-" || t.startsWith "-0" || (t.startsWith "0" && t.length > 1)

def limitsReason : String :=
  "Lanes refuses a bulk string past `bulk_max_bytes` or an aggregate past `elements_max` when it \
    reads the length; hiredis waits for the bytes"

/-- Why hiredis takes the item whose line is `line` after the type byte `t`, where Lanes refuses. -/
def excuse (t : UInt8) (line : List UInt8) : Option String :=
  let text := String.fromUTF8? ⟨line.toArray⟩
  let count := text.bind (·.toNat?)
  if t == 43 || t == 45 then
    if text.isNone then some "hiredis takes a simple string or an error that is not UTF-8; Lanes \
      reads them as text" else none
  else if t == 44 then
    if text.any strtodOnly then some "hiredis reads a double as C's strtod does (`.5`, `5.`, hex, \
      blanks in front, `-nan`, `INF`); Lanes reads RESP3's grammar" else none
  else if t == 40 then
    if text.any looseBig then some "hiredis takes a big number with zeros in front, `-0`, a lone \
      `-` or no digits" else none
  else if t == 124 then some "hiredis reads an attribute as a reply of its own; Redis sends one \
    only to DEBUG PROTOCOL attrib, and Lanes refuses it"
  else if t == 36 || t == 61 then
    if count.any (lim.bulk_max_bytes < ·) then some limitsReason else none
  else if t == 42 || t == 37 || t == 126 || t == 62 then
    if count.any (lim.elements_max < ·) then some limitsReason else none
  else none

/-- How many bytes of `b` Lanes's reader takes before it refuses: the least prefix it refuses. -/
def refusedAt (b : ByteArray) : Option Nat :=
  (List.range (b.size + 1)).find? fun n => (readAll (b.extract 0 n)).2 matches .refuse _

def untilCrlf : List UInt8 → List UInt8
  | 13 :: 10 :: _ => []
  | x :: rest => x :: untilCrlf rest
  | [] => []

mutual
/-- Where the innermost item that the reader refuses starts, in `b` from `p` on: down through
aggregates, past each element read whole, into the one refused. -/
def innermost (b : ByteArray) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, p =>
    match b[p]? with
    | none => none
    | some t =>
      if isAggregateType t then
        match line b (p + 1) with
        | some (l, q) =>
          match readCount l with
          | .ok (some n) =>
            if lim.elements_max < n then some p
            else (elements b fuel (if t == 37 then 2 * n else n) q).orElse fun _ => some p
          | .ok none | .error _ => some p
        | none => none
      else some p

def elements (b : ByteArray) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | _ + 1, 0, _ => none
  | fuel + 1, k + 1, q =>
    match Value.read lim b q with
    | .done _ r => elements b fuel k r
    | .refuse _ => innermost b fuel q
    | .more => none
end

/-- The item Lanes refuses in the first `n` bytes of `b`: its type byte, and its line to CR. -/
def itemAt (b : ByteArray) (n : Nat) : Option (UInt8 × List UInt8) := do
  let cut := b.extract 0 n
  let top ← elements cut (n + 1) (n + 1) 0
  match b.data.toList.drop top with
  | t :: rest => some (t, untilCrlf rest)
  | [] => none

/-- Why hiredis read on where Lanes refused, from the item Lanes refused at. -/
def refusedItem (b : ByteArray) : Option String := do
  let n ← refusedAt b
  let (t, line) ← itemAt b n
  excuse t line

/-- C's strtod reads a double as an infinity, which hiredis refuses. -/
def infinite (t : String) : Bool :=
  let s := if t.startsWith "-" || t.startsWith "+" then (t.drop 1).toString else t
  let low := s.map Char.toLower
  if low == "inf" || low == "infinity" then true
  else
    let (mant, expStr) := match low.splitOn "e" with
      | [m, e] => (m, e)
      | [m] => (m, "0")
      | _ => ("", "0")
    let (intPart, fracPart) := match mant.splitOn "." with
      | [a, b] => (a, b)
      | [a] => (a, "")
      | _ => ("", "")
    let digits := intPart ++ fracPart
    let expClean := if expStr.startsWith "+" then (expStr.drop 1).toString else expStr
    match digits.toNat?, expClean.toInt? with
    | some sig, some e =>
      if sig == 0 then false
      else
        let totalExp : Int := e - fracPart.length
        let mag : Int := totalExp + (digits.toList.dropWhile (· == '0')).length - 1
        if mag > 310 then true
        else if mag < -330 then false
        else (Float.ofScientific sig (totalExp < 0) totalExp.natAbs).isInf
    | _, _ => false

def infiniteReason : Option String :=
  some "hiredis refuses a double that C's strtod reads as infinite, such as `1e999`"

/-- Some line of `b` is a double C's strtod reads as infinite. -/
def infiniteLine (b : ByteArray) : Bool :=
  let rec lines : List UInt8 → List UInt8 → List (List UInt8)
    | 13 :: 10 :: rest, acc => acc.reverse :: lines rest []
    | x :: rest, acc => lines rest (x :: acc)
    | [], acc => [acc.reverse]
  (lines b.data.toList []).any fun
    | 44 :: t => match String.fromUTF8? ⟨t.toArray⟩ with
      | some s => infinite s
      | none => false
    | _ => false

def known (c : Case) (theirs : Answer) : Option String :=
  let (ours, stop) := readAll c.input
  if c.op != "read" then
    match ours, stop, theirs with
    | [_], .refuse _, some _ => refusedItem c.input
    | _, _, _ => none
  else
  match theirs with
  | some (.obj #[("replies", .arr reps), ("then", .str then_)]) =>
    let mine := ours.map (describe 100)
    if mine.isPrefixOf reps.toList then
      match stop, reps[mine.length]? with
      | .refuse _, some _ => refusedItem c.input
      | .refuse _, none => if then_ == "more" then refusedItem c.input else none
      | .more, none => if then_ == "error" && infiniteLine c.input then infiniteReason else none
      | _, _ => none
    else if reps.toList.isPrefixOf mine && then_ == "error" then
      match ours[reps.size]? with
      | some v =>
        if anyNode (fun | .arr #[.str ",", .str t] => infinite t | _ => false) 100 (describe 100 v)
        then infiniteReason else none
      | none => none
    else none
  | _ => none

/-! ## Generators -/

def textAlphabet : List Char := "abcOK é-:\r\n".toList

/-- Doubles RESP3's grammar has. -/
def cleanDoubles : List String :=
  ["0", "1.5", "-0.25", "1e3", "1.5E+300", "-2.5e-7", "inf", "-inf", "nan", "1e999", "10", "+1.5",
    "007"]

def doubles : List String := cleanDoubles ++ [".5", "5.", "0x10", "INF", "-nan", " 1"]

def genScalar (clean : Bool) : Gen Value := do
  match ← Gen.below 10 with
  | 0 =>
    let s ← Gen.text textAlphabet 8
    return .simple (if clean then String.ofList (s.toList.filter (· ∉ ['\r', '\n'])) else s)
  | 1 => return .error ("ERR " ++ (← Gen.text "abc xyz".toList 10))
  | 2 => return .int (← Gen.pick [(0 : Int), 1, -1, 42, -9223372036854775808,
      9223372036854775807, ((← Gen.below 100000 : Nat) : Int) - 50000])
  | 3 => return .bulk (← Gen.bytes 12)
  | 4 => return .null
  | 5 =>
    return .double (← Gen.pick (if clean then cleanDoubles else doubles))
  | 6 => return .bool (← Gen.chance 50)
  | 7 => return .bigNumber ((← Gen.pick [0, 1, -1, 3492890328409238509324850943850943825024385,
      -12345678901234567890123]) : Int)
  | 8 => return .verbatim (← Gen.pick ["txt", "mkd"]) (← Gen.bytes 8)
  | _ => return .bulk (← Gen.bytes 3)

/-- A value; with `clean`, one the encoder writes as itself (`Value.Fits`). -/
def genValue (clean : Bool) : Nat → Gen Value
  | 0 => genScalar clean
  | d + 1 => do
    match ← Gen.below 9 with
    | 0 => return .array (← Gen.list (← Gen.below 4) (genValue clean d))
    | 1 => return .map (← Gen.list (← Gen.below 3) do return (← genValue clean d, ← genValue clean d))
    | 2 => return .set (← Gen.list (← Gen.below 3) (genValue clean d))
    | 3 => return .push (← Gen.list (← Gen.below 3) (genValue clean d))
    | _ => genScalar clean

def mutate (b : ByteArray) : Gen ByteArray := do
  let bytes := b.data.toList
  let at_ ← Gen.below (bytes.length + 1)
  let x ← Gen.pick ("+-:$*_,#(=%~>|!0123456789\r\nab.".toList.map (·.toNat.toUInt8))
  match ← Gen.below 4 with
  | 0 => return (bytes.eraseIdx at_).toByteArray
  | 1 => return (bytes.insertIdx at_ x).toByteArray
  | 2 => return (bytes.set at_ x).toByteArray
  | _ => return (bytes.take at_).toByteArray

def alphabet : List Char := "+-:$*_,#(=%~>|!0123456789\r\nab.".toList

def case : Gen Case := do
  if ← Gen.chance 15 then
    let args ← Gen.list (← Gen.below 4) (Gen.bytes 6)
    let input := (Value.array (args.map .bulk)).encode .resp3
    return ⟨"command", ← if ← Gen.chance 20 then mutate input else pure input⟩
  let protocol := if ← Gen.chance 50 then Protocol.resp3 else .resp2
  let values ← Gen.list ((← Gen.below 3) + 1) (genValue false 3)
  let bytes := values.foldl (fun acc v => acc ++ v.encode protocol) ByteArray.empty
  match ← Gen.below 10 with
  | 0 | 1 | 2 | 3 => return ⟨"read", bytes⟩
  | 4 | 5 | 6 | 7 => return ⟨"read", ← mutate bytes⟩
  | 8 => return ⟨"read", (← Gen.text alphabet 16).toUTF8⟩
  | _ => return ⟨"read", ← mutate (← mutate bytes)⟩

def edges : List Case :=
  ["+OK\r\n", "+a\rb\r\n", "+a\nb\r\n", "-ERR x\r\n", ":0\r\n", ":01\r\n", ":-0\r\n", ":+1\r\n",
    ":\r\n", ":9223372036854775807\r\n", ":9223372036854775808\r\n", ":-9223372036854775808\r\n",
    ":-9223372036854775809\r\n", "$3\r\nabc\r\n", "$3\r\nabcXY", "$0\r\n\r\n", "$-1\r\n", "$-2\r\n",
    "$01\r\na\r\n", "$+1\r\na\r\n", "*-1\r\n", "*0\r\n", "*01\r\n:1\r\n", "_\r\n", "_x\r\n",
    ",1.5\r\n", ",inf\r\n", ",-inf\r\n", ",nan\r\n", ",NaN\r\n", ",-nan\r\n", ",1e3\r\n", ",1e999\r\n",
    ",.5\r\n", ",\r\n", "#t\r\n", "#f\r\n", "#T\r\n", "#x\r\n", "(12345678901234567890123\r\n",
    "(-0\r\n", "(007\r\n", "(\r\n", "(abc\r\n", "!3\r\nabc\r\n", "=7\r\ntxt:abc\r\n", "=2\r\nab\r\n",
    "=4\r\ntxtX\r\n", "%1\r\n+a\r\n:1\r\n", "%2\r\n+a\r\n:1\r\n+a\r\n:2\r\n", "%-1\r\n", "~-1\r\n",
    "~2\r\n:1\r\n:1\r\n", ">2\r\n+a\r\n:1\r\n", ">0\r\n", "|1\r\n+a\r\n:1\r\n+x\r\n", "?x\r\n", ":1\n",
    "%1\r\n*1\r\n:1\r\n:2\r\n", "+OK\r\n:1\r\n$1\r\nx\r\n", "+OK\r", "*2\r\n:1\r\n",
    "$99999999999\r\n", "*99999999999\r\n"].map (LanesTests.Oracle.text · "read")
  ++ ["*2\r\n$3\r\nGET\r\n$1\r\nk\r\n", "*0\r\n", "*1\r\n:1\r\n"].map (LanesTests.Oracle.text · "command")

def package : Package where
  name := "resp"
  reference := .python "hiredis"
  edges := edges
  case := case
  answer := answer
  known := known
  recorded := 1000

/-! ## The reader's limits and waiting -/

def readsBack (protocol : Protocol) (v : Value) : Bool :=
  let b := v.encode protocol
  match Value.read lim b 0 with
  | .done w n => w == v && n == b.size
  | _ => false

/-- Every proper prefix of an encoding reads as `more`. -/
def waitsOnPrefixes (v : Value) : Bool :=
  let b := v.encode .resp3
  (List.range b.size).all fun n =>
    match Value.read lim (b.extract 0 n) 0 with
    | .more => true
    | _ => false

def resp2 : Value → Bool
  | .simple _ | .error _ | .int _ | .bulk _ | .null => true
  | .array xs => xs.attach.all fun ⟨x, _⟩ => resp2 x
  | _ => false

def nested : Nat → Value
  | 0 => .int 1
  | n + 1 => .array [nested n]

def refuses (l : Limits) (b : ByteArray) : Bool :=
  match Value.read l b 0 with
  | .refuse _ => true
  | _ => false

def readsWhole (l : Limits) (b : ByteArray) : Bool :=
  match Value.read l b 0 with
  | .done _ n => n == b.size
  | _ => false

def generated : List Value := Gen.run 7 (Gen.list 400 (genValue true 3))

def tests : List (String × Bool) :=
  let small : Limits := { depth_max := 3, elements_max := 4, bulk_max_bytes := 5 }
  let bulk (n : Nat) := (Value.bulk ⟨(List.replicate n 97).toArray⟩).encode .resp3
  let array (n : Nat) := (Value.array (List.replicate n .null)).encode .resp3
  let map (n : Nat) := (Value.map (List.replicate n (.null, .null))).encode .resp3
  [("RESP3: 400 generated values read back as written", generated.all (readsBack .resp3)),
    ("RESP2: the generated values RESP2 has read back as written",
      (generated.filter resp2).all (readsBack .resp2)),
    ("RESP: every proper prefix of a generated value's bytes reads as more",
      (generated.take 100).all waitsOnPrefixes),
    ("RESP: values nested depth_max deep are read, one deeper refused",
      readsWhole small ((nested 3).encode .resp3) && refuses small ((nested 4).encode .resp3)),
    ("RESP: an aggregate of elements_max is read, of one more refused",
      readsWhole small (array 4) && refuses small (array 5) && readsWhole small (map 4)
        && refuses small (map 5)),
    ("RESP: a bulk string of bulk_max_bytes is read, of one more refused at its length",
      readsWhole small (bulk 5) && refuses small (bulk 6) && refuses small (bulk 6 |>.extract 0 5)),
    ("RESP: two values in a row are read one after the other",
      readAll ("+OK\r\n:1\r\n".toUTF8) matches ([.simple "OK", .int 1], .more)),
    ("RESP: over-length integers, bigNumbers, and counts are refused before bignum parsing",
      let longDigits := String.ofList (List.replicate 2000 '9')
      refuses small ((":" ++ longDigits ++ "\r\n").toUTF8)
        && refuses small (("(" ++ longDigits ++ "\r\n").toUTF8)
        && refuses small (("$" ++ longDigits ++ "\r\n").toUTF8)
        && refuses small (("*" ++ longDigits ++ "\r\n").toUTF8)
        && readsWhole { small with bigNumber_max_digits := 10 } ("(1234567890\r\n".toUTF8)
        && refuses { small with bigNumber_max_digits := 10 } ("(12345678901\r\n".toUTF8)),
    ("RESP: a command is an array of bulk strings",
      Command.encode ["GET".toUTF8, "k".toUTF8] == "*2\r\n$3\r\nGET\r\n$1\r\nk\r\n".toUTF8)]

end LanesTests.Redis.Resp
