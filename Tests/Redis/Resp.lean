/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Services.Redis.Resp
import Lanes.Lib.Encoding.Float
import Tests.Oracle.Basic

/-!
RESP's reader and a command's bytes against hiredis's C library (`oracles/hiredis/main.py`), and
the reader's limits and waiting. A `read` case is one value or more, written in RESP3 or RESP2,
then sometimes cut short, with a byte changed, put in or taken out, or bytes from RESP's
alphabet; the answer is every whole value read from the front and whether the reader then waits
or refuses. A `command` case is an array of bulk strings, sometimes changed; the answer is the
command's bytes.
-/

namespace Tests.Redis.Resp

open Lanes Lanes.Redis Tests.Oracle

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

def notUtf8 (h : String) : Bool :=
  match Bytes.unhex? h with
  | some b => (String.fromUTF8? b).isNone
  | none => false

/-- A node hiredis reads and Lanes refuses, with the reason. -/
def theirsOnly (j : Json) : Option String :=
  match j with
  | .arr #[.str "+", .str h] | .arr #[.str "-", .str h] =>
    if notUtf8 h then some "hiredis takes a simple string or an error that is not UTF-8; \
      Lanes reads them as text" else none
  | .arr #[.str "=", .str f, _] =>
    if notUtf8 f then some "hiredis takes a verbatim string's format that is not UTF-8" else none
  | .arr #[.str ",", .str t] =>
    if isDouble t.toUTF8.data.toList then none
    else some "hiredis reads a double as C's strtod does (`.5`, `5.`, hex, blanks in front, `-nan`, \
      `INF`); Lanes reads RESP3's grammar"
  | .arr #[.str "(", .str t] =>
    if (readInt? t.toUTF8.data.toList).isSome then none
    else some "hiredis takes a big number with zeros in front, `-0`, a lone `-` or no digits"
  | .arr #[.str "|", _] => some "hiredis reads an attribute as a reply of its own; Redis sends \
      one only to DEBUG PROTOCOL attrib, and Lanes refuses it"
  | _ => none

def firstReason (j : Json) : Option String :=
  if anyNode (fun n => (theirsOnly n).isSome) 100 j then
    let rec find : Nat → Json → Option String
      | 0, _ => none
      | fuel + 1, n => (theirsOnly n).orElse fun _ => match n with
        | .arr xs => xs.toList.findSome? (find fuel)
        | _ => none
    find 100 j
  else none

/-- C's strtod reads a double as an infinity, which hiredis refuses. -/
def infinite (t : String) : Bool :=
  match Binary64.parse t with
  | some bits => bits &&& 0x7fffffffffffffff == 0x7ff0000000000000
  | none => false

/-- Why hiredis waits where Lanes refuses, by Lanes's reason: hiredis takes the item. -/
def waitsWhere (why : String) : Option String :=
  if why == "bulk string too long" || why == "too many elements" then
    some "Lanes refuses a bulk string past `bulk_max_bytes` or an aggregate past `elements_max` \
      when it reads the length; hiredis waits for the bytes"
  else if why == "bad big number" then theirsOnly (.arr #["(", ""])
  else if why == "bad double" then theirsOnly (.arr #[",", ""])
  else if why == "bad simple string" || why == "bad error" then theirsOnly (.arr #["+", "ff"])
  else if why == "bad verbatim format" then theirsOnly (.arr #["=", "ff", ""])
  else if why == "unknown type byte" then theirsOnly (.arr #["|", .null])
  else none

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
    | [_], .refuse why, some _ => waitsWhere why
    | _, _, _ => none
  else
  match theirs with
  | some (.obj #[("replies", .arr reps), ("then", .str then_)]) =>
    let mine := ours.map (describe 100)
    if mine.isPrefixOf reps.toList then
      match stop, reps[mine.length]? with
      | .refuse why, some next =>
        (firstReason next).orElse fun _ => if why == "unknown type byte" then waitsWhere why else none
      | .refuse why, none => if then_ == "more" then waitsWhere why else none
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

def doubles : List String :=
  ["0", "1.5", "-0.25", "1e3", "1.5E+300", "-2.5e-7", "inf", "-inf", "nan", "1e999", "10", "+1.5",
    "007", ".5", "5.", "0x10", "INF", "-nan", " 1"]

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
    let d ← Gen.pick doubles
    return .double (if clean && !isDouble d.toUTF8.data.toList then "1.5" else d)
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
    "$99999999999\r\n", "*99999999999\r\n"].map (Tests.Oracle.text · "read")
  ++ ["*2\r\n$3\r\nGET\r\n$1\r\nk\r\n", "*0\r\n", "*1\r\n:1\r\n"].map (Tests.Oracle.text · "command")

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
    ("RESP: a command is an array of bulk strings",
      Command.encode ["GET".toUTF8, "k".toUTF8] == "*2\r\n$3\r\nGET\r\n$1\r\nk\r\n".toUTF8)]

end Tests.Redis.Resp
