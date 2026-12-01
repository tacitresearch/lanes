/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Oracle.Basic
import Lanes.Lib.Trace.Context

/-!
`Lanes.Trace.Parent.parse?` and `Lanes.Trace.State.parse` against OpenTelemetry's Python
propagator (`oracles/opentelemetry/main.py`). The inputs are headers of the grammar's parts, with
blanks around them, other versions and extensions, ids of zeros, lengths at and past the bounds,
and those with a character changed, put in or taken out.
-/

namespace Tests.Oracle.TraceContext

open Lanes Lanes.Trace

def hex (width n : Nat) : String := String.ofList (hexOf width n)

def answer (c : Case) : Answer :=
  match c.op, String.fromUTF8? c.input with
  | "traceparent", some s => (Parent.parse? s).map fun p => Json.mkObj
      [("trace", (hex 32 p.trace.val : Json)), ("span", (hex 16 p.span.val : Json)),
        ("flags", Json.num p.flags.toNat)]
  | "tracestate", some s =>
    some (.arr ((State.parse s).members.map fun m => Json.arr #[.str m.key, .str m.value]).toArray)
  | _, _ => none

/-- Python's `$` matches before a final newline, so it takes one after the flags, and its `.`
matches no newline, so it refuses one inside an extension; an HTTP header holds none. -/
def known (c : Case) (theirs : Answer) : Option String :=
  match c.op, String.fromUTF8? c.input with
  | "traceparent", some s =>
    let ours := (Parent.parse? s).isSome
    let afterFlags := s.endsWith "\n" && !(s.dropEnd 1).toString.contains '\n'
    let inExtension := (s.drop 55).toString.contains '\n'
    if afterFlags && !ours && theirs.isSome then some "a final newline after the flags"
    else if inExtension && ours && theirs.isNone then some "a newline inside an extension"
    else none
  | _, _ => none

def hexChars : List Char := "0123456789abcdef".toList

def parentAlphabet : List Char := hexChars ++ ['-', ' ', '\t', 'F', 'x', '\n']

def genHex (width : Nat) : Gen String := do
  match ← Gen.below 6 with
  | 0 => return String.ofList (List.replicate width '0')
  | 1 => return String.ofList (List.replicate (width - 1) '0') ++ "1"
  | _ => return String.ofList (← Gen.list width (Gen.pick hexChars))

def genParent : Gen String := do
  let version ← Gen.pick ["00", "00", "00", "01", "fe", "ff", "0A"]
  let trace ← genHex 32
  let span ← genHex 16
  let flags ← Gen.pick ["00", "01", "03", "ff"]
  let ext ← Gen.pick ["", "", "", "-", "-ab", "-x-y", " ", "\t", "  -ab"]
  let lead ← Gen.pick ["", "", "", " ", "\t "]
  let core := lead ++ version ++ "-" ++ trace ++ "-" ++ span ++ "-" ++ flags ++ ext
  match ← Gen.below 6 with
  | 0 => Gen.mutate parentAlphabet core
  | 1 => return core ++ String.ofList (List.replicate (450 + (← Gen.below 20)) ' ')
  | _ => return core

def keyChars : List Char := "abcz09_-*/".toList

def genKey : Gen String := do
  match ← Gen.below 8 with
  | 0 =>
    let n ← Gen.pick [240, 241, 242]
    return "a" ++ String.ofList (← Gen.list n (Gen.pick keyChars)) ++ "@" ++
      (← Gen.pick ["v", "vendor", "abcdefghijklmn", "abcdefghijklmno", "9x"])
  | 1 => return "a" ++ String.ofList (← Gen.list (← Gen.pick [254, 255, 256]) (Gen.pick keyChars))
  | 2 => return (← Gen.pick ["0a", "A", "", "a b", "a@", "@b", "a@b@c", "é"])
  | _ => return (← Gen.pick ["a", "b", "rojo", "congo", "t9@x"]) ++
      String.ofList (← Gen.list (← Gen.below 4) (Gen.pick keyChars))

def valueChars : List Char := "az09 !+-<>~/.:".toList

def genValue : Gen String := do
  match ← Gen.below 6 with
  | 0 => return String.ofList (← Gen.list (← Gen.pick [255, 256, 257]) (Gen.pick valueChars)) ++ "z"
  | 1 => return (← Gen.pick ["", " ", "a ", "a,b", "a=b", "\t", "é"])
  | _ => return String.ofList (← Gen.list (1 + (← Gen.below 6)) (Gen.pick valueChars)) ++ "x"

def shortMember : Gen String := do
  return (← Gen.pick ["a", "b", "c", "k9", "t@v"]) ++ String.ofList (← Gen.list 2 (Gen.pick keyChars))
    ++ "=" ++ (← Gen.pick ["1", "x y", "~"])

/-- 32 or 33 members of long keys and values, filled to 8,192 characters, give or take one. -/
def longState : Gen String := do
  let n ← Gen.pick [32, 33]
  let members := (List.range n).map fun i => s!"k{i}=" ++ String.ofList (List.replicate 200 'v')
  let body := ",".intercalate members
  let pad := 8191 - min 8191 body.length
  return body ++ "," ++ s!"z=" ++ String.ofList (List.replicate (pad - min pad 3) 'é')

def genState : Gen String := do
  let n ← Gen.pick [0, 1, 2, 3, 5, 31, 32, 33]
  let members ← Gen.list n do
    match ← Gen.below 10 with
    | 0 => return ""
    | 1 => return "  "
    | _ => if n > 5 then shortMember else return (← genKey) ++ "=" ++ (← genValue)
  let seps ← Gen.list n (Gen.pick [",", ",", " , ", ",\t", " ,"])
  let body := String.join ((members.zip seps).map fun (m, s) => m ++ s)
  let lead ← Gen.pick [" ", "\t", "", "", ""]
  let body := lead ++ body
  match ← Gen.below 8 with
  | 0 => Gen.mutate (valueChars ++ keyChars ++ [',', '=', '@', '\t']) body
  | 1 =>
    let k ← genKey
    return body ++ k ++ "=a," ++ k ++ "=b"
  | 2 => return (← longState) ++ (← Gen.pick ["", "a", "ab", "é", "éé"])
  | _ => return body

def case : Gen Case := do
  if ← Gen.chance 50 then return text (← genParent) "traceparent"
  else return text (← genState) "tracestate"

def p0 : String := "00-0af7651916cd43dd8448eb211c80319c-b7ad6b7169203331-01"

def package : Package where
  name := "tracecontext"
  reference := .python "opentelemetry"
  answers := "tracecontext.jsonl"
  recorded := 250
  edges := [text p0 "traceparent", text (" " ++ p0 ++ "\t") "traceparent",
    text (p0 ++ "-ab") "traceparent", text ("01" ++ p0.drop 2 ++ "-ab") "traceparent",
    text ("ff" ++ p0.drop 2) "traceparent",
    text ("00-00000000000000000000000000000000-b7ad6b7169203331-01") "traceparent",
    text ("00-0af7651916cd43dd8448eb211c80319c-0000000000000000-01") "traceparent",
    text ("00-0AF7651916CD43DD8448EB211C80319C-B7AD6B7169203331-01") "traceparent",
    text (p0 ++ String.ofList (List.replicate 457 ' ')) "traceparent",
    text (p0 ++ String.ofList (List.replicate 458 ' ')) "traceparent",
    text "rojo=00f067aa0ba902b7,congo=t61rcWkgMzE" "tracestate",
    text "rojo=1, ,congo=2 ,\t" "tracestate", text "a=1,a=2" "tracestate",
    text "t@v=1" "tracestate", text "=1" "tracestate", text "a=" "tracestate",
    text "a= 1" "tracestate", text "a=1 2" "tracestate", text "" "tracestate",
    text ("a=1," ++ String.ofList (List.replicate 8188 ' ')) "tracestate",
    text ("a=1," ++ String.ofList (List.replicate 8189 ' ')) "tracestate"]
  case := case
  answer := answer
  known := known

def m (k v : String) : Option State.Member :=
  if hk : State.keyValid k.toList then
    if hv : State.valueValid v.toList then some ⟨k, v, hk, hv⟩ else none
  else none

def tests : List (String × Bool) :=
  [ ("trace context: W3C's example reads, and renders as given",
      (Parent.parse? p0).map Parent.render == some p0),
    ("trace context: a span is sampled by bit 0 of its flags",
      (Parent.parse? p0).map Parent.sampled == some true
        && (Parent.parse? (p0.dropEnd 2 |>.toString |> (· ++ "00"))).map Parent.sampled == some false),
    ("trace context: version 00 refuses an extension, a later version reads past it",
      (Parent.parse? (p0 ++ "-x")).isNone && (Parent.parse? ("01" ++ p0.drop 2 ++ "-x")).isSome),
    ("trace context: a traceparent past 512 characters is refused",
      (Parent.parse? (p0 ++ String.ofList (List.replicate 458 ' '))).isNone
        && (Parent.parse? (p0 ++ String.ofList (List.replicate 457 ' '))).isSome),
    ("trace context: tracestate's members read with the blanks around them dropped",
      (State.parse "rojo=1, ,congo=2 ,\t").members.map (fun m => (m.key, m.value))
        == [("rojo", "1"), ("congo", "2")]),
    ("trace context: a key twice, or 33 members, is no tracestate",
      (State.parse "a=1,a=2").members.isEmpty
        && (State.parse (",".intercalate ((List.range 33).map fun i => s!"k{i}=v"))).members.isEmpty
        && (State.parse (",".intercalate ((List.range 32).map fun i => s!"k{i}=v"))).members.length
          == 32),
    ("trace context: an id is read from exactly its bytes, and from no other number of them",
      (TraceId.ofBytes? ⟨Array.replicate 16 1⟩).isSome && (TraceId.ofBytes? ⟨Array.replicate 15 1⟩).isNone
        && (TraceId.ofBytes? ⟨Array.replicate 32 1⟩).isNone && (TraceId.ofBytes? ⟨Array.replicate 16 0⟩).isNone
        && (SpanId.ofBytes? ⟨Array.replicate 8 1⟩).isSome && (SpanId.ofBytes? ⟨Array.replicate 4 1⟩).isNone),
    ("trace context: tracestate fields are joined, and read only beside a traceparent that is",
      ((Trace.read (some p0) ["a=1", "b=2"]).map fun (_, st) => st.members.map (·.key)) == some ["a", "b"]
        && (Trace.read (some "00-bad") ["a=1"]).isNone && (Trace.read none ["a=1"]).isNone),
    ("trace context: a multi-tenant key reads, and a value may hold a blank inside",
      (m "t@v" "a b").isSome && (m "t@v" "a ").isNone && (m "@v" "a").isNone) ]

end Tests.Oracle.TraceContext
