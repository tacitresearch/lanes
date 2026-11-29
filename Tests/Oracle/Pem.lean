/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Oracle.Basic

/-! `Lanes.Pem` against RFC 7468's examples and against Go's `encoding/pem`. -/

namespace Tests.Oracle.Pem

open Lanes Lanes.Pem

def block (label : String) (bytes : ByteArray) (rest : String) : Json :=
  Json.mkObj [("type", (label : Json)), ("bytes", (Bytes.hex bytes : Json)),
    ("headers", Json.num (0 : Nat)), ("rest", (rest : Json))]

def read? (s : String) : Option (String × List UInt8 × String) :=
  (decode s).map fun (b, rest) => (b.label, b.bytes.data.toList, rest)

/-- After RFC 7468 §5.1's certificate, cut short: CR LF, blanks and text around the block. -/
def cert : String :=
  "Subject: CN=Atlantis\n-----BEGIN CERTIFICATE-----\r\nMIIBmTCCAUegAwIBAgIBKjAJBgUrDgMCHQUAMBMx  \r\n" ++
  "  EaMBYGA1UEAxMIQXRsYW50aXMwAA\r\n-----END CERTIFICATE----- \r\nafter"

def tests : List (String × Bool) :=
  [ ("pem: writes as Go does", write "X" ⟨#[1, 2, 3]⟩ == "-----BEGIN X-----\nAQID\n-----END X-----\n"
      && write "EMPTY" .empty == "-----BEGIN EMPTY-----\n-----END EMPTY-----\n"),
    ("pem: skips text before the block, reads CR LF and blanks, returns what follows",
      (read? cert).map (fun (l, _, r) => (l, r)) == some ("CERTIFICATE", "after")),
    ("pem: refused: no END, a different END, headers, Base64 with unused bits set",
      ["-----BEGIN X-----\nAQID\n", "-----BEGIN X-----\nAQID\n-----END Y-----\n",
        "-----BEGIN X-----\nProc-Type: 4,ENCRYPTED\n\nAQID\n-----END X-----\n",
        "-----BEGIN X-----\nAQJ=\n-----END X-----\n"].all fun s => (decode s).isNone),
    ("pem: a public key's PEM reads back", (read? (write "PUBLIC KEY" ⟨#[0x30, 0x0]⟩ ++ "x")) ==
      some ("PUBLIC KEY", [0x30, 0], "x")) ]

def answer (c : Case) : Answer :=
  match c.op with
  | "decode" => (String.fromUTF8? c.input).bind decode |>.map fun (b, rest) => block b.label b.bytes rest
  | "encode" =>
    let i := (c.input.data.toList.idxOf 10)
    (String.fromUTF8? (c.input.extract 0 i)).map fun label =>
      .str (write label (c.input.extract (i + 1) c.input.size))
  | _ => none

def labels : List String := ["CERTIFICATE", "PUBLIC KEY", "RSA PRIVATE KEY", "X", "", "A-B", "-", "a b "]

def alphabet : List Char := "AQIDBEZz09+/= \t\r\n-:BEGINDX".toList

def case : Gen Case := do
  let label ← Gen.pick labels
  let bytes ← Gen.bytes 100
  match ← Gen.below 5 with
  | 0 => return ⟨"encode", label.toUTF8 ++ ⟨#[10]⟩ ++ bytes⟩
  | 1 => return text ((← Gen.text alphabet 6) ++ write label bytes ++ (← Gen.text alphabet 6)) "decode"
  | 2 | 3 => return text (← Gen.mutate alphabet (write label bytes)) "decode"
  | _ => return text (write label bytes ++ write (← Gen.pick labels) (← Gen.bytes 10)) "decode"

/-- Go reads RFC 1421's headers, `Name: value` lines after the BEGIN line. -/
def readsHeaders (go : Answer) : Bool :=
  match go with
  | some j => (j.getObjValD "headers") != Json.num (0 : Nat)
  | none => false

/-- Go goes on to the next BEGIN line when a block does not read. -/
def readsNext (go : Answer) : Nat → List Char → Bool
  | 0, _ => false
  | fuel + 1, chars => match findBegin [] chars with
    | some (_, rest) => answer (text (String.ofList rest) "decode") == go || readsNext go fuel rest
    | none => false

/-- Go's Base64 does not check that the unused bits of the last character are zero. -/
def uncheckedBits (c : Case) (go : Answer) : Bool :=
  match String.fromUTF8? c.input, go with
  | some s, some j =>
    match findBegin [] s.toList with
    | some (label, rest) => match body (endLine label) [] [] rest,
        (j.getObjValD "bytes").getStr?.toOption.bind Bytes.unhex? with
      | some (text, _), some bytes =>
        let spelled := (Base64.encode .std bytes).toList
        let last := (spelled.filter (· ≠ '=')).length - 1
        text != spelled && text.length == spelled.length &&
          (text.zip spelled).zipIdx.all fun ((a, b), i) => a == b || i == last
      | _, _ => false
    | none => false
  | _, _ => false

def package : Package where
  name := "pem"
  edges := [text cert "decode", text "-----BEGIN -----\n-----END -----\n" "decode",
    text "-----BEGIN X-----\nAQID\n-----END X-----" "decode", text "-----BEGIN X-----" "decode",
    text "-----BEGIN X-----\n\nAQID\n-----END X-----\n" "decode",
    text "-----BEGIN X-----\nAQID\n-----END Y-----\n-----BEGIN Y-----\nAQID\n-----END Y-----\n" "decode",
    text "-----BEGIN X-----\nProc-Type: 4,ENCRYPTED\n\nAQID\n-----END X-----\n" "decode",
    text "-----BEGIN X-----\nAQIE\n-----END X-----\n" "decode", ⟨"encode", "X\n".toUTF8⟩]
  case := case
  answer := answer
  known c go :=
    if readsHeaders go then some "Go reads RFC 1421's headers"
    else if readsNext go c.input.size ((String.fromUTF8? c.input).map String.toList |>.getD []) then some "Go goes on to the next BEGIN line when a block does not read"
    else if uncheckedBits c go then some "Go's Base64 does not check the unused bits"
    else none

end Tests.Oracle.Pem
