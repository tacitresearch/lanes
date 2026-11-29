/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Oracle.Basic

/-! `MediaType.sniff` against WHATWG MIME Sniffing's examples and Go's `http.DetectContentType`. -/

namespace Tests.Oracle.Sniff

open Lanes
open Lanes.MediaType.Sniff (latin1)

def bytesOf (s : String) : ByteArray := ⟨(latin1 s).toArray⟩

def answer (c : Case) : Answer :=
  match c.op with
  | "sniff" => some (.str (MediaType.sniff c.input).format)
  | _ => none

def sniffs (s : String) : String := (MediaType.sniff (bytesOf s)).format

def tests : List (String × Bool) :=
  [ ("sniff: HTML after whitespace, in any case, then a space or >",
      sniffs " \n<html>" == "text/html" && sniffs "<HtMl " == "text/html" && sniffs "<!-- x" == "text/html"
        && sniffs "<htmlx" == "text/plain" && sniffs "<p>" == "text/html"),
    ("sniff: signatures",
      sniffs "%PDF-1.7" == "application/pdf" && sniffs "\x89PNG\x0D\x0A\x1A\x0A" == "image/png"
        && sniffs "RIFF\x01\x02\x03\x04WEBPVP8 " == "image/webp" && sniffs "\x1F\x8B\x08\x00" == "application/x-gzip"
        && sniffs "\x00\x00\x00\x18ftypmp42\x00\x00\x00\x00isommp41" == "video/mp4"),
    ("sniff: text unless a binary byte, else octet-stream",
      sniffs "" == "text/plain" && sniffs "plain text\r\n" == "text/plain"
        && sniffs "a\x00b" == "application/octet-stream" && sniffs "\x1Bx" == "text/plain"),
    ("sniff: only the resource header is read",
      (MediaType.sniff (bytesOf (String.ofList (List.replicate 1445 'a') ++ "\x00"))).format == "text/plain"
        && (MediaType.sniff (bytesOf (String.ofList (List.replicate 1444 'a') ++ "\x00"))).format
          == "application/octet-stream") ]

def signatures : List String :=
  ["%PDF-", "%!PS-Adobe-", "\xFE\xFF", "\xFF\xFE", "\xEF\xBB\xBF", "\x00\x00\x01\x00",
    "\x00\x00\x02\x00", "BM", "GIF87a", "GIF89a", "RIFF\x10\x00\x00\x00WEBPVP", "\x89PNG\x0D\x0A\x1A\x0A",
    "\xFF\xD8\xFF", "FORM\x00\x00\x00\x00AIFF", "ID3", "OggS\x00", "MThd\x00\x00\x00\x06",
    "RIFF\x00\x00\x00\x00AVI ", "RIFF\x24\x00\x00\x00WAVE", "\x1A\x45\xDF\xA3", "\x00\x01\x00\x00",
    "OTTO", "ttcf", "wOFF", "wOF2", "\x1F\x8B\x08", "PK\x03\x04", "Rar!\x1A\x07\x00",
    "Rar!\x1A\x07\x01\x00", "Rar \x1A\x07\x00", "\x00asm", "<?xml"]

def tags : List String :=
  ["<!DOCTYPE HTML", "<HTML", "<HEAD", "<SCRIPT", "<IFRAME", "<H1", "<DIV", "<FONT", "<TABLE", "<A",
    "<STYLE", "<TITLE", "<B", "<BODY", "<BR", "<P", "<!--", "<?xml", "<SVG", "<HTM"]

def word32 (n : Nat) : List UInt8 := [(n / 16777216 % 256).toUInt8, (n / 65536 % 256).toUInt8, (n / 256 % 256).toUInt8, (n % 256).toUInt8]

def byteList (maxLength : Nat) : Gen (List UInt8) := return (← Gen.bytes maxLength).toList

def textByte : Gen UInt8 := do
  if ← Gen.chance 3 then return (← Gen.below 32).toUInt8 else return (32 + (← Gen.below 95)).toUInt8

def flipCase (cs : List UInt8) : Gen (List UInt8) := cs.mapM fun b => do
  if 0x41 ≤ b && b ≤ 0x5A && (← Gen.chance 50) then return b + 32 else return b

def mp4Box : Gen (List UInt8) := do
  let brands ← Gen.list (← Gen.below 6) (Gen.pick ["mp41", "mp42", "isom", "avc1", "qt  ", "M4V ", "mp4x"])
  let body := latin1 "ftyp" ++ latin1 (← Gen.pick ["mp42", "isom", "qt  "]) ++ [0, 0, 0, 0]
    ++ (brands.flatMap latin1)
  let size ← if ← Gen.chance 20 then Gen.below 40 else pure (body.length + 4)
  return word32 size ++ body

def head : Gen (List UInt8) := do
  match ← Gen.below 12 with
  | 0 | 1 | 2 | 3 => return latin1 (← Gen.pick signatures)
  | 4 | 5 | 6 =>
    let ws ← Gen.list (← Gen.below 3) (Gen.pick [0x20, 0x09, 0x0A, 0x0C, 0x0D, 0x0B])
    let tag ← flipCase (latin1 (← Gen.pick tags))
    return ws ++ tag ++ [← Gen.pick [0x20, 0x3E, 0x3E, 0x2F, 0x61]]
  | 7 | 8 => mp4Box
  | 9 => return List.replicate 34 0 ++ latin1 "LP"
  | _ => return []

def tail : Gen (List UInt8) := do
  match ← Gen.below 6 with
  | 0 => byteList 40
  | 1 =>
    let n ← Gen.pick [500, 511, 512, 513, 600, 1440, 1444, 1445, 1446, 1500]
    let text := List.replicate n 0x61
    if ← Gen.chance 70 then return text ++ [← Gen.pick [0x00, 0x01, 0x1B, 0x0B]] else return text
  | _ => Gen.list (← Gen.below 60) textByte

def case : Gen Case := do
  let bytes := (← head) ++ (← tail)
  let bytes ← if ← Gen.chance 10 then
      let i ← Gen.below (bytes.length + 1)
      pure (bytes.take i ++ (← byteList 2) ++ bytes.drop (i + 1))
    else pure bytes
  return ⟨"sniff", ⟨bytes.toArray⟩⟩

def stripParams (go : Answer) : Answer :=
  go.map fun j => match j with
    | .str s => .str ((s.splitOn ";").headD s)
    | j => j

def known (c : Case) (go : Answer) : Option String :=
  let go := stripParams go
  if answer c == go then some "Go adds a charset to text types; WHATWG's have no parameters"
  else if answer ⟨c.op, c.input.extract 0 512⟩ == go then
    some "Go reads 512 bytes; WHATWG's resource header is 1445"
  else if c.input.size < 4 && ["\xFE\xFF", "\xFF\xFE", "\xEF\xBB\xBF"].any (fun b => (latin1 b).isPrefixOf c.input.toList) then
    some "Go matches a byte order mark only in a body of four bytes or more; WHATWG's patterns are its bytes"
  else if MediaType.Sniff.mp4 (c.input.extract 0 1445).toList && (c.input.toList.take 4 |> MediaType.Sniff.word32) ≤ 8 then
    some "WHATWG checks an MP4's major brand whatever its box's size; Go only within the box"
  else none

def package : Package where
  name := "sniff"
  edges := ["", "<html>", " <HTML ", "<htmlx", "<?xml ", "%PDF-", "\xFE\xFF", "\xEF\xBB\xBF",
      "\xEF\xBB\xBFabc", "\xFE\xFF\x18", "RIFF\x00\x00\x00\x00WEBPVP", "\x00\x00\x00\x08ftypmp42",
      "\x00\x00\x00\x00ftypmp42", "\x00\x00\x00\x14ftypisom\x00\x00\x00\x00mp41",
      "Rar \x1A\x07\x00", "Rar!\x1A\x07\x00", "a\x00", "\x1B"].map fun s => ⟨"sniff", bytesOf s⟩
  case := case
  answer := answer
  known := known

end Tests.Oracle.Sniff
