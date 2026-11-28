/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.MediaType

/-!
The type of a body by its first bytes: WHATWG MIME Sniffing's rules for a resource of unknown
type (§7.1, with scripts allowed), over its resource header, the first 1445 bytes (§5.2). An
upload can be checked against the type it claims with it.

As Go's `http.DetectContentType`, beside the standard: fonts and WebAssembly have their
signatures too, RAR is RAR Labs' signature (whatwg/mimesniff#63), a WebM is its EBML header
alone, and an MP3 without an ID3 tag is not looked for, since a frame header is two bytes that
much binary data holds. The types have no parameters, as the standard gives them.
-/

@[expose] public section

namespace Lanes.MediaType.Sniff

def headerBytes_max : Nat := 1445

/-- The bytes of a string whose characters are all below 256. -/
def latin1 (s : String) : List UInt8 := s.toList.map (·.toNat.toUInt8)

def whitespace (b : UInt8) : Bool := b == 0x09 || b == 0x0A || b == 0x0C || b == 0x0D || b == 0x20

def tagEnd (b : UInt8) : Bool := b == 0x20 || b == 0x3E

def binary (b : UInt8) : Bool := b ≤ 0x08 || b == 0x0B || (0x0E ≤ b && b ≤ 0x1A) || (0x1C ≤ b && b ≤ 0x1F)

/-- §4: the data starts with `pattern` where `mask` has its bits set. -/
def masked (pattern mask : List UInt8) (data : List UInt8) : Bool :=
  pattern.length ≤ data.length && ((pattern.zip mask).zip data).all fun ((p, m), d) => d &&& m == p

def exact (pattern : String) (data : List UInt8) : Bool := (latin1 pattern).isPrefixOf data

/-- A pattern whose `0x00` bytes, written `_`, match any byte. -/
def holes (pattern : String) (data : List UInt8) : Bool :=
  masked ((latin1 pattern).map fun b => if b == 0x5F then 0 else b)
    ((latin1 pattern).map fun b => if b == 0x5F then 0 else 0xFF) data

/-- An HTML tag, after any whitespace, in any case, and then a space or `>`. -/
def html (tag : String) (data : List UInt8) : Bool :=
  let data := data.dropWhile whitespace
  let tag := latin1 tag
  masked tag (tag.map fun b => if 0x41 ≤ b && b ≤ 0x5A then 0xDF else 0xFF) data
    && (data.drop tag.length).head?.any tagEnd

def word32 : List UInt8 → Nat
  | a :: b :: c :: d :: _ => ((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat
  | _ => 0

/-- §6.2.1: an `ftyp` box whose major brand, or a compatible brand, starts with `mp4`. -/
def mp4 (data : List UInt8) : Bool :=
  let size := word32 data
  12 ≤ data.length && size ≤ data.length && size % 4 == 0 && exact "ftyp" (data.drop 4)
    && (exact "mp4" (data.drop 8)
      || ((List.range ((size - 16) / 4)).any fun i => exact "mp4" (data.drop (16 + 4 * i))))

private def of (type subtype : String) : MediaType := { type, subtype }

/-- The signatures in the order they are tried; the first that matches decides. -/
@[no_expose] def signatures : List ((List UInt8 → Bool) × MediaType) :=
  (["<!DOCTYPE HTML", "<HTML", "<HEAD", "<SCRIPT", "<IFRAME", "<H1", "<DIV", "<FONT", "<TABLE",
      "<A", "<STYLE", "<TITLE", "<B", "<BODY", "<BR", "<P", "<!--"].map fun tag =>
    (html tag, of "text" "html")) ++
  [ (fun d => exact "<?xml" (d.dropWhile whitespace), of "text" "xml"),
    (exact "%PDF-", of "application" "pdf"),
    (exact "%!PS-Adobe-", of "application" "postscript"),
    (exact "\xFE\xFF", of "text" "plain"), (exact "\xFF\xFE", of "text" "plain"),
    (exact "\xEF\xBB\xBF", of "text" "plain"),
    (exact "\x00\x00\x01\x00", of "image" "x-icon"), (exact "\x00\x00\x02\x00", of "image" "x-icon"),
    (exact "BM", of "image" "bmp"), (exact "GIF87a", of "image" "gif"),
    (exact "GIF89a", of "image" "gif"), (holes "RIFF____WEBPVP", of "image" "webp"),
    (exact "\x89PNG\x0D\x0A\x1A\x0A", of "image" "png"), (exact "\xFF\xD8\xFF", of "image" "jpeg"),
    (holes "FORM____AIFF", of "audio" "aiff"), (exact "ID3", of "audio" "mpeg"),
    (exact "OggS\x00", of "application" "ogg"), (exact "MThd\x00\x00\x00\x06", of "audio" "midi"),
    (holes "RIFF____AVI ", of "video" "avi"), (holes "RIFF____WAVE", of "audio" "wave"),
    (mp4, of "video" "mp4"), (exact "\x1A\x45\xDF\xA3", of "video" "webm"),
    (fun d => exact "LP" (d.drop 34), of "application" "vnd.ms-fontobject"),
    (exact "\x00\x01\x00\x00", of "font" "ttf"), (exact "OTTO", of "font" "otf"),
    (exact "ttcf", of "font" "collection"), (exact "wOFF", of "font" "woff"),
    (exact "wOF2", of "font" "woff2"),
    (exact "\x1F\x8B\x08", of "application" "x-gzip"), (exact "PK\x03\x04", of "application" "zip"),
    (exact "Rar!\x1A\x07\x00", of "application" "x-rar-compressed"),
    (exact "Rar!\x1A\x07\x01\x00", of "application" "x-rar-compressed"),
    (exact "\x00asm", of "application" "wasm"),
    (fun d => !d.any binary, of "text" "plain") ]

end Sniff

/-- The type WHATWG's sniffing gives a body, from its first `Sniff.headerBytes_max` bytes;
`application/octet-stream` when no signature matches and it holds binary bytes. -/
def sniff (body : ByteArray) : MediaType :=
  let header := (body.extract 0 Sniff.headerBytes_max).toList
  ((Sniff.signatures.find? fun (test, _) => test header).map (·.2)).getD
    { type := "application", subtype := "octet-stream" }

end Lanes.MediaType
