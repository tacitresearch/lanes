/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Tests.Gate
import Lanes.Testing.Http

/-!
Compression (`Lanes/Lib/Compress/`, `Lanes/Web/Http/Compress.lean`): the checksums against their
definitions and published values; what the encoder writes read back, on data of many sizes and
kinds; a stream that would decode to more than its bound refused early; which responses the
server compresses; and over a socket, a server that compresses and the client that reads it.
-/

namespace Tests.Compress

open Lanes Lanes.Http Std Std.Async

instance {ε α : Type} [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

def page (n : Nat) : ByteArray :=
  (String.join ((List.range n).map fun i =>
    s!"<li class=\"item\"><a href=\"/items/{i}\">Item {i}</a> of the list</li>\n")).toUTF8

/-- Bytes that compress badly: a linear congruential sequence. -/
def noise (n : Nat) : ByteArray :=
  ⟨((List.range n).foldl (fun (acc, x) _ => (acc.push (x >>> 16).toUInt8, (x * 1103515245 + 12345) % 2147483648))
    ((#[] : Array UInt8), 7)).1⟩

def samples : List ByteArray :=
  [.empty, "a".toUTF8, "abcabcabcabcabcabcabc".toUTF8, page 1, page 500, page 3000, noise 1000,
    noise 65534, noise 65535, noise 65536, noise 70000, noise 131070, noise 131071,
    ⟨Array.replicate 100000 0⟩, ⟨Array.replicate 300 7⟩ ++ noise 40000 ++ page 50]

def roundTrips (data : ByteArray) : Bool :=
  Inflate.inflate data.size (Deflate.compress data) == .ok data
    && Inflate.inflate data.size (Deflate.stored data) == .ok data
    && Gzip.decompress data.size (Gzip.compress data) == .ok data
    && Zlib.decompress data.size (Zlib.compress data) == .ok data

def tests : List (String × Bool) :=
  let bomb := Gzip.compress ⟨Array.replicate 2000000 0⟩
  let big : Response := { headers := [("content-type", "text/html; charset=utf-8"), ("etag", "\"v1\"")]
                          body := page 100 }
  let c : Compression := {}
  [ ("compress: CRC-32 and Adler-32 of the published check values",
      Crc32.hash "123456789".toUTF8 == 0xCBF43926 && Crc32.hash .empty == 0
        && Adler32.hash "Wikipedia".toUTF8 == 0x11E60398 && Adler32.hash .empty == 1),
    ("compress: the CRC-32 table is the bitwise definition, byte by byte and on long input",
      (List.range 256).all (fun b => Crc32.hash ⟨#[b.toUInt8]⟩ == Crc32.bitwise ⟨#[b.toUInt8]⟩)
        && Crc32.hash (noise 5000) == Crc32.bitwise (noise 5000)),
    ("compress: Adler-32 past 5552 bytes, where its sums are reduced",
      Adler32.hash ⟨Array.replicate 100000 255⟩ == 0x149A302C),
    ("compress: zlib's two bytes of header are read before the stream is: one that is no header says so",
      Zlib.decompress 10 ⟨#[0, 0]⟩ == .error (.invalid "zlib header")
        && Zlib.decompress 10 ⟨#[0x78]⟩ == .error .truncated),
    ("compress: every sample reads back, raw, stored, gzip and zlib",
      samples.all roundTrips),
    ("compress: text compresses to well under a third, noise is stored",
      (Deflate.compress (page 3000)).size * 3 < (page 3000).size
        && (Deflate.compress (noise 70000)).size ≤ 70000 + 10),
    ("compress: a stream that decodes past its bound is refused, a byte too few",
      Gzip.decompress 1999999 bomb == .error .tooLarge
        && Gzip.decompress 2000000 bomb == .ok ⟨Array.replicate 2000000 0⟩),
    ("compress: stored blocks and literals are refused a byte past the bound, and read at it",
      [1, 65535, 65536, 131070].all (fun n =>
          Inflate.inflate (n - 1) (Deflate.stored (noise n)) == .error .tooLarge
            && Gzip.decompress (n - 1) (Gzip.compress (noise n)) == .error .tooLarge
            && Gzip.decompress n (Gzip.compress (noise n)) == .ok (noise n))
        && Inflate.inflate 299 (Deflate.fixed (noise 300)) == .error .tooLarge
        && Inflate.inflate 300 (Deflate.fixed (noise 300)) == .ok (noise 300)),
    ("compress: a stored stream ends at its last block, 5 bytes for each 65535 or part",
      [(0, 1), (1, 1), (65534, 1), (65535, 1), (65536, 2), (131070, 2), (131071, 3)].all
        fun (n, blocks) => (Deflate.stored (noise n)).size == n + 5 * blocks
          && Deflate.storedSize n == n + 5 * blocks),
    ("compress: no sample is written larger than its stored blocks",
      samples.all fun x => (Deflate.compress x).size ≤ (Deflate.stored x).size),
    ("compress: the bound is over all the members of a gzip body",
      let two := Gzip.compress "ab".toUTF8 ++ Gzip.compress "cd".toUTF8
      let big := Gzip.compress (noise 65535)
      Gzip.decompress 3 two == .error .tooLarge && Gzip.decompress 4 two == .ok "abcd".toUTF8
        && Gzip.decompress 65535 (big ++ big) == .error .tooLarge
        && Gzip.decompress 131069 (big ++ big) == .error .tooLarge
        && (Gzip.decompress 131070 (big ++ big)).isOk),
    ("compress: a gzip body with two members reads as both",
      Gzip.decompress 100 (Gzip.compress "ab".toUTF8 ++ Gzip.compress "cd".toUTF8)
        == .ok "abcd".toUTF8),
    ("compress: refused: a bad checksum, a wrong size, garbage after a member, a cut stream",
      let g := Gzip.compress (page 10)
      let flip (i : Nat) := g.set! i (g[i]! ^^^ 1)
      (Gzip.decompress 10000 (flip (g.size - 5))).isOk == false
        && (Gzip.decompress 10000 (flip (g.size - 1))).isOk == false
        && (Gzip.decompress 10000 (g ++ ⟨#[0]⟩)).isOk == false
        && (Gzip.decompress 10000 (g.extract 0 (g.size - 1))).isOk == false),
    ("compress: Accept-Encoding: gzip named, by x-gzip or *, and not at q=0",
      accepts "gzip" && accepts "deflate, gzip;q=0.5" && accepts "x-gzip" && accepts "*"
        && accepts "GZIP ; Q=1" && !accepts "gzip;q=0" && !accepts "identity"
        && !accepts "*;q=0" && !accepts "gzip;q=0.0, *" && !accepts ""),
    ("compress: a page is compressed for a client that takes gzip, its ETag made weak",
      let r := c.respond (some "gzip, br") big
      r.header? "content-encoding" == some "gzip"
        && r.header? "vary" == some "Accept-Encoding"
        && r.header? "etag" == some "W/\"v1\""
        && Gzip.decompress 1000000 r.body == .ok big.body),
    ("compress: not for a client that does not take it, but it says Vary",
      let r := c.respond none big
      r.body == big.body && r.header? "vary" == some "Accept-Encoding"
        && (r.header? "content-encoding").isNone),
    ("compress: not a small body, an image, an encoded body, a 304, or no-transform",
      let same (r : Response) := c.respond (some "gzip") r == r
      same { big with body := "short".toUTF8 }
        && same { big with headers := [("content-type", "image/png")] }
        && same { big with headers := big.headers ++ [("content-encoding", "br")] }
        && same { big with status := 304 }
        && same { big with headers := big.headers ++ [("cache-control", "public, no-transform")] }),
    ("compress: the client decodes gzip and deflate, both zlib's and raw, within its bound",
      let r (enc : String) (body : ByteArray) : Response :=
        { headers := [("content-encoding", enc), ("content-length", "1")], body }
      ((decode 10000 (r "gzip" (Gzip.compress (page 20)))).map (·.body)) == .ok (page 20)
        && ((decode 10000 (r "deflate" (Zlib.compress (page 20)))).map (·.body)) == .ok (page 20)
        && ((decode 10000 (r "deflate" (Deflate.compress (page 20)))).map (·.body)) == .ok (page 20)
        && ((decode 10000 (r "gzip" (Gzip.compress (page 20)))).map (·.headers)) == .ok []
        && (decode 100 (r "gzip" (Gzip.compress (page 20)))).isOk == false) ]

def bigBridge : Bridge Tests.Gate.echoSig where
  decode _ r :=
    if r.path == ["page"] then .error { headers := [("content-type", "text/html")], body := page 200 }
    else .ok 0
  encode id := some (id, .text "ok")

/-- A server that compresses, and the client that reads it. -/
def live : IO (List (String × Bool)) := do
  let server ← Lanes.Testing.served (.actors (Server.system Tests.Gate.echo) bigBridge)
      { port := 0, compression := some {} }
  let some port := server.port | return [("compress: the server reports its port", false)]
  let raw ← Client.fetch port
    { method := .get, path := ["page"], headers := [("accept-encoding", "gzip")] }
  let plain ← Client.fetch port
    { method := .get, path := ["page"], headers := [("accept-encoding", "identity")] }
  let decoded ← Client.fetch port { method := .get, path := ["page"] }
  let undecoded ← Client.fetch port { method := .get, path := ["page"] } { acceptGzip := false }
  server.stop.block
  return [
    ("compress: over a socket, a client that takes gzip gets it",
      raw.header? "content-encoding" == some "gzip"
        && raw.header? "vary" == some "Accept-Encoding"
        && raw.body.size * 3 < plain.body.size
        && Gzip.decompress 1000000 raw.body == .ok (page 200)),
    ("compress: one that does not gets the page as it is",
      (plain.header? "content-encoding").isNone && plain.body == page 200),
    ("compress: the client asks for gzip and decodes it, unless told not to",
      decoded.body == page 200 && (decoded.header? "content-encoding").isNone
        && undecoded.body == page 200) ]

end Tests.Compress
