/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-!
What a request costs a connection of the HTTP server, and a response the HTTP client, when its
bytes come in many pieces. The other side chooses the pieces, so a message must cost time linear
in its bytes however it is cut: a reader that read it again from its start at each piece would
take time quadratic in them. No functional test notices: it only shows as time. So these measure
time, with a wide margin.
-/

namespace Tests.HttpPieces

open Lanes Lanes.Http Lanes.Http.Conn

def filler (n : Nat) (b : UInt8) : ByteArray := ByteArray.mk (Array.replicate n b)

/-- A head of `size` bytes that the reader takes: half of it the request line, as far as
`line_max` allows, and the rest one field after `fields`. -/
def head (size : Nat) (fields : String := "") : ByteArray :=
  let pad := size - (32 + fields.utf8ByteSize)
  let target := min (pad / 2) 8178
  "GET /".toUTF8 ++ filler target 97 ++ (" HTTP/1.1\r\nHost: h\r\n" ++ fields ++ "X: ").toUTF8
    ++ filler (pad - target) 98 ++ "\r\n\r\n".toUTF8

/-- A request with a head of `size` bytes and a body of `count` chunks of `each` bytes. -/
def chunked (size count each : Nat) : ByteArray :=
  let chunk := (String.ofList (Nat.toDigits 16 each) ++ "\r\n").toUTF8 ++ filler each 99 ++ "\r\n".toUTF8
  (List.range count).foldl (fun acc _ => acc ++ chunk) (head size "Transfer-Encoding: chunked\r\n")
    ++ "0\r\n\r\n".toUTF8

/-- The requests a connection hands on of `bytes`, received `piece` bytes at a time. -/
@[noinline] def submits (bytes : ByteArray) (piece : Nat) : Nat := Id.run do
  let mut c : Conn := {}
  let mut count := 0
  let mut i := 0
  while i < bytes.size do
    let (c', actions) := c.step {} 0 (.received (bytes.extract i (i + piece)))
    c := c'
    count := count + actions.countP (· matches .submit ..)
    i := i + piece
  return count

/-- Nanoseconds `run` takes, the fastest of three runs; `none` if a run did not hold. -/
def fastest (run : Unit → Bool) : IO (Option Nat) := do
  let mut best := none
  for _ in [0:3] do
    let t0 ← IO.monoNanosNow
    let held := run ()
    let elapsed := (← IO.monoNanosNow) - t0
    if !held then return none
    best := some (min (best.getD elapsed) elapsed)
  return best

/-- Nanoseconds to receive `bytes` in pieces of `piece` bytes; `none` if a run did not hand on
one request. -/
def cost (bytes : ByteArray) (piece : Nat) : IO (Option Nat) :=
  fastest fun _ => submits bytes piece == 1

def ms : Option Nat → String
  | some ns => s!"{ns / 1000000}.{ns / 100000 % 10}{ns / 10000 % 10} ms"
  | none => "no request"

/-- `cost` is at most `bound`, of runs that each handed on their request. -/
def atMost (cost bound : Option Nat) : Bool :=
  match cost, bound with
  | some cost, some bound => cost ≤ bound
  | _, _ => false

def margin_ns : Nat := 50000000

/-- A response with a field of `pad` bytes after `fields` in its head. -/
def response (pad : Nat) (fields : String) (body : ByteArray) : ByteArray :=
  ("HTTP/1.1 200 OK\r\n" ++ fields ++ "X: ").toUTF8 ++ filler pad 98 ++ "\r\n\r\n".toUTF8 ++ body

def chunks (count each : Nat) : ByteArray :=
  let chunk := (String.ofList (Nat.toDigits 16 each) ++ "\r\n").toUTF8 ++ filler each 99 ++ "\r\n".toUTF8
  (List.range count).foldl (fun acc _ => acc ++ chunk) .empty

/-- Whether a client that keeps what it has seen reads a response of `bytes`, received a byte at
a time. -/
@[noinline] def answered (body : Bool) (bytes : ByteArray) : Bool := Id.run do
  let mut received := ByteArray.empty
  let mut seen := Response.Seen.start
  let mut reading : Reading Response := .more
  for i in [0:bytes.size] do
    received := received.push bytes[i]!
    (reading, seen) := Response.resume body bytes.size received false seen
  return reading matches .done (some _)

def clientCost (bytes : ByteArray) (body := true) : IO (Option Nat) := fastest fun _ => answered body bytes

def clientTests : IO (List (String × Bool)) := do
  let empty := "Content-Length: 0\r\n"
  let coded := "Transfer-Encoding: chunked\r\n"
  let smallHead ← clientCost (response 16384 empty .empty)
  let largeHead ← clientCost (response 65536 empty .empty)
  let smallOnly ← clientCost (response 16384 empty .empty) (body := false)
  let largeOnly ← clientCost (response 65536 empty .empty) (body := false)
  IO.eprintln s!"pieces: a response's head of 65536 bytes takes a client {ms largeHead} a byte at a time, and {ms largeOnly} after HEAD; one of 16384 bytes takes {ms smallHead}, and {ms smallOnly}"
  let length := "Content-Length: 65536\r\n"
  let short ← clientCost (response 64 length (filler 65536 99))
  let long ← clientCost (response 16384 length (filler 65536 99))
  IO.eprintln s!"pieces: a response's body of 65536 bytes takes a client {ms short} a byte at a time after a head of 64 bytes and {ms long} after one of 16384"
  let few ← clientCost (response 64 coded (chunks 1024 1 ++ "0\r\n\r\n".toUTF8))
  let many ← clientCost (response 64 coded (chunks 4096 1 ++ "0\r\n\r\n".toUTF8))
  IO.eprintln s!"pieces: a response's body of 4096 chunks of a byte takes a client {ms many} a byte at a time; one of 1024 chunks takes {ms few}"
  let smallTrailer ← clientCost (response 64 coded ("0\r\nX: ".toUTF8 ++ filler 16384 98 ++ "\r\n\r\n".toUTF8))
  let largeTrailer ← clientCost (response 64 coded ("0\r\nX: ".toUTF8 ++ filler 65536 98 ++ "\r\n\r\n".toUTF8))
  IO.eprintln s!"pieces: a response's trailer of 65536 bytes takes a client {ms largeTrailer} a byte at a time; one of 16384 bytes takes {ms smallTrailer}"
  return [("pieces: a response's head received a byte at a time costs a client time linear in its bytes, after HEAD too",
      atMost largeHead ((8 * · + margin_ns) <$> smallHead)
        && atMost largeOnly ((8 * · + margin_ns) <$> smallOnly)),
    ("pieces: a byte of a response's body costs a client the same after a long head as after a short one",
      atMost long (do pure ((← smallHead) + 8 * (← short) + margin_ns))),
    ("pieces: a response's chunked body received a byte at a time costs a client time linear in its bytes",
      atMost many ((8 * · + margin_ns) <$> few)),
    ("pieces: a response's trailer received a byte at a time costs a client time linear in its bytes",
      atMost largeTrailer ((8 * · + margin_ns) <$> smallTrailer))]

def tests : IO (List (String × Bool)) := do
  let small := head 4096
  let large := head 16384
  let whole ← cost large large.size
  let smallBytes ← cost small 1
  let largeBytes ← cost large 1
  IO.eprintln s!"pieces: a head of {large.size} bytes takes {ms whole} in one piece and {ms largeBytes} a byte at a time; one of {small.size} bytes takes {ms smallBytes} a byte at a time"
  let few := chunked 64 256 64
  let many := chunked 64 1024 64
  let bodyWhole ← cost many many.size
  let fewBytes ← cost few 1
  let manyBytes ← cost many 1
  IO.eprintln s!"pieces: a body of 1024 chunks, {many.size} bytes with its head, takes {ms bodyWhole} in one piece and {ms manyBytes} a byte at a time; one of 256 chunks, {few.size} bytes, takes {ms fewBytes} a byte at a time"
  let long := chunked 16384 256 64
  let longBytes ← cost long 1
  IO.eprintln s!"pieces: the body of 256 chunks after a head of 16384 bytes, {long.size} bytes in all, takes {ms longBytes} a byte at a time"
  -- Four times the bytes: linear is four times the time, quadratic sixteen.
  return (← clientTests) ++ [("pieces: a head received a byte at a time costs time linear in its bytes",
      atMost largeBytes ((8 * · + margin_ns) <$> smallBytes)),
    ("pieces: a chunked body received a byte at a time costs time linear in its bytes",
      atMost manyBytes ((8 * · + margin_ns) <$> fewBytes)),
    ("pieces: a byte of a chunked body costs the same after a long head as after a short one",
      atMost longBytes (do pure ((← largeBytes) + 8 * (← fewBytes) + margin_ns)))]

end Tests.HttpPieces
