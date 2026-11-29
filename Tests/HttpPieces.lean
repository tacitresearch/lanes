/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Std.Internal.UV.System
import Tests.HttpClient

/-!
What a request costs a connection of the HTTP server, and a response the HTTP client, received a
byte at a time: the bytes looked at and the buffers copied, counted and not timed.
-/

namespace Tests.HttpPieces

open Lanes Lanes.Http Lanes.Http.Conn

deriving instance DecidableEq for Lanes.Http.Conn

def filler (n : Nat) (b : UInt8) : ByteArray := ByteArray.mk (Array.replicate n b)

def chunks (count each : Nat) : ByteArray :=
  let chunk := (String.ofList (Nat.toDigits 16 each) ++ "\r\n").toUTF8 ++ filler each 99 ++ "\r\n".toUTF8
  (List.range count).foldl (fun acc _ => acc ++ chunk) .empty

def requestHead (target pad : Nat) (fields : String := "") : ByteArray :=
  "GET /".toUTF8 ++ filler target 97 ++ (" HTTP/1.1\r\nHost: h\r\n" ++ fields ++ "X: ").toUTF8
    ++ filler pad 98 ++ "\r\n\r\n".toUTF8

def request (target pad count each : Nat) : ByteArray :=
  requestHead target pad "Transfer-Encoding: chunked\r\n" ++ chunks count each ++ "0\r\n\r\n".toUTF8

def responseHead (pad : Nat) (fields : String) : ByteArray :=
  ("HTTP/1.1 200 OK\r\n" ++ fields ++ "X: ").toUTF8 ++ filler pad 98 ++ "\r\n\r\n".toUTF8

structure Receiver (σ α : Type) where
  start : σ
  receive : σ → ByteArray → σ × α
  buffer : σ → ByteArray
  withBuffer : ByteArray → σ → σ
  /-- What may be read of the buffer at the next byte, unless it makes a head or a message whole. -/
  looks : σ → List (Nat × Nat)
  same : σ × α → σ × α → Bool
  whole : α → Bool

def server (cfg : Config := {}) : Receiver Conn (List Action) where
  start := {}
  receive c piece := c.step cfg 0 (.received piece)
  buffer := (·.buffer)
  withBuffer buffer c := { c with buffer }
  looks c := match c.seen with
    | .head scan => [(scan.line, scan.line + 2), (max scan.line scan.blank, c.buffer.size)]
    | .chunks _ reached =>
      match Request.chunkSize c.buffer reached.pos with
      | .done size start => [(reached.pos, start), (start + size, c.buffer.size)]
      | .more | .refuse _ => [(reached.pos, c.buffer.size)]
  same a b := a.2 == b.2 && { a.1 with buffer := .empty } == { b.1 with buffer := .empty }
  whole actions := actions.countP (· matches .submit ..) == 1

def client (body : Bool := true) : Receiver Response.Reader (Reading Response) where
  start := {}
  receive reader piece :=
    let (reading, reader) := reader.receive body 16777216 piece false
    (reader, reading)
  buffer := (·.received)
  withBuffer received reader := { reader with received }
  looks reader := HttpClient.looks reader.received reader.seen
  same a b := a.2 == b.2 && a.1.seen == b.1.seen
  whole reading := reading matches .done (some _)

def forgetful : Receiver Conn (List Action) :=
  { server with receive c piece := server.receive { c with seen := .head {} } piece }

def forgetfulClient : Receiver Response.Reader (Reading Response) :=
  { client with receive reader piece := client.receive { reader with seen := .start } piece }

/-- What stands where a receiver must not read: blank lines and every byte, or no text at all. -/
def fills : List ByteArray :=
  let every := (List.range 256).foldl (fun acc b => acc.push b.toUInt8) "\r\n\r\n".toUTF8
  [(List.range 150).foldl (fun acc _ => acc ++ every) .empty, filler 39000 255]

def masked (bytes fill : ByteArray) (kept : List (Nat × Nat)) : ByteArray :=
  kept.foldl (init := fill.extract 0 bytes.size) fun out (start, stop) =>
    bytes.copySlice start out start (stop - start)

/-- The bytes `r` looks at to receive `wire` a byte at a time: at each byte those of `looks`, if
whatever stands elsewhere changes neither answer nor state, and all received if it does. `none`
if the message is not whole at its last byte and no sooner. -/
def lookedAt {σ α : Type} (r : Receiver σ α) (wire : ByteArray) : Option Nat := Id.run do
  let mut s := r.start
  let mut count := 0
  for i in [0:wire.size] do
    let piece := wire.extract i (i + 1)
    let buffer := r.buffer s
    let kept := r.looks s
    let next := r.receive s piece
    let only := fills.all fun fill =>
      buffer.size ≤ fill.size
        && r.same (r.receive (r.withBuffer (masked buffer fill kept) s) piece) next
    count := count + 1 + (if only then (kept.map fun (start, stop) => min stop buffer.size - start).sum
      else buffer.size)
    if r.whole next.2 then return if i + 1 == wire.size then some count else none
    s := next.1
  return none

-- `getrusage` counts the whole process, so nothing else may run beside this.
def cpu_ms : IO Nat := do
  let used ← Std.Internal.UV.System.getrusage
  return (used.userTime + used.systemTime).toNat

/-- The CPU time `r` takes to receive `rest` a byte at a time from `s`; with `held`, while something
else holds the buffer, so that Lean copies it to append. -/
@[noinline] def receives_ms {σ α : Type} (r : Receiver σ α) (s : σ) (rest : ByteArray) (held : Bool) :
    IO Nat := do
  let size := (r.buffer s).size
  let mut s := s
  let keep ← IO.mkRef ByteArray.empty
  let t0 ← cpu_ms
  for i in [0:rest.size] do
    if held then keep.set (r.buffer s)
    s := (r.receive s (rest.extract i (i + 1))).1
  keep.set (r.buffer s)
  let t1 ← cpu_ms
  if (← keep.get).size != size + rest.size then throw (IO.userError "pieces: a byte was not kept")
  return t1 - t0

/-- The least of three runs each, a run of one and then of the other: the CPU time to receive
`rest` is at most a quarter of what it takes when each byte has the whole buffer copied. -/
def copiesNothing {σ α : Type} (what : String) (r : Receiver σ α) (first rest : ByteArray) : IO Bool := do
  let s := (r.receive r.start first).1
  let mut own := 1000000
  let mut copied := 1000000
  for _ in [0:3] do
    own := min own (← receives_ms r s rest false)
    copied := min copied (← receives_ms r s rest true)
  IO.eprintln s!"pieces: {what}: {rest.size} bytes after {first.size} take {own} ms of CPU, and {copied} ms with the buffer copied at each"
  return 4 * max own 1 ≤ copied

def looksAtMost {σ α : Type} (what : String) (r : Receiver σ α) (perByte : Nat) (wire : ByteArray) :
    IO Bool := do
  let count := lookedAt r wire
  IO.eprintln s!"pieces: {what}: {count} bytes looked at of {wire.size}"
  return count.any (· ≤ perByte * wire.size)

def all (checks : List (IO Bool)) : IO Bool := return (← checks.mapM id).all id

def large_bytes : Nat := 1048576

def clientTests : IO (List (String × Bool)) := do
  let coded := "Transfer-Encoding: chunked\r\n"
  let length n := s!"Content-Length: {n}\r\n"
  let last := "0\r\n\r\n".toUTF8
  let head := responseHead 16384 (length 0)
  let body pad := responseHead pad (length 16384) ++ filler 16384 99
  let small := responseHead 64 coded ++ chunks 4096 1 ++ last
  let trailer pad := responseHead 64 coded ++ "0\r\nX: ".toUTF8 ++ filler pad 98
  let longHead := responseHead large_bytes (length 0)
  let longField := longHead.extract 0 (longHead.size - 4)
  let more := filler 700 98
  return [
    ("pieces: a response's head received a byte at a time has a client look at each byte at most 6 times and copy none of those before it, after HEAD too",
      ← all [looksAtMost "a response's head" (client) 6 head,
        looksAtMost "a response's head after HEAD" (client false) 6 head,
        copiesNothing "a response's head" client longField more,
        copiesNothing "a response's head after HEAD" (client false) longField more]),
    ("pieces: a byte of a response's body has a client look at no more after a long head than after a short one, and copy nothing",
      ← all [looksAtMost "a body after a short head" client 6 (body 64),
        looksAtMost "a body after a long head" client 6 (body 16384),
        copiesNothing "a body after a long head" client (responseHead large_bytes (length 16384)) more]),
    ("pieces: a response's chunked body received a byte at a time has a client look at each byte at most 6 times and copy none of those before it",
      ← all [looksAtMost "a response's chunks" client 6 small,
        copiesNothing "a response's chunks" client (responseHead 64 coded ++ chunks 256 4096) (chunks 10 64)]),
    ("pieces: a response's trailer received a byte at a time has a client look at each byte at most 6 times and copy none of those before it",
      ← all [looksAtMost "a response's trailer" client 6 (trailer 16384 ++ "\r\n\r\n".toUTF8),
        copiesNothing "a response's trailer" client (trailer large_bytes) more])]

def tests : IO (List (String × Bool)) := do
  let coded := "Transfer-Encoding: chunked\r\n"
  let large := server { limits := { line_max := 2 * large_bytes, head_max := 2 * large_bytes, body_max := 2 * large_bytes } }
  let line := requestHead large_bytes 10
  let field := requestHead 10 large_bytes
  let more := filler 700 98
  let restarts := looksAtMost "a head whose reader forgets" forgetful 7 (requestHead 10 4000)
  let clientRestarts := looksAtMost "a response's head whose reader forgets" forgetfulClient 6
    (responseHead 4000 "Content-Length: 0\r\n")
  return (← clientTests) ++ [
    ("pieces: a head received a byte at a time has a connection look at each byte at most 7 times and copy none of those before it",
      ← all [looksAtMost "a head" (server) 7 (requestHead 8178 8100),
        copiesNothing "a request line" large (line.extract 0 large_bytes) more,
        copiesNothing "a head's fields" large (field.extract 0 large_bytes) more]),
    ("pieces: a chunked body received a byte at a time has a connection look at each byte at most 7 times and copy none of those before it",
      ← all [looksAtMost "a chunked body" (server) 7 (request 10 10 256 64),
        copiesNothing "a chunked body" large (requestHead 10 10 coded ++ chunks 256 4096) (chunks 10 64)]),
    ("pieces: a byte of a chunked body has a connection look at no more after a long head than after a short one, and copy nothing",
      ← all [looksAtMost "a chunked body after a long head" (server) 7 (request 8100 8100 256 64),
        copiesNothing "a chunked body after a long head" large
          (requestHead 10 large_bytes coded) (chunks 10 64)]),
    ("pieces: a reader that forgets what it has seen fails the count",
      (← restarts) == false && (← clientRestarts) == false)]

end Tests.HttpPieces
