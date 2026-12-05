/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async
public import Lanes.Lib.Net.IO.Deadline
public import Lanes.Lib.Net.IO.Tls

/-!
Shared plain-TCP and TLS-over-TCP client transport (`Net.Transport`).

Performs TLS handshakes, writes, reads, and graceful `close_notify` shutdowns directly on
`Std.Async` without spawning per-request dedicated OS threads. On TLS EOF, `recv?` requires the
peer's `close_notify` (`Tls.Session.closed`) and throws on unauthenticated truncation.
-/

public section

namespace Lanes.Net

open Std Std.Async

/-- A client TCP socket, optionally upgraded to TLS, with idempotent socket closing. -/
structure Transport where
  socket : TCP.Socket.Client
  tls : Option Tls.Session
  closedSock : IO.Ref Bool

namespace Transport

/-- Wrap an unconnected or connected plain TCP socket. -/
def ofPlain (socket : TCP.Socket.Client) : BaseIO Transport :=
  return { socket, tls := none, closedSock := ← IO.mkRef false }

/-- Flush all pending encrypted TLS bytes onto `socket`. -/
def flush (socket : TCP.Socket.Client) (session : Tls.Session) : Async Unit := do
  let out ← session.take
  unless out.isEmpty do socket.send out

/-- Complete a client TLS handshake on `socket`, feeding any `initial` leftover bytes first. -/
def handshake (socket : TCP.Socket.Client) (session : Tls.Session)
    (initial : ByteArray := .empty) : Async Unit := do
  unless initial.isEmpty do session.feed initial
  repeat
    let done ← session.handshake
    flush socket session
    if done then break
    let some bytes ← socket.recv? 65536
      | throw (.userError "connection closed during TLS handshake")
    if bytes.isEmpty then
      throw (.userError "connection closed during TLS handshake")
    session.feed bytes

/-- Upgrade a plain transport to TLS using an already-created `Tls.Session`. -/
def upgrade (t : Transport) (session : Tls.Session) (initial : ByteArray := .empty) :
    Async Transport := do
  handshake t.socket session initial
  return { t with tls := some session }

/-- Upgrade a plain transport to TLS using a `Tls.Trust` store for `host`. -/
def upgradeTrust (t : Transport) (trust : Tls.Trust) (host : String)
    (initial : ByteArray := .empty) : Async Transport := do
  let session ← Tls.Session.start trust host
  t.upgrade session initial

/-- Upgrade a plain transport to TLS using a cached `Tls.Trusted` context for `host`. -/
def upgradeTrusted (t : Transport) (trusted : Tls.Trusted) (host : String)
    (initial : ByteArray := .empty) : Async Transport := do
  let session ← Tls.Session.startTrusted trusted host
  t.upgrade session initial

/-- Send `bytes` over plain TCP or through the TLS session. -/
def send (t : Transport) (bytes : ByteArray) : Async Unit := do
  if bytes.isEmpty then return
  match t.tls with
  | none => t.socket.send bytes
  | some session =>
    session.write bytes
    flush t.socket session

private partial def recvTls (socket : TCP.Socket.Client) (session : Tls.Session)
    (capped : UInt32) : Async (Option ByteArray) := do
  let got ← session.read capped
  unless got.isEmpty do return some got
  if ← session.closed then return none
  match ← socket.recv? 65536 with
  | none =>
    let tail ← session.read capped
    unless tail.isEmpty do return some tail
    if ← session.closed then return none
    throw (.userError "TLS connection closed without close_notify")
  | some bytes =>
    if bytes.isEmpty then
      if ← session.closed then return none
      throw (.userError "TLS connection closed without close_notify")
    session.feed bytes
    flush socket session
    recvTls socket session capped

/-- Receive up to `maxBytes` plaintext bytes, or `none` on clean EOF. Over TLS, clean EOF requires
the peer's `close_notify`; TCP EOF without `close_notify` throws an `IO.Error`. -/
def recv? (t : Transport) (maxBytes : Nat := 65536) : Async (Option ByteArray) := do
  let capped := min (max 1 maxBytes) 65536
  match t.tls with
  | none =>
    match ← t.socket.recv? capped.toUInt64 with
    | some bytes => if bytes.isEmpty then return none else return some bytes
    | none => return none
  | some session =>
    recvTls t.socket session capped.toUInt32

/-- Drain decrypted bytes already buffered inside the TLS session without reading the socket. -/
def readBuffered (t : Transport) (maxBytes : Nat := 65536) : IO ByteArray := do
  match t.tls with
  | none => return .empty
  | some session =>
    let capped := min (max 1 maxBytes) 65536
    session.read capped.toUInt32

/-- Feed raw socket bytes into the TLS session, flush any outgoing TLS records, and read up to
`maxBytes` decrypted bytes. For plain transports, returns `bytes` directly. -/
def feedAndRead (t : Transport) (bytes : ByteArray) (maxBytes : Nat := 65536) : Async ByteArray := do
  match t.tls with
  | none => return bytes
  | some session =>
    session.feed bytes
    flush t.socket session
    let capped := min (max 1 maxBytes) 65536
    session.read capped.toUInt32

/-- Whether the TLS peer has sent `close_notify` (always `false` for plain transports). -/
def isTlsClosed (t : Transport) : IO Bool := do
  match t.tls with
  | none => return false
  | some session => session.closed

/-- Close the underlying TCP socket at most once. -/
def closeSocket (t : Transport) : BaseIO Unit := do
  if ← t.closedSock.modifyGet fun c => (!c, true) then
    discard t.socket.close.toBaseIO

/-- Gracefully shut down TLS (sending `close_notify` bounded by `shutdownTimeout_ms`) and close
the underlying TCP socket. -/
def close (t : Transport) (shutdownTimeout_ms : Nat := 300) : Async Unit := do
  match t.tls with
  | none => t.closeSocket
  | some session =>
    let slot ← Deadline.Slot.new
    if ← slot.arm shutdownTimeout_ms t.closeSocket then
      match ← observing (do session.shutdown; flush t.socket session) with
      | .ok () | .error _ => pure ()
    discard slot.finish
    t.closeSocket

end Transport

end Lanes.Net
