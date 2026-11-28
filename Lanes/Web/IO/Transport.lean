/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Async
public import Lanes.Lib.Net.IO.Deadline
public import Lanes.Lib.Net.IO.Tls

/-!
The bytes of a connection the server accepted: the socket's own, or those of a TLS session over
it (`Tls.Session.accept`), whose handshake the first reads do. Either way a read and a write keep
the contract of the socket's `recv?` and `send`, so the server's loop does not know which it has.

The session is used under a lock, by a read or a write, and what it gives to send is handed to
the socket under the same lock, so its records go out in the order it made them, also when a
connection that switched protocols reads while it writes. A read that fails leaves what the
session gave, such as the alert that tells a refused client why, to the end of the connection,
which sends it before `close_notify`.
-/

@[expose] public section

namespace Lanes.Http

open Std Std.Async

abbrev Transport.ReadEnd := IO.Promise (Except IO.Error (Option ByteArray))
abbrev Transport.WriteEnd := IO.Promise (Except IO.Error Unit)

/-- A connection's socket, and its TLS session if it has one. -/
structure Transport where
  socket : TCP.Socket.Client
  tls : Option (Mutex Tls.Session) := none

namespace Transport

/-- Use the session under its lock. -/
private def locked {α : Type} (m : Mutex Tls.Session) (k : Tls.Session → IO α) : IO α :=
  m.atomically (m := IO) do k (← get)

/-- Send what `s` gives, if anything. -/
private def flush (socket : TCP.Socket.Client) (s : Tls.Session) : IO WriteEnd := do
  let bytes ← s.take
  if bytes.isEmpty then
    let done ← IO.Promise.new
    done.resolve (.ok ())
    return done
  socket.native.send #[bytes]

/-- Send `bytes`. -/
@[no_expose]
def send (w : Transport) (bytes : ByteArray) : IO WriteEnd :=
  match w.tls with
  | none => w.socket.native.send #[bytes]
  | some m => locked m fun s => do
    s.write bytes
    flush w.socket s

/-- At most `size` bytes the session can decrypt now: `none` while it needs more of the peer's,
`some none` once the peer has said it closes. -/
private def decrypt (w : Transport) (m : Mutex Tls.Session) (size : Nat) :
    IO (Option (Option ByteArray)) := locked m fun s => do
  let got ← s.read (min size 65536).toUInt32
  discard <| flush w.socket s
  if !got.isEmpty then return some (some got)
  if ← s.closed then return some none
  return none

/-- Decrypt into `into` at most `size` bytes, reading the socket until there are some. -/
private partial def pull (w : Transport) (m : Mutex Tls.Session) (size : Nat) (into : ReadEnd) :
    BaseIO Unit := do
  match ← (decrypt w m size).toBaseIO with
  | .error e => into.resolve (.error e)
  | .ok (some got) => into.resolve (.ok got)
  | .ok none =>
    match ← (w.socket.native.recv? 65536).toBaseIO with
    | .error e => into.resolve (.error e)
    | .ok r =>
      discard <| BaseIO.mapTask (t := r.result?) fun
        | some (Except.ok (some raw)) => do
          match ← (locked m (·.feed raw)).toBaseIO with
          | .ok () => pull w m size into
          | .error e => into.resolve (.error e)
        | some (Except.ok none) => into.resolve (.ok none)
        | some (.error e) => into.resolve (.error e)
        | none => into.resolve (.error (.userError "tls: the socket's read was dropped"))

/-- Read at most `size` bytes: some, `none` at the end of them, or an error. -/
@[no_expose]
def recv? (w : Transport) (size : Nat) : IO ReadEnd := do
  match w.tls with
  | none => w.socket.native.recv? (min size 65536).toUInt64
  | some m =>
    let into ← IO.Promise.new
    pull w m size into
    return into

/-- Everything written is sent before the end of the connection, with the session's
`close_notify` if it has one, and what the client still sends is read and dropped for a while,
so that its last response is not lost to a reset. The read in progress, if any, is the first of
those. -/
@[no_expose]
def hangUp (w : Transport) (reading : Option ReadEnd) (linger_ms : Nat) : BaseIO Unit := do
  if let some m := w.tls then
    discard <| (locked m fun s => do
      s.shutdown
      discard <| flush w.socket s).toBaseIO
  let socket := w.socket
  discard <| EAsync.toBaseIO (ε := IO.Error) do
    try socket.shutdown catch _ => pure ()
    let drain : Async Unit := do
      if let some r := reading then
        let some (.ok (some _)) ← await r.result? | return
      repeat
        let some _ ← socket.recv? 65536 | break
    try discard <| Async.within linger_ms drain catch _ => pure ()
    socket.close

end Transport

end Lanes.Http
