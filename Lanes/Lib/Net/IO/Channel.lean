/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Net.Channel
public import Lanes.Lib.Net.IO.Loop
public import Lanes.Lib.Net.IO.Tls

/-! The bytes of a loop's socket, its own or a TLS session's, as `Lanes.Channel` decides. -/

@[expose] public section

namespace Lanes.Channel

/-- What the session has to send. -/
def pending (tls : Option Tls.Session) : BaseIO ByteArray := do
  match tls with
  | none => return .empty
  | some s => return (← s.take.toBaseIO).toOption.getD .empty

def decrypt (s : Tls.Session) (max : USize) : BaseIO (Decrypted ByteArray) := do
  match ← (s.read max.toUInt32).toBaseIO, ← s.closed.toBaseIO with
  | .ok bytes, .ok closed => return .of bytes closed
  | .error _, _ | _, .error _ => return .failed

/-- One read of the socket into the session. -/
def refill (socket : UInt32) (s : Tls.Session)
    (readFn : UInt32 → USize → BaseIO Loop.Read := Loop.read) : BaseIO Fed := do
  match ← readFn socket 65536 with
  | .bytes raw =>
    match ← (s.feed raw).toBaseIO with
    | .ok () => return .taken
    | .error _ => return .refused
  | .again => return .again
  | .ended => return .ended
  | .broken => return .broken

/-- Read at most `max` bytes: what the session can decrypt now, or else one read of the socket,
whose bytes the session is fed and gives at the next call (`bytes` of none). What the session
has to send is `pending`'s. -/
def read (socket : UInt32) (tls : Option Tls.Session) (max : USize)
    (readFn : UInt32 → USize → BaseIO Loop.Read := Loop.read) : BaseIO Loop.Read := do
  match tls with
  | none => readFn socket max
  | some s =>
    match next (← decrypt s max) with
    | .give bytes => return .bytes bytes
    | .ended => return .ended
    | .broken => return .broken
    | .socket =>
      match classify (← refill socket s readFn) with
      | .retry => return .bytes .empty
      | .again => return .again
      | .broken => return .broken

/-- The bytes to write for `bytes`; `none` if the session cannot send. -/
def encrypt (tls : Option Tls.Session) (bytes : ByteArray) : BaseIO (Option ByteArray) := do
  match tls with
  | none => return some bytes
  | some s =>
    match ← (do s.write bytes; s.take).toBaseIO with
    | .ok sealed => return some sealed
    | .error _ => return none

/-- The bytes that say this side closes; none in the clear. -/
def farewell (tls : Option Tls.Session) : BaseIO ByteArray := do
  if let some s := tls then discard s.shutdown.toBaseIO
  pending tls

end Lanes.Channel
