/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.ByteArray.Basic

/-!
What a connection on a loop makes of a read, in the clear or through a TLS session: the
decisions that `Lanes/Lib/Net/IO/Channel.lean` performs.
-/

@[expose] public section

namespace Lanes.Channel

/-- What a TLS session gave when it was asked for what the peer sent. -/
inductive Decrypted where
  | bytes (bytes : ByteArray)
  /-- It needs more of the peer's bytes. -/
  | needs
  /-- The peer said it closes: nothing follows. -/
  | closed
  /-- The peer cannot be trusted, or broke the protocol. -/
  | failed

/-- What to do next: hand on an outcome, or read the socket into the session. -/
inductive Next where
  | give (bytes : ByteArray)
  | socket
  | ended
  | broken

def next : Decrypted → Next
  | .bytes b => .give b
  | .needs => .socket
  | .closed => .ended
  | .failed => .broken

/-- Whether a read of `got` bytes of the `asked` shows that the socket holds no more, so that
its next bytes are reported. A session may hold more than it gave, and a socket whose peer hung
up is read to its end. -/
def drained (tls hungUp : Bool) (asked got : Nat) : Bool :=
  !tls && !hungUp && got < asked

/-- A short read of a session shows nothing about the socket. -/
theorem drained_tls (hungUp : Bool) (asked got : Nat) : drained true hungUp asked got = false := rfl

/-- A read shows the socket empty only when it is in the clear, its peer has not hung up, and it
gave fewer bytes than were asked. -/
theorem drained_iff {tls hungUp : Bool} {asked got : Nat} :
    drained tls hungUp asked got = true ↔ tls = false ∧ hungUp = false ∧ got < asked := by
  simp [drained, and_assoc]

/-- Bytes are handed on only as the session decrypted them. -/
theorem next_give {d : Decrypted} {b : ByteArray} : next d = .give b ↔ d = .bytes b := by
  cases d <;> simp [next]

/-- A failed session is never read further, nor taken for the peer's end. -/
theorem next_failed {d : Decrypted} : next d = .broken ↔ d = .failed := by
  cases d <;> simp [next]

end Lanes.Channel
