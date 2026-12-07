/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.ByteArray.Basic

/-!
A connection on a loop, in the clear or through a TLS session: the decisions that
`Lanes/Lib/Net/IO/Channel.lean` and `Lanes/Web/IO/Cores.lean` perform, and their spec as two
worlds, reading (`Reading`) and ending (`Ending`). `Lanes/Lib/Net/ChannelSound.lean` proves them.
-/

@[expose] public section

namespace Lanes.Channel

/-- What a TLS session gave when it was asked for what the peer sent. -/
inductive Decrypted (α : Type) where
  | bytes (bytes : α)
  /-- It needs more of the peer's bytes. -/
  | needs
  /-- The peer said it closes: nothing follows. -/
  | closed
  /-- The peer cannot be trusted, or broke the protocol. -/
  | failed
  deriving DecidableEq, Repr

/-- What the session gave: bytes if there are any, else whether the peer said it closes. -/
def Decrypted.of (bytes : ByteArray) (closed : Bool) : Decrypted ByteArray :=
  if !bytes.isEmpty then .bytes bytes else if closed then .closed else .needs

/-- What to do next: hand on an outcome, or read the socket into the session. -/
inductive Next (α : Type) where
  | give (bytes : α)
  | socket
  | ended
  | broken
  deriving DecidableEq, Repr

def next : Decrypted α → Next α
  | .bytes b => .give b
  | .needs => .socket
  | .closed => .ended
  | .failed => .broken

/-- What a read of the socket gave a session that needs more of its peer's bytes. -/
inductive Fed where
  /-- Bytes, which the session took. -/
  | taken
  /-- Bytes, which the session refused. -/
  | refused
  | again
  | ended
  | broken
  deriving DecidableEq, Repr

/-- What the reader of a session is told after the socket was read for it. -/
inductive Refill where
  /-- Ask the session again. -/
  | retry
  /-- Nothing is there to read yet. -/
  | again
  | broken
  deriving DecidableEq, Repr

/-- A socket that ends while its session needs bytes was cut short: a peer that closes says so
first (RFC 8446, section 6.1), which `next` answers with `ended` before the socket is read. -/
def classify : Fed → Refill
  | .taken => .retry
  | .again => .again
  | .refused | .ended | .broken => .broken

/-- Whether a read of `got` bytes of the `asked` shows that the socket holds no more, so that
its next bytes are reported. A session may hold more than it gave, and a socket whose peer hung
up is read to its end. -/
def drained (tls hungUp : Bool) (asked got : Nat) : Bool :=
  !tls && !hungUp && got < asked

/-- What becomes of a connection when its turn ends. -/
inductive Settle where
  /-- It is open, or the socket has not taken what it wrote. -/
  | keep
  | leave
  /-- Write the session's end, `close_notify`, and settle again. -/
  | farewell
  /-- Shut the socket's sending side, and drop what the client sends until it ends or
  `linger_ms` passes. -/
  | linger
  /-- It lingers. -/
  | wait
  deriving DecidableEq, Repr

/-- What a connection that is `closing` does: nothing until the socket took all it wrote; then,
over TLS, it says the session's end once (RFC 8446, section 6.1), and waits for the socket to
take it; then it leaves if the client has ended, and else lingers. -/
def settle (closing unsent ended tls farewell lingering : Bool) : Settle :=
  if !closing || unsent then .keep
  else if tls && !farewell then .farewell
  else if ended then .leave
  else if lingering then .wait
  else .linger

/-! ## Reading -/

/-- Bytes the session takes from the socket at a read, as `Loop.read socket 65536`. -/
def socketRead : Nat := 4

/-- The bytes of a record: the session decrypts whole records only. -/
def record : Nat := 3

/-- A connection's reading, in bytes: the socket's, the session's in both forms, and the
connection's. -/
structure Reading where
  tls : Bool
  socket : Nat := 0
  /-- Fed to the session, short of a whole record. -/
  held : Nat := 0
  /-- Decrypted, not yet given. -/
  plain : Nat := 0
  /-- No read has found the socket empty since the loop said it has bytes. -/
  readable : Bool := false
  given : Nat := 0
  /-- What the peer sent. -/
  sent : Nat := 0
  deriving DecidableEq, Repr

inductive ReadEvent where
  /-- The peer sends `bytes`, and the loop says the socket is readable. -/
  | arrive (bytes : Nat)
  /-- A read of at most `want` bytes, while the socket is readable and the connection wants at
  least a byte (`Conn.wantsInput`): over TLS, a read of none would find the session empty
  whatever it holds. -/
  | read (want : Nat)
  deriving DecidableEq, Repr

/-- The session, fed `bytes` it holds a whole record of. -/
def Reading.feed (r : Reading) (bytes : Nat) : Reading :=
  let held := r.held + bytes
  { r with plain := r.plain + held / record * record, held := held % record }

/-- A read of the session: what it would give, as the IO asks it, at most `want`. -/
def Reading.decrypt (r : Reading) (want : Nat) : Decrypted Nat :=
  if 0 < min want r.plain then .bytes (min want r.plain) else .needs

def Reading.step (r : Reading) : ReadEvent → Reading
  | .arrive n => { r with socket := r.socket + n, sent := r.sent + n, readable := true }
  | .read want =>
    if !r.readable || want = 0 then r
    else if r.tls then
      match next (r.decrypt want) with
      | .give k =>
        { r with plain := r.plain - k, given := r.given + k
                 readable := r.readable && !drained true false want k }
      | .socket =>
        let k := min socketRead r.socket
        if k = 0 then { r with readable := false }
        else { r with socket := r.socket - k }.feed k
      | .ended | .broken => r
    else
      let k := min want r.socket
      if k = 0 then { r with readable := false }
      else { r with socket := r.socket - k, given := r.given + k
                    readable := r.readable && !drained false false want k }

/-- A connection that no read finds readable has nothing waiting, in the socket or the session,
so the loop's next word of bytes is all it needs. -/
def Reading.NoStall (r : Reading) : Prop :=
  r.readable = false → r.socket = 0 ∧ r.plain = 0

/-- The session holds less than a record of what it was fed, and at most a socket's read and a
record decrypted. -/
def Reading.Bounded (r : Reading) : Prop :=
  r.held < record ∧ r.plain + r.held < socketRead + record

/-- Every byte the peer sent is given, in the session or in the socket, and a connection in the
clear holds none in a session. -/
def Reading.Counted (r : Reading) : Prop :=
  r.given + r.plain + r.held + r.socket = r.sent ∧ (r.tls = false → r.plain = 0 ∧ r.held = 0)

/-! ## Ending -/

/-- A connection's end: what it wrote that the socket has not taken, and what was done. -/
structure Ending where
  tls : Bool
  closing : Bool := false
  unsent : Nat := 0
  /-- A write found the socket broken: what is written from then on is dropped. -/
  broken : Bool := false
  ended : Bool := false
  farewell : Bool := false
  lingering : Bool := false
  closed : Bool := false
  /-- The `close_notify` written. -/
  farewells : Nat := 0
  /-- The times the socket's sending side was shut, and the linger began. -/
  shuts : Nat := 0
  /-- The bytes written, the connection's and the session's; those the socket took; those a
  broken socket dropped. -/
  written : Nat := 0
  taken : Nat := 0
  dropped : Nat := 0
  /-- The socket was shut, or closed, only once the connection was over, with nothing unsent
  and, over TLS, after the session's end. -/
  clean : Bool := true
  deriving DecidableEq, Repr

inductive EndEvent where
  /-- The connection writes a byte; while closing, it writes nothing. -/
  | write
  /-- The session writes a byte of its own: of its handshake, or an alert. -/
  | alert
  /-- The connection is over, as `Conn.step` says with `close`. -/
  | close
  /-- The socket takes a byte. -/
  | take
  /-- A write finds the socket broken: what it had not taken is dropped, and the connection is
  over. -/
  | broken
  /-- A read finds the client's end. -/
  | peerEnds
  /-- The turn ends, and the connection settles. -/
  | settle
  /-- `linger_ms` passes. -/
  | expire
  deriving DecidableEq, Repr

/-- Whether the socket may be shut or closed now. -/
def Ending.ready (e : Ending) : Bool :=
  e.closing && e.unsent == 0 && (!e.tls || e.farewell)

/-- A byte written: unsent, or dropped by a broken socket. -/
def Ending.put (e : Ending) : Ending :=
  if e.broken then { e with written := e.written + 1, dropped := e.dropped + 1 }
  else { e with written := e.written + 1, unsent := e.unsent + 1 }

def Ending.decide (e : Ending) : Settle :=
  settle e.closing (e.unsent != 0) e.ended e.tls e.farewell e.lingering

/-- One settling: the session's end is written and the connection settles again, as
`Cores.settle` does. -/
private def Ending.settled (e : Ending) : Ending :=
  let act (e : Ending) : Settle → Ending
    | .keep | .wait | .farewell => e
    | .leave => { e with closed := true, clean := e.clean && e.ready }
    | .linger => { e with lingering := true, shuts := e.shuts + 1, clean := e.clean && e.ready }
  match e.decide with
  | .farewell =>
    let e := { e with farewell := true, farewells := e.farewells + 1 }.put
    act e e.decide
  | d => act e d

@[no_expose] def Ending.step (e : Ending) (event : EndEvent) : Ending :=
  if e.closed then e else
  match event with
  | .write => if e.closing then e else e.put
  | .alert => if e.tls && !e.farewell && !e.lingering then e.put else e
  | .close => { e with closing := true }
  | .take => if e.unsent = 0 then e else { e with unsent := e.unsent - 1, taken := e.taken + 1 }
  | .broken =>
    { e with unsent := 0, dropped := e.dropped + e.unsent, broken := true, closing := true }
  | .peerEnds => { e with ended := true }
  | .settle => e.settled
  | .expire => if e.lingering then { e with closed := true, clean := e.clean && e.ready } else e

/-- The socket was never shut or closed before the connection was over and the socket took all
that was written, the session's alerts and end among it, but what a broken socket dropped; and
never over TLS before the session's end was written. -/
def Ending.Clean (e : Ending) : Prop :=
  e.clean = true

/-- The session's end is written at most once, and only over TLS. -/
def Ending.OneFarewell (e : Ending) : Prop :=
  e.farewells ≤ 1 ∧ (e.farewell = true ↔ e.farewells = 1) ∧ (e.tls = false → e.farewells = 0)

/-- Every byte written, the session's end among them, was taken by the socket, waits to be, or
was dropped by a broken socket. -/
def Ending.Counted (e : Ending) : Prop :=
  e.written = e.taken + e.unsent + e.dropped ∧ e.farewells ≤ e.written

/-- The socket is shut at most once, so the linger has one deadline. -/
def Ending.OneShut (e : Ending) : Prop :=
  e.shuts ≤ 1 ∧ (e.lingering = true ↔ e.shuts = 1)

end Lanes.Channel
