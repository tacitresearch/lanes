/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-!
A connection on a loop in its spec's worlds (`Lanes/Lib/Net/Channel.lean`), in the clear and over
TLS. Reading: the peer sends any number of bytes at any moment and the connection asks for any
number; over every sequence no connection waits for a word from the loop while bytes wait in
its socket or session, the session holds less than a read and a record, and every byte is
counted; each sequence reaches a short read of the session while the socket holds more, and
every byte given. Ending: the socket takes bytes, breaks, and the client ends when they will;
no socket is shut or closed with bytes unsent or, over TLS, before the session's end, which is
written at most once; the sequences reach a close at the client's end, one after the linger, and
a session's end written.
-/

namespace LanesTests.Channel

open Lanes.Channel

def readEvents : List ReadEvent :=
  [.arrive 1, .arrive 5, .read 1, .read 2, .read 7]

def readOk (r : Reading) : Bool :=
  (r.readable || (r.socket == 0 && r.plain == 0))
    && r.held < record && r.plain + r.held < socketRead + record
    && r.given + r.plain + r.held + r.socket == r.sent
    && (r.tls || (r.plain == 0 && r.held == 0))

/-- A read of the session gave fewer bytes than were asked while the socket held more: the case
a short read must not take for an empty socket. -/
def shortWithMore (r : Reading) : ReadEvent → Bool
  | .read want => r.readable && r.tls && 0 < r.plain && r.plain < want && 0 < r.socket
  | .arrive _ => false

/-- Reads until none is readable. -/
def drain (r : Reading) : Reading :=
  (List.range (2 * (r.sent + 1))).foldl (fun r _ => r.step (.read 2)) r

/-- Whether every state of every sequence of `depth` events is `ok`, whether one reaches a short
read of a session with more in the socket, and whether reading after it gives every byte but
less than a record. -/
def exploreReading : Nat → Reading → Bool × Bool × Bool
  | 0, r => (readOk r, false, let d := drain r; d.given + d.held == d.sent && d.held < record)
  | depth + 1, r =>
    readEvents.foldl (init := (readOk r, false, true)) fun (ok, short, all) event =>
      let (ok', short', all') := exploreReading depth (r.step event)
      (ok && ok', short || shortWithMore r event || short', all && all')

def endEvents : List EndEvent :=
  [.write, .alert, .close, .take, .broken, .peerEnds, .settle, .expire]

def endOk (e : Ending) : Bool :=
  e.clean && e.farewells ≤ 1 && (e.farewell == (e.farewells == 1)) && (e.tls || e.farewells == 0)
    && (!e.lingering || e.ready) && e.written == e.taken + e.unsent + e.dropped && e.farewells ≤ e.written && e.shuts ≤ 1 && (e.lingering == (e.shuts == 1))

/-- The ways a connection closed: at the client's end, after the linger, over TLS after the
session's end. -/
def atEnd : Nat := 1
def afterLinger : Nat := 2
def saidEnd : Nat := 4

def closedHow (before : Ending) (event : EndEvent) (after : Ending) : Nat :=
  if before.closed || !after.closed then 0
  else (if event == .expire then afterLinger else atEnd)
    ||| (if after.tls && after.farewell then saidEnd else 0)

def exploreEnding : Nat → Ending → Bool × Nat
  | 0, e => (endOk e, 0)
  | depth + 1, e =>
    endEvents.foldl (init := (endOk e, 0)) fun (ok, reached) event =>
      let e' := e.step event
      let (ok', reached') := exploreEnding depth e'
      (ok && ok', reached ||| closedHow e event e' ||| reached')

set_option compiler.extract_closed false in
def tests (_ : Unit) : List (String × Bool) :=
  let (plainOk, _, plainAll) := exploreReading 6 { tls := false }
  let (tlsOk, short, tlsAll) := exploreReading 6 { tls := true }
  let (clearEnd, clearHow) := exploreEnding 7 { tls := false }
  let (tlsEnd, tlsHow) := exploreEnding 7 { tls := true }
  [ ("channel: over every 6 reads and arrivals, in the clear and over TLS, no connection waits "
      ++ "for the loop with bytes in its socket or session, the session holds less than a read "
      ++ "and a record, and every byte is counted", plainOk && tlsOk),
    ("channel: the sequences reach a short read of a session while the socket holds more",
      short),
    ("channel: reading after any 6 events gives every byte, but less than a record over TLS",
      plainAll && tlsAll),
    ("channel: over every 7 events, no socket is shut or closed with bytes unsent or, over TLS, "
      ++ "before the session's end, which is written once at most and never in the clear, and the "
      ++ "socket is shut once at most",
      clearEnd && tlsEnd),
    ("channel: the sequences close at the client's end and after the linger, and over TLS after "
      ++ "the session's end", clearHow == atEnd ||| afterLinger
        && tlsHow == atEnd ||| afterLinger ||| saidEnd),
    ("channel: a session's empty read is its peer's end only when the peer said so",
      Decrypted.of .empty true == .closed && Decrypted.of .empty false == .needs
        && next (Decrypted.of (.mk #[1]) true) == .give (.mk #[1])),
    ("channel: a session that needs bytes is asked again once it took the socket's, waits when "
      ++ "the socket has none, and is broken by bytes it refuses and by a socket that ended or broke",
      classify .taken == .retry && classify .again == .again && classify .refused == .broken
        && classify .ended == .broken && classify .broken == .broken),
    ("channel: a short read shows a socket empty only in the clear and before the peer hung up",
      drained false false 4 3 && !drained true false 4 3 && !drained false true 4 3
        && !drained false false 4 4),
    ("channel: a read that finds nothing leaves the connection waiting for the loop",
      let read (r : Reading) := [ReadEvent.arrive 2, .read 2, .read 2, .read 2].foldl Reading.step r
      !(read { tls := false }).readable && (read { tls := false }).given == 2
        && !(read { tls := true }).readable),
    ("channel: a byte taken, the connection closed and the peer gone: the socket closes clean; "
      ++ "with the byte unsent it waits, and a broken socket drops it",
      let run (events : List EndEvent) := events.foldl Ending.step { tls := false }
      let done := run [.write, .close, .take, .peerEnds, .settle]
      let broken := run [.write, .broken]
      done.closed && done.clean && !(run [.write, .close, .peerEnds, .settle]).closed
        && broken.broken && broken.closing && broken.dropped == 1 && broken.unsent == 0) ]

end LanesTests.Channel
