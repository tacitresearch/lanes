/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-!
A client's connection on a loop in its spec's worlds (`Lanes/Lib/Net/Dial.lean`). Lookups of a
name end with an address or with none: over every sequence a new connection goes to the last
address found, and to none only before any
was. A connection asks for TLS, the socket reads and the handshake steps at any moment: it is
told `secured` or `insecure` once at most, `secured` only once the handshake is done and
`insecure` once it failed or no session was made, and is
never given the socket's bytes in the clear once it asked for TLS; the sequences reach a session
up, a session not made, a handshake that fails, and a lookup that fails after one that found.
-/

namespace LanesTests.Dial

open Lanes.Dial

def lookups : List Lookup := [⟨some 1⟩, ⟨some 2⟩, ⟨none⟩]

def latest (l : Lookups) : Bool := l.address == l.found.head?

/-- Whether every state of every sequence of `depth` lookups is `latest`, and
whether one keeps an address through a lookup that found none. -/
def exploreLookups : Nat → Lookups → Bool × Bool
  | 0, l => (latest l, false)
  | depth + 1, l =>
    lookups.foldl (init := (latest l, false)) fun (ok, kept) event =>
      let l' := l.step event
      let (ok', kept') := exploreLookups depth l'
      (ok && ok', kept || kept' || (event.found.isNone && l.address.isSome && l'.address == l.address))

def dialEvents : List DialEvent :=
  [.ask true, .ask false, .read, .shake .more, .shake .done, .shake .failed]

def sound (d : Dialing) : Bool :=
  d.secured + d.insecure ≤ 1 && (d.phase == .up) == (d.secured == 1)
    && (d.phase == .failed) == (d.insecure == 1) && d.clearAfter == 0
    && (!d.asked) == (d.phase == .clear) && (d.secured != 1 || d.shook)
    && (!(d.phase == .clear || d.phase == .shaking) || d.secured + d.insecure == 0)

def up : Nat := 1
def notMade : Nat := 2
def shakeFailed : Nat := 4

/-- What the event reached, judged by what the connection was told after it. -/
def reached (d : Dialing) (event : DialEvent) : Nat :=
  let d' := d.step event
  match event with
  | .ask false => if !d.asked && d'.insecure == 1 then notMade else 0
  | .shake .done => if d.phase == .shaking && d'.secured == 1 then up else 0
  | .shake .failed => if d.phase == .shaking && d'.insecure == 1 then shakeFailed else 0
  | .ask true | .read | .shake .more => 0

def exploreDialing : Nat → Dialing → Bool × Nat
  | 0, d => (sound d, 0)
  | depth + 1, d =>
    dialEvents.foldl (init := (sound d, 0)) fun (ok, seen) event =>
      let (ok', seen') := exploreDialing depth (d.step event)
      (ok && ok', seen ||| reached d event ||| seen')

def tests : List (String × Bool) :=
  let (latestOk, kept) := exploreLookups 6 {}
  let (dialOk, seen) := exploreDialing 7 {}
  [ ("dial: over every 6 lookups, a connection goes to the last address found, "
      ++ "and to none only before any was", latestOk),
    ("dial: the sequences keep an address through a lookup that found none", kept),
    ("dial: over every 7 events of a connection's TLS, it is told secured or insecure once at "
      ++ "most, secured only once the handshake is done, insecure once it failed, and is given no bytes in the clear "
      ++ "once it asked for TLS", dialOk),
    ("dial: the sequences reach a session up, a session not made, and a handshake that fails",
      seen == up ||| notMade ||| shakeFailed),
    ("dial: a handshake's answer is a step, its end, or its failure",
      Shake.of (.ok false : Except Unit Bool) == .more && Shake.of (.ok true : Except Unit Bool) == .done
        && Shake.of (.error () : Except Unit Bool) == .failed),
    ("dial: what the socket reads goes to the connection in the clear, to the handshake while it "
      ++ "runs, through the session once it is up, and nowhere once it failed",
      route .clear == .conn && route .shaking == .handshake && route .up == .session
        && route .failed == .drop) ]

end LanesTests.Dial
