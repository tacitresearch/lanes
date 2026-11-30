/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.List.Lemmas

/-!
How a client's connection on a loop reaches its server: the address a name was last found at,
looked up again off the loop (`resolved`), and the connection's TLS as the loop drives it
(`Phase`). The decisions `Lanes/Services/Postgres/IO/Core.lean` performs, and their spec as two
worlds, `Lookups` and `Dialing`. `Lanes/Lib/Net/DialSound.lean` proves them.
-/

@[expose] public section

namespace Lanes.Dial

/-- The address to connect to after a lookup: what it found, else what was found before. -/
def resolved (before found : Option α) : Option α :=
  found <|> before

/-- A client connection's TLS, as its loop drives it. -/
inductive Phase where
  /-- No TLS: the connection's bytes are the socket's. -/
  | clear
  /-- The handshake runs: what the socket reads is the session's. -/
  | shaking
  /-- The session carries the connection's bytes. -/
  | up
  /-- The session could not be made, or its handshake failed: nothing more is read. -/
  | failed
  deriving DecidableEq, Repr

/-- What a step of the handshake gave. -/
inductive Shake where
  | more
  | done
  | failed
  deriving DecidableEq, Repr

/-- What the session's `handshake` answered. -/
def Shake.of : Except ε Bool → Shake
  | .ok false => .more
  | .ok true => .done
  | .error _ => .failed

/-- Where what the socket read goes. -/
inductive Route where
  /-- To the connection, as it came. -/
  | conn
  /-- To the session's handshake. -/
  | handshake
  /-- Through the session, decrypted, to the connection. -/
  | session
  /-- Nowhere. -/
  | drop
  deriving DecidableEq, Repr

def route : Phase → Route
  | .clear => .conn
  | .shaking => .handshake
  | .up => .session
  | .failed => .drop

/-- The phase after the connection asks for TLS: the handshake, if a session was made. -/
def begin (made : Bool) : Phase :=
  if made then .shaking else .failed

/-- The phase after a step of the handshake. -/
def shaken : Shake → Phase
  | .more => .shaking
  | .done => .up
  | .failed => .failed

/-! ## Lookups -/

/-- A name's lookups, off the loop, and the address a new connection goes to. -/
structure Lookups where
  address : Option Nat := none
  /-- The addresses lookups found, the last first. -/
  found : List Nat := []
  /-- The addresses new connections went to, the last first. -/
  used : List (Option Nat) := []
  deriving DecidableEq, Repr

inductive Lookup where
  /-- A lookup ends: with an address, or with none. -/
  | ended (found : Option Nat)
  | connect
  deriving DecidableEq, Repr

def Lookups.step (l : Lookups) : Lookup → Lookups
  | .ended found =>
    { l with address := resolved l.address found, found := found.toList ++ l.found }
  | .connect => { l with used := l.address :: l.used }

/-- A connection goes to the address the last lookup that found one found, and to none only
before any did. -/
def Lookups.Latest (l : Lookups) : Prop :=
  l.address = l.found.head?

/-! ## A connection's TLS -/

/-- A connection's TLS, and what the connection was told and given. -/
structure Dialing where
  phase : Phase := .clear
  /-- The connection asked for TLS. -/
  asked : Bool := false
  secured : Nat := 0
  insecure : Nat := 0
  /-- Bytes of the socket given to the connection as they came, after it asked for TLS. -/
  clearAfter : Nat := 0
  /-- A step of the handshake said it is done. -/
  shook : Bool := false
  deriving DecidableEq, Repr

inductive DialEvent where
  /-- The connection asks for TLS, and a session is made or not. -/
  | ask (made : Bool)
  /-- The socket reads bytes. -/
  | read
  /-- A step of the handshake, after bytes were fed to it. -/
  | shake (s : Shake)
  deriving DecidableEq, Repr

/-- What telling the connection about a new phase adds: `secured` when the handshake is done,
`insecure` when it failed. -/
def Dialing.enter (d : Dialing) (phase : Phase) : Dialing :=
  match phase with
  | .up => { d with phase, secured := d.secured + 1 }
  | .failed => { d with phase, insecure := d.insecure + 1 }
  | .clear | .shaking => { d with phase }

def Dialing.step (d : Dialing) : DialEvent → Dialing
  | .ask made =>
    if d.asked || d.phase != .clear then d else { d with asked := true }.enter (begin made)
  | .read =>
    match route d.phase with
    | .conn => if d.asked then { d with clearAfter := d.clearAfter + 1 } else d
    | .handshake | .session | .drop => d
  | .shake s =>
    if d.phase != .shaking then d
    else { d with shook := d.shook || s == Shake.done }.enter (shaken s)

/-- The connection is told `secured` or `insecure` once at most, and neither before the
handshake ends; `secured` only once the handshake is done; and it is never given the socket's
bytes as they came once it asked for TLS. -/
def Dialing.Sound (d : Dialing) : Prop :=
  d.secured + d.insecure ≤ 1 ∧ (d.phase = .up ↔ d.secured = 1) ∧ d.clearAfter = 0
    ∧ (d.asked = false ↔ d.phase = .clear) ∧ (d.secured = 1 → d.shook = true)
    ∧ ((d.phase = .clear ∨ d.phase = .shaking) → d.secured + d.insecure = 0)

end Lanes.Dial
