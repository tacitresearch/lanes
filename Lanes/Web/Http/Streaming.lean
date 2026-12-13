/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Conn

/-!
Responses that stream, served on a core's loop: what a core does with each action of a connection
(`ask`), which event its answer becomes (`Kind.event`), and when the connection is told that what
it wrote was sent (`sentDue`), as `Lanes/Web/IO/Cores.lean` performs them.
`Lanes/Web/Http/StreamingSound.lean` proves them, and `LanesTests/Streaming.lean` checks them with
`Conn.step` against a client that takes its bytes when it will.
-/

@[expose] public section

namespace Lanes.Http.Streaming

/-- Which answer of the system a connection's request waits for. -/
inductive Kind where
  | whole
  | pull (index : Nat)
  deriving DecidableEq, Repr

/-- Payload carried by a `Kind` answer: a whole HTTP `Response` or a `Stream.Part`. -/
abbrev Kind.Answer : Kind → Type
  | .whole => Response
  | .pull _ => Stream.Part

/-- What the connection is told of the system's answer to its request numbered `seq`. -/
def Kind.event (seq : Nat) : (k : Kind) → k.Answer → Conn.Event
  | .whole, response => .answered seq response
  | .pull index, part => .pulled seq index part

/-- The ids the heads of a connection's streams entered the gate with, by request number. -/
abbrev Heads := List (Nat × Nat)

/-- The heads once the stream numbered `seq` entered with `id`: those of requests the connection
has written are forgotten. -/
def Heads.enter (heads : Heads) (written seq id : Nat) : Heads :=
  (seq, id) :: heads.filter (written ≤ ·.1)

/-- What a core does with an action of a connection. -/
inductive Ask where
  /-- Hand the request on through the operators' front and the request's work in IO. -/
  | front (seq : Nat) (request : Request)
  /-- Ask whoever answers pulls for part `index` of the stream whose head entered with `headId`. -/
  | pull (seq index headId : Nat) (head : Request) (after : Option String)
  | write (bytes : ByteArray)
  | close
  deriving Repr

/-- A pull is of the stream whose head entered the gate; a pull of a stream whose head did not
enter is in a state the core does not cover, and closes. -/
def ask (heads : Heads) : Conn.Action → Ask
  | .submit seq request => .front seq request
  | .pull seq index head after => match heads.lookup seq with
    | some id => .pull seq index id head after
    | none => .close
  | .interim _ bytes | .write _ bytes | .part _ bytes => .write bytes
  | .close => .close

/-- The stream a connection is woken under, and the one to close for it: the stream at the
front (`front`, the id its head entered the gate under), else the one `held`. When one stream
ends in the step that brings the next, pipelined behind it, to the front, the connection streams
on under another id: the one held is closed, and the next is the one woken. -/
def frontStream (front held : Option Nat) : Option (Nat × Option Nat) :=
  match front.or held with
  | some id => some (id, if held == some id then none else held)
  | none => none

/-- How often a core tells a connection `sent` after a step, while `sentDue` says: after a
`sent` the connection asks for a part, which writes nothing, or writes a heartbeat, after whose
`sent` nothing is due at the same moment. `LanesTests/Streaming.lean` checks that no `sent` is still
due after them, with a socket that takes every byte as it is written. -/
def sentRounds : Nat := 1

/-- Whether the connection is told that what it wrote was sent: it waits for that, and the
socket has taken every byte written, from `sent` on of `out`. -/
def sentDue (unsent : Bool) (out sent : Nat) : Bool :=
  unsent && out ≤ sent

end Lanes.Http.Streaming
