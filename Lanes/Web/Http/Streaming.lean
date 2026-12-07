/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Conn

/-!
Requests that stream, served on a core's loop: what a core does with each action of a connection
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
  /-- The head of a request that streams. -/
  | head
  | piece (index : Nat)
  | pull (index : Nat)
  deriving DecidableEq, Repr

/-- What the connection is told of the system's answer to its request numbered `seq`. -/
def Kind.event (seq : Nat) (response : Response) : Kind → Conn.Event
  | .whole => .answered seq response
  | .head => .responded seq response
  | .piece index => .took seq index response
  | .pull index => .pulled seq index response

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
  /-- Hand the head of a request that streams to the gate, and tell the connection the answer. -/
  | enter (seq : Nat) (request : Request)
  /-- Hand piece `index` of the body of the stream whose head entered with `headId` to whoever
  takes pieces, and tell the connection the answer. -/
  | piece (seq index headId : Nat) (head : Request) (data : ByteArray) (last : Bool)
  /-- Ask whoever answers pulls for part `index` of the stream whose head entered with `headId`. -/
  | pull (seq index headId : Nat) (head : Request) (after : Option String)
  /-- The body of the stream whose head entered with `headId` was cut short. -/
  | abort (headId : Nat)
  | write (bytes : ByteArray)
  | close
  deriving Repr

/-- A piece, a pull or an abort is of the stream whose head entered the gate; a piece or a pull of
a stream whose head did not enter is in a state the core does not cover, and closes. -/
def ask (heads : Heads) : Conn.Action → Ask
  | .submit seq request => .front seq request
  | .begin seq request => .enter seq request
  | .piece seq index head data last => match heads.lookup seq with
    | some id => .piece seq index id head data last
    | none => .close
  | .pull seq index head after => match heads.lookup seq with
    | some id => .pull seq index id head after
    | none => .close
  | .abort seq _ => match heads.lookup seq with
    | some id => .abort id
    | none => .write .empty
  | .interim _ bytes | .write _ bytes | .part _ bytes => .write bytes
  | .switch .. | .close => .close

/-- The protocol a connection is handed over to, when the action hands it over, its request may
switch (`wants`) and was answered `101`: the head, the answer and the bytes read after the head.
Any other handing over closes the connection (`ask`). -/
def switches (wants : Request → Bool) : Conn.Action → Option (Request × Response × ByteArray)
  | .switch _ head response rest =>
    if wants head && response.status == 101 then some (head, response, rest) else none
  | .submit .. | .begin .. | .piece .. | .pull .. | .abort .. | .interim .. | .write .. | .part .. | .close =>
    none

/-- The heads once the gate took what `ask` said, under `id`: a stream's head is kept. -/
def Heads.after (heads : Heads) (written id : Nat) : Ask → Heads
  | .enter seq _ => heads.enter written seq id
  | .piece .. | .pull .. | .abort _ | .front .. | .write _ | .close => heads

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
