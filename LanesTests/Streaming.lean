/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check

/-!
A connection whose responses stream, on a core's loop (`Lanes/Web/Http/Streaming.lean`): the
connection is `Conn.step`, and the core does what `Streaming.ask` says with each of its actions,
keeps the id of each request whose answer opens a stream as `Heads.enter` says, counts the bytes
written that the socket has not taken, and tells it `sent` `sentRounds` times while `sentDue`
says. The client sends a download and then a stream of events on the same connection, or a
stream of events; the system answers each request and pull in any order with any answer it may
give; the socket takes every byte as it is written, or every byte or some when it will, or none
until the connection is closed; time passes, the client may leave and the server may stop. The
search checks that the system is asked for a part only when the socket holds no byte written, so
that a connection holds one part at most; that every pull reaches the system tagged with the id
its stream's head entered with, which it always finds; that no `sent` is still due after the
core's turn; and that each stream's parts come.
-/

namespace LanesTests.Streaming

open Lanes Lanes.Check Lanes.Http Lanes.Http.Streaming

def cfg : Conn.Config :=
  { limits := { line_max := 40, head_max := 90, fields_max := 4, body_max := 4, chunks_max := 2 }
    inflight_max := 2, idle_ms := 9, head_ms := 9, body_ms := 9
    part_max := 4
    poll_ms := 1, heartbeat_ms := 2 }

/-- A download, then a stream of events on the same connection. -/
def download : ByteArray :=
  ("GET /dl HTTP/1.1\r\nHost: h\r\n\r\n" ++ "GET /ev HTTP/1.1\r\nHost: h\r\n\r\n").toUTF8

def events : ByteArray :=
  "GET /ev HTTP/1.1\r\nHost: h\r\n\r\n".toUTF8

def opening (r : Request) : Response :=
  if r.path == ["dl"] then Response.stream
  else if r.path == ["ev"] then Response.events
  else .text "got"

def partOf (r : Request) (index : Nat) : Stream.Part :=
  if r.path == ["ev"] then .event { data := s!"d{index}", id := some s!"e{index + 1}" }
  else .data s!"p{index}".toUTF8

structure World where
  conn : Conn := {}
  heads : Heads := []
  /-- Bytes written that the socket has not taken. -/
  queued : Nat := 0
  /-- What is with the system: its id, the request's number, the kind of answer and the request. -/
  asks : List (Nat × Nat × Kind × Request) := []
  next : Nat := 0
  /-- The id each stream's head entered with, never forgotten. -/
  entered : List (Nat × Nat) := []
  now : Nat := 0
  read : Nat := 0
  ended : Bool := false
  stopped : Bool := false
  /-- The connection was closed, by itself or for a client that takes nothing. -/
  closed : Bool := false
  busy : Bool := false
  emptied : Bool := false
  pullQueued : Bool := false
  untagged : Bool := false
  missed : Bool := false
  trickled : Bool := false
  slowPull : Bool := false
  pulls : Nat := 0
  /-- The socket takes every byte as it is written. -/
  eager : Bool := false
  heartbeat : Bool := false

instance : Hashable Kind where
  hash
    | .whole => 0
    | .pull i => mixHash 1 (hash i)

def key (w : World) :=
  ((w.conn.buffer, w.conn.pos, w.conn.need, w.conn.seen, w.conn.slots, w.conn.written, w.conn.reading,
      w.conn.closed, w.conn.stage, w.conn.since_ms, w.conn.continued, w.conn.unsent,
      w.conn.ending),
    (w.heads, w.queued, w.asks.map fun (id, seq, kind, _) => (id, seq, kind), w.next, w.entered,
      w.now, w.read, w.ended, w.stopped, w.closed),
    (w.busy, w.emptied, w.pullQueued, w.untagged, w.missed, w.trickled, w.slowPull, w.pulls,
      w.eager, w.heartbeat))

set_option synthInstance.maxSize 256 in
instance : BEq World := ⟨fun a b => key a == key b⟩
instance : Hashable World := ⟨fun w => hash (key w)⟩

def perform (w : World) : Ask → World
  | .front seq request =>
    { w with asks := w.asks ++ [(w.next, seq, .whole, request)], next := w.next + 1 }
  | .pull seq index headId head _ =>
    { w with asks := w.asks ++ [(w.next, seq, Kind.pull index, head)], next := w.next + 1
             untagged := w.untagged || some headId != w.entered.lookup seq
             pullQueued := w.pullQueued || 0 < w.queued, slowPull := w.slowPull || w.trickled
             pulls := w.pulls + 1 }
  | .write bytes =>
    let w := { w with heartbeat := w.heartbeat || bytes == Conn.heartbeatChunk }
    if w.eager then w else { w with queued := w.queued + bytes.size }
  | .close => { w with closed := true }

def react (w : World) (event : Conn.Event) : World :=
  let (conn, actions) := w.conn.step cfg w.now event
  actions.foldl (init := { w with conn }) fun w a =>
    let missed := match a, ask w.heads a with
      | .pull .., .close => true
      | _, _ => false
    perform { w with missed := w.missed || missed } (ask w.heads a)

/-- Tell the connection `event`, then `sent` while `sentDue` says, as a core does after a write. -/
def tell (w : World) (event : Conn.Event) : World :=
  (List.range sentRounds).foldl (init := react w event) fun w _ =>
    if sentDue w.conn.unsent w.queued 0 then react w .sent else w

def answers (w : World) : List (String × World) :=
  w.asks.flatMap fun (id, seq, kind, request) =>
    let w := { w with asks := w.asks.filter (·.1 != id) }
    match kind with
    | .whole =>
      let say := fun (label : String) (w : World) (r : Response) =>
        (label, tell w (Kind.whole.event seq r))
      let r := opening request
      let opened := if (Stream.mode? r).isSome then
          { w with heads := w.heads.enter w.conn.written seq id, entered := (seq, id) :: w.entered }
        else w
      [say "answered" opened r]
        ++ (if w.busy then [] else [say "refused: busy" { w with busy := true } busy])
    | .pull index =>
      let say := fun (label : String) (w : World) (p : Stream.Part) =>
        (label, tell w ((Kind.pull index).event seq p))
      (if index < 2 then [say "part" w (partOf request index)] else [])
        ++ (if w.emptied then [] else [say "nothing yet" { w with emptied := true } .nothing])
        ++ (if 1 ≤ index then [say "finished" w .finish] else [])

def next (stream : ByteArray) (w : World) : List (String × World) :=
  if w.closed || (w.conn.closed && w.queued == 0) then []
  else
    let reads :=
      if w.conn.wantsInput cfg && !w.ended && w.read < stream.size then
        let n := min (w.conn.room cfg) (stream.size - w.read)
        if n == 0 then []
        else [("read", tell { w with read := w.read + n } (.received (stream.extract w.read (w.read + n))))]
      else []
    let takes :=
      if w.queued == 0 then []
      else [("the socket takes all", tell { w with queued := 0 } .tick),
            ("the client takes nothing until it is closed", { w with closed := true })]
        ++ (if 1 < w.queued then [("the socket takes some", { w with queued := w.queued - 1, trickled := true })]
            else [])
    reads ++ answers w ++ takes
      ++ (if w.now < 3 then [("tick", tell { w with now := w.now + 1 } .tick)] else [])
      ++ (if w.read == stream.size && !w.ended then [("the client leaves", tell { w with ended := true } .ended)] else [])
      ++ (if w.stopped then [] else [("stop", tell { w with stopped := true } .stop)])

def model (stream : ByteArray) : Machine World String where
  init := [{}, { eager := true }]
  next := next stream

def properties : List (Property World) :=
  [ .always "the system is asked for a part only when the socket holds no byte written"
      fun w => !w.pullQueued,
    .always "every pull reaches the system under the id its stream's head entered with"
      fun w => !w.untagged,
    .always "every pull finds its stream's head" fun w => !w.missed,
    .always "after the core's turn no sent is still due to an open connection"
      fun w => w.closed || w.conn.closed || !sentDue w.conn.unsent w.queued 0 ]

def downloadProperties : List (Property World) :=
  [ .sometimes "a download, then a stream of events on the same connection, are asked for four parts"
      fun w => 4 ≤ w.pulls,
    .sometimes "a part is asked for after the socket took what was written a little at a time"
      fun w => w.slowPull ]

def eventProperties : List (Property World) :=
  [ .sometimes "a stream of events is asked for two parts" fun w => 2 ≤ w.pulls,
    .sometimes "a stream of events to a socket that takes every byte as it is written is asked for two parts"
      fun w => w.eager && 2 ≤ w.pulls,
    .sometimes "a heartbeat is written to a socket that takes every byte as it is written"
      fun w => w.eager && w.heartbeat,
    .sometimes "a part of events is asked for after the socket took what was written a little at a time"
      fun w => w.slowPull ]

@[never_extract] def report (stream : ByteArray) (more : List (Property World)) :=
  search (model stream) (properties ++ more) {} id

def checks : IO (List (String × Bool)) := do
  let down := report download downloadProperties
  let evs := report events eventProperties
  for (name, r) in [("download", down), ("events", evs)] do
    match r.failure with
    | some (.violated p t) => IO.eprintln s!"streaming {name}: {p}: {t.labels}"
    | some (.unreached ps) => IO.eprintln s!"streaming {name}: unreached {ps}"
    | some (.deadlock t) => IO.eprintln s!"streaming {name}: deadlock {t.labels}"
    | none => unless r.complete do IO.eprintln s!"streaming {name}: incomplete at {r.states}"
  return [
    ("streaming: on a core's loop a download and a stream of events after it on one connection are "
      ++ "asked for each part only once the socket took what was written, every pull under "
      ++ "its head's id", down.ok),
    ("streaming: a stream of events likewise", evs.ok),
    ("streaming: a stream that comes to the front behind one that ended is the one woken, and "
      ++ "the one that ended is closed; the stream held stays while it is at the front",
      frontStream (some 8) (some 7) == some (8, some 7) && frontStream (some 7) (some 7) == some (7, none)
        && frontStream none (some 7) == some (7, none) && frontStream (some 8) none == some (8, none)
        && frontStream none none == none) ]

end LanesTests.Streaming
