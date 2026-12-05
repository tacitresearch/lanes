/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check

/-!
A connection whose requests stream, on a core's loop (`Lanes/Web/Http/Streaming.lean`): the
connection is `Conn.step`, and the core does what `Streaming.ask` says with each of its actions,
keeps its heads as `Heads.after` says, counts the bytes written that the socket has not taken,
and tells it `sent` `sentRounds` times while `sentDue` says. The client sends a download and then
a stream of events on the same connection, a stream of events, or an upload; the system answers
each request, piece and pull in any order with any answer it may give; the socket takes every
byte as it is written, or every byte or some when it will, or none until the connection is
closed; time passes, the client may leave and the server may stop. The search checks that the
system is asked for a part only when the socket holds no byte written, so that a connection
holds one part at most; that every piece and pull reaches the system tagged with the id its
stream's head entered with, which it always finds; that no `sent` is still due after the core's
turn; and that each stream's parts come.
-/

namespace LanesTests.Streaming

open Lanes Lanes.Check Lanes.Http Lanes.Http.Streaming

def streaming (r : Request) : Bool :=
  r.path == ["up"] || r.path == ["dl"] || r.path == ["ev"]

def cfg : Conn.Config :=
  { limits := { line_max := 40, head_max := 90, fields_max := 4, body_max := 4, chunks_max := 2 }
    inflight_max := 2, idle_ms := 9, head_ms := 9, body_ms := 9
    streams := some streaming, piece_max := 3, streamBody_max := 20, part_max := 4
    poll_ms := 1, heartbeat_ms := 2 }

/-- A download, then a stream of events on the same connection. -/
def download : ByteArray :=
  ("GET /dl HTTP/1.1\r\nHost: h\r\n\r\n" ++ "GET /ev HTTP/1.1\r\nHost: h\r\n\r\n").toUTF8

def events : ByteArray :=
  "GET /ev HTTP/1.1\r\nHost: h\r\n\r\n".toUTF8

def upload : ByteArray :=
  "POST /up HTTP/1.1\r\nHost: h\r\nContent-Length: 5\r\n\r\nabcde".toUTF8

def opening (r : Request) : Response :=
  if r.path == ["dl"] then Response.stream
  else if r.path == ["ev"] then Response.events
  else .text "got"

def partOf (r : Request) (index : Nat) : Response :=
  if r.path == ["ev"] then Sse.Event.response { data := s!"d{index}", id := some s!"e{index + 1}" }
  else Response.part s!"p{index}".toUTF8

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
  pieces : Nat := 0
  /-- The socket takes every byte as it is written. -/
  eager : Bool := false
  heartbeat : Bool := false

instance : Hashable Kind where
  hash
    | .whole => 0
    | .head => 1
    | .piece i => mixHash 2 (hash i)
    | .pull i => mixHash 3 (hash i)

def key (w : World) :=
  ((w.conn.buffer, w.conn.pos, w.conn.need, w.conn.seen, w.conn.slots, w.conn.written, w.conn.reading,
      w.conn.closed, w.conn.stage, w.conn.since_ms, w.conn.continued, w.conn.inflow, w.conn.unsent,
      w.conn.ending),
    (w.heads, w.queued, w.asks.map fun (id, seq, kind, _) => (id, seq, kind), w.next, w.entered,
      w.now, w.read, w.ended, w.stopped, w.closed),
    (w.busy, w.emptied, w.pullQueued, w.untagged, w.missed, w.trickled, w.slowPull, w.pulls,
      w.pieces, w.eager, w.heartbeat))

set_option synthInstance.maxSize 256 in
instance : BEq World := ⟨fun a b => key a == key b⟩
instance : Hashable World := ⟨fun w => hash (key w)⟩

def headOf : Stream.Msg → Nat
  | .piece head _ _ _ => head
  | .pull head _ _ => head
  | .abort head => head

def perform (w : World) : Ask → World
  | .front seq request =>
    { w with asks := w.asks ++ [(w.next, seq, .whole, request)], next := w.next + 1 }
  | .enter seq kind request =>
    let w := { w with asks := w.asks ++ [(w.next, seq, kind, request)], next := w.next + 1 }
    let w := { w with heads := w.heads.after w.conn.written (w.next - 1) (.enter seq kind request) }
    match kind with
    | .head => { w with entered := (seq, w.next - 1) :: w.entered }
    | .whole => w
    | .piece _ | .pull _ =>
      let tagged := (Stream.msg? request).any fun m => some (headOf m) == w.entered.lookup seq
      let w := { w with untagged := w.untagged || !tagged }
      match kind with
      | .pull _ =>
        { w with pullQueued := w.pullQueued || 0 < w.queued, slowPull := w.slowPull || w.trickled
                 pulls := w.pulls + 1 }
      | _ => { w with pieces := w.pieces + 1 }
  | .notify _ => w
  | .write bytes =>
    let w := { w with heartbeat := w.heartbeat || bytes == Conn.heartbeatChunk }
    if w.eager then w else { w with queued := w.queued + bytes.size }
  | .close => { w with closed := true }

def react (w : World) (event : Conn.Event) : World :=
  let (conn, actions) := w.conn.step cfg w.now event
  actions.foldl (init := { w with conn }) fun w a =>
    let missed := match a, ask w.heads a with
      | .piece .., .close | .pull .., .close => true
      | _, _ => false
    perform { w with missed := w.missed || missed } (ask w.heads a)

/-- Tell the connection `event`, then `sent` while `sentDue` says, as a core does after a write. -/
def tell (w : World) (event : Conn.Event) : World :=
  (List.range sentRounds).foldl (init := react w event) fun w _ =>
    if sentDue w.conn.unsent w.queued 0 then react w .sent else w

def answers (w : World) : List (String × World) :=
  w.asks.flatMap fun (id, seq, kind, request) =>
    let w := { w with asks := w.asks.filter (·.1 != id) }
    let say := fun (label : String) (w : World) (r : Response) => (label, tell w (kind.event seq r))
    match kind with
    | .whole => [say "answered" w (.text "r")]
    | .head =>
      [say "opened" w (opening request)]
        ++ (if w.busy then [] else [say "head refused: busy" { w with busy := true } busy])
    | .piece _ =>
      [say "piece taken" w Response.taken]
        ++ (if w.busy then [] else [say "piece refused: busy" { w with busy := true } busy])
    | .pull index =>
      (if index < 2 then [say "part" w (partOf request index)] else [])
        ++ (if w.emptied then [] else [say "nothing yet" { w with emptied := true } .nothing])
        ++ (if 1 ≤ index then [say "finished" w .finished] else [])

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

def model (stream : ByteArray) : Model World String where
  init := [{}, { eager := true }]
  next := next stream

def properties : List (Property World) :=
  [ .always "the system is asked for a part only when the socket holds no byte written"
      fun w => !w.pullQueued,
    .always "every piece and pull reaches the system tagged with the id its stream's head entered with"
      fun w => !w.untagged,
    .always "every piece and pull finds its stream's head" fun w => !w.missed,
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

def uploadProperties : List (Property World) :=
  [ .sometimes "an upload hands the system two pieces" fun w => 2 ≤ w.pieces ]

@[never_extract] def report (stream : ByteArray) (more : List (Property World)) :=
  search (model stream) (properties ++ more) {} id

def checks : IO (List (String × Bool)) := do
  let down := report download downloadProperties
  let evs := report events eventProperties
  let up := report upload uploadProperties
  for (name, r) in [("download", down), ("events", evs), ("upload", up)] do
    match r.failure with
    | some (.violated p t) => IO.eprintln s!"streaming {name}: {p}: {t.labels}"
    | some (.unreached ps) => IO.eprintln s!"streaming {name}: unreached {ps}"
    | some (.deadlock t) => IO.eprintln s!"streaming {name}: deadlock {t.labels}"
    | none => unless r.complete do IO.eprintln s!"streaming {name}: incomplete at {r.states}"
  return [
    ("streaming: on a core's loop a download and a stream of events after it on one connection are "
      ++ "asked for each part only once the socket took what was written, every pull tagged with "
      ++ "its head's id", down.ok),
    ("streaming: a stream of events likewise", evs.ok),
    ("streaming: an upload's pieces each reach the system tagged with its head's id", up.ok) ]

end LanesTests.Streaming
