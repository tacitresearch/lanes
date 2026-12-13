/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check

/-!
A connection of the HTTP server against a client and a system that do anything they may. The
loop reads the client's bytes in pieces of any of a few sizes, only while the connection wants
them and never more than its room; the client may leave at any moment, before, between or
inside requests; the system answers the requests in any order, some twice, and answers numbers
nobody asked; time passes, and the server may stop. The search explores every order of these
and checks what the connection promises.

The stream pipelines three requests: a `GET`, a `POST` that asks for `100 Continue`, and a
`HEAD` that closes the connection; a second stream has a request the reader refuses between two
it reads, after two; a third has a request with a chunked body between two without one. The
limits are small, so that the room of the buffer and the bound on requests in flight both come
into play.
-/

namespace LanesTests.HttpConn

open Lanes Lanes.Check Lanes.Http Lanes.Http.Conn

def cfg : Config :=
  { limits := { line_max := 40, head_max := 80, fields_max := 4, body_max := 4, chunks_max := 2 }
    inflight_max := 2, idle_ms := 2, head_ms := 2, body_ms := 3 }

def pipelined : ByteArray :=
  ("GET /a HTTP/1.1\r\nHost: h\r\n\r\n"
    ++ "POST /b HTTP/1.1\r\nHost: h\r\nContent-Length: 3\r\nExpect: 100-continue\r\n\r\nxyz"
    ++ "HEAD /c HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n").toUTF8

def smuggled : ByteArray :=
  ("GET /a HTTP/1.1\r\nHost: h\r\n\r\n" ++ "GET /z HTTP/1.1\r\nHost: h\r\n\r\n"
    ++ "GET /b HTTP/1.1\r\nHost: h\r\nContent-Length: 1\r\nContent-Length: 1\r\n\r\nx"
    ++ "GET /c HTTP/1.1\r\nHost: h\r\n\r\n").toUTF8

def chunked : ByteArray :=
  ("GET /a HTTP/1.1\r\nHost: h\r\n\r\n"
    ++ "POST /b HTTP/1.1\r\nHost: h\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nxy\r\n1\r\nz\r\n0\r\n\r\n"
    ++ "GET /c HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n").toUTF8

/-- The requests the reader reads in turn from the whole stream, up to one that closes, and the
refusal that ends them, if one does. -/
def readAll (bytes : ByteArray) : Nat → Nat → List Request.Incoming × Option Refusal
  | 0, _ => ([], none)
  | fuel + 1, pos =>
    match Request.read cfg.limits bytes pos with
    | .done incoming stop =>
      if incoming.close then ([incoming], none)
      else
        let (rest, why) := readAll bytes fuel stop
        (incoming :: rest, why)
    | .refuse why => ([], some why)
    | .more => ([], none)

def reply (seq : Nat) : Response := .text s!"r{seq}"

inductive Out where
  | interim (seq : Nat)
  | write (seq : Nat) (bytes : ByteArray)
  | close
  deriving DecidableEq, Hashable

structure World where
  conn : Conn := {}
  now : Nat := 0
  read : Nat := 0
  ended : Bool := false
  stopped : Bool := false
  submitted : List (Nat × Request) := []
  answered : List Nat := []
  twice : Bool := false
  stranger : Bool := false
  out : List Out := []
  /-- An action was asked for by a connection already closed. -/
  stray : Bool := false
  /-- A request was read from more than one piece. -/
  pieced : Bool := false
  /-- At a tick, a deadline had passed and still stood. -/
  overdue : Bool := false
  wasFull : Bool := false
  /-- A head that asks for `100 Continue` was whole behind a response not yet written. -/
  waited : Bool := false

def key (w : World) :=
  ((w.conn.buffer, w.conn.pos, w.conn.need, w.conn.seen, w.conn.slots, w.conn.written, w.conn.reading,
      w.conn.closed, w.conn.stage, w.conn.since_ms, w.conn.continued, w.conn.unsent),
    (w.now, w.read, w.ended, w.stopped, w.submitted.map (·.1), w.answered, w.twice, w.stranger),
    (w.out, w.stray, w.pieced, w.overdue, w.wasFull, w.waited))

instance : BEq World := ⟨fun a b => key a == key b⟩
instance : Hashable World := ⟨fun w => hash (key w)⟩

def perform (w : World) : Action → World
  | .submit seq request => { w with submitted := w.submitted ++ [(seq, request)] }
  | .interim seq _ => { w with out := w.out ++ [.interim seq] }
  | .write seq bytes => { w with out := w.out ++ [.write seq bytes] }
  | .close => { w with out := w.out ++ [.close] }
  | .pull .. | .part .. => { w with stray := true }

/-- The connection reads the body of a request whose head is whole and asks for `100 Continue`. -/
def awaitsContinue (c : Conn) : Bool :=
  !c.closed && c.reading && Request.read cfg.limits c.buffer c.pos matches .more
    && match Request.readHead cfg.limits c.buffer c.pos with
      | .done head _ => head.version == .http11 && head.expectsContinue
      | _ => false

def tell (w : World) (e : Event) : World :=
  let (conn, actions) := w.conn.step cfg w.now e
  let w := actions.foldl perform { w with conn, stray := w.stray || (w.conn.closed && !actions.isEmpty) }
  let overdue := match e, conn.deadline cfg with
    | .tick, some t => t ≤ w.now
    | _, _ => false
  { w with overdue := w.overdue || overdue, wasFull := w.wasFull || conn.stage == .full
           waited := w.waited || (awaitsContinue conn && !conn.slots.isEmpty) }

def next (stream : ByteArray) (w : World) : List (String × World) :=
  if w.conn.closed then []
  else
    let room := w.conn.room cfg
    let reads := if w.conn.wantsInput cfg && !w.ended then
      ([1, 9, 1000].filterMap fun piece =>
        let n := min piece (min room (stream.size - w.read))
        if n = 0 then none
        else
          let pieced := w.pieced || (w.conn.pos < w.conn.buffer.size && n < stream.size - w.read)
          some ("read", tell { w with read := w.read + n, pieced }
            (.received (stream.extract w.read (w.read + n)))))
        ++ [("the client leaves", tell { w with ended := true } .ended)]
      else []
    let answers := w.submitted.filterMap fun (seq, _) =>
      if w.answered.contains seq then
        if w.twice then none
        else some ("answered again", tell { w with twice := true } (.answered seq (reply 7)))
      else some ("answered", tell { w with answered := w.answered ++ [seq] } (.answered seq (reply seq)))
    reads ++ answers
      ++ (if w.conn.unsent then [("the socket takes what was written", tell w .sent)] else [])
      ++ (if w.stranger then [] else
        [("a number nobody asked is answered", tell { w with stranger := true } (.answered 9 (reply 9)))])
      ++ (if w.now < 3 then [("tick", tell { w with now := w.now + 1 } .tick)] else [])
      ++ (if w.stopped then [] else [("stop", tell { w with stopped := true } .stop)])

def model (stream : ByteArray) : Machine World String where
  init := [{}]
  next := next stream

def writes (w : World) : List (Nat × ByteArray) :=
  w.out.filterMap fun
    | .write seq bytes => some (seq, bytes)
    | _ => none

def position (w : World) (o : Out → Bool) : Option Nat := w.out.findIdx? o

/-- Each response written is the system's first answer to the request of its number, written as
that request asks, or the refusal or the timeout that ends the connection, which no request was
handed on for. -/
def answeredRight (stream : ByteArray) (w : World) : Bool :=
  let (expected, why) := readAll stream 8 0
  (writes w).all fun (seq, bytes) =>
    match w.submitted.find? (·.1 == seq), expected[seq]? with
    | some _, some incoming =>
      w.answered.contains seq && bytes == encode incoming.headOnly incoming.close (reply seq)
    | some _, none => false
    | none, _ =>
      bytes == timeout || why.any fun why => seq == expected.length && bytes == refusal why

/-- `100 Continue` is written after every earlier response, before its own, once. -/
def continuedInTurn (w : World) : Bool :=
  w.out.all fun
    | .interim seq =>
      w.out.count (.interim seq) == 1
        && (writes w).all fun (s, bytes) =>
          let here := (position w (· == .write s bytes)).getD 0
          let mine := (position w (· == .interim seq)).getD 0
          if s < seq then here < mine else if s == seq then mine < here else true
    | _ => true

/-- A request whose head asks for `100 Continue` has it once every earlier response is written. -/
def continuedOnceFirst (w : World) : Bool :=
  !(awaitsContinue w.conn && w.conn.slots.isEmpty && !w.conn.unsent) || w.out.contains (.interim w.conn.written)

/-- The client has sent everything, stayed, and every request handed on is answered, in no
time, and the socket has taken what was written: so every response is written and the connection closed after the one that asked. -/
def settled (stream : ByteArray) (w : World) : Bool :=
  w.read == stream.size && !w.ended && !w.stopped && w.now == 0
    && w.submitted.all (w.answered.contains ·.1) && !w.conn.unsent

def properties (stream : ByteArray) : List (Property World) :=
  let (expected, why) := readAll stream 8 0
  [ .always "responses are written in the order the requests were read, each once" fun w =>
      (writes w).map (·.1) == List.range (writes w).length,
    .always "the requests handed on are those the reader reads in turn from the whole stream"
      fun w => w.submitted == (List.range w.submitted.length).zip
        ((expected.take w.submitted.length).map (·.request)),
    .always "each response is the first answer to its request, or the refusal or timeout last"
      (answeredRight stream),
    .always "100 Continue goes out after the earlier responses and before its own" continuedInTurn,
    .always "a head that asks for 100 Continue has it once the earlier responses are written"
      continuedOnceFirst,
    .always "a closed connection asks for nothing more" fun w => !w.stray,
    .always "the connection closes once, and nothing is written after" fun w =>
      w.out.count .close ≤ 1 && (w.out.getLast?.all (· == .close) || !w.out.contains .close),
    .always "the buffer stays within its bound" fun w =>
      w.conn.pos ≤ w.conn.buffer.size && w.conn.buffer.size ≤ cfg.limits.message_max,
    .always "no more requests are in flight than the bound" fun w =>
      w.conn.slots.length ≤ cfg.inflight_max,
    .always "no deadline stands once it has passed" fun w => !w.overdue,
    .always "once settled, every request is answered on the wire and the connection closes"
      fun w => !settled stream w || why.isSome
        || ((writes w).length == expected.length && w.out.contains .close),
    .sometimes "every request is answered and the connection closes" fun w =>
      (writes w).length == expected.length + (if why.isSome then 1 else 0)
        && w.out.contains .close,
    .sometimes "a request is read from more than one piece" (·.pieced),
    .sometimes "requests in flight reach the bound" (·.wasFull),
    .sometimes "a request waits in the buffer behind a response the socket has not taken" fun w =>
      w.conn.unsent && w.conn.reading && w.conn.slots.isEmpty && w.conn.pos < w.conn.buffer.size,
    .sometimes "an answer is given twice" fun w => w.twice && !w.conn.closed,
    .sometimes "a request is refused or times out" fun w =>
      (writes w).any fun (seq, _) => !(w.submitted.any (·.1 == seq)) ]

/-- The connection remembers that it has read a chunk of a chunked body, and reads on after it. -/
def readOn (w : World) : Bool :=
  match w.conn.seen with
  | .chunks _ reached => 0 < reached.size
  | .head _ => false

/-- Not a constant, so that the search runs when the tests do, not whenever the test binary
starts, as it does for each child process. -/
@[never_extract] def report (stream : ByteArray) (more : List (Property World) := []) :=
  search (model stream) (properties stream ++ more) {} id

def checks : IO (List (String × Bool)) := do
  let pipelined := report pipelined
    [.sometimes "100 Continue goes out to a head that waited behind an earlier response" fun w =>
      w.waited && w.out.contains (.interim 1)]
  let smuggled := report smuggled
  let chunked := report chunked [.sometimes "a chunked body is read on from a chunk after its first" readOn]
  return [
    ("http conn: against a client that sends in any pieces, pipelines and leaves, every promise "
      ++ "holds", pipelined.ok),
    ("http conn: and with a request the reader refuses between two it reads",
      smuggled.ok),
    ("http conn: and with a chunked body, which is read on from where reading it stopped",
      chunked.ok)]

def steps (c : Conn) (events : List Event) : Conn × List Action :=
  c.run cfg (events.map (0, ·))

/-- The connection reads no more requests after a head that says `Connection: close`, but while
the stream of events it opened is at the front it is still read: what comes is dropped, and the
client leaving ends the stream with its last chunk and closes. -/
def hangUp : Bool :=
  let cfg : Config := {}
  let (c, opened) := ({} : Conn).step cfg 0
    (.received "GET /ev HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n".toUTF8)
  let (c, _) := c.step cfg 0 (.answered 0 Response.events)
  let watched := !c.reading && c.watching && c.wantsInput cfg
  let (c', more) := c.step cfg 0 (.received "GET /a HTTP/1.1\r\n\r\n".toUTF8)
  let (c'', ended) := c'.step cfg 0 .ended
  opened.any (· matches .submit 0 _) && watched && more.isEmpty && c'.buffer == c.buffer
    && ended.contains (.write 0 lastChunk) && ended.getLast? == some .close && c''.closed
    && !c''.wantsInput cfg

/-- The server stops while a request waits for its answer; the answer then opens a
stream, which ends at once: of events, its head and its last chunk, of bytes, cut short. Neither
pulls the system, and the connection closes. -/
def stopThenStream : Bool :=
  let cfg : Config := {}
  let answer (path : String) (r : Response) :=
    let (c, _) := ({} : Conn).step cfg 0 (.received s!"GET /{path} HTTP/1.1\r\nHost: h\r\n\r\n".toUTF8)
    let (c, _) := c.step cfg 0 .stop
    c.step cfg 0 (.answered 0 r)
  let noPull (actions : List Action) := !actions.any (· matches .pull ..)
  let (evs, evActions) := answer "ev" Response.events
  let (dl, dlActions) := answer "dl" Response.stream
  evActions.contains (.write 0 lastChunk) && evActions.getLast? == some .close && evs.closed
    && noPull evActions
    && dlActions.getLast? == some .close && dl.closed && noPull dlActions
    && !dlActions.any (· matches .write ..)

/-- A stream of bytes whose second part is empty: the chunk of no bytes is the one that ends a
response, so nothing is written for it and the stream is asked again `poll_ms` later. What is
written in all is the head, the two parts with bytes and one last chunk, at the end. -/
def emptyPart : Bool :=
  let cfg : Config := {}
  let events : List (Nat × Event) := [
    (0, .received "GET /dl HTTP/1.1\r\nHost: h\r\n\r\n".toUTF8), (0, .answered 0 Response.stream),
    (0, .sent), (0, .pulled 0 0 (.data "hello".toUTF8)), (0, .sent),
    (0, .pulled 0 1 (.data .empty)), (0, .sent), (cfg.poll_ms, .tick),
    (cfg.poll_ms, .pulled 0 2 (.data "second".toUTF8)), (cfg.poll_ms, .sent),
    (cfg.poll_ms, .pulled 0 3 .finish)]
  let (_, actions) := ({} : Conn).run cfg events
  let wrote := actions.foldl (init := ByteArray.empty) fun out a => match a with
    | .write _ bytes | .part _ bytes => out ++ bytes
    | _ => out
  let pulls := actions.filterMap fun | .pull _ index _ _ => some index | _ => none
  let body := "5\r\nhello\r\n6\r\nsecond\r\n0\r\n\r\n".toUTF8
  pulls == [0, 1, 2, 3] && wrote.size ≥ body.size
    && wrote.extract (wrote.size - body.size) wrote.size == body
    && (((String.fromUTF8? wrote).getD "").splitOn "0\r\n\r\n").length == 2

def tests : List (String × Bool) :=
  [ ("http conn: an empty part of a stream of bytes writes nothing, not the chunk that ends the "
      ++ "response, and the parts after it still come", emptyPart),
    ("http conn: a stream that opens after the server stops ends at once, of events with its last "
      ++ "chunk, of bytes cut short", stopThenStream),
    ("http conn: a stream of events after a head that says Connection: close is read for its end, "
      ++ "what else comes is dropped, and the client leaving ends it", hangUp),
    ("http conn: the model reads three requests and refuses one",
      (readAll pipelined 8 0).1.length == 3 && (readAll smuggled 8 0).1.length == 2
        && (readAll smuggled 8 0).2 == some .badRequest && (readAll chunked 8 0).1.length == 3),
    ("http conn: 100 Continue is sent for a head that asks, and the body then read",
      let (_, actions) := steps {} [.received
        "POST /b HTTP/1.1\r\nHost: h\r\nContent-Length: 3\r\nExpect: 100-continue\r\n\r\n".toUTF8,
        .received "xyz".toUTF8]
      actions.take 2 == [.interim 0 continueWire,
        .submit 0 { method := .post, path := ["b"], body := "xyz".toUTF8
                    headers := [("host", "h"), ("content-length", "3"), ("expect", "100-continue")] }]),
    ("http conn: 100 Continue is sent to a head read behind a request not yet answered, once that "
        ++ "one is",
      let (c, waiting) := steps {} [.received ("GET /a HTTP/1.1\r\nHost: h\r\n\r\n"
        ++ "POST /b HTTP/1.1\r\nHost: h\r\nContent-Length: 3\r\nExpect: 100-continue\r\n\r\n").toUTF8]
      let (c, answered) := steps c [.answered 0 (reply 0), .sent]
      let (_, body) := steps c [.received "xyz".toUTF8]
      !waiting.any (· matches .interim ..)
        && answered == [.write 0 (encode false false (reply 0)), .interim 1 continueWire]
        && body.any (· matches .submit 1 _) && !body.any (· matches .interim ..)),
    ("http conn: requests behind a response that is written and not sent are not read: a client "
        ++ "that takes nothing is owed the responses in flight and no more",
      let one := "GET /a HTTP/1.1\r\nHost: h\r\n\r\n"
      let (c, first) := steps {} [.received (one ++ one ++ one ++ one).toUTF8]
      let asked := first.filterMap fun | .submit seq _ => some seq | _ => none
      let (c, held) := asked.foldl (init := (c, [])) fun (c, out) seq =>
        let (c, more) := steps c [.answered seq (reply seq)]
        (c, out ++ more)
      let (_, freed) := steps c [.sent]
      !asked.isEmpty && asked.length < 4
        && (held.filter (· matches .write ..)).length == asked.length
        && !held.any (· matches .submit ..)
        && freed.any (· matches .submit ..)),
    ("http conn: a request that waits in the buffer for an unsent response is not idle time: the "
        ++ "connection is not closed on before the request is read, and reads it once sent",
      let one := "GET /a HTTP/1.1\r\nHost: h\r\n\r\n"
      let (c, _) := steps {} [.received one.toUTF8, .answered 0 (reply 0), .received one.toUTF8]
      let waits := c.unsent && c.slots.isEmpty && c.pos < c.buffer.size
      let (late, at_) := c.run cfg [(cfg.idle_ms + 5, .tick)]
      let (_, freed) := late.run cfg [(cfg.idle_ms + 5, .sent)]
      -- With nothing waiting, the same connection is closed at the idle deadline as before.
      let (idle, _) := steps {} [.received one.toUTF8, .answered 0 (reply 0)]
      let (gone, _) := idle.run cfg [(cfg.idle_ms + 5, .tick)]
      waits && c.deadline cfg == none && !late.closed && late.reading && at_.isEmpty
        && freed.any (· matches .submit 1 _) && gone.closed),
    ("http conn: the chunk that ends a stream is unsent like any response: no request behind it "
        ++ "is read until it is sent",
      let (c, _) := steps {} [.received ("GET /s HTTP/1.1\r\nHost: h\r\n\r\n"
        ++ "GET /a HTTP/1.1\r\nHost: h\r\n\r\n").toUTF8]
      let (c, _) := steps c [.answered 0 (.stream 200 []), .sent]
      let (c, ended) := steps c [.pulled 0 0 .finish]
      ended.contains (.write 0 lastChunk) && c.unsent),
    ("http conn: a stream to an HTTP/1.0 client, which reads no chunked body, is written plain: "
        ++ "no transfer coding, the parts as they are, and the connection's close ends it",
      let run (version : String) : Conn × List Action × String :=
        let (c, actions) := steps {} [.received s!"GET /s HTTP/{version}\r\nHost: h\r\n\r\n".toUTF8,
          .answered 0 (.stream 200 []), .sent, .pulled 0 0 (.data "hello".toUTF8), .sent,
          .pulled 0 1 .finish]
        let wrote := actions.foldl (init := ByteArray.empty) fun out (a : Action) => match a with
          | .write _ bytes | .part _ bytes => out ++ bytes
          | _ => out
        (c, actions, (String.fromUTF8? wrote).getD "?")
      let (old, oldActions, oldText) := run "1.0"
      let (_, _, newText) := run "1.1"
      old.closed && oldActions.getLast? == some .close
        -- Its end writes no bytes, so leaves nothing unsent.
        && !old.unsent
        && !oldText.toLower.contains "transfer-encoding" && oldText.toLower.contains "connection: close"
        && oldText.endsWith "\r\n\r\nhello"
        && newText.toLower.contains "transfer-encoding: chunked"
        && newText.endsWith "5\r\nhello\r\n0\r\n\r\n"),
    ("http conn: a head over its limit is refused with 431 and the connection closed",
      let (c, actions) := steps {}
        [.received ("GET / HTTP/1.1\r\nHost: h\r\nX: " ++ String.ofList (List.replicate 70 'a')).toUTF8]
      c.closed && actions == [.write 0 (refusal .fieldsTooLarge), .close]
        && (String.fromUTF8? (refusal .fieldsTooLarge)).any (·.startsWith "HTTP/1.1 431")),
    ("http conn: more bytes than its room close the connection at once",
      let (c, actions) := steps {} [.received (ByteArray.mk (Array.replicate 145 65))]
      c.closed && actions == [.close]),
    ("http conn: a broken socket closes at once, with requests in flight",
      let (c, actions) := steps {} [.received "GET / HTTP/1.1\r\nHost: h\r\n\r\n".toUTF8, .broken]
      c.closed && actions.getLast? == some .close && actions.length == 2),
    ("http conn: an idle connection is closed at its deadline, with nothing written",
      let (c, actions) := ({} : Conn).run cfg [(1, .tick), (2, .tick)]
      c.closed && actions == [.close]),
    ("http conn: a HEAD is answered with the length of the body and no body",
      encode true false (.text "four") == "HTTP/1.1 200 \r\nContent-Length: 4\r\ncontent-type: text/plain; charset=utf-8\r\nX-Content-Type-Options: nosniff\r\n\r\n".toUTF8),
    ("http conn: 204 and 304 omit Content-Length on both GET and HEAD",
      let r204 : Response := { status := 204 }
      let r304 : Response := { status := 304, headers := [("etag", "\"abc\"")] }
      let s204 := (String.fromUTF8? (encode false false r204)).getD ""
      let s304 := (String.fromUTF8? (encode false false r304)).getD ""
      let h204 := (String.fromUTF8? (encode true false r204)).getD ""
      !s204.contains "Content-Length" && !s304.contains "Content-Length" && !h204.contains "Content-Length"),
    ("http conn: framing/Connection headers are stripped; malformed headers and bad status fail closed to 500 with close and nosniff",
      sendable false { status := 99, headers := [("Content-Length", "9"), ("a b", "c"), ("x", "ok")] }
          == { status := 500, headers := [("X-Content-Type-Options", "nosniff"), ("Connection", "close")] }
        && sendable true { headers := [("Content-Length", "9"), ("x", " y")] }
          == { status := 500, headers := [("X-Content-Type-Options", "nosniff"), ("Connection", "close")] }
        && sendable true { headers := [("Content-Length", "9"), ("Connection", "keep-alive"), ("x", "ok")] }
          == { headers := [("x", "ok"), ("X-Content-Type-Options", "nosniff"), ("Connection", "close")] }
        && (streamed false { status := 200 }).headers.contains ("X-Content-Type-Options", "nosniff")),
    ("http conn: every response says nosniff, once, the refusals' included",
      (sendable false (.text "a")).headers.contains ("X-Content-Type-Options", "nosniff")
        && (sendable false { headers := [("x-content-type-options", "nosniff")] }).headers
          == [("x-content-type-options", "nosniff")]
        && (((String.fromUTF8? (refusal .contentTooLarge)).getD "").splitOn
          "X-Content-Type-Options: nosniff").length == 2),
    ("http conn: the date is the wall clock's second, in IMF-fixdate",
      httpDate 784111777000 == some "Sun, 06 Nov 1994 08:49:37 GMT"
        && httpDate 784111777999 == httpDate 784111777000),
    ("http conn: given the date, every response carries it once, unless it has its own",
      let date := httpDate 784111777000
      let answered := { ({} : Conn) with date }.run cfg
        [(0, .received "GET /a HTTP/1.1\r\nHost: h\r\n\r\n".toUTF8), (0, .answered 0 (.text "a"))]
      (answered.2.any fun
          | .write 0 bytes => (((String.fromUTF8? bytes).getD "").splitOn
              "Date: Sun, 06 Nov 1994 08:49:37 GMT\r\n").length == 2
          | _ => false)
        && (sendable false { headers := [("date", "x")] } date).headers.filter
            (·.1.toLower == "date") == [("date", "x")]
        && (sendable false { status := 99 } date).headers
          == [("X-Content-Type-Options", "nosniff"), ("Date", "Sun, 06 Nov 1994 08:49:37 GMT"),
            ("Connection", "close")]
        && (sendable false (.text "a")).headers.all (·.1 != "Date")),
    ("http conn: a refusal of its own carries the date and is noted with its status, once",
      let (c, actions) := { ({} : Conn) with date := httpDate 0 }.run cfg
        [(0, .received ("GET / HTTP/1.1\r\nHost: h\r\nX: " ++ String.ofList (List.replicate 70 'a')).toUTF8)]
      c.refused == some 431 && actions == [.write 0 (refusal .fieldsTooLarge (httpDate 0)), .close]
        && (String.fromUTF8? (refusal .fieldsTooLarge (httpDate 0))).any
          (·.contains "Date: Thu, 01 Jan 1970 00:00:00 GMT")),
    ("http conn: a request cut short at its deadline is noted as a 408; an idle close is not",
      let (cut, actions) := ({} : Conn).run cfg [(0, .received "GET / HT".toUTF8), (5, .tick)]
      let (idle, _) := ({} : Conn).run cfg [(1, .tick), (2, .tick)]
      cut.refused == some 408 && actions == [.write 0 timeout, .close] && idle.refused == none),
    ("http conn: a request read and answered is not noted as refused",
      let (c, _) := steps {} [.received "GET / HTTP/1.1\r\nHost: h\r\n\r\n".toUTF8, .answered 0 {}]
      c.refused == none),
    ("http conn: no more connections are taken than the bound, and one is once one leaves",
      let (a, n) := ({} : Count).admit 1
      let (b, n) := n.admit 1
      let (c, _) := n.leave.admit 1
      a && !b && c) ]

end LanesTests.HttpConn
