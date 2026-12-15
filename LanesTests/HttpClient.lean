/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check
import Lanes.Testing
import LanesTests.Live
import LanesTests.Tls

/-!
The HTTP client adapter: the wire format as pure functions, a caller model-checked against what
a called service may do, and the same caller run against a real server, a closed port, and
servers that never answer, keep the connection or send too much.
-/

namespace LanesTests.HttpClient

open Lanes Lanes.Http Std Std.Async

def bytes (s : String) : ByteArray := s.toUTF8

def body? (response : Option Response) : Option String :=
  response.bind fun r => String.fromUTF8? r.body

def get (headers : List (String × String)) : Request := { method := .get, path := [], headers }

def own : List String :=
  ["GET / HTTP/1.1", "Host: 10.0.0.1", "Connection: close", "Content-Length: 0"]

def headLines (r : Request) (host : String := "10.0.0.1") : Option (List String) := do
  let text ← String.fromUTF8? (← r.wire host)
  return ((text.splitOn "\r\n\r\n").headD "").splitOn "\r\n"

def calm (c : Char) : Bool := c == '\t' || (c.val ≥ 32 && c.val != 127)

/-- What a server must find in whatever is written: one of each header that frames the message
and no `Transfer-Encoding`, however leniently it reads a name; no control character but tab in
any line, and a request line of three parts; the body right after the first blank line. A
request is refused only for its host. -/
def framed (r : Request) (host : String) : Bool :=
  match r.wire host with
  | none => host.isEmpty || !host.toList.all fun c => 33 ≤ c.val && c.val ≤ 126
  | some wire =>
    match headEnd wire with
    | none => false
    | some bodyStart =>
      let lines := ((String.fromUTF8? (wire.extract 0 (bodyStart - 4))).getD "\n").splitOn "\r\n"
      let names := (lines.drop 1).map fun line =>
        ((line.splitOn ":").headD "").trimAscii.toString.toLower
      wire.extract bodyStart wire.size == r.body && lines.all (·.toList.all calm)
        && ((lines.headD "").splitOn " ").length == 3 && !(lines.headD "").toList.contains '\t'
        && names.count "content-length" == 1 && names.count "host" == 1
        && names.count "connection" == 1 && !names.contains "transfer-encoding"
        && !names.contains ""

def hostileNames : List String :=
  ["X-Ok", "Content-Length", "content-length ", " content-length", "Content-Length\t",
    "Transfer-Encoding", "transfer-encoding ", "TRANSFER-ENCODING", "\tTransfer-Encoding", "Host",
    "Host ", "Connection", "", " ", "a b", "a:b", "X\r\nContent-Length", "X\nTransfer-Encoding",
    "X\r", "X\x00", "é"]

def hostileValues : List String :=
  ["1", "chunked", "", "a\r\nContent-Length: 5", "a\nTransfer-Encoding: chunked", "a\rb", "a\x00",
    "a\tb", " padded ", "é", "\r\n\r\nGET / HTTP/1.1"]

def hostileRequests : List (Request × String) :=
  ["10.0.0.1", "h\r\nTransfer-Encoding: chunked", "h h", "h\x00", ""].flatMap fun host =>
    hostileNames.flatMap fun name =>
      (hostileValues.flatMap fun value =>
        ["", "hi", "\r\n\r\n"].map fun body =>
          ({ method := .post, path := ["a\r\nb c"], query := [(value, name)]
             headers := [(name, value)], body := bytes body }, host))
      ++ hostileNames.map fun other =>
        ({ method := .get, path := [], headers := [(name, "1"), (other, "chunked")] }, host)

def chunkedHead : String := "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n"

def parse (text : String) : Option Response := Response.parse (bytes text)

def refused (text : String) : Bool := (parse text).isNone

def lengthResponse : String := "HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nhello"

def chunkedResponse : String := chunkedHead ++ "3\r\nhel\r\n2;x=y\r\nlo\r\n0\r\n\r\n"

def trailerResponse : String := chunkedHead ++ "5\r\nhello\r\n0\r\nX-Sum: 1\r\nX-More: 2\r\n\r\n"

/-- The response is whole exactly when its last byte has arrived, with the connection still
open; before that more is awaited, and a connection that ends before that is refused. -/
def wholeAtLastByte (text : String) : Bool :=
  let all := bytes text
  let whole := fun (reading : Reading Response) =>
    match reading with
    | .done (some r) => r.status == 200 && String.fromUTF8? r.body == some "hello"
    | _ => false
  (List.range all.size).all (fun n =>
      Response.read 4096 (all.extract 0 n) false == .more
        && Response.read 4096 (all.extract 0 n) true == .done none)
    && whole (Response.read 4096 all false) && whole (Response.read 4096 all true)
    && whole (Response.read 4096 (all ++ bytes "HTTP/1.1 500 Extra\r\n\r\n") false)

def manyChunks (count : Nat) : ByteArray :=
  (List.range count).foldl (init := bytes chunkedHead) (fun wire n =>
    wire.push 49 |>.push 13 |>.push 10 |>.push (97 + n % 26).toUInt8 |>.push 13 |>.push 10)
    ++ bytes "0\r\n\r\n"

def manyChunksBody (count : Nat) : ByteArray :=
  ⟨(Array.range count).map fun n => (97 + n % 26).toUInt8⟩

/-- info: 'Lanes.Http.Request.fields_framing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Request.fields_framing

/-- info: 'Lanes.Http.Request.head_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Request.head_plain

/-- info: 'Lanes.Http.Response.read_ended' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Response.read_ended

def requestTests : List (String × Bool) :=
  [ ("http wire: a request is written with its path and query escaped and no smuggled header",
      (({ method := .post, path := ["a b", "c"], query := [("q", "x&y")]
          headers := [("X-Test", "1"), ("Evil", "a\r\nInjected: 1")], body := bytes "hi" } :
        Request).wire "10.0.0.1")
        == some (bytes ("POST /a%20b/c?q=x%26y HTTP/1.1\r\nHost: 10.0.0.1\r\nConnection: close\r\n"
          ++ "Content-Length: 2\r\nX-Test: 1\r\n\r\nhi"))),
    ("http wire: the caller's framing headers are dropped in favour of the writer's own",
      headLines (get [("Transfer-Encoding", "chunked"), ("transfer-encoding", "gzip"),
        ("Content-Length", "99"), ("HOST", "evil"), ("connection", "keep-alive"), ("X-Kept", "1")])
        == some (own ++ ["X-Kept: 1"])),
    ("http wire: a header whose name is not a token is not written",
      headLines (get [("Content-Length ", "9"), ("content-length\t", "9"), ("Host ", "evil"),
        ("", "empty"), ("X Y", "space"), ("X:Y", "colon"), ("X\r\nY", "break"), ("X\x00", "nul"),
        ("X-Kept", "1")])
        == some (own ++ ["X-Kept: 1"])),
    ("http wire: a header whose value has a control character other than tab is not written",
      headLines (get [("A", "a\rb"), ("B", "a\nb"), ("C", "a\x00b"), ("D", "a\x7fb"),
        ("E", "a\tb")])
        == some (own ++ ["E: a\tb"])),
    ("http wire: a host with a control character or a space is refused",
      ["10.0.0.1\r\nX-Injected: 1", "10.0.0.1 x", "10.0.0.1\x00", "10.0.0.1\t", "a\nb", "a\rb",
        ""].all fun host => ((get []).wire host).isNone),
    ("http wire: a control character or a space in the path or the query is written escaped",
      headLines { method := .get, path := ["a b\r\nX: 1", "\x00"], query := [("k\r\n", "v \t")] }
        == some ("GET /a%20b%0D%0AX%3A%201/%00?k%0D%0A=v%20%09 HTTP/1.1" :: own.drop 1)),
    ("http wire: whatever the headers, host and body, what is written is framed once",
      hostileRequests.all fun (r, host) => framed r host) ]

def responseTests : List (String × Bool) :=
  [ ("http wire: a response with a length is read to that length",
      let r := parse "HTTP/1.1 201 Created\r\nContent-Length: 2\r\nX-A: b\r\n\r\nokEXTRA"
      r.map (·.status) == some 201 && body? r == some "ok"
        && (r.bind (·.headers.lookup "x-a")) == some "b"),
    ("http wire: a chunked response is put together",
      body? (parse (chunkedHead ++ "4\r\nWiki\r\n5;ext=1\r\npedia\r\n0\r\n\r\n"))
        == some "Wikipedia"),
    ("http wire: without a length the body runs to the end",
      body? (parse "HTTP/1.0 200 OK\r\n\r\nall of it") == some "all of it"),
    ("http wire: a cut body, a cut chunk, a cut head, what is not HTTP or not UTF-8 are refused",
      [ "HTTP/1.1 200 OK\r\nContent-Length: 10\r\n\r\nshort",
        chunkedHead ++ "4\r\nWi",
        "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n",
        "SSH-2.0-OpenSSH\r\n\r\n", "" ].all refused
        && (Response.parse
          (bytes "HTTP/1.1 200 OK\r\nX-A: " ++ ⟨#[0xff]⟩ ++ bytes "\r\n\r\n")).isNone),
    ("http wire: two lengths that differ are refused; two that agree are one",
      refused "HTTP/1.1 200 OK\r\nContent-Length: 2\r\nContent-Length: 3\r\n\r\nabc"
        && refused "HTTP/1.1 200 OK\r\nContent-Length: 2\r\nContent-Length: x\r\n\r\nabc"
        && body? (parse "HTTP/1.1 200 OK\r\nContent-Length: 2\r\ncontent-length: 2\r\n\r\nabc")
          == some "ab"),
    ("http wire: a length that is not all digits is refused",
      ["abc", "-1", "1_0", "+1", "0x10", "1 0", "1,1", "", "١", "10000000000000000000"].all
        fun length => refused s!"HTTP/1.1 200 OK\r\nContent-Length: {length}\r\n\r\n0123456789"),
    ("http wire: a status that is not three digits is refused",
      ["20", "2000", "2x0", "200OK", "-20", "2_0", "", "099", "٢٠٠"].all fun code =>
        refused s!"HTTP/1.1 {code} OK\r\nContent-Length: 0\r\n\r\n"),
    ("http wire: a version other than HTTP/1.0 and HTTP/1.1 is refused",
      ["HTTP/1.2", "HTTP/1.", "HTTP/1.10", "HTTP/2", "HTTP/0.9", "http/1.1", "HTTP/1.1x", ""].all
          (fun version => refused s!"{version} 200 OK\r\nContent-Length: 0\r\n\r\n")
        && ["HTTP/1.0", "HTTP/1.1"].all fun version =>
          (parse s!"{version} 200 OK\r\nContent-Length: 0\r\n\r\n").map (·.status) == some 200),
    ("http wire: a transfer coding other than chunked alone is refused",
      ["gzip", "gzip, chunked", "chunked, gzip", "identity", "chunkedx", "chunked;q=1", ""].all
          (fun coding =>
            refused s!"HTTP/1.1 200 OK\r\nTransfer-Encoding: {coding}\r\n\r\n2\r\nok\r\n0\r\n\r\n")
        && refused ("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nTransfer-Encoding: chunked"
          ++ "\r\n\r\n2\r\nok\r\n0\r\n\r\n")
        && refused ("HTTP/1.1 200 OK\r\nContent-Length: 2\r\nTransfer-Encoding: chunked"
          ++ "\r\n\r\n2\r\nok\r\n0\r\n\r\n")
        && body? (parse
            "HTTP/1.1 200 OK\r\ntransfer-encoding: \t CHUNKED \r\n\r\n2\r\nok\r\n0\r\n\r\n")
          == some "ok"),
    ("http wire: chunk data not followed by CRLF is refused",
      ["2\r\nokXX0\r\n\r\n", "2\r\nok0\r\n\r\n", "2\r\nok\n0\r\n\r\n", "2\r\nok\r0\r\n\r\n",
        "2\r\nok\r\r\n0\r\n\r\n", "1\r\nok\r\n0\r\n\r\n", "3\r\nok\r\n0\r\n\r\n"].all fun body =>
          refused (chunkedHead ++ body)),
    ("http wire: a last chunk without the final CRLF is refused; trailers are skipped",
      ["0\r\n", "0\r\n\r", "0", "0\r", "2\r\nok\r\n", "2\r\nok\r\n0\r\nX-Sum: 1\r\n"].all
          (fun body => refused (chunkedHead ++ body))
        && body? (parse (chunkedHead ++ "2\r\nok\r\n0\r\nX-Sum: 1\r\n\r\n")) == some "ok"
        && body? (parse (chunkedHead ++ "0\r\n\r\n")) == some ""),
    ("http wire: a chunk size that is not one to sixteen hex digits is refused",
      ["", "g", "0x2", "-2", " 2", "2 2", "2\n", "00000000000000002", "2;\x00", "2x",
          "2;" ++ String.ofList (List.replicate 300 'e')].all
          (fun size => refused (chunkedHead ++ size ++ "\r\nok\r\n0\r\n\r\n"))
        && ["2", "0000000000000002", "2 \t", "2;a=b", "2 ; a=\"b c\""].all fun size =>
          body? (parse (chunkedHead ++ size ++ "\r\nok\r\n0\r\n\r\n")) == some "ok"),
    ("http wire: a header name with whitespace before the colon, or no colon, is refused",
      ["Content-Length : 2", "Content-Length\t: 2", "X-A : b", "X-A", ": b", "X A: b"].all
        fun line => refused s!"HTTP/1.1 200 OK\r\n{line}\r\nContent-Length: 2\r\n\r\nok"),
    ("http wire: a header line that starts with a space or a tab is refused",
      [" X-A: b", "\tX-A: b", "X-A: b\r\n c", "X-A: b\r\n\tc"].all fun lines =>
        refused s!"HTTP/1.1 200 OK\r\n{lines}\r\nContent-Length: 2\r\n\r\nok"),
    ("http wire: a control character in a header's value is refused",
      ["X-A: a\rb", "X-A: a\nb", "X-A: a\x00b", "X-A: b\r"].all fun line =>
        refused s!"HTTP/1.1 200 OK\r\n{line}\r\nContent-Length: 2\r\n\r\nok"),
    ("http wire: an interim 1xx response is skipped and the one after it is read",
      let r := parse ("HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 103 Early Hints\r\nLink: </a>\r\n\r\n"
        ++ "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok")
      r.map (·.status) == some 200 && body? r == some "ok" && r.map (·.headers.length) == some 1
        && refused "HTTP/1.1 100 Continue\r\n\r\n"
        && refused "HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 2 OK\r\n\r\n"),
    ("http wire: a 204 and a 304 have no body, whatever their headers say",
      [204, 304].all fun status =>
        let r := parse s!"HTTP/1.1 {status} X\r\nContent-Length: 9\r\n\r\n"
        r.map (·.status) == some status && body? r == some ""),
    ("http wire: three hundred chunks are put together in order",
      (Response.parse (manyChunks 300)).map (·.body) == some (manyChunksBody 300)) ]

def readingTests : List (String × Bool) :=
  [ ("http wire: a response with a length is whole at its last byte and not before",
      wholeAtLastByte lengthResponse),
    ("http wire: a chunked response is whole at its last byte and not before",
      wholeAtLastByte chunkedResponse && wholeAtLastByte trailerResponse),
    ("http wire: a response after an interim one is whole at its last byte and not before",
      wholeAtLastByte ("HTTP/1.1 100 Continue\r\n\r\n" ++ lengthResponse)),
    ("http wire: a body without a length is whole only when the connection ends",
      let wire := bytes "HTTP/1.1 200 OK\r\n\r\nall of it"
      Response.read 4096 wire false == .more
        && (match Response.read 4096 wire true with
          | .done r => body? r == some "all of it"
          | .more => false)),
    ("http wire: a 304 is whole at the end of its head",
      Response.read 4096 (bytes "HTTP/1.1 304 X\r\nContent-Length: 9\r\n\r\n") false
        == .done (some { status := 304, headers := [("content-length", "9")] })),
    ("http wire: what cannot become a response is refused without waiting for more",
      ["HTTP/1.1 200 OK\r\nContent-Length: x\r\n\r\n", "SSH-2.0-OpenSSH\r\n\r\n",
        chunkedHead ++ "2\r\nokX", chunkedHead ++ "z"].all fun text =>
          Response.read 4096 (bytes text) false == .done none),
    ("http wire: bytes past the limit are refused, whole response or not",
      let wire := bytes lengthResponse
      Response.read (wire.size - 1) wire false == .done none
        && Response.read (wire.size - 1) wire true == .done none
        && Response.read 10 (wire.extract 0 11) false == .done none
        && Response.read 10 (wire.extract 0 10) false == .more
        && Response.read wire.size wire false != .done none) ]

def whole (body : Bool) (limit : Nat) (received : ByteArray) (ended : Bool) : Reading Response :=
  if body then Response.read limit received ended else Response.readHead limit received ended

/-- A client that keeps what it has seen is answered, at each of `pieces` and whether or not
the connection ends there, what one that reads all the bytes from their start is. -/
def resumesAs (body : Bool) (limit : Nat) (pieces : List ByteArray) : Bool := Id.run do
  let mut received := ByteArray.empty
  let mut seen := Response.Seen.start
  for piece in pieces do
    received := received ++ piece
    if (Response.resume body limit received true seen).1 != whole body limit received true then
      return false
    let (reading, now) := Response.resume body limit received false seen
    if reading != whole body limit received false then return false
    seen := now
  return true

/-- `wire` a byte at a time, and cut in three at every pair of places. -/
def cuts (wire : ByteArray) : List (List ByteArray) :=
  (List.range wire.size).map (fun i => wire.extract i (i + 1))
    :: (List.range (wire.size + 1)).flatMap fun i => (List.range (wire.size + 1 - i)).map fun k =>
      [wire.extract 0 i, wire.extract i (i + k), wire.extract (i + k) wire.size]

def resumed : List String :=
  [lengthResponse, chunkedResponse, trailerResponse, "HTTP/1.1 100 Continue\r\n\r\n" ++ lengthResponse,
    "HTTP/1.1 103 Early Hints\r\nLink: </a>\r\n\r\n" ++ chunkedHead ++ "1 \t;a=b\r\nx\r\n0\r\n\r\n",
    "HTTP/1.1 200 OK\r\n\r\nall of it", "HTTP/1.1 304 X\r\nContent-Length: 9\r\n\r\n",
    "HTTP/1.1 200 OK\r\nContent-Length: x\r\n\r\n", chunkedHead ++ "2\r\nokX", chunkedHead ++ "z\r\n",
    chunkedHead ++ "0\r\nX: 1\r\r\n\r\n\r\n", "\r\n\r\n\r\n",
    "HTTP/1.1 204 No Content\r\nContent-Length: 5\r\n\r\n",
    "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nContent-Length: 5\r\n\r\n5\r\nhello\r\n0\r\n\r\n"]

def looks (received : ByteArray) : Response.Seen → List (Nat × Nat)
  | .head pos scanned =>
    [(if (headEnd received scanned).isSome then pos else scanned, received.size)]
  | .trailer _ scanned => [(scanned, received.size)]
  | .chunks pos =>
    match chunkHead received pos with
    | .done (some (size, start)) => [(pos, start), (start + size, received.size)]
    | .done none | .more => [(pos, received.size)]
  | .length _ | .toEnd => []

def masked (received : ByteArray) (kept : List (Nat × Nat)) : ByteArray :=
  (List.range received.size).foldl (init := .empty) fun out i =>
    out.push (if kept.any fun (from_, to) => from_ ≤ i && i < to then received[i]!
      else if i % 2 == 0 then 13 else 10)

/-- The bytes a client looks at before it reads `wire` from its start, received a byte at a
time: at each arrival those of `looks`, outside which `look` answers the same whatever is there.
`none` if it does not, or if it stops waiting anywhere but at the last byte. -/
def looked (body : Bool) (wire : ByteArray) : Option Nat := Id.run do
  let mut received := ByteArray.empty
  let mut seen := Response.Seen.start
  let mut count := 0
  for i in [0:wire.size] do
    received := received.push wire[i]!
    let kept := looks received seen
    let now := Response.look body received seen
    if Response.look body (masked received kept) seen != now then return none
    count := count + (kept.map fun (from_, to) => to - from_).sum
    match now with
    | some next => seen := next
    | none => return if received.size == wire.size then some count else none
  return none

def looksAtMost (perByte : Nat) (wire : ByteArray) (body := true) : Bool :=
  (looked body wire).any (· ≤ perByte * wire.size)

set_option compiler.extract_closed false in
def resumeTests (_ : Unit) : List (String × Bool) :=
  [ ("http wire: the answer to HEAD is whole at the end of its head, whatever its headers say, within the limit",
      let wire := bytes "HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\n"
      let short := wire.extract 0 (wire.size - 1)
      Response.readHead wire.size wire false
          == .done (some { status := 200, headers := [("content-length", "5")] })
        && Response.readHead (wire.size - 1) wire false == .done none
        && Response.readHead wire.size short false == .more
        && Response.readHead wire.size short true == .done none),
    (s!"http wire: {resumed.length} responses, cut at every pair of places, are read with what was seen as from their start, at the limit and a byte under it",
      resumed.all fun text =>
        let wire := bytes text
        [true, false].all fun body => [wire.size + 1, wire.size, wire.size - 1].all fun limit =>
          (cuts wire).all (resumesAs body limit)),
    ("http wire: a response of exactly the limit is read with what was seen, and one a byte longer is refused",
      [lengthResponse, chunkedResponse, trailerResponse].all fun text =>
        let wire := bytes text
        let last := fun limit => Id.run do
          let mut seen := Response.Seen.start
          let mut reading := Reading.more
          for n in [1:wire.size + 1] do
            (reading, seen) := Response.resume true limit (wire.extract 0 n) false seen
          return reading
        (match last wire.size with
          | .done (some r) => r.body == bytes "hello"
          | _ => false) && last (wire.size - 1) == .done none),
    ("http wire: received a byte at a time, a head, a trailer and small chunks are looked at 5 times a byte at most, and a chunk's size line once for each byte of the chunk",
      let pad := String.ofList (List.replicate 2000 'a')
      let head := bytes ("HTTP/1.1 200 OK\r\nContent-Length: 0\r\nX: " ++ pad ++ "\r\n\r\n")
      let trailer := bytes (chunkedHead ++ "0\r\nX: " ++ pad ++ "\r\n\r\n")
      let large := "1000\r\n"
      let longest := String.ofList (List.replicate (chunkSizeDigits_max - 3) '0') ++ "7d0"
        ++ String.ofList (List.replicate chunkExtensionBytes_max ' ') ++ ";"
        ++ String.ofList (List.replicate (chunkExtensionBytes_max - 1) 'a') ++ "\r\n"
      looksAtMost 5 head && looksAtMost 5 head (body := false) && looksAtMost 5 trailer
        && looksAtMost 5 (manyChunks 300)
        && looksAtMost large.length
          (bytes (chunkedHead ++ large ++ String.ofList (List.replicate 4096 'a') ++ "\r\n0\r\n\r\n"))
        && looksAtMost longest.length (bytes (chunkedHead ++ longest ++ pad ++ "\r\n0\r\n\r\n"))) ]

def split (body : ByteArray) (size : Nat) : List ByteArray :=
  (List.range ((body.size + size - 1) / size)).map fun i =>
    body.extract (i * size) (i * size + size)

/-- Responses the writer can send: statuses, headers and bodies that try the reader's edges. -/
def written : List Response :=
  let statuses := [200, 201, 204, 206, 304, 404, 500, 599, 999]
  let headerSets : List (List (String × String)) :=
    [[], [("x-a", "b")], [("X-A", "b c"), ("Set-Cookie", "k=v; Path=/"), ("y", "ü\tz")],
      [("x-empty", "")], [("connection", "close"), ("x-a", "1"), ("x-a", "2"), ("host", "h:1")],
      [("x-colon", "a: b"), ("x-quote", "\"q\"")]]
  let bodies := ["", "hello", "\r\n\r\n", "HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n",
    "0\r\n\r\n", String.ofList ((List.range 120).map fun n => Char.ofNat (n % 95 + 32))]
  statuses.flatMap fun status => headerSets.flatMap fun headers => bodies.filterMap fun body =>
    let r : Response := { status, headers, body := bytes body }
    if r.writable then some r else none

def wholeOnlyAtEnd (wire : ByteArray) (expected : Response) : Bool :=
  (List.range wire.size).all (fun n =>
      Response.read wire.size (wire.extract 0 n) false == .more
        && Response.read wire.size (wire.extract 0 n) true == .done none)
    && [false, true].all fun ended =>
      [ByteArray.empty, bytes "HTTP/1.1 500 Extra\r\n\r\n", bytes "\r\n\r\n"].all fun tail =>
        Response.read wire.size (wire ++ tail) ended == .done (some expected)

def interims : List Response :=
  [{ status := 100 }, { status := 103, headers := [("Link", "</a>; rel=preload")] }]

def roundTrip (r : Response) : Bool :=
  let framed := { r with
    headers := r.wireOwnLowered ++ Response.lowered r.headers }
  let toEnd := r.wireToEnd
  wholeOnlyAtEnd r.wire framed && wholeOnlyAtEnd (r.wireAfter interims) framed
    && (r.status == 204 || r.status == 304
      || ([1, 7, r.body.size].all (fun size =>
          size == 0 || wholeOnlyAtEnd (r.wireChunked (split r.body size))
            { r with headers := ("transfer-encoding", "chunked") :: Response.lowered r.headers })
        && Response.read toEnd.size toEnd true
          == .done (some { r with headers := Response.lowered r.headers })
        && (List.range (toEnd.size + 1)).all fun n =>
          Response.read toEnd.size (toEnd.extract 0 n) false == .more))

def roundTripTests : List (String × Bool) :=
  [ (s!"http wire: {written.length} responses, each written five ways, are read back as written",
      written.length ≥ 200 && written.all roundTrip),
    ("http wire: a response the writer cannot send is not writable",
      interims.all (·.interim) && [({ status := 199 } : Response), { status := 1000 },
        { status := 204, body := bytes "x" }, { headers := [("Content-Length", "1")] },
        { headers := [("content-length", "1")] }, { headers := [("Transfer-Encoding", "chunked")] },
        { headers := [("x", " padded")] }, { headers := [("x", "a\r\nb")] },
        { headers := [("a b", "1")] }].all (!·.writable)),
    ("http wire: forms a server may send that the writers do not write are read",
      body? (parse "HTTP/1.1 200 OK\r\nContent-Length:002\r\nX-A:b\r\n\r\nokEXTRA") == some "ok"
        && (parse "HTTP/1.1 200 OK\r\nX-A:\tb \t\r\nContent-Length: 0\r\n\r\n").map (·.headers)
          == some [("x-a", "b"), ("content-length", "0")]
        && body? (parse (chunkedHead ++ "A\r\n0123456789\r\n0\r\n\r\n")) == some "0123456789"
        && body? (parse ("HTTP/1.1 100 Continue\r\n\r\n" ++ chunkedHead ++ "2\r\nok\r\n0\r\n\r\n"))
          == some "ok"
        && body? (parse "HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 200 OK\r\n\r\nto the end")
          == some "to the end"),
    ("http wire: a bare CR or another control character in the reason is refused",
      ["HTTP/1.1 200 O\rK", "HTTP/1.1 200 O\nK", "HTTP/1.1 200 O\x00K"].all fun line =>
        refused s!"{line}\r\nContent-Length: 2\r\n\r\nok"),
    ("http wire: a whole response within the limit is read whatever arrives after it",
      let wire := bytes lengthResponse
      Response.read wire.size (wire ++ bytes "more than the limit") false
          != .done none
        && Response.read wire.size (wire ++ bytes "more than the limit") true != .done none) ]

/-! A caller: asked to fetch, it calls a service and reports the status it got, or that it got
none. -/

inductive In where
  | fetch (id : Nat) (target : Client.Call)
  | reply (id : Nat) (response : Option Response)
  deriving DecidableEq, Repr, Hashable

inductive Out where
  | call (id : Nat) (target : Client.Call)
  | done (id : Nat) (status : Option Nat)
  deriving DecidableEq, Repr, Hashable

/-- The state is how many calls are open. -/
def callerStep (calls : Nat) : In → Nat × List Out
  | .fetch id target => (calls + 1, [.call id target])
  | .reply id response => (calls - 1, [.done id (response.map (·.status))])

/-- The caller, the clients that ask each fetch once and remember what they were told, and the
service, which answers a call that is open, once, with any response or none, or never. -/
structure World where
  calls : Nat := 0
  asked : List Nat := []
  told : List (Nat × Option Nat) := []
  open_ : List Nat := []
  deriving DecidableEq, Hashable

def World.see (w : World) : Out → World
  | .call id _ => { w with open_ := id :: w.open_ }
  | .done id status => { w with told := (id, status) :: w.told }

def World.allow (w : World) : In → Option World
  | .fetch id _ => if id ∈ w.asked then none else some { w with asked := id :: w.asked }
  | .reply id _ => if id ∈ w.open_ then some { w with open_ := w.open_.erase id } else none

def World.take (w : World) (x : In) : Option World :=
  (w.allow x).map fun w =>
    let (calls, outs) := callerStep w.calls x
    outs.foldl World.see { w with calls }

/-- Whether the clients and the service allow a run of what was sent and told. -/
def World.allows (events : List (Out ⊕ In)) : Bool :=
  (events.foldlM (fun (w : World) (e : Out ⊕ In) => match e with
    | .inl out => some (w.see out)
    | .inr x => w.allow x) {}).isSome

def target (tcpPort : UInt16) (path : List String := []) : Client.Call :=
  { host := "127.0.0.1", port := tcpPort, request := { method := .get, path } }

set_option compiler.extract_closed false in
def check (_ : Unit) :=
  Check.search
    { init := [({} : World)]
      next := fun w =>
        (([.fetch 0 (target 80), .fetch 1 (target 80)] : List In) ++ w.open_.flatMap fun id =>
          [In.reply id (some { status := 200 }), In.reply id none]).filterMap fun x =>
            (w.take x).map (x, ·) }
    [ .always "nothing is reported that was not asked for" fun w =>
        w.told.all fun (id, _) => id ∈ w.asked,
      .always "no fetch is reported twice" fun w =>
        (w.told.map (·.1)).eraseDups.length == w.told.length,
      .always "the caller knows how many calls are open" fun w =>
        w.calls ≥ w.open_.length,
      .sometimes "a fetch succeeds and another finds no service" fun w =>
        w.told.any (·.2 == some 200) && w.told.any (·.2 == none) ]

def proxyTests : List (String × Bool) :=
  [ ("http proxy: Proxy.parse? parses http URLs with/without port, bare host:port, IPv6, and Basic auth credentials",
      Client.Proxy.parse? "http://proxy.example.com:8080"
          == some { host := "proxy.example.com", port := 8080 }
        && Client.Proxy.parse? "http://proxy.example.com:8080/"
          == some { host := "proxy.example.com", port := 8080 }
        && Client.Proxy.parse? "HTTP://127.0.0.1:3128"
          == some { host := "127.0.0.1", port := 3128 }
        && Client.Proxy.parse? "http://proxy.example.com"
          == some { host := "proxy.example.com", port := 80 }
        && Client.Proxy.parse? "proxy.example.com:8080"
          == some { host := "proxy.example.com", port := 8080 }
        && Client.Proxy.parse? "http://[::1]:8080"
          == some { host := "::1", port := 8080 }
        && Client.Proxy.parse? "[::1]:8080"
          == some { host := "::1", port := 8080 }
        && Client.Proxy.parse? "http://[2001:db8::1]"
          == some { host := "2001:db8::1", port := 80 }
        && Client.Proxy.parse? "http://alice:secret@proxy.example.com:8080"
          == some { host := "proxy.example.com", port := 8080,
                    credentials := some { username := "alice", password := ⟨"secret"⟩ } }
        && Client.Proxy.parse? "http://alice:p:a:s:s@proxy.example.com:8080"
          == some { host := "proxy.example.com", port := 8080,
                    credentials := some { username := "alice", password := ⟨"p:a:s:s"⟩ } }
        && Client.Proxy.parse? "http://a%40b:p%3Ass%201@proxy.example.com:8080"
          == some { host := "proxy.example.com", port := 8080,
                    credentials := some { username := "a@b", password := ⟨"p:ss 1"⟩ } }
        && Client.Proxy.parse? "http://token@proxy.example.com:8080"
          == some { host := "proxy.example.com", port := 8080,
                    credentials := some { username := "token", password := ⟨""⟩ } }
        && (let p : Client.Proxy := {
              host := "proxy", port := 8080,
              credentials := some { username := "alice", password := ⟨"supersecret"⟩ } }
            ((toString (repr p)).splitOn "supersecret").length == 1)),
    ("http proxy: Proxy.parse? rejects unsupported schemes, paths, queries, bad ports, and control/CRLF injection",
      ["", "   ", "https://proxy:8443", "socks5://127.0.0.1:1080", "ftp://proxy:21",
        "http://", "http://:8080", "http://proxy:0", "http://proxy:65536", "http://proxy:",
        "http://proxy:abc", "http://proxy:8080/path", "http://proxy:8080?q=1",
        "http://proxy:8080#frag", "http://proxy\r\n:8080", "http://u%0d%0a:p@proxy:8080",
        "http://u%3Aser:p@proxy:8080", "not a url"].all fun s =>
          (Client.Proxy.parse? s).isNone),
    ("http proxy: Proxy.ofVars reads HTTPS_PROXY/https_proxy and NO_PROXY/no_proxy and fails closed on malformed values",
      (Client.Proxy.ofVars [("HTTPS_PROXY", "http://upper:8080"), ("https_proxy", "http://lower:3128"),
          ("NO_PROXY", "localhost, .internal"), ("no_proxy", "ignored")]).toOption
          == some (some { host := "upper", port := 8080, noProxy := ["localhost", ".internal"] })
        && (Client.Proxy.ofVars [("HTTPS_PROXY", ""), ("https_proxy", "http://lower:3128"),
          ("no_proxy", " 127.0.0.1 , ::1 ")]).toOption
          == some (some { host := "lower", port := 3128, noProxy := ["127.0.0.1", "::1"] })
        && (match Client.Proxy.ofVars [("HTTPS_PROXY", "socks5://user:secretpw@bad:1080")] with
            | .error msg => !msg.contains "secretpw"
            | .ok _ => false)
        && (Client.Proxy.ofVars []).toOption == some none),
    ("http proxy: noProxy handles exact, suffix, domain, IP, CIDR, port-qualified, and wildcard rules, and route applies only to https",
      let p : Client.Proxy := {
        host := "proxy.corp", port := 8080
        noProxy := ["localhost", ".corp.internal", "example.org", "127.0.0.1", "::1",
          "10.0.0.0/8", "192.168.0.0/16", "fd00::/8", "[2001:db8::]/32",
          "[10.1.0.0]/16", "app.local:8443", "[::1]:9443"] }
      let wild : Client.Proxy := { host := "proxy.corp", port := 8080, noProxy := ["*"] }
      let wildPort : Client.Proxy := { host := "proxy.corp", port := 8080, noProxy := ["*:443"] }
      p.bypasses "localhost"
        && p.bypasses "LOCALHOST"
        && !p.bypasses "evil-localhost"
        && !p.bypasses "localhost.evil"
        && p.bypasses "api.corp.internal"
        && p.bypasses "a.b.corp.internal"
        && !p.bypasses "corp.internal"
        && !p.bypasses "notcorp.internal"
        && p.bypasses "example.org"
        && p.bypasses "sub.example.org"
        && !p.bypasses "notexample.org"
        && p.bypasses "127.0.0.1"
        && !p.bypasses "127.0.0.2"
        && p.bypasses "::1"
        && p.bypasses "0:0:0:0:0:0:0:1"
        && p.bypasses "2001:db8::1"
        && !p.bypasses "2001:db9::1"
        && p.bypasses "10.20.30.40"
        && !p.bypasses "11.0.0.1"
        && p.bypasses "192.168.42.1"
        && !p.bypasses "192.169.0.1"
        && p.bypasses "fd12::1"
        && !p.bypasses "fe80::1"
        && p.bypasses "app.local" 8443
        && !p.bypasses "app.local" 443
        && wild.bypasses "anywhere.example.com"
        && wildPort.bypasses "anywhere.example.com" 443
        && !wildPort.bypasses "anywhere.example.com" 8443
        && Client.Proxy.route (some p) .https "public.example.com" 443 == some p
        && Client.Proxy.route (some p) .https "api.corp.internal" 443 == none
        && Client.Proxy.route (some p) .http "public.example.com" 80 == none),
    ("http proxy: *.domain in noProxy, as Go and Python write it, is every name under the domain",
      let star : Client.Proxy := { host := "proxy.corp", port := 8080, noProxy := ["*.corp.example"] }
      star.bypasses "api.corp.example" && star.bypasses "a.b.corp.example"
        && !star.bypasses "corp.example" && !star.bypasses "notcorp.example"),
    ("http proxy: connectRequest formats authority-form (including IPv6 brackets and Basic auth) and rejects CRLF/injection",
      Client.Proxy.connectRequest "example.com" 443 none
          == some (bytes "CONNECT example.com:443 HTTP/1.1\r\nHost: example.com:443\r\n\r\n")
        && Client.Proxy.connectRequest "::1" 8443 none
          == some (bytes "CONNECT [::1]:8443 HTTP/1.1\r\nHost: [::1]:8443\r\n\r\n")
        && Client.Proxy.connectRequest "[::1]" 8443 none
          == some (bytes "CONNECT [::1]:8443 HTTP/1.1\r\nHost: [::1]:8443\r\n\r\n")
        && Client.Proxy.connectRequest "example.com" 443 (some { username := "alice", password := ⟨"secret"⟩ })
          == some (bytes ("CONNECT example.com:443 HTTP/1.1\r\nHost: example.com:443\r\n"
            ++ "Proxy-Authorization: Basic YWxpY2U6c2VjcmV0\r\n\r\n"))
        && (["", "evil.com\r\nX-Injected: 1", "evil.com\nX: 1", "evil.com\rX: 1",
            "evil.com HTTP/1.1", "evil.com/path", "user@evil.com", "evil.com?q=1",
            "evil.com#f", "evil.com:80", "[::1", "a]b", "evil\x00.com"].all fun h =>
              (Client.Proxy.connectRequest h 443 none).isNone)
        && (Client.Proxy.connectRequest "example.com" 0 none).isNone
        && ([{ username := "a\r\nb", password := ⟨"p"⟩ },
             { username := "a", password := ⟨"p\r\nX: 1"⟩ },
             { username := "a:b", password := ⟨"p"⟩ },
             { username := "a", password := ⟨"p\x00q"⟩ }].all fun c =>
              (Client.Proxy.connectRequest "example.com" 443 (some c)).isNone)),
    ("http proxy: readConnectResponse handles 200 (with extra bytes and incremental chunks), 407, 502, malformed, and limit",
      let ok200 := bytes "HTTP/1.1 200 Connection Established\r\n\r\n"
      let incremental := (List.range ok200.size).all fun n =>
        Client.Proxy.readConnectResponse 4096 (ok200.extract 0 n) false == .more
          && Client.Proxy.readConnectResponse 4096 (ok200.extract 0 n) true == .done .malformed
      incremental
        && Client.Proxy.readConnectResponse 4096 ok200 false == .done (.established 200 .empty)
        && Client.Proxy.readConnectResponse 4096
            (bytes "HTTP/1.1 200 OK\r\nContent-Length: 99\r\n\r\nEXTRA") false
            == .done (.established 200 (bytes "EXTRA"))
        && Client.Proxy.readConnectResponse 4096
            (bytes "HTTP/1.1 407 Proxy Authentication Required\r\nProxy-Authenticate: Basic\r\n\r\n") false
            == .done (.rejected 407)
        && Client.Proxy.readConnectResponse 4096
            (bytes "HTTP/1.1 502 Bad Gateway\r\n\r\n") false
            == .done (.rejected 502)
        && Client.Proxy.readConnectResponse 4096
            (bytes "SSH-2.0-OpenSSH\r\n\r\n") false == .done .malformed
        && Client.Proxy.readConnectResponse 4096
            (bytes "HTTP/1.1 200 O\rK\r\n\r\n") false == .done .malformed
        && Client.Proxy.readConnectResponse (ok200.size - 1) ok200 false == .done .malformed
        && Client.Proxy.readConnectResponse 10 (ok200.extract 0 11) false == .done .malformed) ]

/-! ## Exhaustive model checks and unit tests for `Http.ClientPool` -/

/-- Two concurrent callers (`c0`, `c1`) interacting with a bounded LRU origin directory
(`hosts_max = 2`, 3 origins `{0, 1, 2}`) with concurrent acquires, LRU evictions, and close
interleaving between `.touch` and `.acquire`. -/
structure OriginsWorld where
  origins : ClientPool.Origins.State Nat Nat := {}
  c0 : Option Nat := none
  c1 : Option Nat := none
  sawEviction : Bool := false
  sawDupRace : Bool := false
  sawRejectedAfterClose : Bool := false
  lruExact : Bool := true
  deriving DecidableEq, Hashable

inductive OriginsStep where
  | touch (slot : Nat) (key : Nat)
  | acquire (slot : Nat)
  | close
  deriving DecidableEq, Repr, Hashable

def OriginsWorld.next (w : OriginsWorld) : List (OriginsStep × OriginsWorld) :=
  let keys : List Nat := [0, 1, 2]
  let touchSlot (slot : Nat) (cur : Option Nat) (setSlot : Option Nat → OriginsWorld → OriginsWorld) :
      List (OriginsStep × OriginsWorld) :=
    match cur with
    | some _ => []
    | none =>
      keys.map fun k =>
        let (o', act) := ClientPool.Origins.step 2 w.origins (.touch k)
        let w' := match act with
          | .miss => setSlot (some k) { w with origins := o' }
          | .use _ _ _ => { w with origins := o' }
          | .rejected _ =>
            { w with origins := o', sawRejectedAfterClose := w.sawRejectedAfterClose || w.origins.closed }
          | .closedAll _ => { w with origins := o' }
        (.touch slot k, w')
  let acquireSlot (slot : Nat) (cur : Option Nat) (clearSlot : OriginsWorld → OriginsWorld) :
      List (OriginsStep × OriginsWorld) :=
    match cur with
    | none => []
    | some k =>
      let freshId := 10 * k + slot
      let wasFullAndNew := !w.origins.closed && w.origins.entries.length == 2
        && !(w.origins.entries.any (·.1 == k))
      let expectedVictim := w.origins.entries.head?
      let (o', act) := ClientPool.Origins.step 2 w.origins (.acquire k freshId)
      let wBase := clearSlot { w with origins := o' }
      let w' := match act with
        | .use _ evicted unused =>
          let evOk := if wasFullAndNew then evicted.head? == expectedVictim && evicted.length == 1
            else evicted.isEmpty
          { wBase with
            sawEviction := wBase.sawEviction || !evicted.isEmpty
            sawDupRace := wBase.sawDupRace || unused.isSome
            lruExact := wBase.lruExact && evOk }
        | .rejected _ =>
          { wBase with
            sawRejectedAfterClose := wBase.sawRejectedAfterClose || w.origins.closed }
        | .miss | .closedAll _ => wBase
      [(.acquire slot, w')]
  let closeStep : List (OriginsStep × OriginsWorld) :=
    if w.origins.closed then []
    else
      let (o', _) := ClientPool.Origins.step 2 w.origins .close
      [(.close, { w with origins := o' })]
  touchSlot 0 w.c0 (fun v s => { s with c0 := v })
    ++ touchSlot 1 w.c1 (fun v s => { s with c1 := v })
    ++ acquireSlot 0 w.c0 (fun s => { s with c0 := none })
    ++ acquireSlot 1 w.c1 (fun s => { s with c1 := none })
    ++ closeStep

set_option compiler.extract_closed false in
def originsModelCheck (_ : Unit) :=
  Check.search
    { init := [({} : OriginsWorld)]
      next := OriginsWorld.next }
    [ .always "origin directory size never exceeds hosts_max" fun w =>
        w.origins.entries.length ≤ 2,
      .always "origin directory keys are always distinct" fun w =>
        (w.origins.entries.map Prod.fst).eraseDups.length == w.origins.entries.length,
      .always "closed origin directory holds no entries" fun w =>
        !w.origins.closed || w.origins.entries.isEmpty,
      .always "eviction when full always evicts the least-recently-used origin" fun w =>
        w.lruExact,
      .sometimes "LRU eviction occurs" fun w => w.sawEviction,
      .sometimes "concurrent duplicate-origin acquire race reuses existing runner" fun w =>
        w.sawDupRace,
      .sometimes "close during in-flight acquire rejects the pending acquire" fun w =>
        w.sawRejectedAfterClose ]

inductive AttemptPhase where
  | start
  | awaitingCheckout
  | awaitingExchange
  | finished (failure : Option Client.Failure)
  deriving DecidableEq, Repr, Hashable

structure AttemptWorld where
  st : ClientPool.Attempt.State
  phase : AttemptPhase := .start
  now_ms : Nat := 0
  sends : Nat := 0
  lastOutcome : Option ClientPool.Attempt.ExchangeOutcome := none
  deriving DecidableEq, Hashable

inductive AttemptStep where
  | begin (now_ms : Nat)
  | refused (why : Lanes.Pool.Refusal)
  | checkedOut (reusable : Bool) (lastUsed_ms : Nat) (now_ms : Nat)
  | exchanged (outcome : ClientPool.Attempt.ExchangeOutcome) (now_ms : Nat)
  deriving DecidableEq, Repr, Hashable

def AttemptWorld.applyAction (w : AttemptWorld) (st' : ClientPool.Attempt.State) (now' : Nat)
    (sent : Bool) (outcome : Option ClientPool.Attempt.ExchangeOutcome := none) :
    ClientPool.Attempt.Action → AttemptWorld
  | .checkout _ | .discardAndCheckout _ =>
    { st := st', phase := .awaitingCheckout, now_ms := now', sends := w.sends, lastOutcome := outcome }
  | .send _ =>
    { st := st', phase := .awaitingExchange, now_ms := now',
      sends := w.sends + (if sent then 1 else 0), lastOutcome := outcome }
  | .succeed =>
    { st := st', phase := .finished none, now_ms := now', sends := w.sends, lastOutcome := outcome }
  | .fail why | .discardAndFail why =>
    { st := st', phase := .finished (some why), now_ms := now', sends := w.sends, lastOutcome := outcome }
  | .noop =>
    { w with st := st', now_ms := now', lastOutcome := outcome }

def AttemptWorld.times (now_ms : Nat) : List Nat :=
  ([now_ms, min 3 (now_ms + 1), 3]).eraseDups

def AttemptWorld.next (w : AttemptWorld) : List (AttemptStep × AttemptWorld) :=
  match w.phase with
  | .finished _ => []
  | .start =>
    (AttemptWorld.times w.now_ms).map fun t =>
      let (st', act) := ClientPool.Attempt.step w.st (.begin t)
      (.begin t, w.applyAction st' t false none act)
  | .awaitingCheckout =>
    let refusals := [Lanes.Pool.Refusal.full, .timeout, .unavailable].map fun why =>
      let (st', act) := ClientPool.Attempt.step w.st (.poolRefused why)
      (.refused why, w.applyAction st' w.now_ms false none act)
    let checkouts := (AttemptWorld.times w.now_ms).flatMap fun t =>
      [(true, t), (true, 0), (false, t)].map fun (reusable, lastUsed) =>
        let (st', act) := ClientPool.Attempt.step w.st (.checkedOut reusable lastUsed t)
        let isSend := act matches .send _
        (.checkedOut reusable lastUsed t, w.applyAction st' t isSend none act)
    refusals ++ checkouts
  | .awaitingExchange =>
    (AttemptWorld.times w.now_ms).flatMap fun t =>
      [ClientPool.Attempt.ExchangeOutcome.ok, .stale, .err .incomplete].map fun outcome =>
        let (st', act) := ClientPool.Attempt.step w.st (.exchangeResult outcome t)
        (.exchanged outcome t, w.applyAction st' t false (some outcome) act)

set_option compiler.extract_closed false in
def attemptModelCheck (_ : Unit) :=
  Check.search
    { init := [
        { st := ClientPool.Attempt.init true 0 3 2 2 },
        { st := ClientPool.Attempt.init false 0 3 2 2 } ]
      next := AttemptWorld.next }
    [ .always "idleSkips never exceeds skip_max" fun w =>
        w.st.idleSkips ≤ w.st.skip_max,
      .always "staleRetries never exceeds 1" fun w =>
        w.st.staleRetries ≤ 1,
      .always "unsafe method never retries stale connections and sends at most once" fun w =>
        w.st.isSafe || (w.st.staleRetries == 0 && w.sends ≤ 1),
      .always "safe method sends at most twice" fun w =>
        !w.st.isSafe || w.sends ≤ 2,
      .always "finished phase agrees with st.done" fun w =>
        (w.phase matches .finished _) == w.st.done,
      .always "no attempt ever succeeds at or after the absolute deadline" fun w =>
        !(w.phase == .finished none && w.st.deadline_ms ≤ w.now_ms),
      .sometimes "safe method retries once on stale and succeeds" fun w =>
        w.st.isSafe && w.st.staleRetries == 1 && w.phase == .finished none,
      .sometimes "unsafe method fails immediately on stale without retrying" fun w =>
        !w.st.isSafe && w.sends == 1 && w.lastOutcome == some .stale
          && w.phase == .finished (some .incomplete),
      .sometimes "exhausting idle skip bound fails with noConnection" fun w =>
        w.phase == .finished (some .noConnection) && w.st.idleSkips == w.st.skip_max,
      .sometimes "deadline expiry terminates with timedOut" fun w =>
        w.phase == .finished (some .timedOut),
      .sometimes "ok exchange completing at or past the deadline fails with timedOut" fun w =>
        w.sends > 0 && w.lastOutcome == some .ok && w.st.deadline_ms ≤ w.now_ms
          && w.phase == .finished (some .timedOut) ]

set_option compiler.extract_closed false in
def clientPoolTests (_ : Unit) : List (String × Bool) :=
  [ ("http client pool model: exhaustive check of Origins LRU directory (eviction, concurrent race, close)",
      (originsModelCheck ()).ok),
    ("http client pool model: exhaustive check of Attempt policy (idle skips, safe vs unsafe stale retry, deadline)",
      (attemptModelCheck ()).ok),
    ("http client pool pure: LRU touch promotes oldest origin so next-oldest is evicted",
      let s0 : ClientPool.Origins.State String Nat := {}
      let (s1, a1) := ClientPool.Origins.step 2 s0 (.acquire "a" 1)
      let (s2, a2) := ClientPool.Origins.step 2 s1 (.acquire "b" 2)
      let (s3, a3) := ClientPool.Origins.step 2 s2 (.touch "a")
      let (s4, a4) := ClientPool.Origins.step 2 s3 (.acquire "c" 3)
      a1 == .use 1 [] none && a2 == .use 2 [] none && a3 == .use 1 [] none
        && a4 == .use 3 [("b", 2)] none
        && s4.entries == [("a", 1), ("c", 3)]),
    ("http client pool pure: close drains all origins and permanently rejects touch and acquire",
      let s0 : ClientPool.Origins.State String Nat := {}
      let (s1, _) := ClientPool.Origins.step 2 s0 (.acquire "a" 1)
      let (s2, actClose) := ClientPool.Origins.step 2 s1 .close
      let (s3, actTouch) := ClientPool.Origins.step 2 s2 (.touch "a")
      let (s4, actAcq) := ClientPool.Origins.step 2 s3 (.acquire "b" 2)
      actClose == .closedAll [("a", 1)] && s2.closed && s2.entries.isEmpty
        && actTouch == .rejected none && actAcq == .rejected (some 2)
        && s4.closed && s4.entries.isEmpty),
    ("http client pool pure: safe method retries stale once and fails on second stale; unsafe never retries",
      let safe0 := ClientPool.Attempt.init true 100 500 1000 2
      let (safe1, sa1) := ClientPool.Attempt.step safe0 (.begin 100)
      let (safe2, sa2) := ClientPool.Attempt.step safe1 (.checkedOut true 100 100)
      let (safe3, sa3) := ClientPool.Attempt.step safe2 (.exchangeResult .stale 110)
      let (safe4, sa4) := ClientPool.Attempt.step safe3 (.checkedOut true 110 110)
      let (safe5, sa5) := ClientPool.Attempt.step safe4 (.exchangeResult .stale 120)
      let unsafe0 := ClientPool.Attempt.init false 100 500 1000 2
      let (unsafe1, _) := ClientPool.Attempt.step unsafe0 (.begin 100)
      let (unsafe2, _) := ClientPool.Attempt.step unsafe1 (.checkedOut true 100 100)
      let (unsafe3, ua3) := ClientPool.Attempt.step unsafe2 (.exchangeResult .stale 110)
      sa1 == .checkout 500 && sa2 == .send 500
        && sa3 == .checkout 490 && safe3.staleRetries == 1 && !safe3.done
        && sa4 == .send 490 && sa5 == .fail .incomplete && safe5.done
        && ua3 == .fail .incomplete && unsafe3.done && unsafe3.staleRetries == 0),
    ("http client pool pure: idle expiry skips up to skip_max then terminates with noConnection",
      let s0 := ClientPool.Attempt.init true 1000 500 100 2
      let (s1, _) := ClientPool.Attempt.step s0 (.begin 1000)
      let (s2, a2) := ClientPool.Attempt.step s1 (.checkedOut true 800 1000)
      let (s3, a3) := ClientPool.Attempt.step s2 (.checkedOut true 850 1000)
      let (s4, a4) := ClientPool.Attempt.step s3 (.checkedOut true 900 1000)
      a2 == .discardAndCheckout 500 && s2.idleSkips == 1
        && a3 == .discardAndCheckout 500 && s3.idleSkips == 2
        && a4 == .discardAndFail .noConnection && s4.done),
    ("http client pool pure: ok exchange succeeds before deadline and times out at or after deadline",
      let s0 := ClientPool.Attempt.init true 100 50 1000 2
      let (s1, _) := ClientPool.Attempt.step s0 (.begin 100)
      let (s2, _) := ClientPool.Attempt.step s1 (.checkedOut true 100 100)
      let (sBefore, aBefore) := ClientPool.Attempt.step s2 (.exchangeResult .ok 149)
      let (sAt, aAt) := ClientPool.Attempt.step s2 (.exchangeResult .ok 150)
      let (sAfter, aAfter) := ClientPool.Attempt.step s2 (.exchangeResult .ok 151)
      aBefore == .succeed && sBefore.done
        && aAt == .fail .timedOut && sAt.done
        && aAfter == .fail .timedOut && sAfter.done) ]

set_option compiler.extract_closed false in
def tests (_ : Unit) : List (String × Bool) :=
  requestTests ++ responseTests ++ readingTests ++ resumeTests () ++ roundTripTests ++ proxyTests
    ++ clientPoolTests () ++
  [ ("http client: a caller is right against everything a service may do, answers or not",
      (check ()).ok),
    ("http client: a call takes the application's idempotency key, unless it has one",
      let call : Client.Call := { host := "127.0.0.1", port := 80, request := { method := .post, path := [] } }
      let own := { call with request := { call.request with headers := [("Idempotency-Key", "mine")] } }
      let lower := { call with request := { call.request with headers := [("idempotency-key", "mine")] } }
      (call.keyed "j-3-0").request.headers == [("Idempotency-Key", "j-3-0")]
        && (own.keyed "j-3-0").request.headers == [("Idempotency-Key", "mine")]
        && (lower.keyed "j-3-0").request.headers == [("idempotency-key", "mine")]
        && (call.keyed "j-3-0" "X-Request-Id").request.headers == [("X-Request-Id", "j-3-0")]),
    ("http client: IPv6 literals are parsed by Call.at and bracketed in Call.authority",
      let v6 := Client.Call.at "http://[::1]:8080" (get [])
      let v6Default := Client.Call.at "https://[2001:db8::1]/" (get [])
      v6.map (fun c => (c.host, c.port, c.authority)) == some ("::1", 8080, "[::1]:8080")
        && v6Default.map (fun c => (c.host, c.port, c.authority))
          == some ("2001:db8::1", 443, "[2001:db8::1]")),
    ("http wire: wireKeepAlive writes Connection: keep-alive and drops caller framing headers",
      let req : Request := { method := .get, path := ["ok"], headers := [("Connection", "close"), ("X-A", "1")] }
      req.wireKeepAlive "example.com"
        == some (bytes "GET /ok HTTP/1.1\r\nHost: example.com\r\nConnection: keep-alive\r\nContent-Length: 0\r\nX-A: 1\r\n\r\n")),
    ("http wire: receiveKeepAlive allows reuse only on clean HTTP/1.1 explicit-framed responses without Connection: close or trailing bytes",
      let checkKA (raw : String) (ended : Bool) (body : Bool := true) :=
        match (Response.Reader.receiveKeepAlive body 4096 {} (bytes raw) ended).1 with
        | .done (some (_, ka)) => some ka
        | _ => none
      checkKA "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok" false == some true
        && checkKA "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nok\r\n0\r\n\r\n" false == some true
        && checkKA "HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\nok" false == some false
        && checkKA "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nokEXTRA" false == some false
        && checkKA "HTTP/1.0 200 OK\r\nContent-Length: 2\r\n\r\nok" false == some false
        && checkKA "HTTP/1.1 200 OK\r\n\r\nok" true == some false
        && checkKA "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok" true == some false) ]

/-- A server on a local port. To whoever connects it sends `reply` (nothing, when that is
empty) and then holds the connection open until the other side leaves. -/
def holding (reply : ByteArray) : Async (TCP.Socket.Server × UInt16) := do
  let server ← TCP.Socket.Server.mk
  server.bind (.v4 ⟨.ofParts 127 0 0 1, 0⟩)
  server.listen 128
  let tcpPort := (← server.getSockName).port
  background do
    try
      repeat
        let client ← server.accept
        background do
          try
            unless reply.isEmpty do client.send reply
            while (← client.recv? 4096).isSome do pure ()
          catch _ => pure ()
          client.close
    catch _ => pure ()
  return (server, tcpPort)

/-- One fetch to each port, all at once. Answers what came back and after how many
milliseconds the last of it did; an answer that takes longer than `patience_ms` is missing.
The wait is on `result?`: `await` on a promise dropped unresolved blocks the thread that drops
it, here the runtime as it stops. -/
def fetchAll (config : Client.Config) (ports : List UInt16) (patience_ms : Nat) :
    Async (List (Nat × Option Nat) × Nat) := do
  let reported ← IO.mkRef #[]
  let all ← IO.Promise.new
  let start ← IO.monoMsNow
  for (tcpPort, id) in ports.zipIdx do
    background do
      let call := (target tcpPort).keyed s!"call-{id}"
      let r ← Client.exchange call config
      let status := r.toOption.map (·.status)
      if (← reported.modifyGet fun acc => let acc := acc.push (id, status); (acc.size, acc))
          == ports.length
      then all.resolve ()
  let answered : Async Unit := discard <| await all.result?
  Async.race answered (Async.sleep (.ofNat patience_ms))
  let elapsed_ms := (← IO.monoMsNow) - start
  return ((← reported.get).toList, elapsed_ms)

/-- `none` where there is no `/proc`. -/
def openFiles : IO (Option Nat) := do
  let dir : System.FilePath := "/proc/self/fd"
  if ← dir.pathExists then return some (← dir.readDir).size else return none

/-- The count of open files once it is back to `settled` or below, or after a second. -/
def openFilesSettled (settled : Nat) : Async (Option Nat) := do
  let mut count ← openFiles
  for _ in [0:50] do
    if count.all (· ≤ settled) then break
    Async.sleep 20
    count ← openFiles
  return count

@[noinline] def timedChunks (count : Nat) : IO (String × Bool) := do
  let wire := manyChunks count
  let expected := manyChunksBody count
  let mut right := true
  let mut best := none
  -- The fastest of three runs: a busy machine slows a run, and never speeds one.
  for _ in [0:3] do
    let start ← IO.monoMsNow
    right := right && (Response.parse wire).map (·.body) == some expected
    let took := (← IO.monoMsNow) - start
    best := some (min took (best.getD took))
  let elapsed_ms := best.getD 0
  return (s!"http wire: {count} one-byte chunks are read in well under 200 ms ({elapsed_ms} ms)",
    right && elapsed_ms < 200)

def framingTest : Async (List (String × Bool)) := do
  let large := bytes ("HTTP/1.1 200 OK\r\nContent-Length: 5000\r\n\r\n"
    ++ String.ofList (List.replicate 5000 'x'))
  let (keeping, keepingPort) ← holding (bytes ("HTTP/1.1 200 OK\r\nContent-Length: 2\r\n"
    ++ "Connection: keep-alive\r\n\r\nok"))
  let (sending, sendingPort) ← holding large
  let (kept, kept_ms) ← fetchAll { timeout_ms := 4000 } [keepingPort] 6000
  let (fits, _) ← fetchAll { timeout_ms := 4000, maxResponseBytes := large.size } [sendingPort] 6000
  let (over, over_ms) ←
    fetchAll { timeout_ms := 4000, maxResponseBytes := large.size - 1 } [sendingPort] 6000
  keeping.close
  sending.close
  return [
    (s!"http client: a whole response on a connection kept open is answered at once ({kept_ms} ms)",
      kept == [(0, some 200)] && kept_ms < 2000),
    (s!"http client: a response over the size limit is refused, at once ({over_ms} ms)",
      fits == [(0, some 200)] && over == [(0, none)] && over_ms < 2000) ]

def deadlineTest : Async (List (String × Bool)) := do
  let calls := 20
  let (silent, silentPort) ← holding .empty
  let before ← openFiles
  let (answers, elapsed_ms) ← fetchAll { timeout_ms := 200 } (List.replicate calls silentPort) 4000
  let after ← openFilesSettled (before.getD 0 + 2)
  silent.close
  -- A lookup that does not come back: closing the call's socket does not end it, so the lookup
  -- has the call's time of its own.
  let slowDone ← IO.mkRef false
  let slow (_ : String) : Async (Array Std.Net.IPAddr) := do
    Async.sleep 5000
    slowDone.set true
    return #[]
  let asked ← IO.monoMsNow
  let unresolved ← Net.resolveWithin 200 "slow.invalid" 80 slow
  let lookup_ms := (← IO.monoMsNow) - asked
  let finishedEarly ← slowDone.get
  let literal ← Net.resolveWithin 200 "127.0.0.1" 80 slow
  return [
    (s!"http client: a lookup that does not come back is given up on at the deadline \
      ({lookup_ms} ms), and an address needs none",
      unresolved.isNone && !finishedEarly && 100 ≤ lookup_ms && lookup_ms < 4000
        && (literal matches some (some _))),
    (s!"http client: a server that never answers is given up on at the deadline ({elapsed_ms} ms)",
      answers.length == calls && answers.all (·.2 == none) && 100 ≤ elapsed_ms
        && elapsed_ms < 4000),
    (s!"http client: a call given up on leaves no socket open ({before} before, {after} after)",
      match before, after with
      | some before, some after => after < before + calls
      | _, _ => true) ]

def sized (size : Nat) : ByteArray :=
  bytes s!"HTTP/1.1 200 OK\r\nContent-Length: {size}\r\n\r\n" ++ ⟨Array.replicate size 120⟩

/-- The fastest of three fetches from `port`, in milliseconds, or `none` if one did not bring
back `size` bytes. -/
def fetchTime (port : UInt16) (size : Nat) : IO (Option Nat) := do
  let mut best : Option Nat := none
  for _ in [0:3] do
    let start ← IO.monoMsNow
    let r ← Client.fetch port (get []) { timeout_ms := 20000, maxResponseBytes := size + 1024 }
    let elapsed_ms := (← IO.monoMsNow) - start
    unless r.status == 200 && r.body.size == size do return none
    best := some (min elapsed_ms (best.getD elapsed_ms))
  return best

/-- A socket's `recv?` gives at most 65536 bytes, so 32 MiB arrive in at least 512 pieces. -/
def piecesTest : Async (List (String × Bool)) := do
  let small := 8 * 1048576
  let (smallServer, smallPort) ← holding (sized small)
  let (largeServer, largePort) ← holding (sized (4 * small))
  let smallTime ← fetchTime smallPort small
  let largeTime ← fetchTime largePort (4 * small)
  smallServer.close
  largeServer.close
  return [(s!"http client: a response of 32 MiB over a socket takes under 6 times one of 8 MiB, or 150 ms "
      ++ s!"({largeTime} ms against {smallTime} ms)",
    match smallTime, largeTime with
    | some s, some l => l < 6 * max s 25
    | _, _ => false)]

/-- Local HTTP/1.1 server counting accepted TCP connections and serving up to `maxPerConn`
requests per connection (sending `Connection: close` if `sendClose` is true). -/
def keepAliveServer (maxPerConn : Nat) (sendClose : Bool := false) :
    Async (TCP.Socket.Server × UInt16 × IO.Ref Nat) := do
  let server ← TCP.Socket.Server.mk
  server.bind (.v4 ⟨.ofParts 127 0 0 1, 0⟩)
  server.listen 128
  let tcpPort := (← server.getSockName).port
  let accepts ← IO.mkRef 0
  let reply := if sendClose then
    bytes "HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\nok"
  else
    bytes "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok"
  background do
    try
      repeat
        let client ← server.accept
        accepts.modify (· + 1)
        background do
          try
            for _ in [0:maxPerConn] do
              let some req ← client.recv? 4096 | break
              if req.isEmpty then break
              client.send reply
          catch _ => pure ()
          client.close
    catch _ => pure ()
  return (server, tcpPort, accepts)

def poolTest : Async (List (String × Bool)) := do
  let (kaSrv, kaPort, kaAccepts) ← keepAliveServer 10 false
  let (closeSrv, closePort, closeAccepts) ← keepAliveServer 10 true
  let (dropSrv, dropPort, dropAccepts) ← keepAliveServer 1 false
  let (silentSrv, silentPort) ← holding .empty
  let pool ← Client.Pool.new {
    perHost := { max := 2, waiting_max := 8 }
    hosts_max := 8
    idle_ms := 60000
    client := { timeout_ms := 2000 } }
  let mut kaOk := true
  for _ in [0:5] do
    match ← pool.exchange (target kaPort) with
    | .ok r => kaOk := kaOk && r.status == 200 && String.fromUTF8? r.body == some "ok"
    | .error _ => kaOk := false
  let reusedCount ← kaAccepts.get
  let rClose1 ← pool.exchange (target closePort)
  let rClose2 ← pool.exchange (target closePort)
  let closeCount ← closeAccepts.get
  let get1 ← pool.exchange (target dropPort)
  Async.sleep 40
  let get2 ← pool.exchange (target dropPort)
  Async.sleep 40
  let postCall : Client.Call := { host := "127.0.0.1", port := dropPort, request := { method := .post, path := [] } }
  let post2 ← pool.exchange postCall
  let dropCount ← dropAccepts.get
  let idlePool ← Client.Pool.new {
    perHost := { max := 1, waiting_max := 4 }
    idle_ms := 40
    client := { timeout_ms := 2000 } }
  let _ ← idlePool.exchange (target kaPort)
  let beforeIdle ← kaAccepts.get
  Async.sleep 80
  let postAfterIdle ← idlePool.exchange
    { host := "127.0.0.1", port := kaPort, request := { method := .post, path := [] } }
  let afterIdle ← kaAccepts.get
  let fastPool ← Client.Pool.new { client := { timeout_ms := 150 } }
  let t0 ← IO.monoMsNow
  let timedOut ← fastPool.exchange (target silentPort)
  let elapsed := (← IO.monoMsNow) - t0
  pool.close
  idlePool.close
  fastPool.close
  let afterClose ← pool.exchange (target kaPort)
  kaSrv.close
  closeSrv.close
  dropSrv.close
  silentSrv.close
  return [
    (s!"http client pool: 5 keep-alive requests reuse 1 TCP connection (accepts={reusedCount})",
      kaOk && reusedCount == 1),
    (s!"http client pool: Connection: close discards connection and next call dials fresh (accepts={closeCount})",
      rClose1.isOk && rClose2.isOk && closeCount == 2),
    (s!"http client pool: stale closed socket redials once on GET and never silently retries POST (accepts={dropCount})",
      get1.isOk && get2.isOk && post2 matches .error .incomplete && dropCount == 2),
    (s!"http client pool: idle TTL expires before send so even POST gets a fresh connection ({beforeIdle} -> {afterIdle})",
      postAfterIdle.isOk && afterIdle == beforeIdle + 1),
    (s!"http client pool: per-call deadline aborts silent server ({elapsed} ms) and close refuses new calls",
      timedOut matches .error .timedOut && 120 ≤ elapsed && elapsed < 1500
        && afterClose matches .error .poolClosed) ]

inductive TestProxyMode where
  | tunnel (forwardPort : UInt16) (requiredAuth : Option String) (seenTargets : IO.Ref (List String))
  | reject (status : Nat) (reason : String)

def pumpSocket (src dst : TCP.Socket.Client) : Async Unit := do
  try
    repeat
      let some more ← src.recv? 65536 | break
      dst.send more
  catch _ => pure ()
  discard dst.close.toBaseIO

def runTunnel (client : TCP.Socket.Client) (forwardPort : UInt16) (extra : ByteArray) :
    Async Unit := do
  let up ← TCP.Socket.Client.mk
  try
    up.connect (.v4 ⟨.ofParts 127 0 0 1, forwardPort⟩)
    client.send (bytes "HTTP/1.1 200 Connection Established\r\n\r\n")
    unless extra.isEmpty do up.send extra
    background (pumpSocket up client)
    pumpSocket client up
  catch _ => pure ()
  discard up.close.toBaseIO
  discard client.close.toBaseIO

def handleProxyClient (mode : TestProxyMode) (client : TCP.Socket.Client) : Async Unit := do
  let _ ← observing do
    let mut buf := ByteArray.empty
    let mut stop? : Option Nat := none
    for _ in [0:64] do
      if let some s := headEnd buf then
        stop? := some s
        break
      let some chunk ← client.recv? 4096 | break
      buf := buf ++ chunk
      if buf.size > 16384 then break
    if let some stop := stop? then
      let headText := (String.fromUTF8? (buf.extract 0 (stop - 4))).getD ""
      let lines := headText.splitOn "\r\n"
      let reqParts := (lines.headD "").splitOn " "
      match mode with
      | .reject status reason =>
        client.send (bytes s!"HTTP/1.1 {status} {reason}\r\nContent-Length: 0\r\n\r\n")
      | .tunnel forwardPort requiredAuth seenTargets =>
        let method := reqParts.headD ""
        let targetAuth := (reqParts.drop 1).headD ""
        if method != "CONNECT" || targetAuth.isEmpty then
          client.send (bytes "HTTP/1.1 400 Bad Request\r\nContent-Length: 0\r\n\r\n")
        else
          let authOk := match requiredAuth with
            | none => true
            | some wantAuth =>
              (lines.drop 1).any fun l =>
                l.toLower == ("proxy-authorization: " ++ wantAuth).toLower
          if !authOk then
            client.send (bytes "HTTP/1.1 407 Proxy Authentication Required\r\nProxy-Authenticate: Basic\r\n\r\n")
          else
            seenTargets.modify (· ++ [targetAuth])
            runTunnel client forwardPort (buf.extract stop buf.size)
  discard client.close.toBaseIO

/-- Minimal in-process local TCP HTTP `CONNECT` proxy for live end-to-end TLS tunneling tests. -/
def connectProxy (mode : TestProxyMode) : Async (TCP.Socket.Server × UInt16 × IO.Ref Nat) := do
  let server ← TCP.Socket.Server.mk
  server.bind (.v4 ⟨.ofParts 127 0 0 1, 0⟩)
  server.listen 128
  let proxyPort := (← server.getSockName).port
  let accepts ← IO.mkRef 0
  background do
    try
      repeat
        let client ← server.accept
        accepts.modify (· + 1)
        background (handleProxyClient mode client)
    catch _ => pure ()
  return (server, proxyPort, accepts)

def proxyTest : Async (List (String × Bool)) := do
  unless ← LanesTests.Tls.hasOpenssl do
    return ← Lanes.Testing.skip "http client proxy" .openssl
  let dir ← LanesTests.Live.scratch "http-client-proxy"
  IO.FS.createDirAll dir
  try
    IO.FS.writeFile (dir / "ca.cnf") LanesTests.Tls.config
    LanesTests.Tls.authority dir "ca"
    LanesTests.Tls.leaf dir "target" "ca" "DNS:target.example"
    LanesTests.Tls.leaf dir "local" "ca" "DNS:localhost,IP:127.0.0.1"
    let trust := Tls.Trust.file (dir / "ca.pem")
    let targetSrv ← Http.serve (.respond fun _ => .text "proxied-ok")
      { port := 0, tls := some { cert := dir / "target.pem", key := dir / "target.key" } }
    let localSrv ← Http.serve (.respond fun _ => .text "local-ok")
      { port := 0, tls := some { cert := dir / "local.pem", key := dir / "local.key" } }
    let seenTargets ← IO.mkRef ([] : List String)
    let wantBasic := "Basic YWxpY2U6c2VjcmV0"
    let (okProxy, okProxyPort, okProxyAccepts) ←
      connectProxy (.tunnel targetSrv.port (some wantBasic) seenTargets)
    let mismatchTargets ← IO.mkRef ([] : List String)
    let (mismatchProxy, mismatchProxyPort, _) ←
      connectProxy (.tunnel localSrv.port none mismatchTargets)
    let (reject502, reject502Port, reject502Accepts) ←
      connectProxy (.reject 502 "Bad Gateway")
    let creds : Client.Proxy.Credentials := { username := "alice", password := ⟨"secret"⟩ }
    let goodProxyCfg : Client.Proxy := {
      host := "127.0.0.1", port := okProxyPort, credentials := some creds }
    let targetCall : Client.Call := {
      host := "target.example", port := targetSrv.port, scheme := .https, request := get [] }
    let pool ← Client.Pool.new {
      perHost := { max := 2, waiting_max := 8 }
      idle_ms := 60000
      client := { timeout_ms := 5000, trust, proxy := some goodProxyCfg } }
    let mut pooledOk := true
    for _ in [0:5] do
      match ← pool.exchange targetCall with
      | .ok r => pooledOk := pooledOk && r.status == 200 && String.fromUTF8? r.body == some "proxied-ok"
      | .error _ => pooledOk := false
    let pooledConnects ← okProxyAccepts.get
    let seen ← seenTargets.get
    let oneShot ← Client.exchange targetCall
      { timeout_ms := 5000, trust, proxy := some goodProxyCfg }
    let oneShotOk := match oneShot with
      | .ok r => r.status == 200 && String.fromUTF8? r.body == some "proxied-ok"
      | .error _ => false
    -- Target host is `target.example` while server presents cert for `localhost`/`127.0.0.1` (proxy host).
    let wrongHostCall : Client.Call := {
      host := "target.example", port := localSrv.port, scheme := .https, request := get [] }
    let wrongHostProxy : Client.Proxy := { host := "127.0.0.1", port := mismatchProxyPort }
    let wrongHostOneShot ← Client.exchange wrongHostCall
      { timeout_ms := 5000, trust, proxy := some wrongHostProxy }
    let wrongHostPool ← Client.Pool.new {
      client := { timeout_ms := 5000, trust, proxy := some wrongHostProxy } }
    let wrongHostPooled ← wrongHostPool.exchange wrongHostCall
    -- Missing credentials -> proxy replies 407 -> fail closed.
    let noAuthProxy : Client.Proxy := { host := "127.0.0.1", port := okProxyPort }
    let rej407OneShot ← Client.exchange targetCall
      { timeout_ms := 5000, trust, proxy := some noAuthProxy }
    let rej407HasCode := rej407OneShot matches .error (.proxyRejected 407)
    let rej407Pool ← Client.Pool.new {
      client := { timeout_ms := 5000, trust, proxy := some noAuthProxy } }
    let rej407Pooled ← rej407Pool.exchange targetCall
    -- Proxy replies 502 -> fail closed.
    let badGwProxy : Client.Proxy := { host := "127.0.0.1", port := reject502Port }
    let rej502OneShot ← Client.exchange targetCall
      { timeout_ms := 5000, trust, proxy := some badGwProxy }
    let rej502HasCode := rej502OneShot matches .error (.proxyRejected 502)
    let rej502Pool ← Client.Pool.new {
      client := { timeout_ms := 5000, trust, proxy := some badGwProxy } }
    let rej502Pooled ← rej502Pool.exchange targetCall
    let acceptsBeforeBypass ← reject502Accepts.get
    -- `noProxy` bypasses the 502 proxy and reaches `localSrv` directly over TLS.
    let bypassProxy : Client.Proxy := {
      host := "127.0.0.1", port := reject502Port, noProxy := ["localhost"] }
    let localCall : Client.Call := {
      host := "localhost", port := localSrv.port, scheme := .https, request := get [] }
    let bypassOneShot ← Client.exchange localCall
      { timeout_ms := 5000, trust, proxy := some bypassProxy }
    let bypassPool ← Client.Pool.new {
      client := { timeout_ms := 5000, trust, proxy := some bypassProxy } }
    let bypassPooled ← bypassPool.exchange localCall
    let acceptsAfterBypass ← reject502Accepts.get
    let bypassOk :=
      (match bypassOneShot with
        | .ok r => r.status == 200 && String.fromUTF8? r.body == some "local-ok"
        | .error _ => false)
      && (match bypassPooled with
        | .ok r => r.status == 200 && String.fromUTF8? r.body == some "local-ok"
        | .error _ => false)
      && acceptsAfterBypass == acceptsBeforeBypass
    pool.close
    wrongHostPool.close
    rej407Pool.close
    rej502Pool.close
    bypassPool.close
    okProxy.close
    mismatchProxy.close
    reject502.close
    targetSrv.stop
    localSrv.stop
    return [
      (s!"http proxy: 5 pooled HTTPS requests through authenticated CONNECT proxy reuse 1 tunnel (connects={pooledConnects})",
        pooledOk && pooledConnects == 1 && seen == [s!"target.example:{targetSrv.port}"]),
      ("http proxy: one-shot HTTPS request succeeds through authenticated CONNECT proxy",
        oneShotOk),
      ("http proxy: TLS SNI and hostname verification check target host rather than proxy host",
        !wrongHostOneShot.isOk && !wrongHostPooled.isOk),
      ("http proxy: 407 and 502 proxy CONNECT rejections fail closed (one-shot and pooled)",
        rej407HasCode && !rej407Pooled.isOk && rej502HasCode && !rej502Pooled.isOk),
      ("http proxy: noProxy bypasses the proxy and connects directly over TLS",
        bypassOk) ]
  finally
    IO.FS.removeDirAll dir

def live : Async (List (String × Bool)) := do
  let server ← Http.serve (.respond fun r => if r.path == ["bad"] then .text "bad\n" 400 else .text "ok")
      { port := 0 }
  let tcpPort := server.port
  let calls : List (Nat × Client.Call) := [
    (0, target tcpPort),
    (1, target tcpPort ["bad"]),
    (2, target 1),
    (3, { (target tcpPort) with host := "not an address" })
  ]
  let mut statuses : List (Nat × Option Nat) := []
  let mut events : List (Out ⊕ In) := []
  for (id, call) in calls do
    events := events ++ [.inr (.fetch id call), .inl (.call id call)]
    let resp := (← Client.exchange call { timeout_ms := 3000 }).toOption
    let status := resp.map (·.status)
    statuses := statuses ++ [(id, status)]
    events := events ++ [.inr (.reply id resp), .inl (.done id status)]
  server.stop
  return [
    ("http client: a real call brings back the server's answer",
      statuses.lookup 0 == some (some 200) && statuses.lookup 1 == some (some 400)),
    ("http client: a closed port and a bad address are reported as no answer",
      statuses.lookup 2 == some none && statuses.lookup 3 == some none),
    ("http client: the real service does only what its model allows", World.allows events),
    ← timedChunks 20000 ] ++ (← framingTest) ++ (← deadlineTest) ++ (← poolTest)
      ++ (← proxyTest) ++ (← piecesTest)

end LanesTests.HttpClient
