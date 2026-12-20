/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.IO.Client
public import Lanes.Web.IO.App
public import Std.Async
public import Lanes.Web.Http.Conn
public import Lanes.Web.Http.Sse
public import Lanes.Web.Html.Unescape
public import Lanes.Web.Http.Router.Loopback

/-!
What a test over HTTP keeps writing: a server on a local port that answers a request a
connection, for a fake of another service; and reading what came back, a page's text, a header,
a cookie it sets, the text between two markers with HTML's escapes undone; and what `Loopback`
and a server answer to the same requests. A page's elements and forms are read with
`Testing.page` (`Page.byId`, `Page.formFor?`, `Page.elements`), not by scanning its text.

Use `Loopback.session` with `Loopback.fetch` and `Loopback.peek` for requests in order on a
router with no socket, `Http.Client.fetch port request` and `Http.Client.events` for a server a
test started, `Testing.parity` to check that both answer alike, `Testing.setCookie` for a cookie a
response sets, `Testing.shows` for the text a person reads, and `Testing.listen` for a fake of
another service on a free port. Instead of: `lb0 … lbN` threaded through `Loopback.send` by
hand, a `set-cookie` header split on `;`, or a port written into a test.
-/

@[expose] public section

namespace Lanes.Testing

/-- Start the real application and run `test` with its bound port once listening. The
server is stopped even if the client throws. A refusal, a nonzero exit or a missing
callback fails the test. Environment and driver selection remain explicit in `cfg`. -/
def withApp {S E α : Type} [Db.DbState S] {Cmd : Type → Type} [Lanes.CmdKind Cmd]
    {C A : Type} {L : Type → Type} (cfg : App.Config S E Cmd C A L) (args : List String)
    (test : UInt16 → IO α) : IO (Except String α) := do
  let result ← IO.mkRef (none : Option α)
  try
    let code ← App.run { cfg with waitForStop := some fun running => do
      try result.set (some (← test running.port))
      finally Lanes.block running.stop } args
    if code != 0 then return .error s!"{cfg.name} exited with code {code}"
    let some value ← result.get | return .error s!"{cfg.name} exited before listening"
    return .ok value
  catch e => return .error s!"{cfg.name} test failed: {e}"


open Lanes.Http Std Std.Async

/-- A server on `127.0.0.1` and a port the system chose: each connection is read with the
server's reader, within `limits`, until one request is whole; `handler`'s answer is written as
the server writes it, without its body to a `HEAD`, and the connection closed. To `none` nothing
is written and the connection is held for `hold_ms`, as by a service that does not answer. A
request the reader refuses closes the connection. -/
def serve (handler : Request.Incoming → IO (Option Response)) (limits : Request.Limits := {})
    (hold_ms : Nat := 5000) (backlog : UInt32 := 128) : Async (TCP.Socket.Server × UInt16) := do
  let server ← TCP.Socket.Server.mk
  server.bind (.v4 ⟨.ofParts 127 0 0 1, 0⟩)
  server.listen backlog
  let port := (← server.getSockName).port
  background do
    try
      repeat
        let client ← server.accept
        background do
          try
            let mut got := ByteArray.empty
            repeat
              let some bytes ← client.recv? 65536 | break
              got := got ++ bytes
              match Request.read limits got 0 with
              | .done incoming _ =>
                match ← handler incoming with
                | some r => client.send (Conn.encode incoming.headOnly true r)
                | none => Async.sleep (.ofNat hold_ms)
                break
              | .more => pure ()
              | .refuse _ => break
          catch _ => pure ()
          client.close
    catch _ => pure ()
  return (server, port)

/-- Like `serve`, over TLS using the certificate chain `cert` and private key `key`. -/
def serveTls (cert key : System.FilePath) (handler : Request.Incoming → IO (Option Response))
    (limits : Request.Limits := {}) (hold_ms : Nat := 5000) (backlog : UInt32 := 128) :
    Async (TCP.Socket.Server × UInt16) := do
  let identity ← Tls.Identity.load cert key
  let server ← TCP.Socket.Server.mk
  server.bind (.v4 ⟨.ofParts 127 0 0 1, 0⟩)
  server.listen backlog
  let port := (← server.getSockName).port
  background do
    try
      repeat
        let client ← server.accept
        background do
          let base ← Net.Transport.ofPlain client
          let transportRef ← IO.mkRef base
          try
            let session ← Tls.Session.accept identity
            let transport ← base.upgrade session
            transportRef.set transport
            let mut got := ByteArray.empty
            repeat
              let some bytes ← transport.recv? 65536 | break
              got := got ++ bytes
              match Request.read limits got 0 with
              | .done incoming _ =>
                match ← handler incoming with
                | some r => transport.send (Conn.encode incoming.headOnly true r)
                | none => Async.sleep (.ofNat hold_ms)
                break
              | .more => pure ()
              | .refuse _ => break
          catch _ => pure ()
          (← transportRef.get).close
    catch _ => pure ()
  return (server, port)

/-- `serve` with an answer to every request. -/
def listen (handler : Request → IO Response) : Async (TCP.Socket.Server × UInt16) :=
  serve fun incoming => some <$> handler incoming.request

def json (body : String) (status : Nat := 200) : Response :=
  Response.ofText "application/json" body status

/-- What a test reads text from: a page's text itself, a response's body, or the answer of a
client that may not have come. -/
class Body (α : Type) where
  /-- The text: empty when there is no response or its body is not UTF-8. -/
  text : α → String

instance : Body String := ⟨id⟩

instance : Body Response := ⟨fun r => (String.fromUTF8? r.body).getD ""⟩

instance : Body (Option Response) := ⟨fun r => (r.map (Body.text ·)).getD ""⟩

/-- The body as text; empty when there is no response or it is not UTF-8. -/
def text {α : Type} [Body α] (r : α) : String := Body.text r

/-- Whether the body holds `part`. -/
def shows {α : Type} [Body α] (r : α) (part : String) : Bool :=
  ((text r).splitOn part).length > 1

/-- The status, `0` when there is no response. -/
def status (r : Option Response) : Nat := (r.map (·.status)).getD 0

def location (r : Option Response) : String := (r.bind (·.headers.lookup "location")).getD ""

/-- The text after the first `start` in the body, up to the next `stop`, unescaped as an
attribute's value is (`Html.unescape`), so that a link's `&copy=2` stays as written. -/
def between {α : Type} [Body α] (r : α) (start stop : String) : Option String := do
  let rest ← ((text r).splitOn start)[1]?
  return Html.unescape ((rest.splitOn stop).headD "") (inAttribute := true)

/-- The value of the hidden field `name` a page's form carries. -/
def field {α : Type} [Body α] (r : α) (name : String) : Option String :=
  between r s!"name=\"{name}\" value=\"" "\""

/-- The value a `set-cookie` of the response gives `name`. Use it instead of splitting a
`set-cookie` header on `;`. -/
def setCookie (r : Option Response) (name : String) : Option String := do
  let header ← ((← r).headers.filter (·.1 == "set-cookie")).find? (·.2.startsWith (name ++ "="))
  return ((header.2.drop (name.length + 1)).takeWhile (· != ';')).toString

/-- The query of a URL, decoded. -/
def queryOf (url : String) : List (String × String) :=
  ((Url.parse url).bind (·.query)).map parseForm |>.getD []

/-- A path as a list of segments: `/v/3` is `["v", "3"]`. -/
def segments (path : String) : List String := (path.splitOn "/").filter (· != "")

end Lanes.Testing

namespace Lanes.Http.Client

open Std Std.Async

/-- One request to a server on this machine, for tests: its response, or an error that says why
there is none. -/
def fetch (port : UInt16) (request : Request) (config : Config := {}) (host := "127.0.0.1") :
    IO Response := do
  match ← (exchange { host, port, request } config).block with
  | .ok response => return response
  | .error why => throw (IO.userError s!"lanes: no response from {host}:{port} to {request.target}: {why}")

/-- A stream of events from a server on this machine, for tests: the events read once `enough`
holds of them, or when the server ends the stream, or at the deadline. `onEvent` is run on each
event, in order, as it arrives and while the stream stays open, so that a test can act on what
the stream said and read what the stream says next; the deadline counts its time too. -/
def events (port : UInt16) (request : Request) (enough : List Sse.Event → Bool)
    (timeout_ms : Nat := 5000) (host := "127.0.0.1")
    (onEvent : Sse.Event → Async Unit := fun _ => pure ()) : IO (List Sse.Event) := do
  let some bytes := request.wire host | return []
  let socket ← TCP.Socket.Client.mk
  let received ← IO.mkRef ByteArray.empty
  let read : Async Unit := do
    let some addr ← Net.resolve host port | return
    socket.connect addr
    socket.send bytes
    let mut told := 0
    repeat
      let some more ← socket.recv? 65536 | break
      received.modify (· ++ more)
      let events := Sse.received (← received.get)
      for e in events.drop told do onEvent e
      told := events.length
      if enough events then break
  try
    let reading ← (Async.within timeout_ms (discard (observing read))).asTask
    discard <| IO.ofExcept (← IO.wait reading)
  finally discard socket.close.toBaseIO
  return Sse.received (← received.get)

end Lanes.Http.Client

namespace Lanes.Testing

open Lanes.Http

universe v

/-- **Requests run in order on a `Loopback`**, each on the state the ones before it left
(`Loopback.fetch`), in `do` notation: a test that adds a request names its answer and renumbers
nothing. -/
def _root_.Lanes.Http.Loopback.Session (S : Type) [Db.DbState S] (E : Type) (Cmd : Type → Type v)
    (C A : Type) (L : Type → Type) (α : Type) : Type (max 1 v) :=
  Loopback S E Cmd C A L → α × Loopback S E Cmd C A L

instance {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    : Monad (Loopback.Session S E Cmd C A L) where
  pure a := fun lb => (a, lb)
  bind x f := fun lb => let (a, lb) := x lb; f a lb

/-- **One request in a session**: sent on the state the requests before it left, which it leaves
for the next. -/
def _root_.Lanes.Http.Loopback.fetch {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A : Type}
    {L : Type → Type} (request : Request) : Loopback.Session S E Cmd C A L Response :=
  fun lb => (lb.send request).swap

/-- What `f` reads of the `Loopback` as the requests before have left it, which it leaves as it
was: a request sent on a changed copy (a store that fails), or a branch not taken further. -/
def _root_.Lanes.Http.Loopback.peek {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    {α : Type} (f : Loopback S E Cmd C A L → α) : Loopback.Session S E Cmd C A L α :=
  fun lb => (f lb, lb)

/-- **Run a session on `lb`**: what its steps make of their answers. Use it instead of naming each
state `lb0 … lbN` and passing it to `Loopback.send` by hand. -/
def _root_.Lanes.Http.Loopback.session {S E : Type} [Db.DbState S] {Cmd : Type → Type v}
    {C A : Type} {L : Type → Type} {α : Type} (lb : Loopback S E Cmd C A L) (steps : Loopback.Session S E Cmd C A L α) :
    α :=
  (steps lb).1

section
variable {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type} {α β : Type}

/-- Advance a session's clock to at least `now_ms`, without sleeping. -/
def _root_.Lanes.Http.Loopback.Session.atTime (now_ms : Nat) : Loopback.Session S E Cmd C A L Unit :=
  fun lb => ((), lb.atTime now_ms)

/-- Restart the process, keeping the database, outside world and clock. -/
def _root_.Lanes.Http.Loopback.Session.restart : Loopback.Session S E Cmd C A L Unit :=
  fun lb => ((), lb.restart)

@[simp] theorem _root_.Lanes.Http.Loopback.session_atTime_bind (lb : Loopback S E Cmd C A L)
    (now_ms : Nat) (rest : Unit → Loopback.Session S E Cmd C A L α) :
    lb.session (Loopback.Session.atTime now_ms >>= rest) =
      (lb.atTime now_ms).session (rest ()) := rfl

@[simp] theorem _root_.Lanes.Http.Loopback.session_restart_bind (lb : Loopback S E Cmd C A L)
    (rest : Unit → Loopback.Session S E Cmd C A L α) :
    lb.session (Loopback.Session.restart >>= rest) = lb.restart.session (rest ()) := rfl

/-- A session that answers `a` at once answers `a`. -/
@[simp] theorem _root_.Lanes.Http.Loopback.session_pure (lb : Loopback S E Cmd C A L) (a : α) :
    lb.session (pure a : Loopback.Session S E Cmd C A L α) = a := rfl

/-- **A session's first request is `send`**: its answer is what `send` answers, and the rest of
the session runs on the state `send` leaves. -/
@[simp] theorem _root_.Lanes.Http.Loopback.session_fetch_bind (lb : Loopback S E Cmd C A L) (request : Request)
    (rest : Response → Loopback.Session S E Cmd C A L α) :
    lb.session (Loopback.fetch request >>= rest) = (lb.send request).1.session (rest (lb.send request).2) :=
  rfl

/-- What `peek` reads is of the state the requests before left, and the rest of the session runs
on that state unchanged. -/
@[simp] theorem _root_.Lanes.Http.Loopback.session_peek_bind (lb : Loopback S E Cmd C A L) (f : Loopback S E Cmd C A L → β)
    (rest : β → Loopback.Session S E Cmd C A L α) :
    lb.session (Loopback.peek f >>= rest) = lb.session (rest (f lb)) := rfl

end

/-- The requests of `requests` that `Loopback`, sent them in order from `lb`, and the server on
`port`, sent them in order, answer apart: by status, body, or a header `kept` names. Each is
given with its index and both responses. The connection adds `X-Content-Type-Options` to every
response (`Conn.nosniff`), so it is not kept by default. `Loopback` numbers live versions from
zero: a store in memory compared with it is made with `liveBase := some 0`
(`Db.Memory.Database.new`), else `lanes-version` and the pages' `data-lanes-version` differ. Use it
instead of checking the served instance's answers one request at a time. -/
def parity {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A : Type} {L : Type → Type}
    (lb : Loopback S E Cmd C A L) (port : UInt16) (requests : List Request)
    (kept : List String := ["content-type", "location", "allow", "lanes-version",
      "content-security-policy", "referrer-policy", "set-cookie"]) :
    IO (List (Nat × Response × Response)) := do
  let pures := lb.session (requests.mapM Loopback.fetch)
  let mut apart := []
  for ((request, pure), i) in (requests.zip pures).zipIdx do
    let served ← Client.fetch port request
    let same := pure.status == served.status && pure.body == served.body
      && kept.all fun name => pure.header? name == served.header? name
    unless same do apart := apart ++ [(i, pure, served)]
  return apart

end Lanes.Testing
