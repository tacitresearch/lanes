/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.IO.Client
public import Std.Async
public import Lanes.Web.Http.Conn
public import Lanes.Web.Http.Sse
public import Lanes.Web.Html.Unescape
public import Lanes.Web.Http.Router.Loopback

/-!
What a test over HTTP keeps writing: a server on a local port that answers a request a
connection, for a fake of another service; and reading what came back, a page's text, a header,
a cookie it sets, the text between two markers with HTML's escapes undone, a page's tags and the
form it carries; and what `Loopback` and a server answer to the same requests.
-/

@[expose] public section

namespace Lanes.Testing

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

/-- A tag as `tags` reads it: its name lowercased, `/form` for an end tag, and its attributes, each
name lowercased and each value unquoted and unescaped. -/
structure Tag where
  name : String
  attrs : List (String × String)
  deriving DecidableEq, Repr

def Tag.attr? (t : Tag) (name : String) : Option String := t.attrs.lookup name

/-- Where `tags` is in the text: between tags, in a tag's name, between its attributes, in an
attribute's name, after one before an `=`, before a value, or in a value quoted or bare. -/
inductive Tag.Lexing where
  | text
  | name (rev : List Char)
  | between
  | attr (rev : List Char)
  | named (attr : String)
  | equals (attr : String)
  | quoted (quote : Char) (attr : String) (rev : List Char)
  | bare (attr : String) (rev : List Char)

/-- The tags read so far, newest first; the tag being read, its name and attributes newest
first; and where in the text the next character is. -/
structure Tag.Lexer where
  done : List Tag := []
  tag : String := ""
  attrs : List (String × String) := []
  at_ : Tag.Lexing := .text

def Tag.nameChar (c : Char) : Bool := c.isAlphanum || c == '-' || c == '_' || c == ':' || c == '.'

def Tag.lower (rev : List Char) : String := String.ofList (rev.reverse.map Char.toLower)

/-- An attribute's value read backwards, unescaped as a browser unescapes one. -/
def Tag.value (rev : List Char) : String :=
  Html.unescape (String.ofList rev.reverse) (inAttribute := true)

def Tag.Lexer.close (l : Tag.Lexer) (attrs : List (String × String)) : Tag.Lexer :=
  { done := ⟨l.tag, attrs.reverse⟩ :: l.done, at_ := .text }

def Tag.Lexer.step (l : Tag.Lexer) (c : Char) : Tag.Lexer :=
  match l.at_ with
  | .text => if c == '<' then { l with at_ := .name [] } else l
  | .name rev =>
    if Tag.nameChar c || (rev.isEmpty && c == '/') then { l with at_ := .name (c :: rev) }
    else if rev.isEmpty then { l with at_ := .text }
    else
      let l := { l with tag := Tag.lower rev, attrs := [] }
      if c == '>' then l.close [] else { l with at_ := .between }
  | .between =>
    if c == '>' then l.close l.attrs
    else if Tag.nameChar c then { l with at_ := .attr [c] } else l
  | .attr rev =>
    if Tag.nameChar c then { l with at_ := .attr (c :: rev) }
    else if c == '=' then { l with at_ := .equals (Tag.lower rev) }
    else if c == '>' then l.close ((Tag.lower rev, "") :: l.attrs)
    else { l with at_ := .named (Tag.lower rev) }
  | .named a =>
    if c == '=' then { l with at_ := .equals a }
    else if c == '>' then l.close ((a, "") :: l.attrs)
    else if Tag.nameChar c then { l with attrs := (a, "") :: l.attrs, at_ := .attr [c] }
    else l
  | .equals a =>
    if c == '"' || c == '\'' then { l with at_ := .quoted c a [] }
    else if c == '>' then l.close ((a, "") :: l.attrs)
    else if c.isWhitespace then l
    else { l with at_ := .bare a [c] }
  | .quoted q a rev =>
    if c == q then { l with attrs := (a, Tag.value rev) :: l.attrs,
                            at_ := .between }
    else { l with at_ := .quoted q a (c :: rev) }
  | .bare a rev =>
    let value := Tag.value rev
    if c == '>' then l.close ((a, value) :: l.attrs)
    else if c.isWhitespace then { l with attrs := (a, value) :: l.attrs, at_ := .between }
    else { l with at_ := .bare a (c :: rev) }

/-- The tags of an HTML text, in order, with their attributes: what a test reads a page's markup
with, as a browser would, not by searching its text. Comments and the text of scripts are not
told apart from markup. -/
def tags (html : String) : List Tag :=
  (html.toList.foldl Tag.Lexer.step {}).done.reverse

/-- What a form posts to, and its hidden fields, in order. -/
structure Form where
  action : String
  fields : List (String × String)
  deriving DecidableEq, Repr

/-- The form of the page whose `id` is `id`: its `action` and the `name` and `value` of each
hidden `input` in it. Attributes may come in any order, quoted either way, and escaped as
`Lanes.Html` writes them. -/
def form? (page : Option Response) (id : String) : Option Form := do
  let rest := (tags (text page)).dropWhile fun t => !(t.name == "form" && t.attr? "id" == some id)
  let start ← rest.head?
  let inside := (rest.drop 1).takeWhile (·.name != "/form")
  return { action := (start.attr? "action").getD ""
           fields := inside.filterMap fun t => do
             guard (t.name == "input" && (t.attr? "type").map (·.toLower) == some "hidden")
             return (← t.attr? "name", (t.attr? "value").getD "") }

/-- The value a `set-cookie` of the response gives `name`. -/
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
    (C A : Type) (α : Type) : Type (max 1 v) :=
  Loopback S E Cmd C A → α × Loopback S E Cmd C A

instance {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A : Type} :
    Monad (Loopback.Session S E Cmd C A) where
  pure a := fun lb => (a, lb)
  bind x f := fun lb => let (a, lb) := x lb; f a lb

/-- **One request in a session**: sent on the state the requests before it left, which it leaves
for the next. -/
def _root_.Lanes.Http.Loopback.fetch {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A : Type}
    (request : Request) : Loopback.Session S E Cmd C A Response :=
  fun lb => (lb.send request).swap

/-- What `f` reads of the `Loopback` as the requests before have left it, which it leaves as it
was: a request sent on a changed copy (a store that fails), or a branch not taken further. -/
def _root_.Lanes.Http.Loopback.peek {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A : Type}
    {α : Type} (f : Loopback S E Cmd C A → α) : Loopback.Session S E Cmd C A α :=
  fun lb => (f lb, lb)

/-- **Run a session on `lb`**: what its steps make of their answers. -/
def _root_.Lanes.Http.Loopback.session {S E : Type} [Db.DbState S] {Cmd : Type → Type v}
    {C A : Type} {α : Type} (lb : Loopback S E Cmd C A) (steps : Loopback.Session S E Cmd C A α) :
    α :=
  (steps lb).1

section
variable {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A : Type} {α β : Type}

/-- A session that answers `a` at once answers `a`. -/
@[simp] theorem _root_.Lanes.Http.Loopback.session_pure (lb : Loopback S E Cmd C A) (a : α) :
    lb.session (pure a : Loopback.Session S E Cmd C A α) = a := rfl

/-- **A session's first request is `send`**: its answer is what `send` answers, and the rest of
the session runs on the state `send` leaves. -/
@[simp] theorem _root_.Lanes.Http.Loopback.session_fetch_bind (lb : Loopback S E Cmd C A) (request : Request)
    (rest : Response → Loopback.Session S E Cmd C A α) :
    lb.session (Loopback.fetch request >>= rest) = (lb.send request).1.session (rest (lb.send request).2) :=
  rfl

/-- What `peek` reads is of the state the requests before left, and the rest of the session runs
on that state unchanged. -/
@[simp] theorem _root_.Lanes.Http.Loopback.session_peek_bind (lb : Loopback S E Cmd C A) (f : Loopback S E Cmd C A → β)
    (rest : β → Loopback.Session S E Cmd C A α) :
    lb.session (Loopback.peek f >>= rest) = lb.session (rest (f lb)) := rfl

end

/-- The requests of `requests` that `Loopback`, sent them in order from `lb`, and the server on
`port`, sent them in order, answer apart: by status, body, or a header `kept` names. Each is
given with its index and both responses. The connection adds `X-Content-Type-Options` to every
response (`Conn.nosniff`), so it is not kept by default. `Loopback` numbers live versions from
zero: a store in memory compared with it is made with `liveBase := some 0`
(`Db.Memory.Database.new`), else `lanes-version` and the pages' `data-lanes-version` differ. -/
def parity {S E : Type} [Db.DbState S] {Cmd : Type → Type v} {C A : Type}
    (lb : Loopback S E Cmd C A) (port : UInt16) (requests : List Request)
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
