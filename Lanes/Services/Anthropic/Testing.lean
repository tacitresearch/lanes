/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Testing.Http
public import Lanes.Services.Anthropic.IO.Client

/-!
A fake Messages API for tests, over plain HTTP on a local port, on the test kit's server
(`Testing.serve`), written from the API's documented wire format. It takes `POST /v1/messages`
with the account's key in `x-api-key`, an `anthropic-version` and a body that reads as a
`Anthropic.Request` asking for a stream, and refuses any other as the API does. It answers with a stream
of events, a reply of text, or of a tool's use when the request has tools and its last message
is the user's text, never longer than the request's `max_tokens`.

`Fake.script` has it answer the next requests otherwise, one `Turn` each, and `Fake.scriptFor`
the next requests whose last message is the user's given text: a limit, with a
`retry-after` or a `retry-after-ms`; a spent limit; a refusal; a failure, which may say
`x-should-retry: false`; a stream cut short; a stream ended by an
`error` event; or no answer at all. It keeps every request it took, and counts those it may
have billed: each it answered with a stream or did not answer.
-/

@[expose] public section

namespace Lanes.Testing.Anthropic

open Lanes Lanes.Http Lanes.Anthropic Std Std.Async

inductive Turn where
  | reply
  /-- A `429` or a `529`, with a `retry-after` in seconds or a `retry-after-ms`. -/
  | limited (status : Nat) (retryAfter_s retryAfter_ms : Option Nat)
  | spent
  | refused (status : Nat) (type : String)
  /-- A `408`, a `409` or a `5xx`, with `x-should-retry: false` when `retry` is false. -/
  | failing (status : Nat) (retry : Bool := true)
  | cut
  | failed
  | silent
  deriving DecidableEq, Repr

structure State where
  script : List Turn := []
  /-- Turns for the requests whose last message is the user's text, by that text, before `script`. -/
  scripts : List (String × List Turn) := []
  requests : List Anthropic.Request := []
  billed : Nat := 0

def error (status : Nat) (type : String) (details : List (String × Json) := [])
    (headers : List (String × String) := []) : Response :=
  let body := Json.mkObj ([("type", "error"), ("error", Json.mkObj ([("type", Json.str type),
    ("message", Json.str type)] ++ if details.isEmpty then [] else [("details", Json.mkObj details)]))])
  { Lanes.Testing.json (status := status) body.compress with
    headers := (Lanes.Testing.json body.compress).headers ++ headers }

def lastUserText (r : Anthropic.Request) : Option String :=
  r.messages.getLast?.bind fun m =>
    if m.role == .user then m.content.findSome? Block.text? else none

/-- The reply the fake makes to `r`, its `n`-th: a text, or a use of the first tool. -/
def replyTo (n : Nat) (r : Anthropic.Request) : Reply :=
  let tokens := min 7 r.max_tokens
  let stop := if tokens < 7 then "max_tokens" else "end_turn"
  let content := match r.tools, lastUserText r with
    | some (tool :: _), some _ => [Block.tool_use s!"toolu_fake_{n}" tool.name (Json.mkObj [("city", "Paris")])]
    | _, _ => [Block.text s!"Hello from the fake, reply {n}."]
  { id := s!"msg_fake_{n}", model := r.model, content
    stop_reason := some (if content.any (·.toolUse?.isSome) && tokens == 7 then "tool_use" else stop)
    usage := { input_tokens := 12, output_tokens := tokens } }

def event (type : String) (fields : List (String × Json)) : String :=
  let data := Json.mkObj (("type", Json.str type) :: fields)
  s!"event: {type}\ndata: {data.compress}\n\n"

def blockEvents (i : Nat) : Block → List String
  | .text t =>
    [event "content_block_start" [("index", (i : Json)), ("content_block", Json.mkObj [("type", "text"), ("text", "")])],
     event "content_block_delta" [("index", (i : Json)), ("delta", Json.mkObj [("type", "text_delta"), ("text", .str t)])],
     event "content_block_stop" [("index", (i : Json))]]
  | .tool_use id name input =>
    [event "content_block_start" [("index", (i : Json)), ("content_block", Json.mkObj [("type", "tool_use"),
       ("id", .str id), ("name", .str name), ("input", Json.mkObj [])])],
     event "content_block_delta" [("index", (i : Json)), ("delta", Json.mkObj [("type", "input_json_delta"),
       ("partial_json", .str input.compress)])],
     event "content_block_stop" [("index", (i : Json))]]
  | b => [event "content_block_start" [("index", (i : Json)), ("content_block", toJson b)],
     event "content_block_stop" [("index", (i : Json))]]

/-- The events of `r` as the API streams them; `ending` replaces what follows the first block's
first delta, to cut the stream short or end it with an error. -/
def streamOf (r : Reply) (ending : Option String := none) : String :=
  let start := event "message_start" [("message", Json.mkObj [("id", .str r.id), ("type", "message"),
    ("role", "assistant"), ("content", Json.arr #[]), ("model", .str r.model), ("stop_reason", .null),
    ("stop_sequence", .null), ("usage", Json.mkObj [("input_tokens", (r.usage.input_tokens : Json)),
      ("output_tokens", (1 : Json))])])]
  let blocks := (r.content.zipIdx.map fun (b, i) => blockEvents i b).flatten
  let finish := [event "message_delta" [("delta", Json.mkObj [("stop_reason", toJson r.stop_reason),
      ("stop_sequence", .null)]), ("usage", Json.mkObj [("output_tokens", (r.usage.output_tokens : Json))])],
    event "message_stop" []]
  match ending with
  | some e => String.join (start :: blocks.take 2) ++ e
  | none => String.join (start :: event "ping" [] :: blocks ++ finish)

def stream (body : String) : Response :=
  { status := 200, headers := [("content-type", "text/event-stream"), ("cache-control", "no-cache")]
    body := body.toUTF8 }

def overloaded : String :=
  event "error" [("error", Json.mkObj [("type", "overloaded_error"), ("message", "Overloaded")])]

/-- The answer to a request, or `none` for none. -/
def serve (key : Secret) (s : State) (incoming : Http.Request) : State × Option Response :=
  if incoming.header? "x-api-key" != some key.reveal then
    (s, some (error 401 "authentication_error"))
  else if incoming.method != .post || incoming.path != Anthropic.path then
    (s, some (error 404 "not_found_error"))
  else if (incoming.header? "anthropic-version").isNone then
    (s, some (error 400 "invalid_request_error"))
  else
    match (String.fromUTF8? incoming.body).bind fun t => (Json.parse t).toOption.bind
      fun j => (fromJson? j : Except String Anthropic.Request).toOption with
    | none => (s, some (error 400 "invalid_request_error"))
    | some r =>
      if r.stream != some true then (s, some (error 400 "invalid_request_error")) else
      let n := s.requests.length
      let scripted := (lastUserText r).bind fun text => (s.scripts.lookup text).map (text, ·)
      let (turn, s) := match scripted, s.script with
        | some (text, t :: rest), _ => (t, { s with scripts := (text, rest) :: s.scripts.filter (·.1 != text) })
        | _, t :: rest => (t, { s with script := rest })
        | _, [] => (.reply, s)
      let s := { s with requests := s.requests ++ [r] }
      let billed := { s with billed := s.billed + 1 }
      match turn with
      | .reply => (billed, some (stream (streamOf (replyTo n r))))
      | .cut => (billed, some (stream (streamOf (replyTo n r) (some ""))))
      | .failed => (billed, some (stream (streamOf (replyTo n r) (some overloaded))))
      | .silent => (billed, none)
      | .limited status after_s after_ms =>
        (s, some (error status (if status == 529 then "overloaded_error" else "rate_limit_error")
          (headers := (after_s.map fun n => ("retry-after", toString n)).toList
            ++ (after_ms.map fun ms => ("retry-after-ms", toString ms)).toList)))
      | .spent => (s, some (error 429 "rate_limit_error" [("error_code", "enforced_spend_limit_reached")]))
      | .refused status type => (s, some (error status type))
      | .failing status retry =>
        (s, some (error status "api_error" (headers := if retry then [] else [("x-should-retry", "false")])))

structure Fake where
  server : TCP.Socket.Server
  account : Account
  state : IO.Ref State

/-- A fake Messages API on a local port, whose key is `key`. A request it does not answer is
held for `hold_ms`. -/
def Fake.start (key : Secret := ⟨"sk-ant-fake"⟩) (hold_ms : Nat := 5000) : Async Fake := do
  let state ← IO.mkRef ({} : State)
  let (server, port) ← Lanes.Testing.serve (hold_ms := hold_ms) fun i =>
    state.modifyGet fun s => let (s, answer) := serve key s i.request; (answer, s)
  return { server, state, account := { key, host := "127.0.0.1", port, scheme := .http } }

def Fake.script (f : Fake) (turns : List Turn) : IO Unit := f.state.modify fun s => { s with script := turns }

def Fake.scriptFor (f : Fake) (text : String) (turns : List Turn) : IO Unit :=
  f.state.modify fun s => { s with scripts := (text, turns) :: s.scripts.filter (·.1 != text) }

def Fake.requests (f : Fake) : IO (List Anthropic.Request) := return (← f.state.get).requests

def Fake.billed (f : Fake) : IO Nat := return (← f.state.get).billed

def Fake.stop (f : Fake) : Async Unit := f.server.close

end Lanes.Testing.Anthropic
