/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Services.Anthropic
import Lanes.Services.Anthropic.Testing
import Lanes.Testing

/-!
The Messages API's JSON: the body a request is written as, and a reply read with the fields the
service adds, a thinking block, a tool's use and a block of a type the reader does not name.
Then streams folded into a reply: the documentation's examples of text and of a tool's use, a
stream cut short, one ended by an error, one with CRLF, and streams out of order. Then the
client: the request it writes, what it makes of each status, and when it tries again; and the
client against the fake service (`Lanes/Services/Anthropic/Testing.lean`) over HTTP, each run
one the model allows (`Outside.allows`), and against the API itself when `ANTHROPIC_API_KEY`
names a key. Last, a job kind that calls the model: a small application on the store in memory
whose jobs ask the fake for a summary and write the reply back, keyed by the job.
-/

namespace Tests.Anthropic

open Lanes Lanes.Anthropic Lanes.Testing.Anthropic Std Std.Async

def weather : Tool :=
  { name := "get_weather", description := some "The weather in a city"
    input_schema := Json.mkObj [("type", "object"),
      ("properties", Json.mkObj [("city", Json.mkObj [("type", "string")])]),
      ("required", Json.arr #["city"])] }

def ask : Request :=
  { model := "claude-opus-5-5", max_tokens := 1024, system := some "Be brief."
    messages := [{ role := .user, content := [.text "Weather in Paris?"] }]
    tools := some [weather], stop_sequences := some ["\n\nHuman:"]
    metadata := some { user_id := some ⟨"user-7", by decide⟩ } }

def toolTurn : Request :=
  { ask with
    messages := ask.messages ++
      [{ role := .assistant, content := [.thinking "" "sig", .tool_use "toolu_1" "get_weather"
          (Json.mkObj [("city", "Paris")])] },
       { role := .user, content := [.tool_result "toolu_1" "18 C, clear" false] }] }

def hi : Request :=
  { model := "claude-opus-5-5", max_tokens := 16
    messages := [{ role := .user, content := [.text "Hi"] }] }

def parsed (s : String) : Option Json := (Json.parse s).toOption

def replyText : String :=
  "{\"id\":\"msg_01\",\"type\":\"message\",\"role\":\"assistant\",\"model\":\"claude-opus-5-5\","
    ++ "\"content\":[{\"type\":\"thinking\",\"thinking\":\"\",\"signature\":\"EqQB\"},"
    ++ "{\"type\":\"text\",\"text\":\"Let me check.\",\"citations\":null},"
    ++ "{\"type\":\"text\",\"text\":\" Cited.\",\"citations\":[{\"type\":\"char_location\",\"cited_text\":\"x\"}]},"
    ++ "{\"type\":\"tool_use\",\"id\":\"toolu_2\",\"name\":\"get_weather\",\"input\":{},\"caller\":{\"type\":\"direct\"}},"
    ++ "{\"type\":\"server_tool_use\",\"id\":\"srvtoolu_1\",\"name\":\"web_search\",\"input\":{\"query\":\"paris\"}},"
    ++ "{\"type\":\"tool_use\",\"id\":\"toolu_1\",\"name\":\"get_weather\",\"input\":{\"city\":\"Paris\"}}],"
    ++ "\"stop_reason\":\"tool_use\",\"stop_sequence\":null,\"stop_details\":null,"
    ++ "\"usage\":{\"input_tokens\":472,\"output_tokens\":89,\"cache_creation_input_tokens\":0,"
    ++ "\"cache_read_input_tokens\":0,\"service_tier\":\"standard\"}}"

def reply? : Option Reply := (parsed replyText).bind fun j => (fromJson? j).toOption

def jsonTests : List (String × Bool) :=
  [ ("anthropic json: a request is written with the wire's field names, an absent option left out",
      Json.compress (toJson hi)
        == "{\"max_tokens\":16,\"messages\":[{\"content\":[{\"text\":\"Hi\",\"type\":\"text\"}],"
          ++ "\"role\":\"user\"}],\"model\":\"claude-opus-5-5\"}"),
    ("anthropic json: a block names its type, and a tool's use and result their fields",
      toJson (Block.tool_use "toolu_1" "get_weather" (Json.mkObj [("city", "Paris")]))
          == Json.mkObj [("type", "tool_use"), ("id", "toolu_1"), ("name", "get_weather"),
            ("input", Json.mkObj [("city", "Paris")])]
        && toJson (Block.tool_result "toolu_1" "18 C" true)
          == Json.mkObj [("type", "tool_result"), ("tool_use_id", "toolu_1"), ("content", "18 C"),
            ("is_error", true)]),
    ("anthropic json: a request with tools, metadata and a tool's turn reads back as it was written",
      [ask, toolTurn].all fun r =>
        (parsed (Json.compress (toJson r))).bind (fun j => (fromJson? j).toOption) == some r),
    ("anthropic json: a reply is read with the fields the service adds, and its usage",
      reply?.map (fun r => (r.id, r.model, r.stop_reason, r.stop_sequence, r.usage))
        == some ("msg_01", "claude-opus-5-5", some "tool_use", none,
          { input_tokens := 472, output_tokens := 89, cache_creation_input_tokens := some 0,
            cache_read_input_tokens := some 0 })),
    ("anthropic json: a reply's blocks: thinking, text, a block of another type kept whole, a tool's use",
      match (reply?.map (·.content) : Option (List Block)) with
      | some [.thinking "" "EqQB", .text "Let me check.", .other _ _, .other _ _, .other raw _,
          .tool_use "toolu_1" "get_weather" input] =>
        raw.getObjValD "id" == "srvtoolu_1" && input == Json.mkObj [("city", "Paris")]
      | _ => false),
    ("anthropic json: every block of a reply is written back as it came, a null field left out",
      ((parsed replyText).map fun j => match j.getObjValD "content", reply? with
        | .arr blocks, some r => r.content.map toJson == blocks.toList.map Json.dropNulls
        | _, _ => false) == some true),
    ("anthropic json: a text block with citations and a tool's use with a caller are kept whole, and read as text and as a use",
      match (reply?.map (·.content) : Option (List Block)) with
      | some [_, _, cited, called, _, _] =>
        cited.text? == some " Cited." && called.toolUse? == some ("toolu_2", "get_weather", Json.mkObj [])
      | _ => false),
    ("anthropic json: a known type that its constructor cannot read is kept whole",
      ((parsed "{\"type\":\"text\"}").map fun j => match (fromJson? j : Except String Block) with
        | .ok (.other _ _) => true
        | _ => false) == some true),
    ("anthropic json: an object without a string type is no block",
      ["{\"text\":\"x\"}", "{\"type\":7}", "{\"type\":null}", "[]", "\"text\"", "null"].all fun s =>
        ((parsed s).map fun j => (fromJson? j : Except String Block).toOption.isNone) == some true),
    ("anthropic json: a reply's text is its text blocks, in order",
      reply?.map Reply.text == some "Let me check. Cited.") ]

def sseOf (events : List String) : String :=
  String.join (events.map fun data =>
    let type := ((Json.parse data).toOption.bind fun j => (j.getObjValD "type").getStr?.toOption).getD ""
    "event: " ++ type ++ "\ndata: " ++ data ++ "\n\n")

def start : String :=
  "{\"type\": \"message_start\", \"message\": {\"id\": \"msg_1nZdL29xx5MUA1yADyHTEsnR8uuvGzszyY\", \"type\": \"message\", \"role\": \"assistant\", \"content\": [], \"model\": \"claude-opus-5-5\", \"stop_reason\": null, \"stop_sequence\": null, \"usage\": {\"input_tokens\": 25, \"output_tokens\": 1}}}"

def textStream : List String :=
  [start,
   "{\"type\": \"content_block_start\", \"index\": 0, \"content_block\": {\"type\": \"text\", \"text\": \"\"}}",
   "{\"type\": \"ping\"}",
   "{\"type\": \"content_block_delta\", \"index\": 0, \"delta\": {\"type\": \"text_delta\", \"text\": \"Hello\"}}",
   "{\"type\": \"content_block_delta\", \"index\": 0, \"delta\": {\"type\": \"text_delta\", \"text\": \"!\"}}",
   "{\"type\": \"content_block_stop\", \"index\": 0}",
   "{\"type\": \"message_delta\", \"delta\": {\"stop_reason\": \"end_turn\", \"stop_sequence\":null}, \"usage\": {\"output_tokens\": 15}}",
   "{\"type\": \"message_stop\"}"]

def toolStream : List String :=
  [start,
   "{\"type\":\"content_block_start\",\"index\":0,\"content_block\":{\"type\":\"tool_use\",\"id\":\"toolu_01T1x1fJ34qAmk2tNTrN7Up6\",\"name\":\"get_weather\",\"input\":{}}}",
   "{\"type\":\"content_block_delta\",\"index\":0,\"delta\":{\"type\":\"input_json_delta\",\"partial_json\":\"\"}}",
   "{\"type\":\"content_block_delta\",\"index\":0,\"delta\":{\"type\":\"input_json_delta\",\"partial_json\":\"{\\\"location\\\":\"}}",
   "{\"type\":\"content_block_delta\",\"index\":0,\"delta\":{\"type\":\"input_json_delta\",\"partial_json\":\" \\\"San Francisco, CA\\\"}\"}}",
   "{\"type\":\"content_block_stop\",\"index\":0}",
   "{\"type\":\"message_delta\",\"delta\":{\"stop_reason\":\"tool_use\",\"stop_sequence\":null},\"usage\":{\"output_tokens\":89}}",
   "{\"type\":\"message_stop\"}"]

def overloaded : String :=
  "{\"type\": \"error\", \"error\": {\"type\": \"overloaded_error\", \"message\": \"Overloaded\"}}"

def streamTests : List (String × Bool) :=
  let hello : Reply :=
    { id := "msg_1nZdL29xx5MUA1yADyHTEsnR8uuvGzszyY", model := "claude-opus-5-5", content := [.text "Hello!"]
      stop_reason := some "end_turn", usage := { input_tokens := 25, output_tokens := 15 } }
  let sofar : Reply := { hello with content := [.text "Hello"], stop_reason := none, usage := hello.usage }
  let sofar := { sofar with usage := { input_tokens := 25, output_tokens := 1 } }
  [ ("anthropic stream: the documentation's text stream folds into its reply, the counts the last totals",
      (Outcome.ofBody (sseOf textStream)).toOption == some (.stopped hello)),
    ("anthropic stream: a tool's input comes in pieces of JSON and is read whole at its block's stop",
      match Outcome.ofBody (sseOf toolStream) with
      | .ok (.stopped r) => r.content == [.tool_use "toolu_01T1x1fJ34qAmk2tNTrN7Up6" "get_weather"
          (Json.mkObj [("location", "San Francisco, CA")])] && r.stop_reason == some "tool_use"
      | _ => false),
    ("anthropic stream: CRLF ends a line as LF does",
      (Outcome.ofBody ((sseOf textStream).replace "\n" "\r\n")).toOption == some (.stopped hello)),
    ("anthropic stream: cut before message_stop, it is cut, with the reply so far and no stop reason",
      (Outcome.ofBody (sseOf (textStream.take 4))).toOption == some (.cut (some sofar))
        && (Outcome.ofBody "").toOption == some (.cut none)
        && (Outcome.ofBody (String.ofList ((sseOf textStream).toList.dropLast.dropLast.dropLast))).toOption == some (.cut (some { hello with stop_reason := some "end_turn" }))),
    ("anthropic stream: an error event ends it as failed, before the message or within it",
      (Outcome.ofBody (sseOf (textStream.take 3 ++ [overloaded]))).toOption == some (.failed "overloaded_error" "Overloaded")
        && (Outcome.ofBody (sseOf [overloaded])).toOption == some (.failed "overloaded_error" "Overloaded")),
    ("anthropic stream: an event of another type, a delta of another type and a ping with no JSON are passed over",
      (Outcome.ofBody (sseOf (textStream.take 2 ++ ["{\"type\":\"future_event\"}",
          "{\"type\":\"content_block_delta\",\"index\":0,\"delta\":{\"type\":\"future_delta\"}}"]
          ++ textStream.drop 2) ++ "event: ping\ndata: \n\n")).toOption == some (.stopped hello)),
    ("anthropic stream: a citation makes a text block one kept whole, to which later text is added",
      match Outcome.ofBody (sseOf (textStream.take 4 ++
          ["{\"type\":\"content_block_delta\",\"index\":0,\"delta\":{\"type\":\"citations_delta\",\"citation\":{\"type\":\"char_location\",\"cited_text\":\"x\"}}}"]
          ++ textStream.drop 4)) with
      | .ok (.stopped r) => r.content.map Block.text? == [some "Hello!"]
          && (match r.content with
            | [.other raw _] => raw.getObjValD "citations" == Json.arr #[Json.mkObj [("type", "char_location"), ("cited_text", "x")]]
            | _ => false)
      | _ => false),
    ("anthropic stream: a tool's input cut at max_tokens is kept as the string that came, and the reply read",
      match Outcome.ofBody (sseOf (toolStream.take 4 ++ toolStream.drop 5 |>.map fun e =>
          e.replace "\"stop_reason\":\"tool_use\"" "\"stop_reason\":\"max_tokens\"")) with
      | .ok (.stopped r) => r.content == [.tool_use "toolu_01T1x1fJ34qAmk2tNTrN7Up6" "get_weather" (.str "{\"location\":")]
          && r.stop_reason == some "max_tokens"
      | _ => false),
    ("anthropic stream: a message_delta without usage keeps the counts",
      (Outcome.ofBody (sseOf (textStream.take 6 ++
          ["{\"type\": \"message_delta\", \"delta\": {\"stop_reason\": \"end_turn\", \"stop_sequence\": null}}",
           "{\"type\": \"message_stop\"}"]))).toOption
        == some (.stopped { hello with usage := { input_tokens := 25, output_tokens := 1 } })),
    ("anthropic stream: out of order (a delta or a stop after its block's stop, a block not stopped, one started before the last stopped), a delta for no block or one its block does not take, or JSON that does not read, it is malformed",
      [sseOf (textStream.drop 1), sseOf (textStream.take 1 ++ textStream.drop 3), sseOf (start :: textStream),
        sseOf (textStream.take 1 ++ ["{\"type\":\"content_block_start\",\"index\":1,\"content_block\":{\"type\":\"text\",\"text\":\"\"}}"]),
        "event: other\ndata: {not json\n\n",
        sseOf (textStream.take 6 ++ [textStream[3]!] ++ textStream.drop 6),
        sseOf (textStream.take 6 ++ [textStream[5]!] ++ textStream.drop 6),
        sseOf (textStream.take 5 ++ textStream.drop 6),
        sseOf (textStream.take 5 ++ ["{\"type\":\"content_block_start\",\"index\":1,\"content_block\":{\"type\":\"text\",\"text\":\"\"}}"]),
        sseOf (toolStream.take 2 ++ ["{\"type\":\"content_block_delta\",\"index\":0,\"delta\":{\"type\":\"text_delta\",\"text\":\"x\"}}"])].all fun body => (Outcome.ofBody body).toOption.isNone) ]

/-! ## The client -/

def account : Account := { key := ⟨"sk-ant-test"⟩ }

def errorBody (type : String) (code : Option String := none) : String :=
  let details := (code.map fun c => [("details", Json.mkObj [("error_code", Json.str c)])]).getD []
  (Json.mkObj [("type", "error"), ("error", Json.mkObj ([("type", Json.str type), ("message", "m")] ++ details))]).compress

def response (status : Nat) (body : String) (headers : List (String × String) := []) : Http.Response :=
  { status, headers, body := body.toUTF8 }

def clientTests : List (String × Bool) :=
  let c := call account ask
  let sent := (String.fromUTF8? c.request.body).bind fun t => (Json.parse t).toOption
  let cfg : Config := { retries_max := 2, backoff_ms := 100, backoff_max_ms := 1000 }
  [ ("anthropic client: POST /v1/messages on api.anthropic.com over HTTPS, the key, the version, JSON",
      c.host == "api.anthropic.com" && c.port == 443 && c.scheme == .https && c.request.method == .post
        && c.request.target == "/v1/messages"
        && c.request.headers == [("x-api-key", "sk-ant-test"), ("anthropic-version", "2026-10-21"),
          ("content-type", "application/json"), ("accept", "text/event-stream")]),
    ("anthropic client: the body is the request, asking for a stream",
      (sent.bind fun j => (fromJson? j : Except String Request).toOption) == some { ask with stream := some true }),
    ("anthropic client: a request past max_tokens or the bytes' bound is not sent, and one at them is",
      (admitted { maxTokens_max := 1023 } account ask).toOption.isNone
        && (admitted { maxTokens_max := 1024 } account ask).toOption.isSome
        && (admitted { requestBytes_max := c.request.body.size - 1 } account ask).toOption.isNone
        && (admitted { requestBytes_max := c.request.body.size } account ask).toOption.isSome),
    ("anthropic client: a 200 is its stream, whole, failed or cut, and a stream that does not read is unreadable",
      interpret (response 200 (sseOf textStream)) == .streamed (.stopped
          { id := "msg_1nZdL29xx5MUA1yADyHTEsnR8uuvGzszyY", model := "claude-opus-5-5", content := [.text "Hello!"]
            stop_reason := some "end_turn", usage := { input_tokens := 25, output_tokens := 15 } })
        && interpret (response 200 (sseOf [overloaded])) == .streamed (.failed "overloaded_error" "Overloaded")
        && interpret (response 200 "") == .streamed (.cut none)
        && (match interpret (response 200 (sseOf (textStream.drop 1))) with | .unreadable 200 _ => true | _ => false)),
    ("anthropic client: a 429 and a 529 are limited, with retry-after-ms or retry-after in seconds",
      interpret (response 429 (errorBody "rate_limit_error") [("retry-after", "7")]) == .limited 429 (some 7000) true
        && interpret (response 429 (errorBody "rate_limit_error") [("retry-after-ms", "250"), ("retry-after", "7")])
          == .limited 429 (some 250) true
        && interpret (response 529 (errorBody "overloaded_error")) == .limited 529 none true
        && interpret (response 429 "" [("retry-after", "Wed, 21 Oct 2026 07:28:00 GMT")]) == .limited 429 none true),
    ("anthropic client: x-should-retry: false takes the worth of another try from a limit and a failure",
      interpret (response 529 (errorBody "overloaded_error") [("x-should-retry", "false")]) == .limited 529 none false
        && interpret (response 500 (errorBody "api_error") [("x-should-retry", "false")]) == .failing 500 false
        && interpret (response 500 (errorBody "api_error") [("x-should-retry", "true")]) == .failing 500 true),
    ("anthropic client: a 429 of a spent limit is spent",
      interpret (response 429 (errorBody "rate_limit_error" (some "enforced_spend_limit_reached"))) == .spent),
    ("anthropic client: a 400, 401, 403, 404 and 413 are refused with the error's type, and a 4xx not the API's too",
      [(400, "invalid_request_error"), (401, "authentication_error"), (403, "permission_error"),
        (404, "not_found_error"), (413, "request_too_large")].all (fun (st, t) =>
          interpret (response st (errorBody t)) == .refused st t)
        && interpret (response 403 "<html>") == .refused 403 ""),
    ("anthropic client: a 408, a 409, a 500, a 503 and a 599 are failing; a 3xx and a 600 are unreadable",
      [408, 409, 500, 503, 599].all (fun st => interpret (response st (errorBody "api_error")) == .failing st true)
        && [302, 600, 100].all fun st => match interpret (response st "") with | .unreadable s _ => s == st | _ => false),
    ("anthropic client: a limit and a failure are tried again after the backoff, at least the retry-after, and only before the deadline",
      again cfg 0 0 10000 (.limited 429 (some 700) true) == some 700
        && again cfg 0 0 10000 (.limited 429 (some 10) true) == some 50
        && again cfg 1 0 10000 (.failing 500 true) == some 100
        && again cfg 0 0 700 (.limited 429 (some 700) true) == none
        && again cfg 0 0 10000 (.limited 529 none true) == some 50),
    ("anthropic client: no more than retries_max times, and never after a stream, a refusal, a spent limit or x-should-retry: false",
      again cfg 2 0 10000 (.failing 500 true) == none
        && [Answer.streamed (.cut none), .streamed (.failed "overloaded_error" ""), .refused 400 "x", .spent,
            .unreadable 200 "x", .failing 500 false, .limited 529 none false].all (again cfg 0 0 10000 · == none)),
    ("anthropic client: a temperature is not sent on the version 2026-10-21, and is on an older one",
      (admitted {} account { ask with temperature := some 0 }).toOption.isNone
        && (admitted {} { account with version := "2023-06-01" } { ask with temperature := some 0 }).toOption.isSome) ]

/-! ## Against the fake, and the model -/

inductive In where
  | reply (call : Nat) (reply : Rpc.Reply Read)
  deriving DecidableEq, Repr

abbrev sig : Signature where
  Id := Unit
  Msg _ := Unit
  In := In
  Out := Rpc.Call Request

def port : Rpc.Port sig Request Read Empty where
  called c := some c
  replied | .reply call r => some (call, r)

def model := Rpc.outside port server

def quick : Config := { retries_max := 2, backoff_ms := 10, backoff_max_ms := 40 }

structure Run where
  events : List (Event sig) := []
  answers : List (Unsent ⊕ Option Answer) := []

def Run.send (run : Run) (a : Account) (r : Request) (cfg : Config := quick) (deadline_ms : Nat := 3000) :
    Async Run := do
  let sent : Unsent ⊕ Option Answer := match ← Anthropic.send a cfg r deadline_ms with
    | .error why => .inl why
    | .ok answer => .inr answer
  let id := run.answers.length
  let events := match sent with
    | .inl _ => []
    | .inr answer => [.output ⟨id, deadline_ms, r⟩,
        .input (.reply id (match answer with | some a => .answer a.read | none => .unknown))]
  return { events := run.events ++ events, answers := run.answers ++ [sent] }

def hiTo (text : String) (max_tokens : Nat := 64) : Request :=
  { model := "claude-opus-5-5", max_tokens, messages := [{ role := .user, content := [.text text] }]
    metadata := some { user_id := some ⟨"user-7", by decide⟩ } }

def stopped? : Unsent ⊕ Option Answer → Option Reply
  | .inr (some (.streamed (.stopped r))) => some r
  | _ => none

def exchanges : Async (List (String × Bool)) := do
  let fake ← Fake.start (hold_ms := 600)
  let a := fake.account
  let mut run : Run := {}
  run ← run.send a (hiTo "Hi")
  run ← run.send a { hiTo "Weather?" with tools := some [weather] }
  run ← run.send a (hiTo "Hi" 3)
  fake.script [.limited 429 none (some 120), .limited 529 none none]
  let before ← IO.monoMsNow
  run ← run.send a (hiTo "after limits")
  let waited := (← IO.monoMsNow) - before
  fake.script [.failing 500, .failing 503, .failing 500, .failing 500]
  run ← run.send a (hiTo "failing")
  fake.script [.failing 503 false]
  run ← run.send a (hiTo "no retry")
  fake.script [.limited 429 (some 1) none]
  let before1 ← IO.monoMsNow
  run ← run.send a (hiTo "retry-after in seconds")
  let waited1 := (← IO.monoMsNow) - before1
  fake.script [.refused 400 "invalid_request_error", .spent, .cut, .failed]
  run ← run.send a (hiTo "refused")
  run ← run.send a (hiTo "spent")
  run ← run.send a (hiTo "cut")
  run ← run.send a (hiTo "failed")
  run ← run.send { a with key := ⟨"sk-ant-wrong"⟩ } (hiTo "wrong key")
  fake.script [.limited 429 none (some 5000)]
  run ← run.send a (hiTo "a wait past the deadline") (deadline_ms := 1000)
  fake.script [.silent]
  let before ← IO.monoMsNow
  run ← run.send a (hiTo "silent") (deadline_ms := 300)
  let silentFor := (← IO.monoMsNow) - before
  let taken := (← fake.requests).length
  run ← run.send a (hiTo "too long" 200000)
  let untaken := (← fake.requests).length == taken
  let requests ← fake.requests
  let billed ← fake.billed
  fake.stop
  let texts := requests.map fun r => (lastUserText r).getD ""
  let count (t : String) := (texts.filter (· == t)).length
  let answers := run.answers
  let long := run.events ++ [.output ⟨90, 300, hiTo "x" 5⟩, .input (.reply 90 (.answer (.whole 6)))]
  return [
    ("anthropic fake: a reply is streamed and read whole, with the request's metadata and the model's name",
      (stopped? <$> answers[0]?).join.map (fun r => (r.text, r.model, r.stop_reason))
          == some ("Hello from the fake, reply 0.", "claude-opus-5-5", some "end_turn")
        && (requests.head?.bind (·.metadata)) == some { user_id := some ⟨"user-7", by decide⟩ }),
    ("anthropic fake: a tool's use is streamed in pieces and read whole",
      ((stopped? <$> answers[1]?).join.bind fun r => r.content.head?.bind Block.toolUse?)
        == some ("toolu_fake_1", "get_weather", Json.mkObj [("city", "Paris")])),
    ("anthropic fake: a reply is no longer than max_tokens",
      (stopped? <$> answers[2]?).join.map (fun r => (r.usage.output_tokens, r.stop_reason)) == some (3, some "max_tokens")),
    (s!"anthropic fake: after a 429 with a retry-after and a 529 the request is sent again and answered, not before the retry-after ({waited} ms)",
      ((stopped? <$> answers[3]?).join).isSome && count "after limits" == 3 && waited ≥ 120),
    ("anthropic fake: a 5xx is tried again retries_max times, then is the answer",
      answers[4]? == some (.inr (some (.failing 500 true))) && count "failing" == 3),
    ("anthropic fake: a failure marked x-should-retry: false is not tried again",
      answers[5]? == some (.inr (some (.failing 503 false))) && count "no retry" == 1),
    (s!"anthropic fake: a retry-after in seconds is waited ({waited1} ms)",
      ((stopped? <$> answers[6]?).join).isSome && count "retry-after in seconds" == 2 && waited1 ≥ 1000),
    ("anthropic fake: a refusal, a spent limit, a cut stream and a failed stream are answers, not tried again",
      answers[7]? == some (.inr (some (.refused 400 "invalid_request_error"))) && count "refused" == 1
        && answers[8]? == some (.inr (some .spent)) && count "spent" == 1
        && (match (answers[9]? : Option (Unsent ⊕ Option Answer)) with | some (.inr (some (.streamed (.cut (some _))))) => true | _ => false) && count "cut" == 1
        && (match (answers[10]? : Option (Unsent ⊕ Option Answer)) with | some (.inr (some (.streamed (.failed "overloaded_error" _)))) => true | _ => false)
        && count "failed" == 1),
    ("anthropic fake: another key is refused 401, and not tried again",
      answers[11]? == some (.inr (some (.refused 401 "authentication_error"))) && count "wrong key" == 0),
    ("anthropic fake: a retry-after past the attempt's deadline is the answer, at once",
      answers[12]? == some (.inr (some (.limited 429 (some 5000) true))) && count "a wait past the deadline" == 1),
    (s!"anthropic fake: no answer by the deadline is none, at the deadline ({silentFor} ms)",
      answers[13]? == some (.inr none) && silentFor < 600),
    ("anthropic fake: a request past max_tokens' bound is not sent",
      answers[14]? == some (.inl (.maxTokens 200000)) && untaken),
    ("anthropic fake: the fake billed each request it streamed to or did not answer, and no other",
      billed == 8),
    ("anthropic fake: the run is one the model allows", model.allows run.events),
    ("anthropic fake: and the model refuses a reply longer than its request's max_tokens", !model.allows long) ]

/-- One small request to the API, with the key `ANTHROPIC_API_KEY` names. -/
def againstApi : Async (List (String × Bool)) := do
  let some key ← IO.getEnv "ANTHROPIC_API_KEY"
    | return ← Lanes.Testing.skip "anthropic: a request to the API itself" .anthropic
  let run ← ({} : Run).send { key := ⟨key⟩ } (hiTo "Say hello in five words." 1024) {} 120000
  let answer := run.answers.head?
  return [
    ("anthropic api: a request is answered with a whole reply, no longer than max_tokens",
      ((answer.bind stopped?).any fun r => r.usage.output_tokens ≤ 1024)),
    ("anthropic api: the run is one the model allows", model.allows run.events) ]

/-! ## A job that calls the model -/

namespace Summaries

open Lanes.Db Lanes.Db.Jobs

lanes_data structure Summary where
  job : Int64
  number : Int64
  text : String
  deriving DecidableEq, Repr
  table summaries key job, number

def prompts : Jobs.Queue String := { name := "prompts", payload := Payload.text }

lanes_data inductive Action where
  /-- Ask for a summary of `prompt`, once under `key`. -/
  | ask (key prompt : String)
  /-- The reply to run `number` of job `job`: kept if it is the first. -/
  | answered (job number : Int64) (text : String)
  | look
  deriving DecidableEq, Repr

inductive Reply where
  | asked (e : Jobs.Queue.Enqueued)
  | recorded (first : Bool)
  | looked (summaries : List Summary) (jobs : List (Job String))
  deriving DecidableEq

def jobs : Jobs.Config := { batch_max := 1, attempts_max := 3, lease_ms := 4000, backoff_ms := 10 }

def handler : Handler Action Reply where
  ids := 1
  txnAt c
    | .ask key prompt => .asked <$> prompts.enqueue (c.id 0) key prompt 0
    | .answered job number text => .recorded <$> summaries.insert { job, number, text }
    | .look => do
      return .looked (← summaries.scan { table := summaries.table, limit := 100 })
        (← prompts.rows.scan { table := prompts.table, limit := 100 })

def program : Program (Action ⊕ Req) (Reply ⊕ Ans String) :=
  { schema := [summaries.table, prompts.table], handler := beside handler (prompts.handler jobs)
    queries := besideQueries (fun _ => none) (prompts.queries jobs) }

def worker : Worker.Config Called :=
  { jobs, attempt_ms := 1000, claim_ms := 2000, classify }

def render (prompt : String) : Request :=
  { model := "claude-opus-5-5", max_tokens := if prompt == "too long" then 200000 else 256
    system := some "Summarise in one sentence."
    messages := [{ role := .user, content := [.text prompt] }] }

/-- The summaries and the jobs once every job has ended, or after `tries` looks. -/
def settled (calls : Calls program) (tries : Nat) : Async (List Summary × List (Job String)) := do
  let mut last := ([], [])
  for _ in [0:tries] do
    if let .committed (.inl (.looked ss js)) ← calls.call (.inl .look) then
      last := (ss, js)
      if !js.isEmpty && js.all (·.status != .pending) then break
    Std.Async.sleep 50
  return last

def run : Async (List (String × Bool)) := do
  let fake ← Fake.start (hold_ms := 1500)
  let db ← Memory.Database.new
  let .ok calls ← Db.Store.start db program | return [("anthropic job: the program starts", false)]
  fake.scriptFor "refused" [.refused 400 "invalid_request_error"]
  fake.scriptFor "limited" [.limited 529 none (some 20)]
  fake.scriptFor "silent" [.silent]
  let mut asked := []
  for (key, prompt) in [("a", "first"), ("b", "refused"), ("c", "limited"), ("d", "silent"),
      ("e", "twice"), ("f", "too long"), ("a", "first")] do
    asked := asked ++ [← calls.call (.inl (.ask key prompt))]
  let lost ← IO.mkRef false
  let written ← IO.mkRef ([] : List String)
  let record (run : Jobs.Run) (prompt : String) (r : Anthropic.Reply) : Async Bool := do
    if prompt == "twice" then written.modify (· ++ [r.text])
    match ← calls.call (.inl (.answered run.job run.number r.text)) with
    | .committed (.inl (.recorded _)) =>
      if prompt == "twice" then lost.modifyGet fun l => (l, true)
      else return true
    | _ => return false
  let w ← Db.Worker.start worker prompts calls rfl
    (perform render record fake.account { retries_max := 2, backoff_ms := 10, backoff_max_ms := 40 } 300)
    (poll_ms := 20)
  let (ss, js) ← settled calls 200
  w.stop
  let requests ← fake.requests
  let billed ← fake.billed
  let twice ← written.get
  fake.stop
  let jobOf (key : String) := js.find? (·.key == key)
  let summaryOf (key : String) := (jobOf key).bind fun j => ss.find? (·.job == j.id)
  let sentFor (prompt : String) := (requests.filter fun r => lastUserText r == some prompt).length
  return [
    ("anthropic job: a prompt asked twice under one key is one job",
      asked.getLast? == some (.committed (.inl (.asked (.already ((jobOf "a").map (·.id) |>.getD 0)))))
        && js.length == 6),
    ("anthropic job: a whole reply is written back under its job, and the job is done",
      ((summaryOf "a").any (·.text.startsWith "Hello from the fake")) && ((jobOf "a").map (·.status)) == some .done),
    ("anthropic job: a refused request fails its job for good, with the status in its note, and writes nothing",
      ((jobOf "b").map fun j => (j.status, j.note)) == some (.failed, "400 invalid_request_error")
        && (summaryOf "b").isNone && sentFor "refused" == 1),
    ("anthropic job: a 529 is tried again within the attempt, and the reply written back",
      (summaryOf "c").isSome && ((jobOf "c").map fun j => (j.status, j.attempts)) == some (.done, 1)
        && sentFor "limited" == 2),
    ("anthropic job: no answer by the attempt's deadline is tried again by the job, as a second call",
      (summaryOf "d").isSome && ((jobOf "d").map fun j => (j.status, j.attempts)) == some (.done, 2)
        && sentFor "silent" == 2),
    ("anthropic job: a reply written back and its answer lost is tried again, and the second reply dropped: one row, the first",
      twice.length == 2 && twice[0]? != twice[1]? && (summaryOf "e").map (·.text) == twice[0]?
        && ((jobOf "e").map fun j => (j.status, j.attempts)) == some (.done, 2)
        && (ss.filter fun x => some x.job == (jobOf "e").map (·.id)).length == 1),
    ("anthropic job: a request past its bound is not sent, and fails its job for good",
      ((jobOf "f").any fun j => j.status == .failed && j.note.startsWith "not sent") && sentFor "too long" == 0),
    ("anthropic job: the fake billed each call it streamed or did not answer: six", billed == 6),
    ("anthropic job: each summary is one row, under its job's run", ss.length == 4) ]

end Summaries

def jobTests : List (String × Bool) :=
  [ ("anthropic job: what came of send is a request not sent, an answer, or nothing",
      called (.error .temperature) == some (.unsent .temperature)
        && called (.ok (some .spent)) == some (.answered .spent) && called (.ok none) == none),
    ("anthropic job: a reply written back is answered as it came, one not written back is unrecorded",
      afterRecord (.answered .spent) true == .answered .spent && afterRecord (.answered .spent) false == .unrecorded
        && classify .unrecorded == .retry "the reply was not written back") ]

def live : Async (List (String × Bool)) := do
  return (← exchanges) ++ (← Summaries.run) ++ (← againstApi)

def tests : List (String × Bool) := jsonTests ++ streamTests ++ clientTests ++ jobTests

end Tests.Anthropic
