/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Services.Anthropic
import Tests.Oracle.Basic

/-!
The Messages API's reply, read by ours and by Anthropic's Python SDK (`oracles/anthropic`).

- `reply`: the body of a reply, read as a `Reply` and by the SDK's `Message` in strict mode.
  The answer is the id, the model, the stop reason and sequence, the counts of tokens and each
  block as its type and fields. Bodies are generated well formed, with the fields the service
  adds, then some edited: a field taken out, or given a value of another type.
- `request`: the body of a generated `Request`, validated by the SDK's
  `MessageCreateParamsNonStreaming` in strict mode. Ours answers that it is taken.
- `stream`: the body of a streamed reply, folded by `Outcome.ofBody` and by the SDK's
  `messages.stream`. The answer is how it ended (`stop`, `error` or `cut`) and the reply so far.
  Streams are generated from a reply's blocks, text cut into deltas and inputs into pieces of
  JSON, with pings and events of another type among them, then some cut short, some ended by an
  `error` event, some written with CRLF.
-/

namespace Tests.Oracle.Anthropic

open Lanes Lanes.Anthropic Tests.Oracle

/-! ## Ours -/

def opt {α : Type} (f : α → Json) : Option α → Json
  | some a => f a
  | none => .null

def citationCount (j : Json) : Nat :=
  match j with
  | .arr cs => cs.size
  | _ => 0

def blockSummary : Block → Json
  | .text t => .arr #[.str "text", .str t, (0 : Nat)]
  | .tool_use id name input => .arr #[.str "tool_use", .str id, .str name, input]
  | .tool_result .. => .arr #[.str "tool_result"]
  | .thinking t s => .arr #[.str "thinking", .str t, .str s]
  | .redacted_thinking d => .arr #[.str "redacted_thinking", .str d]
  | .other raw _ =>
    let f (k : String) := raw.getObjValD k
    match f "type" with
    | "text" => .arr #["text", f "text", (citationCount (f "citations") : Json)]
    | "server_tool_use" => .arr #["server_tool_use", f "id", f "name", f "input"]
    | "tool_use" => .arr #["tool_use", f "id", f "name", f "input"]
    | "thinking" => .arr #["thinking", f "thinking", f "signature"]
    | "redacted_thinking" => .arr #["redacted_thinking", f "data"]
    | t => .arr #[t]

def summary (r : Reply) : Json :=
  Json.mkObj [("id", r.id), ("model", r.model), ("stop_reason", opt .str r.stop_reason),
    ("stop_sequence", opt .str r.stop_sequence), ("input_tokens", r.usage.input_tokens),
    ("output_tokens", r.usage.output_tokens),
    ("cache_creation_input_tokens", opt (fun n => (n : Json)) r.usage.cache_creation_input_tokens),
    ("cache_read_input_tokens", opt (fun n => (n : Json)) r.usage.cache_read_input_tokens),
    ("blocks", .arr (r.content.map blockSummary).toArray)]

def parsed (c : Case) : Option Json := (String.fromUTF8? c.input).bind fun s => (Json.parse s).toOption

def replyAnswer (c : Case) : Answer :=
  (parsed c).bind fun j => ((fromJson? j : Except String Reply).toOption).map summary

def outcomeJson : Outcome → Json
  | .stopped r => Json.mkObj [("end", "stop"), ("reply", summary r)]
  | .failed type _ => Json.mkObj [("end", "error"), ("type", .str type)]
  | .cut sofar => Json.mkObj [("end", "cut"), ("reply", opt summary sofar)]

def streamAnswer (c : Case) : Answer :=
  (String.fromUTF8? c.input).bind fun body => (Outcome.ofBody body).toOption.map outcomeJson

def answer (c : Case) : Answer :=
  if c.op == "request" then some (.bool true)
  else if c.op == "stream" then streamAnswer c
  else replyAnswer c

/-! ## Bodies -/

def texts : List String := ["", "Hello!", "é \"q\" \\ /", "line\nbreak", "\u0000", "😀"]

def inputs : List Json :=
  [Json.mkObj [], Json.mkObj [("city", "Paris")], Json.mkObj [("n", 3), ("xs", Json.arr #[1, "a", .null])],
    Json.mkObj [("nested", Json.mkObj [("b", true)])]]

def citation : Json :=
  Json.mkObj [("type", "char_location"), ("cited_text", "x"), ("document_index", 0),
    ("document_title", .null), ("start_char_index", 0), ("end_char_index", 1)]

/-- A block of a type the SDK names, some with a field more than ours reads. -/
def genBlock : Gen Json := do
  match ← Gen.below 6 with
  | 0 =>
    let extra ← Gen.pick [[], [("citations", Json.null)], [("citations", Json.arr #[])],
      [("citations", Json.arr #[citation])], [("future_field", (1 : Nat))]]
    return Json.mkObj ([("type", Json.str "text"), ("text", Json.str (← Gen.pick texts))] ++ extra)
  | 1 =>
    let extra ← Gen.pick [[], [("caller", Json.mkObj [("type", "direct")])]]
    return Json.mkObj ([("type", Json.str "tool_use"), ("id", Json.str (← Gen.pick ["toolu_01", "t"])),
      ("name", Json.str (← Gen.pick ["get_weather", "x_y-z"])), ("input", ← Gen.pick inputs)] ++ extra)
  | 2 => return Json.mkObj [("type", "thinking"), ("thinking", .str (← Gen.pick texts)),
      ("signature", .str (← Gen.pick ["EqQB", ""]))]
  | 3 => return Json.mkObj [("type", "redacted_thinking"), ("data", .str (← Gen.pick ["EmwK", ""]))]
  | 4 => return Json.mkObj [("type", "server_tool_use"), ("id", "srvtoolu_01"), ("name", "web_search"),
      ("input", Json.mkObj [("query", "paris")])]
  | _ => return Json.mkObj [("type", "text"), ("text", .str (← Gen.pick texts))]

def futureBlock : Json := Json.mkObj [("type", "future_block"), ("anything", Json.arr #[1])]

def stopReasons : List Json :=
  [.null, "end_turn", "max_tokens", "stop_sequence", "tool_use", "pause_turn", "refusal",
    "model_context_window_exceeded"]

def genUsage : Gen Json := do
  let count : Gen Json := do return ((← Gen.pick [0, 1, 25, 472, 1000000, 2 ^ 40]) : Nat)
  let cache ← Gen.pick [[], [("cache_creation_input_tokens", Json.null)],
    [("cache_creation_input_tokens", (← count)), ("cache_read_input_tokens", (← count))]]
  let extra ← Gen.pick [[], [("service_tier", Json.str "standard")],
    [("server_tool_use", Json.mkObj [("web_search_requests", 1), ("web_fetch_requests", 0)])]]
  return Json.mkObj ([("input_tokens", ← count), ("output_tokens", ← count)] ++ cache ++ extra)

def genReply : Gen Json := do
  let blocks ← Gen.list (← Gen.below 5) genBlock
  return Json.mkObj [("id", .str (← Gen.pick ["msg_01XFDUDYJgAACzvnptvVoYEL", "", "msg é"])),
    ("type", "message"), ("role", "assistant"),
    ("model", .str (← Gen.pick ["claude-opus-5-5", "claude-haiku-5-5", "any-model"])),
    ("content", .arr blocks.toArray), ("stop_reason", ← Gen.pick stopReasons),
    ("stop_sequence", ← Gen.pick [.null, .str "\n\nHuman:"]), ("usage", ← genUsage)]

/-- `"decimal"` stands for a count written as `25.0` or `1e2`, put in the text after. -/
def wrongs : List Json := [.null, "5", 5, .num (-1 : Int), "decimal", Json.arr #[], Json.mkObj [], true]

def keys : List String :=
  ["id", "type", "role", "model", "content", "stop_reason", "stop_sequence", "usage"]

def setField (j : Json) (key : String) (v : Option Json) : Json :=
  match j with
  | .obj fields => Json.mkObj ((fields.toList.filter (·.1 != key)) ++ (v.map (key, ·)).toList)
  | j => j

/-- A reply edited once: a field taken out, given a wrong value, or a count of tokens made wrong. -/
def edit (j : Json) : Gen Json := do
  match ← Gen.below 3 with
  | 0 => return setField j (← Gen.pick keys) none
  | 1 => return setField j (← Gen.pick keys) (some (← Gen.pick wrongs))
  | _ => return setField j "usage" (some (setField (j.getObjValD "usage") "input_tokens" (some (← Gen.pick wrongs))))

/-- What ours reads and the SDK's release does not: a block or a stop reason of a newer type,
and a `type` or `role` ours does not read. -/
def newer (j : Json) : Gen Json := do
  match ← Gen.below 4 with
  | 0 => match j.getObjValD "content" with
    | .arr blocks => return setField j "content" (some (.arr (blocks.push futureBlock)))
    | _ => return j
  | 1 => return setField j "stop_reason" (some "future_reason")
  | 2 => return setField j "type" (some (← Gen.pick [Json.null, "other"]))
  | _ => return setField j "role" (some (← Gen.pick [Json.null, "user"]))

def genRequestBlock (role : Role) : Gen Block := do
  match role with
  | .user => match ← Gen.below 2 with
    | 0 => return .text (← Gen.pick (texts.filter (· ≠ "")))
    | _ => return .tool_result "toolu_01" (← Gen.pick texts) (← Gen.pick [false, true])
  | .assistant => match ← Gen.below 4 with
    | 0 => return .text (← Gen.pick (texts.filter (· ≠ "")))
    | 1 => return .tool_use "toolu_01" "get_weather" (← Gen.pick inputs)
    | 2 => return .thinking (← Gen.pick texts) "EqQB"
    | _ => return .redacted_thinking "EmwK"

def genRequest : Gen Request := do
  let turns ← Gen.below 4
  let messages ← (List.range (turns + 1)).mapM fun i => do
    let role := if i % 2 = 0 then Role.user else .assistant
    return { role, content := ← Gen.list ((← Gen.below 3) + 1) (genRequestBlock role) : Message }
  let tool : Tool := { name := "get_weather", description := ← Gen.pick [none, some "The weather"]
                       input_schema := Json.mkObj [("type", "object")] }
  return { model := ← Gen.pick ["claude-opus-5-5", "claude-haiku-5-5"], max_tokens := ← Gen.pick [1, 1024, 128000]
           messages, system := ← Gen.pick [none, some "Be brief."]
           temperature := ← Gen.pick [none, some 0, some (JsonNumber.fromNat 1), some (0.5 : JsonNumber)]
           stop_sequences := ← Gen.pick [none, some [], some ["\n\nHuman:", "END"]]
           tools := ← Gen.pick [none, some [tool]]
           metadata := ← Gen.pick [none, some {}, some { user_id := some ⟨"user-7", by decide⟩ }] }

def replyCase : Gen Case := do
  let j ← genReply
  let j ← match ← Gen.below 10 with
    | 0 | 1 | 2 => edit j
    | 3 | 4 => newer j
    | _ => pure j
  let decimal ← Gen.pick ["25.0", "1e2"]
  return ⟨"reply", (j.compress.replace "\"decimal\"" decimal).toUTF8⟩

/-! ## Streams -/

/-- `s` in pieces of at most `most` characters, the cuts chosen at random. -/
def pieces (most : Nat) : List Char → Gen (List String)
  | [] => return []
  | c :: rest => do
    let n ← Gen.below (min most (rest.length + 1) + 1)
    let n := max n 1
    let chars := c :: rest
    return String.ofList (chars.take n) :: (← pieces most (chars.drop n))
termination_by l => l.length
decreasing_by all_goals simp_wf; omega

def ev (type : String) (fields : List (String × Json)) : Json := Json.mkObj (("type", .str type) :: fields)

def delta (i : Nat) (d : Json) : Json := ev "content_block_delta" [("index", (i : Json)), ("delta", d)]

/-- The events of one block at `i`: its start, its deltas and its stop. -/
def genBlockEvents (i : Nat) : Gen (List Json) := do
  let start (b : Json) := ev "content_block_start" [("index", (i : Json)), ("content_block", b)]
  let stop := ev "content_block_stop" [("index", (i : Json))]
  let textDeltas (kind field : String) (t : String) : Gen (List Json) := do
    return (← pieces 4 t.toList).map fun p => delta i (Json.mkObj [("type", .str kind), (field, .str p)])
  let inputDeltas (input : Json) : Gen (List Json) := do
    if ← Gen.chance 15 then return []
    let ps ← pieces 6 input.compress.toList
    let ps := if ← Gen.chance 20 then "" :: ps else ps
    let ps := if ps.length > 1 && (← Gen.chance 10) then ps.dropLast else ps
    return ps.map fun p => delta i (Json.mkObj [("type", "input_json_delta"), ("partial_json", .str p)])
  match (← Gen.below 19) / 3 with
  | 0 | 1 =>
    let ds ← textDeltas "text_delta" "text" (← Gen.pick texts)
    let cite := if ← Gen.chance 10 then [delta i (Json.mkObj [("type", "citations_delta"),
      ("citation", Json.mkObj [("type", "char_location"), ("cited_text", "x")])])] else []
    return [start (Json.mkObj [("type", "text"), ("text", "")])] ++ ds ++ cite ++ [stop]
  | 2 =>
    let ds ← textDeltas "thinking_delta" "thinking" (← Gen.pick texts)
    let sig := delta i (Json.mkObj [("type", "signature_delta"), ("signature", .str (← Gen.pick ["EqQB", "Sig2"]))])
    return [start (Json.mkObj [("type", "thinking"), ("thinking", ""), ("signature", "")])] ++ ds ++ [sig, stop]
  | 3 =>
    let ds ← inputDeltas (← Gen.pick inputs)
    let caller ← Gen.pick [[], [("caller", Json.mkObj [("type", "direct")])]]
    return [start (Json.mkObj ([("type", Json.str "tool_use"), ("id", Json.str "toolu_01"),
      ("name", Json.str "get_weather"), ("input", Json.mkObj [])] ++ caller))] ++ ds ++ [stop]
  | 4 =>
    let ds ← inputDeltas (Json.mkObj [("query", "paris")])
    return [start (Json.mkObj [("type", "server_tool_use"), ("id", "srvtoolu_01"), ("name", "web_search"),
      ("input", Json.mkObj [])])] ++ ds ++ [stop]
  | 5 => return [start (Json.mkObj [("type", "redacted_thinking"), ("data", "EmwK")]), stop]
  | _ =>
    let wrong := delta i (Json.mkObj [("type", "text_delta"), ("text", "x")])
    return [start (Json.mkObj [("type", "thinking"), ("thinking", ""), ("signature", "")]), wrong, stop]

def withPings (events : List Json) : Gen (List Json) :=
  events.flatMapM fun e => do
    match ← Gen.below 12 with
    | 0 => return [ev "ping" [], e]
    | 1 => return [ev "future_event" [("x", 1)], e]
    | _ => return [e]

def genStream : Gen (List Json) := do
  let count ← Gen.below 4
  let blocks ← (List.range count).mapM genBlockEvents
  let usage := Json.mkObj [("input_tokens", ((← Gen.pick [0, 25, 472]) : Nat)), ("output_tokens", (1 : Nat))]
  let message := Json.mkObj [("id", "msg_01"), ("type", "message"), ("role", "assistant"),
    ("model", .str (← Gen.pick ["claude-opus-5-5", "any-model"])), ("content", Json.arr #[]),
    ("stop_reason", .null), ("stop_sequence", .null), ("usage", usage)]
  let finalUsage ← Gen.pick [Json.mkObj [("output_tokens", (15 : Nat))],
    Json.mkObj [("output_tokens", (89 : Nat)), ("input_tokens", (10682 : Nat)),
      ("cache_creation_input_tokens", (0 : Nat)), ("cache_read_input_tokens", (7 : Nat))],
    Json.mkObj [("output_tokens", (3 : Nat)), ("cache_read_input_tokens", .null)]]
  let usage := if ← Gen.chance 5 then [] else [("usage", finalUsage)]
  let md := ev "message_delta" ([("delta", Json.mkObj [("stop_reason", ← Gen.pick stopReasons),
    ("stop_sequence", ← Gen.pick [.null, .str "\n\nHuman:"])])] ++ usage)
  withPings ([ev "message_start" [("message", message)]] ++ blocks.flatten ++ [md, ev "message_stop" []])

def sse (crlf : Bool) (events : List Json) : String :=
  let nl := if crlf then "\r\n" else "\n"
  String.join (events.map fun e =>
    "event: " ++ ((e.getObjValD "type").getStr?.toOption.getD "") ++ nl ++ "data: " ++ e.compress ++ nl ++ nl)

def streamCase : Gen Case := do
  let events ← genStream
  let failure := ev "error" [("error", Json.mkObj [("type", "overloaded_error"), ("message", "Overloaded")])]
  let at_ ← Gen.below events.length
  let events := match ← Gen.below 10 with
    | 0 | 1 => events.take at_
    | 2 => events.take at_ ++ [failure]
    | _ => events
  let text := sse (← Gen.chance 10) events
  let text ← if ← Gen.chance 5 then pure (String.ofList (text.toList.take (← Gen.below text.length)))
    else pure text
  return ⟨"stream", text.toUTF8⟩

def case : Gen Case := do
  match ← Gen.below 5 with
  | 0 => return ⟨"request", (toJson (← genRequest)).compress.toUTF8⟩
  | 1 | 2 => streamCase
  | _ => replyCase

def edges : List Case :=
  [ "{\"id\":\"msg_1\",\"type\":\"message\",\"role\":\"assistant\",\"model\":\"claude-opus-5-5\",\"content\":[{\"type\":\"text\",\"text\":\"Hi\"}],\"stop_reason\":\"end_turn\",\"stop_sequence\":null,\"usage\":{\"input_tokens\":25,\"output_tokens\":1}}",
    "{\"id\":\"msg_1\",\"type\":\"message\",\"role\":\"assistant\",\"model\":\"m\",\"content\":[],\"stop_reason\":null,\"stop_sequence\":null,\"usage\":{\"input_tokens\":0,\"output_tokens\":0}}",
    "{\"id\":\"msg_1\",\"type\":\"message\",\"role\":\"assistant\",\"model\":\"m\",\"content\":[{\"type\":\"tool_use\",\"id\":\"t\",\"name\":\"n\",\"input\":{}}],\"stop_reason\":\"tool_use\",\"stop_sequence\":null,\"usage\":{\"input_tokens\":1,\"output_tokens\":2,\"cache_creation_input_tokens\":null}}",
    "{}", "[]", "null" ].map (text · "reply")
  ++ [ "", "event: ping\ndata: {\"type\": \"ping\"}\n\n",
       "event: message_start\ndata: {\"type\": \"message_start\", \"message\": {\"id\": \"msg_1\", \"type\": \"message\", \"role\": \"assistant\", \"content\": [], \"model\": \"m\", \"stop_reason\": null, \"stop_sequence\": null, \"usage\": {\"input_tokens\": 1, \"output_tokens\": 1}}}\n\n"
         ++ "event: content_block_delta\ndata: {\"type\": \"content_block_delta\", \"index\": 3, \"delta\": {\"type\": \"text_delta\", \"text\": \"x\"}}\n\n",
       "event: error\ndata: {\"type\": \"error\", \"error\": {\"type\": \"overloaded_error\", \"message\": \"Overloaded\"}}\n\n",
       "event: message_start\ndata: {\"type\": \"message_start\", \"message\": {\"id\": \"msg_1\", \"type\": \"message\", \"role\": \"assistant\", \"content\": [], \"model\": \"claude-opus-5-5\", \"stop_reason\": null, \"stop_sequence\": null, \"usage\": {\"input_tokens\": 25, \"output_tokens\": 1}}}\n\n"
         ++ "event: content_block_start\ndata: {\"type\": \"content_block_start\", \"index\": 0, \"content_block\": {\"type\": \"text\", \"text\": \"\"}}\n\n"
         ++ "event: ping\ndata: {\"type\": \"ping\"}\n\n"
         ++ "event: content_block_delta\ndata: {\"type\": \"content_block_delta\", \"index\": 0, \"delta\": {\"type\": \"text_delta\", \"text\": \"Hello\"}}\n\n"
         ++ "event: content_block_delta\ndata: {\"type\": \"content_block_delta\", \"index\": 0, \"delta\": {\"type\": \"text_delta\", \"text\": \"!\"}}\n\n"
         ++ "event: content_block_stop\ndata: {\"type\": \"content_block_stop\", \"index\": 0}\n\n"
         ++ "event: message_delta\ndata: {\"type\": \"message_delta\", \"delta\": {\"stop_reason\": \"end_turn\", \"stop_sequence\":null}, \"usage\": {\"output_tokens\": 15}}\n\n"
         ++ "event: message_stop\ndata: {\"type\": \"message_stop\"}\n\n" ].map (text · "stream")

/-! ## Where the SDK is stricter, or looser -/

def blockTypes (j : Json) : List String :=
  match j.getObjValD "content" with
  | .arr blocks => blocks.toList.filterMap fun b => (b.getObjValD "type").getStr?.toOption
  | _ => []

/-- The stop reasons the SDK's `StopReason` names. -/
def sdkStopReasons : List String :=
  ["end_turn", "max_tokens", "stop_sequence", "tool_use", "pause_turn", "refusal",
    "model_context_window_exceeded"]

/-- What the SDK's types refuse and ours reads: a block or a stop reason of a type it does not
name, a `type` other than `message` or a `role` other than `assistant`, which ours does not read. -/
def stricter (j : Json) : Bool :=
  (blockTypes j).contains "future_block"
    || (match j.getObjValD "stop_reason" with
        | .str r => !sdkStopReasons.contains r
        | _ => false)
    || j.getObjValD "type" != "message" || j.getObjValD "role" != "assistant"

/-- What the SDK reads and ours refuses: a negative count of tokens. -/
def negative (j : Json) : Bool := (j.getObjValD "usage").getObjValD "input_tokens" == .num (-1 : Int)

/-- The fold where a stream ran out, if it ran out after `message_start`. -/
def lastFold (f : Fold) : List StreamEvent → Option Fold
  | [] => some f
  | e :: rest => match f.step e with
    | .ok (.inl f) => lastFold f rest
    | _ => none

/-- Whether a stream ran out inside a block whose input had begun to come. -/
def openInput (c : Case) : Bool :=
  ((String.fromUTF8? c.input).bind fun body => (events body).toOption).any fun evs =>
    match evs.dropWhile (fun | .message_start _ => false | _ => true) with
    | .message_start r :: rest =>
      (lastFold { reply := r } rest).any fun f =>
        f.blocks.any fun | .input _ json => !json.isEmpty | _ => false
    | _ => false

/-- What ours reads and the SDK in strict mode refuses: a count written `25.0` or `1e2`. -/
def decimal (c : Case) : Bool :=
  (String.fromUTF8? c.input).any fun t =>
    ["\"input_tokens\":25.0", "\"input_tokens\":1e2"].any fun d => (t.splitOn d).length > 1


def streamEvents (c : Case) : List StreamEvent :=
  ((String.fromUTF8? c.input).bind fun body => (events body).toOption).getD []

/-- Whether ours read a tool's input that does not read as JSON, which it keeps as a string. -/
def stringInput (c : Case) : Bool :=
  match streamAnswer c with
  | some j => ((j.getObjValD "reply").getObjValD "blocks").getArr?.toOption.any fun bs =>
      bs.any fun b => match b with
        | .arr #[.str "tool_use", _, _, .str _] => true
        | .arr #[.str "server_tool_use", _, _, .str _] => true
        | _ => false
  | none => false

/-- Whether a stream has a text delta to a thinking block, as the generator writes one. -/
def wrongDelta (c : Case) : Bool :=
  (String.fromUTF8? c.input).any fun t => (t.splitOn "\"text\":\"x\",\"type\":\"text_delta\"").length > 1

def noUsage (c : Case) : Bool :=
  (streamEvents c).any fun | .message_delta _ _ none => true | _ => false

def package : Package where
  name := "anthropic"
  reference := .python "anthropic"
  edges := edges
  case := case
  answer := answer
  shrinks := false
  recorded := 400
  known c reference :=
    if c.op == "stream" then
      if openInput c then
        some "a stream cut inside a tool's input: the SDK parses the JSON so far, and ours keeps the input the block started with"
      else if stringInput c then
        some "a tool's input that does not read as JSON, as at max_tokens: the SDK parses what it can, and ours keeps the string"
      else if wrongDelta c && (answer c).isNone && reference.isSome then
        some "a delta its block does not take: the SDK passes over it, and ours finds the stream malformed"
      else if noUsage c && reference.isNone && (answer c).isSome then
        some "a message_delta without usage, as the API's documentation shows one: the SDK fails on it, and ours keeps the counts"
      else none
    else
    (parsed c).bind fun j =>
      if reference.isNone && (answer c).isSome && stricter j then
        some "the SDK's types name the blocks, stop reasons, type and role it knows; ours keeps a block of another type and reads any stop reason, and does not read type or role"
      else if reference.isNone && (answer c).isSome && decimal c then
        some "the SDK in strict mode reads a count of tokens only as an integer literal; ours reads 25.0 and 1e2 by their value"
      else if reference.isSome && (answer c).isNone && negative j then
        some "the SDK reads a count of tokens as any integer; ours as a natural number"
      else none

end Tests.Oracle.Anthropic
