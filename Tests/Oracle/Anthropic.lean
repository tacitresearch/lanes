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
-/

namespace Tests.Oracle.Anthropic

open Lanes Lanes.Anthropic Tests.Oracle

/-! ## Ours -/

def opt {α : Type} (f : α → Json) : Option α → Json
  | some a => f a
  | none => .null

def blockSummary : Block → Json
  | .text t => .arr #[.str "text", .str t]
  | .tool_use id name input => .arr #[.str "tool_use", .str id, .str name, input]
  | .tool_result .. => .arr #[.str "tool_result"]
  | .thinking t s => .arr #[.str "thinking", .str t, .str s]
  | .redacted_thinking d => .arr #[.str "redacted_thinking", .str d]
  | .other raw _ =>
    let f (k : String) := raw.getObjValD k
    match f "type" with
    | "text" => .arr #["text", f "text"]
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

def answer (c : Case) : Answer :=
  if c.op == "request" then some (.bool true)
  else (parsed c).bind fun j => ((fromJson? j : Except String Reply).toOption).map summary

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

def case : Gen Case := do
  if ← Gen.chance 25 then return ⟨"request", (toJson (← genRequest)).compress.toUTF8⟩
  let j ← genReply
  let j ← match ← Gen.below 10 with
    | 0 | 1 | 2 => edit j
    | 3 | 4 => newer j
    | _ => pure j
  let decimal ← Gen.pick ["25.0", "1e2"]
  return ⟨"reply", (j.compress.replace "\"decimal\"" decimal).toUTF8⟩

def edges : List Case :=
  [ "{\"id\":\"msg_1\",\"type\":\"message\",\"role\":\"assistant\",\"model\":\"claude-opus-5-5\",\"content\":[{\"type\":\"text\",\"text\":\"Hi\"}],\"stop_reason\":\"end_turn\",\"stop_sequence\":null,\"usage\":{\"input_tokens\":25,\"output_tokens\":1}}",
    "{\"id\":\"msg_1\",\"type\":\"message\",\"role\":\"assistant\",\"model\":\"m\",\"content\":[],\"stop_reason\":null,\"stop_sequence\":null,\"usage\":{\"input_tokens\":0,\"output_tokens\":0}}",
    "{\"id\":\"msg_1\",\"type\":\"message\",\"role\":\"assistant\",\"model\":\"m\",\"content\":[{\"type\":\"tool_use\",\"id\":\"t\",\"name\":\"n\",\"input\":{}}],\"stop_reason\":\"tool_use\",\"stop_sequence\":null,\"usage\":{\"input_tokens\":1,\"output_tokens\":2,\"cache_creation_input_tokens\":null}}",
    "{}", "[]", "null" ].map (text · "reply")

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

/-- What ours reads and the SDK in strict mode refuses: a count written `25.0` or `1e2`. -/
def decimal (c : Case) : Bool :=
  (String.fromUTF8? c.input).any fun t =>
    ["\"input_tokens\":25.0", "\"input_tokens\":1e2"].any fun d => (t.splitOn d).length > 1


def package : Package where
  name := "anthropic"
  reference := .python "anthropic"
  edges := edges
  case := case
  answer := answer
  shrinks := false
  recorded := 400
  known c reference :=
    (parsed c).bind fun j =>
      if reference.isNone && (answer c).isSome && stricter j then
        some "the SDK's types name the blocks, stop reasons, type and role it knows; ours keeps a block of another type and reads any stop reason, and does not read type or role"
      else if reference.isNone && (answer c).isSome && decimal c then
        some "the SDK in strict mode reads a count of tokens only as an integer literal; ours reads 25.0 and 1e2 by their value"
      else if reference.isSome && (answer c).isNone && negative j then
        some "the SDK reads a count of tokens as any integer; ours as a natural number"
      else none

end Tests.Oracle.Anthropic
