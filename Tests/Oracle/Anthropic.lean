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
  | .other raw _ => .arr #[raw.getObjValD "type"]

def summary (r : Reply) : Json :=
  Json.mkObj [("id", r.id), ("model", r.model), ("stop_reason", opt .str r.stop_reason),
    ("stop_sequence", opt .str r.stop_sequence), ("input_tokens", r.usage.input_tokens),
    ("output_tokens", r.usage.output_tokens),
    ("cache_creation_input_tokens", opt (fun n => (n : Json)) r.usage.cache_creation_input_tokens),
    ("cache_read_input_tokens", opt (fun n => (n : Json)) r.usage.cache_read_input_tokens),
    ("blocks", .arr (r.content.map blockSummary).toArray)]

def parsed (c : Case) : Option Json := (String.fromUTF8? c.input).bind fun s => (Json.parse s).toOption

def answer (c : Case) : Answer :=
  (parsed c).bind fun j => ((fromJson? j : Except String Reply).toOption).map summary

/-! ## Bodies -/

def texts : List String := ["", "Hello!", "é \"q\" \\ /", "line\nbreak", "\u0000", "😀"]

def inputs : List Json :=
  [Json.mkObj [], Json.mkObj [("city", "Paris")], Json.mkObj [("n", 3), ("xs", Json.arr #[1, "a", .null])],
    Json.mkObj [("nested", Json.mkObj [("b", true)])]]

def genBlock : Gen Json := do
  match ← Gen.below 7 with
  | 0 =>
    let extra ← Gen.pick [[], [("citations", Json.null)], [("citations", Json.arr #[])]]
    return Json.mkObj ([("type", Json.str "text"), ("text", Json.str (← Gen.pick texts))] ++ extra)
  | 1 => return Json.mkObj [("type", "tool_use"), ("id", .str (← Gen.pick ["toolu_01", "t"])),
      ("name", .str (← Gen.pick ["get_weather", "x_y-z"])), ("input", ← Gen.pick inputs)]
  | 2 => return Json.mkObj [("type", "thinking"), ("thinking", .str (← Gen.pick texts)),
      ("signature", .str (← Gen.pick ["EqQB", ""]))]
  | 3 => return Json.mkObj [("type", "redacted_thinking"), ("data", .str (← Gen.pick ["EmwK", ""]))]
  | 4 => return Json.mkObj [("type", "server_tool_use"), ("id", "srvtoolu_01"), ("name", "web_search"),
      ("input", Json.mkObj [("query", "paris")])]
  | 5 => return Json.mkObj [("type", "future_block"), ("anything", Json.arr #[1])]
  | _ => return Json.mkObj [("type", "text"), ("text", .str (← Gen.pick texts))]

def stopReasons : List Json :=
  [.null, "end_turn", "max_tokens", "stop_sequence", "tool_use", "pause_turn", "refusal", "future_reason"]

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

def wrongs : List Json := [.null, "5", 5, .num (-1 : Int), Json.arr #[], Json.mkObj [], true]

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

def case : Gen Case := do
  let j ← genReply
  let j ← if ← Gen.chance 30 then edit j else pure j
  return ⟨"reply", j.compress.toUTF8⟩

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
      else if reference.isSome && (answer c).isNone && negative j then
        some "the SDK reads a count of tokens as any integer; ours as a natural number"
      else none

end Tests.Oracle.Anthropic
