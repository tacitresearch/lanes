/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Services.Anthropic

/-!
The Messages API's JSON: the body a request is written as, and a reply read with the fields the
service adds, a thinking block, a tool's use and a block of a type the reader does not name.
-/

namespace Tests.Anthropic

open Lanes Lanes.Anthropic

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

def tests : List (String × Bool) :=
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

end Tests.Anthropic
