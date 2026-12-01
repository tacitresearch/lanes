/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Services.Anthropic

/-!
The Messages API's JSON: the body a request is written as, and a reply read with the fields the
service adds, a thinking block, a tool's use and a block of a type the reader does not name.
Then streams folded into a reply: the documentation's examples of text and of a tool's use, a
stream cut short, one ended by an error, one with CRLF, and streams out of order.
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

def tests : List (String × Bool) := jsonTests ++ streamTests

end Tests.Anthropic
