/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes

/-!
# A request to Anthropic's Messages API, and its answer, as JSON

The body of `POST /v1/messages` (`Request`) and of its answer (`Reply`), each written and read
with the law that what is written reads back (`LawfulJson`). Field names are the wire's.

A content block (`Block`) is an object that names its type in the field `type`. A block of a
type this file does not name is kept whole (`Block.other`), so a reply that carries one, such as
a server tool's result, is read, and can be sent back as it came.
-/

@[expose] public section

namespace Lanes.Anthropic

open Lanes.Json

lanes_data inductive Role where
  | user
  | assistant
  deriving DecidableEq, Repr, ToJson, FromJson

abbrev Known :=
  String ⊕ (String × String × Json) ⊕ (String × String × Bool) ⊕ (String × String) ⊕ String

def known : Typed Known :=
  let key := "type"
  let text := Typed.ctor key "text" (Fields.field "text") (by decide)
  let toolUse := Typed.ctor key "tool_use"
    ((Fields.field "id").pair ((Fields.field "name").pair (Fields.field "input"))) (by decide)
  let toolResult := Typed.ctor key "tool_result"
    ((Fields.field "tool_use_id").pair ((Fields.field "content").pair (Fields.field "is_error")))
    (by decide)
  let thinking := Typed.ctor key "thinking"
    ((Fields.field "thinking").pair (Fields.field "signature")) (by decide)
  let redacted := Typed.ctor key "redacted_thinking" (Fields.field "data") (by decide)
  text.sum (toolUse.sum (toolResult.sum (thinking.sum redacted rfl (by decide)) rfl (by decide))
    rfl (by decide)) rfl (by decide)

inductive Block where
  | text (text : String)
  /-- `input` is the JSON object the model wrote for the tool. -/
  | tool_use (id name : String) (input : Json)
  | tool_result (tool_use_id content : String) (is_error : Bool)
  /-- `thinking` is empty unless the request asked to see a summary. A block is sent back
  unchanged, `signature` with it, in the turn after a tool's use. -/
  | thinking (thinking signature : String)
  | redacted_thinking (data : String)
  /-- An object whose `type` names none of the others, kept as it came. -/
  | other (raw : Json) (h : known.other raw = true)
  deriving DecidableEq, Repr

namespace Block

def toKnown : Block → Known ⊕ {j : Json // known.other j}
  | text t => .inl (.inl t)
  | tool_use id name input => .inl (.inr (.inl (id, name, input)))
  | tool_result id content e => .inl (.inr (.inr (.inl (id, content, e))))
  | thinking t s => .inl (.inr (.inr (.inr (.inl (t, s)))))
  | redacted_thinking d => .inl (.inr (.inr (.inr (.inr d))))
  | other raw h => .inr ⟨raw, h⟩

def ofKnown : Known ⊕ {j : Json // known.other j} → Block
  | .inl (.inl t) => text t
  | .inl (.inr (.inl (id, name, input))) => tool_use id name input
  | .inl (.inr (.inr (.inl (id, content, e)))) => tool_result id content e
  | .inl (.inr (.inr (.inr (.inl (t, s))))) => thinking t s
  | .inl (.inr (.inr (.inr (.inr d)))) => redacted_thinking d
  | .inr ⟨raw, h⟩ => other raw h

def jsonCodec : Codec Block :=
  (Codec.typedOr known).map toKnown ofKnown (by intro b; cases b <;> rfl)

instance : ToJson Block := ⟨jsonCodec.1⟩
instance : FromJson Block := ⟨jsonCodec.2⟩
instance : LawfulJson Block := ⟨jsonCodec.3⟩
instance : NonNullJson Block := ⟨jsonCodec.4⟩

end Block

lanes_data structure Message where
  role : Role
  content : List Block
  deriving DecidableEq, Repr, ToJson, FromJson

/-- A tool the model may call. `input_schema` is a JSON Schema of an object. -/
lanes_data structure Tool where
  name : String
  description : Option String := none
  input_schema : Json
  deriving DecidableEq, Repr, ToJson, FromJson

/-- `user_id` is an opaque identifier of the application's user, at most 512 characters. -/
lanes_data structure Metadata where
  user_id : Option String := none
  deriving DecidableEq, Repr, ToJson, FromJson

/-- The body of `POST /v1/messages`. `model` is any model's name, such as `claude-opus-5-5`.
`temperature` is refused with a `400` on the API version `2026-10-21` and later. -/
lanes_data structure Request where
  model : String
  max_tokens : Nat
  messages : List Message
  system : Option String := none
  temperature : Option JsonNumber := none
  stop_sequences : Option (List String) := none
  tools : Option (List Tool) := none
  metadata : Option Metadata := none
  stream : Option Bool := none
  deriving DecidableEq, Repr, ToJson, FromJson

/-- Tokens counted for a reply. The service sends more fields; these are the ones read. -/
lanes_data structure Usage where
  input_tokens : Nat
  output_tokens : Nat
  cache_creation_input_tokens : Option Nat := none
  cache_read_input_tokens : Option Nat := none
  deriving DecidableEq, Repr, ToJson, FromJson

/-- The answer of `POST /v1/messages`: an assistant's message. `stop_reason` is a string, since
the service adds reasons (`end_turn`, `max_tokens`, `stop_sequence`, `tool_use`, `pause_turn`,
`refusal` among them); it is `none` only in a stream, before the message ends. -/
lanes_data structure Reply where
  id : String
  model : String
  content : List Block
  stop_reason : Option String := none
  stop_sequence : Option String := none
  usage : Usage
  deriving DecidableEq, Repr, ToJson, FromJson

theorem Request.fromJson?_toJson (r : Request) : fromJson? (toJson r) = .ok r :=
  LawfulJson.fromJson?_toJson r

theorem Reply.fromJson?_toJson (r : Reply) : fromJson? (toJson r) = .ok r :=
  LawfulJson.fromJson?_toJson r

theorem Block.toJson_other (raw : Json) (h : known.other raw = true) :
    toJson (Block.other raw h) = raw := rfl

def Reply.text (r : Reply) : String :=
  String.join (r.content.filterMap fun | .text t => some t | _ => none)

end Lanes.Anthropic
