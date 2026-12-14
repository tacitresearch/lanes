/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Encoding.Json.Basic
public import Lanes.Lib.Encoding.Json.Parser
public import Lanes.Lib.Encoding.Json.Printer
public import Lanes.Lib.Encoding.Json.Classes
public import Lanes.Lib.Encoding.Json.Grammar
public import Lanes.Lib.Encoding.Json.Derive
public import Lanes.Lib.Encoding.Json.Text

/-!
# JSON

A JSON library that imports only `Std`, for runtime modules and adapters: the value type
(`Lanes.Json`), a parser (`Json.parse`), printers (`Json.compress`, `Json.pretty`) and the
`ToJson` and `FromJson` classes, a value as JSON text and back (`Json.text`, `Json.ofText?`),
and what `lanes_data` derives them from (`Json.Codec`). It is a
port of `Lean.Data.Json`, with total functions throughout.

Use it for JSON a request or a reply carries: derive the classes with `lanes_data` and read a body
with `Json.ofText?`, write one with `Json.text` (`Response.json` for an answer). Instead of: JSON
text built by string concatenation, or `Json.mkObj` in a handler.
-/
