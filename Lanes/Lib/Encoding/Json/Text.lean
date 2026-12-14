/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Encoding.Json.Classes
public import Lanes.Lib.Encoding.Json.Parser

/-!
A value as JSON text, and back: the one way a value is written as text and read again, for a
job's work (`Db.Jobs.Payload.json`) and a value sealed in a token (`Auth.Box`). Text a plain value
was written as reads back as that value (`Json.ofText?_text`, `Lanes/Lib/Encoding/Json/PlainSound.lean`).
-/

@[expose] public section

namespace Lanes.Json

/-- `a` as JSON text, with no whitespace. -/
def text {α : Type} [ToJson α] (a : α) : String := (toJson a).compress

/-- The value JSON text `s` is, read with the text's length for the parser's limits. -/
def ofText? {α : Type} [FromJson α] (s : String) : Option α :=
  (parse s s.length s.length).toOption.bind fun j => (fromJson? j).toOption

end Lanes.Json
