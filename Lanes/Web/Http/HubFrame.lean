/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Encoding.Base64
public import Lanes.Lib.Encoding.Json
public import Lanes.Web.Http.WebSocket

/-! The wire envelope of cross-instance pub/sub hub bridges. -/

@[expose] public section

namespace Lanes.WebSocket

/-- Wire envelope for cross-instance hub bridges (PostgreSQL `NOTIFY`, Redis `PUBLISH`):
carries an instance `origin` so a node ignores echoes of its own publishes. -/
structure HubFrame where
  origin : String
  topic : String
  message : Message

namespace HubFrame

def encode (f : HubFrame) : String :=
  let (kind, body) := match f.message with
    | .text s => ("text", s)
    | .binary b => ("binary", Base64.encode .std b)
  Json.compress (.obj #[
    ("o", .str f.origin),
    ("t", .str f.topic),
    ("k", .str kind),
    ("b", .str body)
  ])

def decode (raw : String) : Option HubFrame := do
  let .ok (.obj fields) := Json.parse raw | none
  let pairs := fields.toList
  let some (.str origin) := pairs.lookup "o" | none
  let some (.str topic) := pairs.lookup "t" | none
  let some (.str kind) := pairs.lookup "k" | none
  let some (.str body) := pairs.lookup "b" | none
  let message ← match kind with
    | "text" => some (.text body)
    | "binary" => (Base64.decode .std body).map .binary
    | _ => none
  return { origin, topic, message }

end HubFrame

end Lanes.WebSocket
