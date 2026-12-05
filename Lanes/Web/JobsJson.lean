/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Jobs
public import Lanes.Lib.Encoding.Json.SafeSound

/-!
# JSON payloads for jobs (`Jobs.Payload.ofJson`, `Jobs.Payload.json`)

Opt-in `Jobs.Payload` constructors backed by `Json.compress` and `Json.parse`, proved round-trip
via `Json.parse_compress` (`Lanes/Lib/Encoding/Json/SafeSound.lean`). Kept in the `proofs` layer
so production serving binaries importing `Lanes` do not pull in `Json.ParserSound`.
-/

@[expose] public section

namespace Lanes.Db.Jobs.Payload

/-- A JSON-encoded job payload with proved round-trip via `Json.parse_compress`. -/
def jsonOf {W : Type} [ToJson W] [FromJson W]
    (hnorm : ∀ w : W, FromJson.fromJson? (ToJson.toJson w).normalize = .ok w)
    (hnoexp : ∀ w : W, Json.NoExponent (ToJson.toJson w)) : Payload W where
  encode w := Json.compress (ToJson.toJson w)
  decode s :=
    ((Json.parse s s.length s.length).toOption).bind fun j => (FromJson.fromJson? j).toOption
  decode_encode w := by
    have hd := Json.depth_le_compress_length (ToJson.toJson w)
    have hm := Json.digits_le_compress_length (ToJson.toJson w) (hnoexp w)
    rw [Json.parse_compress (ToJson.toJson w) hd hm]
    simp [Except.toOption, hnorm w]

/-- A JSON-encoded job payload for any type with `Json.SafeJson`. -/
def json {W : Type} [ToJson W] [FromJson W] [Json.SafeJson W] : Payload W :=
  jsonOf Json.SafeJson.from_normalize Json.SafeJson.no_exponent

/-- Canonical `LawfulJson` / `SafeJson` job payload constructor. -/
def ofJson {W : Type} [ToJson W] [FromJson W] [Json.SafeJson W] : Payload W :=
  json

/-- A JSON-encoded job payload from `[LawfulJson W]` with normalization and zero-exponent proofs. -/
def ofJsonLawful {W : Type} [ToJson W] [FromJson W] [LawfulJson W]
    (hnorm : ∀ w : W, (ToJson.toJson w).normalize = ToJson.toJson w)
    (hnoexp : ∀ w : W, Json.NoExponent (ToJson.toJson w)) : Payload W :=
  jsonOf (fun w => by rw [hnorm, LawfulJson.fromJson?_toJson]) hnoexp

end Lanes.Db.Jobs.Payload
