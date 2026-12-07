/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Encoding.Json.Printer
public import Lanes.Lib.Time.Format

/-!
# Structured logs

A record is a time, a level, a message, attributes and the request it is about; `render` writes
it as one line of JSON, with the fields in the order Go's `slog.JSONHandler` writes them: `time`,
`level`, `msg`, the attributes in order, then `request_id` when there is one. Rendering is pure;
`Lanes/Runtime/IO/Log.lean` writes lines. A line holds no control character, so no newline
(`Log.render_printable`), and the JSON parser reads it back as the record's value
(`Log.parse_render`), both in `Lanes/Lib/LogSound.lean`: whatever a message or an attribute holds,
a line is one line and one JSON object.

This module is in the lowest package (`LanesCli/Layers.lean`), with the JSON printer and the
time format it uses, so that the runtime logs through it.
-/

@[expose] public section

namespace Lanes.Log

inductive Level where
  | debug | info | warn | error
  deriving DecidableEq, Repr, Hashable, Inhabited

namespace Level

/-- As `slog` writes it. -/
private def name : Level → String
  | .debug => "DEBUG"
  | .info => "INFO"
  | .warn => "WARN"
  | .error => "ERROR"

private def rank : Level → Nat
  | .debug => 0
  | .info => 1
  | .warn => 2
  | .error => 3

/-- Whether a record at `l` is written by a logger at `least`. -/
@[no_expose] def atLeast (l least : Level) : Bool :=
  least.rank ≤ l.rank

end Level

structure Record where
  /-- Milliseconds since the epoch, by the wall clock. -/
  time_ms : Nat
  level : Level
  msg : String
  attrs : List (String × Json) := []
  requestId : Option String := none
  deriving DecidableEq, Repr

/-- RFC 3339 in UTC, with milliseconds when there are any. -/
private def time (time_ms : Nat) : String :=
  let dateTime := Civil.DateTime.ofUnix (time_ms / 1000 : Nat)
  let nanos : Fin 1000000000 := ⟨time_ms % 1000 * 1000000, by omega⟩
  (TimeFormat.printRfc3339? { dateTime, nanos, offset := ⟨0, by decide⟩ }).getD ""

def reservedKeys : List String := ["time", "level", "msg", "request_id"]

/-- Keep the last entry for each key, preserving its position. -/
def dedupAttrs : List (String × Json) → List (String × Json)
  | [] => []
  | (k, v) :: rest =>
    if rest.any (·.1 == k) then dedupAttrs rest else (k, v) :: dedupAttrs rest

/-- The record's fields in `slog`'s order (`time`, `level`, `msg`, non-reserved attributes
deduplicated keeping the last value, then `request_id` if present), with distinct keys. -/
@[no_expose] def Record.fields (r : Record) : List (String × Json) :=
  [("time", .str (time r.time_ms)), ("level", .str r.level.name), ("msg", .str r.msg)]
    ++ dedupAttrs (r.attrs.filter fun (k, _) => !reservedKeys.contains k)
    ++ (r.requestId.map fun id => ("request_id", Json.str id)).toList

/-- The record's fields as a canonical JSON object (sorted by key, matching `Json.parse`). -/
def Record.json (r : Record) : Json :=
  Json.mkObj r.fields

/-- The record's fields as a JSON object in `slog`'s field order, as `render` writes it. -/
def Record.ordered (r : Record) : Json :=
  .obj r.fields.toArray

def render (r : Record) : String :=
  r.ordered.compress

/-- Where lines go: nowhere, to standard error, or to a function. -/
inductive Sink where
  | off
  | stderr
  | call (write : String → IO Unit)

def Sink.isOn : Sink → Bool
  | .off => false
  | _ => true

end Lanes.Log
