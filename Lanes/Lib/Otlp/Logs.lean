/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Log
public import Lanes.Lib.Encoding.Json
public import Lanes.Lib.Otlp.Basic

/-! Log records as OTLP's `ExportLogsServiceRequest`, and the records of `Lanes/Lib/Log.lean` as log records. -/

@[expose] public section

namespace Lanes.Otlp

open Lanes.Protobuf

structure LogRecord where
  time_ns : UInt64
  level : Log.Level
  body : String
  attributes : List Attribute := []
  span : Option Trace.Parent := none

/-- OpenTelemetry's severity number of a level: the first of its range. -/
def severity : Log.Level → UInt64
  | .debug => 5
  | .info => 9
  | .warn => 13
  | .error => 17

def LogRecord.fields (r : LogRecord) : List Field :=
  fixed64 1 r.time_ns ++ uvarint 2 (severity r.level) ++ str 3 r.level.name
    ++ msg 5 (Value.str r.body).fields ++ attrs 6 r.attributes
    ++ (match r.span with
      | some p => (if p.flags == 0 then [] else [⟨8, .fixed32 p.flags.toUInt32⟩])
          ++ raw 9 (traceId p.trace) ++ raw 10 (spanId p.span)
      | none => [])
    ++ fixed64 11 r.time_ns

/-- A JSON value as an attribute's value: text, a boolean or a whole number in 64 bits as
itself, anything else as its JSON text. -/
def Value.ofJson (j : Json) : Value :=
  match j with
  | .str s => .str s
  | .bool b => .bool b
  | .num n => match n.toInt? with
    | some i => if -2 ^ 63 ≤ i ∧ i < 2 ^ 63 then .int (Int64.ofInt i) else .str j.compress
    | none => .str j.compress
  | _ => .str j.compress

def LogRecord.ofRecord (r : Log.Record) (span : Option Trace.Parent := none) : LogRecord :=
  { time_ns := (r.time_ms * 1000000).toUInt64, level := r.level, body := r.msg, span
    attributes := r.attrs.map (fun (k, v) => { key := k, value := Value.ofJson v })
      ++ (r.requestId.filter (fun _ => !r.attrs.any (·.1 == "request_id"))
        |>.map fun id => { key := "request_id", value := .str id }).toList }

def level? : String → Option Log.Level
  | "DEBUG" => some .debug
  | "INFO" => some .info
  | "WARN" => some .warn
  | "ERROR" => some .error
  | _ => none

/-- The record of a line `Log.render` wrote, at `time_ns`: its level, message, attributes and
request id; none when the line is not one. -/
def LogRecord.ofLine (time_ns : UInt64) (line : String) : Option LogRecord := do
  let .obj fields ← (Json.parse line).toOption | none
  let .str level := (fields.find? (·.1 == "level")).map (·.2) |>.getD .null | none
  let .str msg := (fields.find? (·.1 == "msg")).map (·.2) |>.getD .null | none
  let level ← level? level
  let rest := fields.toList.filter fun (k, _) => k != "time" && k != "level" && k != "msg"
  return { time_ns, level, body := msg
           attributes := rest.map fun (k, v) => { key := k, value := Value.ofJson v } }

/-- The body of a `POST` to `/v1/logs`. -/
def logs (resource : Resource) (scope : Scope) (records : List LogRecord) : ByteArray :=
  encode <| msg 1 <| msg 1 resource.fields ++
    msg 2 (msg 1 scope.fields ++ records.flatMap fun r => msg 2 r.fields)

end Lanes.Otlp
