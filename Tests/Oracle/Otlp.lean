/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Oracle.Basic
import Lanes.Lib.Otlp.Trace
import Lanes.Lib.Encoding.Float

/-!
`Lanes.Otlp.traces` against `opentelemetry-proto`'s Python classes (`oracles/opentelemetry/main.py`).
A case is an export described in proto3's JSON mapping, by the fields' own names; both sides make
the message it describes and write it, ours with `Otlp.traces` and the reference with
`json_format.ParseDict` and `SerializeToString(deterministic=True)`, and the bytes must be equal.
The exports are of random spans: ids at their bounds, times of zero and of 2^64 - 1, attributes of
every kind of value, empty and non-ASCII text, and statuses set or not.
-/

namespace Tests.Oracle.Otlp

open Lanes Lanes.Otlp

def b64 (b : ByteArray) : Json := .str (Base64.encode .std b)

def u64 (n : UInt64) : Json := .str (toString n.toNat)

def Value.json : Value → Json
  | .str s => Json.mkObj [("string_value", .str s)]
  | .bool b => Json.mkObj [("bool_value", .bool b)]
  | .int i => Json.mkObj [("int_value", .str (toString i.toInt))]
  | .double f => Json.mkObj [("double_value", .str (Float.shortest f))]

def Attribute.json (a : Attribute) : Json :=
  Json.mkObj [("key", .str a.key), ("value", Value.json a.value)]

def attrsJson (as : List Attribute) : Json := .arr (as.map Attribute.json).toArray

def Span.json (s : Span) : Json :=
  Json.mkObj <|
    [("trace_id", b64 (traceId s.trace)), ("span_id", b64 (spanId s.span)),
      ("trace_state", .str s.traceState)]
    ++ (match s.parent with | some p => [("parent_span_id", b64 (spanId p))] | none => [])
    ++ [("name", .str s.name), ("kind", Json.num s.kind.code.toNat),
      ("start_time_unix_nano", u64 s.start_ns), ("end_time_unix_nano", u64 s.end_ns),
      ("attributes", attrsJson s.attributes),
      ("dropped_attributes_count", Json.num s.droppedAttributes.toNat)]
    ++ (if s.status == {} then [] else
      [("status", Json.mkObj [("message", .str s.status.message),
        ("code", Json.num s.status.code.code.toNat)])])

structure Export where
  resource : Resource
  scope : Scope
  spans : List Span

def Export.json (e : Export) : Json :=
  Json.mkObj [("resource_spans", .arr #[Json.mkObj [
    ("resource", Json.mkObj [("attributes", attrsJson e.resource.attributes)]),
    ("scope_spans", .arr #[Json.mkObj [
      ("scope", Json.mkObj [("name", .str e.scope.name), ("version", .str e.scope.version)]),
      ("spans", .arr (e.spans.map Span.json).toArray)]])]])]

/-! Reading the description back, for `answer`. -/

def field (j : Json) (k : String) : Json := j.getObjValD k

def nat? (j : Json) : Option Nat :=
  match j with
  | .str s => s.toNat?
  | _ => (j.getNat?).toOption

def bytes? (j : Json) : Option ByteArray := do Base64.decode .std (← j.getStr?.toOption)

def ofBigEndian (b : ByteArray) : Nat := b.data.foldl (fun n x => 256 * n + x.toNat) 0

def traceId? (j : Json) : Option Trace.TraceId := do
  let n := ofBigEndian (← bytes? j)
  if h : 0 < n ∧ n < 2 ^ 128 then some ⟨n, h.2, h.1⟩ else none

def spanId? (j : Json) : Option Trace.SpanId := do
  let n := ofBigEndian (← bytes? j)
  if h : 0 < n ∧ n < 2 ^ 64 then some ⟨n, h.2, h.1⟩ else none

def value? (j : Json) : Option Value :=
  match field j "string_value", field j "bool_value", field j "int_value", field j "double_value" with
  | .str s, _, _, _ => some (.str s)
  | _, .bool b, _, _ => some (.bool b)
  | _, _, .str i, _ => i.toInt?.map (.int ∘ Int64.ofInt)
  | _, _, _, .str f => (Float.parse? f).map .double
  | _, _, _, _ => none

def attrs? (j : Json) : Option (List Attribute) := do
  (← j.getArr?.toOption).toList.mapM fun a =>
    return { key := ← (field a "key").getStr?.toOption, value := ← value? (field a "value") }

def kind? : Nat → Option Kind
  | 1 => some .internal | 2 => some .server | 3 => some .client | 4 => some .producer
  | 5 => some .consumer | _ => none

def code? : Nat → Option Code
  | 0 => some .unset | 1 => some .ok | 2 => some .error | _ => none

def span? (j : Json) : Option Span := do
  let status ← match field j "status" with
    | .null => some {}
    | st => do pure { message := ← (field st "message").getStr?.toOption,
                      code := ← code? (← nat? (field st "code")) }
  let parent ← match field j "parent_span_id" with
    | .null => some none
    | p => some <$> spanId? p
  return { trace := ← traceId? (field j "trace_id"), span := ← spanId? (field j "span_id")
           traceState := ← (field j "trace_state").getStr?.toOption, parent
           name := ← (field j "name").getStr?.toOption, kind := ← kind? (← nat? (field j "kind"))
           start_ns := (← nat? (field j "start_time_unix_nano")).toUInt64
           end_ns := (← nat? (field j "end_time_unix_nano")).toUInt64
           attributes := ← attrs? (field j "attributes")
           droppedAttributes := (← nat? (field j "dropped_attributes_count")).toUInt32, status }

def export? (j : Json) : Option Export := do
  let #[rs] ← (field j "resource_spans").getArr?.toOption | none
  let #[ss] ← (field rs "scope_spans").getArr?.toOption | none
  let scope := field ss "scope"
  return { resource := { attributes := ← attrs? (field (field rs "resource") "attributes") }
           scope := { name := ← (field scope "name").getStr?.toOption,
                      version := ← (field scope "version").getStr?.toOption }
           spans := ← (← (field ss "spans").getArr?.toOption).toList.mapM span? }

def answer (c : Case) : Answer :=
  match c.op with
  | "traces" => do
    let e ← export? (← (Json.parse (← String.fromUTF8? c.input)).toOption)
    return .str (Bytes.hex (traces e.resource e.scope e.spans))
  | _ => none

/-! Generated exports. -/

def genNat (bits : Nat) : Gen Nat := do
  match ← Gen.below 5 with
  | 0 => return 1
  | 1 => return 2 ^ bits - 1
  | _ => return (← Gen.below (2 ^ bits - 1)) + 1

def genTrace : Gen Trace.TraceId := do
  let n ← genNat 128
  if h : 0 < n ∧ n < 2 ^ 128 then return ⟨n, h.2, h.1⟩ else return ⟨1, by decide, by decide⟩

def genSpanId : Gen Trace.SpanId := do
  let n ← genNat 64
  if h : 0 < n ∧ n < 2 ^ 64 then return ⟨n, h.2, h.1⟩ else return ⟨1, by decide, by decide⟩

def genText : Gen String :=
  Gen.pick ["", "GET /orders/:id", "store.call", "é ü 日本", "a", "job\nrun", "x=y,z"]

def genValue : Gen Value := do
  match ← Gen.below 4 with
  | 0 => return .str (← genText)
  | 1 => return .bool (← Gen.chance 50)
  | 2 => return .int (Int64.ofInt ((← Gen.pick [0, 1, -1, 300, -9223372036854775808,
      9223372036854775807]) : Int))
  | _ => return .double (← Gen.pick [0.5, -2.25, 0.0, 1e300, -0.0, 3.0])

def genAttrs : Gen (List Attribute) := do
  Gen.list (← Gen.below 4) do
    return { key := ← Gen.pick ["http.method", "db.system", "", "k"], value := ← genValue }

def genU64 : Gen UInt64 := do
  match ← Gen.below 4 with
  | 0 => return 0
  | 1 => return 0xFFFFFFFFFFFFFFFF
  | _ => return (← Gen.below (2 ^ 64)).toUInt64

def genSpan : Gen Span := do
  return { trace := ← genTrace, span := ← genSpanId
           traceState := ← Gen.pick ["", "rojo=1"]
           parent := ← (do if ← Gen.chance 50 then return some (← genSpanId) else return none)
           name := ← genText
           kind := ← Gen.pick [.internal, .server, .client, .producer, .consumer]
           start_ns := ← genU64, end_ns := ← genU64, attributes := ← genAttrs
           droppedAttributes := (← Gen.pick [0, 1, 4294967295]).toUInt32
           status := ← (do
             match ← Gen.below 4 with
             | 0 => return { code := .error, message := ← genText }
             | 1 => return { code := .ok }
             | 2 => return { message := "m" }
             | _ => return {}) }

def genExport : Gen Export := do
  return { resource := { attributes := ← genAttrs }
           scope := { name := ← Gen.pick ["lanes", ""], version := ← Gen.pick ["", "0.1"] }
           spans := ← Gen.list (← Gen.below 4) genSpan }

def case : Gen Case := do
  return text (Json.compress (← genExport).json) "traces"

def package : Package where
  name := "otlp"
  reference := .python "opentelemetry"
  answers := "otlp.jsonl"
  recorded := 150
  shrinks := false
  edges := [text (Json.compress (Export.json { resource := {}, scope := {}, spans := [] })) "traces"]
  case := case
  answer := answer

def p0 : Option Trace.Parent :=
  Trace.Parent.parse? "00-0af7651916cd43dd8448eb211c80319c-b7ad6b7169203331-01"

def tests : List (String × Bool) :=
  [ ("otlp: an id is written big-endian, as its hex reads",
      p0.map (fun p => (Bytes.hex (traceId p.trace), Bytes.hex (spanId p.span)))
        == some ("0af7651916cd43dd8448eb211c80319c", "b7ad6b7169203331")),
    ("otlp: an export of no spans is a resource and a scope, both empty",
      Bytes.hex (traces {} {} []) == "0a040a0012" ++ "00"),
    ("otlp: a description reads back as the export it describes",
      (Gen.run 1 (Gen.list 50 genExport)).all fun e =>
        (export? e.json).map (fun r => traces r.resource r.scope r.spans)
          == some (traces e.resource e.scope e.spans)) ]

end Tests.Oracle.Otlp
