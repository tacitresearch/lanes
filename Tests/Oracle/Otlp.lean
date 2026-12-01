/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Oracle.Basic
import Lanes.Lib.Otlp.Trace
import Lanes.Lib.Otlp.Metrics
import Lanes.Lib.Otlp.Logs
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

/-! Metrics and logs, described and read back. -/

def f64 (f : Float) : Json := .str (Float.shortest f)

def number : Number → List (String × Json)
  | .int i => [("as_int", .str (toString i.toInt))]
  | .double f => [("as_double", f64 f)]

structure MetricsExport where
  resource : Resource
  scope : Scope
  start_ns : UInt64
  time_ns : UInt64
  metrics : List Metric

def numberPoint (e : MetricsExport) (p : NumberPoint) : Json :=
  Json.mkObj ([("start_time_unix_nano", u64 e.start_ns), ("time_unix_nano", u64 e.time_ns)]
    ++ number p.value ++ [("attributes", attrsJson p.attributes)])

def histogramPoint (e : MetricsExport) (p : HistogramPoint) : Json :=
  Json.mkObj [("start_time_unix_nano", u64 e.start_ns), ("time_unix_nano", u64 e.time_ns),
    ("count", u64 p.count), ("sum", f64 p.sum), ("bucket_counts", .arr (p.buckets.map u64).toArray),
    ("explicit_bounds", .arr (p.bounds.map f64).toArray), ("attributes", attrsJson p.attributes)]

def metricJson (e : MetricsExport) (m : Metric) : Json :=
  Json.mkObj <| [("name", .str m.name), ("description", .str m.description), ("unit", .str m.unit)]
    ++ match m.data with
    | .gauge ps => [("gauge", Json.mkObj [("data_points", .arr (ps.map (numberPoint e)).toArray)])]
    | .sum mono ps => [("sum", Json.mkObj [("data_points", .arr (ps.map (numberPoint e)).toArray),
        ("aggregation_temporality", Json.num 2), ("is_monotonic", .bool mono)])]
    | .histogram ps => [("histogram", Json.mkObj [
        ("data_points", .arr (ps.map (histogramPoint e)).toArray),
        ("aggregation_temporality", Json.num 2)])]

def MetricsExport.json (e : MetricsExport) : Json :=
  Json.mkObj [("resource_metrics", .arr #[Json.mkObj [
    ("resource", Json.mkObj [("attributes", attrsJson e.resource.attributes)]),
    ("scope_metrics", .arr #[Json.mkObj [
      ("scope", Json.mkObj [("name", .str e.scope.name), ("version", .str e.scope.version)]),
      ("metrics", .arr (e.metrics.map (metricJson e)).toArray)]])]])]

def float? (j : Json) : Option Float := do Float.parse? (← j.getStr?.toOption)

def arr? (j : Json) : Option (List Json) := (j.getArr?.toOption).map (·.toList)

def numberPoint? (j : Json) : Option NumberPoint := do
  let value ← match field j "as_int", field j "as_double" with
    | .str i, _ => i.toInt?.map (.int ∘ Int64.ofInt)
    | _, d => (float? d).map .double
  return { attributes := ← attrs? (field j "attributes"), value }

def histogramPoint? (j : Json) : Option HistogramPoint := do
  return { attributes := ← attrs? (field j "attributes")
           count := (← nat? (field j "count")).toUInt64, sum := ← float? (field j "sum")
           buckets := ← (← arr? (field j "bucket_counts")).mapM fun b => (·.toUInt64) <$> nat? b
           bounds := ← (← arr? (field j "explicit_bounds")).mapM float? }

def metric? (j : Json) : Option Metric := do
  let data ← match field j "gauge", field j "sum", field j "histogram" with
    | .null, .null, h => (.histogram ·) <$> (← arr? (field h "data_points")).mapM histogramPoint?
    | .null, sm, _ => do
      let mono ← (field sm "is_monotonic").getBool?.toOption
      (.sum mono ·) <$> (← arr? (field sm "data_points")).mapM numberPoint?
    | g, _, _ => (.gauge ·) <$> (← arr? (field g "data_points")).mapM numberPoint?
  return { name := ← (field j "name").getStr?.toOption
           description := ← (field j "description").getStr?.toOption
           unit := ← (field j "unit").getStr?.toOption, data }

def metricsExport? (j : Json) : Option (ByteArray) := do
  let [rm] ← arr? (field j "resource_metrics") | none
  let [sm] ← arr? (field rm "scope_metrics") | none
  let scope := field sm "scope"
  let ms ← arr? (field sm "metrics")
  let points ← ms.flatMapM fun m => arr? <| match field m "gauge", field m "sum" with
    | .null, .null => field (field m "histogram") "data_points"
    | .null, sm => field sm "data_points"
    | g, _ => field g "data_points"
  let times ← match points with
    | [] => some (0, 0)
    | p :: _ => do pure ((← nat? (field p "start_time_unix_nano")).toUInt64,
        (← nat? (field p "time_unix_nano")).toUInt64)
  return metrics { attributes := ← attrs? (field (field rm "resource") "attributes") }
    { name := ← (field scope "name").getStr?.toOption,
      version := ← (field scope "version").getStr?.toOption } times.1 times.2 (← ms.mapM metric?)

structure LogsExport where
  resource : Resource
  scope : Scope
  records : List LogRecord

def LogRecord.json (r : LogRecord) : Json :=
  Json.mkObj <| ([("time_unix_nano", u64 r.time_ns), ("severity_number", Json.num (severity r.level).toNat),
    ("severity_text", .str r.level.name), ("body", Value.json (.str r.body)),
    ("attributes", attrsJson r.attributes)]
    ++ match r.span with
    | some p => [("flags", Json.num p.flags.toNat), ("trace_id", b64 (traceId p.trace)),
        ("span_id", b64 (spanId p.span))]
    | none => [])
    ++ [("observed_time_unix_nano", u64 r.time_ns)]

def LogsExport.json (e : LogsExport) : Json :=
  Json.mkObj [("resource_logs", .arr #[Json.mkObj [
    ("resource", Json.mkObj [("attributes", attrsJson e.resource.attributes)]),
    ("scope_logs", .arr #[Json.mkObj [
      ("scope", Json.mkObj [("name", .str e.scope.name), ("version", .str e.scope.version)]),
      ("log_records", .arr (e.records.map LogRecord.json).toArray)]])]])]

def level? : Nat → Option Log.Level
  | 5 => some .debug | 9 => some .info | 13 => some .warn | 17 => some .error | _ => none

def logRecord? (j : Json) : Option LogRecord := do
  let span ← match field j "trace_id" with
    | .null => some none
    | t => do
      let trace ← traceId? t
      let span ← spanId? (field j "span_id")
      pure (some { trace, span, flags := (← nat? (field j "flags")).toUInt8 })
  let .str body := field (field j "body") "string_value" | none
  return { time_ns := (← nat? (field j "time_unix_nano")).toUInt64
           level := ← level? (← nat? (field j "severity_number")), body
           attributes := ← attrs? (field j "attributes"), span }

def logsExport? (j : Json) : Option ByteArray := do
  let [rl] ← arr? (field j "resource_logs") | none
  let [sl] ← arr? (field rl "scope_logs") | none
  let scope := field sl "scope"
  return logs { attributes := ← attrs? (field (field rl "resource") "attributes") }
    { name := ← (field scope "name").getStr?.toOption,
      version := ← (field scope "version").getStr?.toOption }
    (← (← arr? (field sl "log_records")).mapM logRecord?)

def answer (c : Case) : Answer := do
  let j ← (Json.parse (← String.fromUTF8? c.input)).toOption
  match c.op with
  | "traces" => do
    let e ← export? j
    return .str (Bytes.hex (traces e.resource e.scope e.spans))
  | "metrics" => return .str (Bytes.hex (← metricsExport? j))
  | "logs" => return .str (Bytes.hex (← logsExport? j))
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

def genText : Gen String := do
  match ← Gen.below 12 with
  | 0 => return String.ofList (List.replicate (← Gen.pick [127, 128]) 'a')
  | 1 => return "😀" ++ String.ofList (List.replicate (← Gen.pick [30, 31]) '😀')
  | _ => Gen.pick ["", "GET /orders/:id", "store.call", "é ü 日本", "a", "job\nrun", "x=y,z"]

def genDouble : Gen Float :=
  Gen.pick [0.5, -2.25, 0.0, 1e300, -0.0, 3.0, 1.0 / 0.0, -1.0 / 0.0, Float.ofBits 1,
    Float.ofBits 0x000fffffffffffff]

def genValue : Gen Value := do
  match ← Gen.below 4 with
  | 0 => return .str (← genText)
  | 1 => return .bool (← Gen.chance 50)
  | 2 => return .int (Int64.ofInt ((← Gen.pick [0, 1, -1, 300, -9223372036854775808,
      9223372036854775807]) : Int))
  | _ => return .double (← genDouble)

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

def genFloat : Gen Float := Gen.pick [0.5, -2.25, 0.0, 1e300, -0.0, 3.0, 0.001, 2.5e-7, 1.0 / 0.0]

def genNumberPoint : Gen NumberPoint := do
  return { attributes := ← genAttrs
           value := ← (do if ← Gen.chance 50 then return .double (← genFloat) else
             return .int (Int64.ofInt ((← Gen.pick [0, 1, -1, 9223372036854775807,
               -9223372036854775808]) : Int))) }

def genHistogramPoint : Gen HistogramPoint := do
  let n ← Gen.below 4
  return { attributes := ← genAttrs, count := ← genU64, sum := ← genFloat
           buckets := ← Gen.list (if n = 0 then 0 else n + 1) genU64
           bounds := ← Gen.list n genFloat }

def genMetric : Gen Metric := do
  let data ← match ← Gen.below 3 with
    | 0 => pure <| Data.gauge (← Gen.list (← Gen.below 3) genNumberPoint)
    | 1 => pure <| Data.sum (← Gen.chance 50) (← Gen.list (← Gen.below 3) genNumberPoint)
    | _ => pure <| Data.histogram (← Gen.list (← Gen.below 3) genHistogramPoint)
  return { name := ← Gen.pick ["http_requests_total", "", "store.calls"]
           description := ← genText, unit := ← Gen.pick ["", "s", "By"], data }

def genMetrics : Gen MetricsExport := do
  let ms ← Gen.list (← Gen.below 4) genMetric
  let empty := ms.all fun m => match m.data with
    | .gauge ps | .sum _ ps => ps.isEmpty
    | .histogram ps => ps.isEmpty
  let start_ns ← genU64
  let time_ns ← genU64
  return { resource := { attributes := ← genAttrs }
           scope := { name := ← Gen.pick ["lanes", ""], version := ← Gen.pick ["", "0.1"] }
           start_ns := if empty then 0 else start_ns, time_ns := if empty then 0 else time_ns
           metrics := ms }

def genLogRecord : Gen LogRecord := do
  return { time_ns := ← genU64, level := ← Gen.pick [.debug, .info, .warn, .error]
           body := ← genText, attributes := ← genAttrs
           span := ← (do
             if ← Gen.chance 50 then
               return some { trace := ← genTrace, span := ← genSpanId,
                             flags := (← Gen.pick [0, 1, 255]).toUInt8 }
             else return none) }

def genLogs : Gen LogsExport := do
  return { resource := { attributes := ← genAttrs }
           scope := { name := ← Gen.pick ["lanes", ""], version := ← Gen.pick ["", "0.1"] }
           records := ← Gen.list (← Gen.below 4) genLogRecord }

def case : Gen Case := do
  match ← Gen.below 3 with
  | 0 => return text (Json.compress (← genExport).json) "traces"
  | 1 => return text (Json.compress (← genMetrics).json) "metrics"
  | _ => return text (Json.compress (← genLogs).json) "logs"

/-- An export whose scope's name takes a length of `n` bytes: two bytes below 16384, three from it. -/
def longScope (n : Nat) : Case :=
  let e : Export := { resource := {}, scope := { name := String.ofList (List.replicate n 'a') }, spans := [] }
  text (Json.compress e.json) "traces"

def package : Package where
  name := "otlp"
  reference := .python "opentelemetry"
  answers := "otlp.jsonl"
  recorded := 100
  shrinks := false
  edges := [text (Json.compress (Export.json { resource := {}, scope := {}, spans := [] })) "traces",
    longScope 16383, longScope 16384]
  case := case
  answer := answer

def p0 : Option Trace.Parent :=
  Trace.Parent.parse? "00-0af7651916cd43dd8448eb211c80319c-b7ad6b7169203331-01"

def twice : Log.Record where
  time_ms := 2
  level := .info
  msg := "m"
  requestId := some "r1"
  attrs := [("request_id", .str "r0")]

def tests : List (String × Bool) :=
  [ ("otlp: an id is written big-endian, as its hex reads",
      p0.map (fun p => (Bytes.hex (traceId p.trace), Bytes.hex (spanId p.span)))
        == some ("0af7651916cd43dd8448eb211c80319c", "b7ad6b7169203331")),
    ("otlp: an export of no spans is a resource and a scope, both empty",
      Bytes.hex (traces {} {} []) == "0a060a0012020a00"),
    ("otlp: a description reads back as the export it describes",
      (Gen.run 1 (Gen.list 50 genExport)).all fun e =>
        (export? e.json).map (fun r => traces r.resource r.scope r.spans)
          == some (traces e.resource e.scope e.spans)),
    ("otlp: a histogram of the page is exported with what each bound adds",
      let h := Metrics.Histogram.observeAll [10, 20] [5, 15, 15, 30]
      match (Metric.ofFamily { name := "t", help := "", series := .histogram [10, 20] [([], h)] }).data with
      | .histogram [p] => p.buckets == [1, 2, 1] && p.count == 4 && p.bounds == [10.0, 20.0]
          && runningSums 0 (p.buckets.map UInt64.toNat) == h.buckets
      | _ => false),
    ("otlp: a counter is a monotonic sum, of whole numbers at scale 0 and of decimals past it",
      match (Metric.ofFamily { name := "c", help := "", series := .counter [([("k", "v")], 7)] }).data,
          (Metric.ofFamily { name := "c", help := "", scale := 3, series := .counter [([], 2500)] }).data with
      | .sum true [⟨[a], .int 7⟩], .sum true [⟨[], .double d⟩] => a.key == "k" && d == 2.5
      | _, _ => false),
    ("otlp: a log record carries its request id as an attribute, and its span",
      let r := LogRecord.ofRecord { time_ms := 2, level := .warn, msg := "m", requestId := some "r1" } p0
      r.time_ns == 2000000 && r.attributes.map (·.key) == ["request_id"] && r.span.isSome),
    ("otlp: a record whose attributes hold request_id keeps one",
      (LogRecord.ofRecord twice).attributes.map (·.key) == ["request_id"]),
    ("otlp: a count past 64 bits saturates, as a counter and as a gauge",
      match (Metric.ofFamily { name := "c", help := "", series := .counter [([], 2 ^ 70)] }).data,
          (Metric.ofFamily { name := "g", help := "", series := .gauge [([], 2 ^ 63), ([], -(2 ^ 64))] }).data with
      | .sum true [⟨[], .int c⟩], .gauge [⟨[], .int g⟩, ⟨[], .int n⟩] =>
        c.toInt == 2 ^ 63 - 1 && g.toInt == 2 ^ 63 - 1 && n.toInt == -(2 ^ 63)
      | _, _ => false) ]

end Tests.Oracle.Otlp
