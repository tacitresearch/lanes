/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.IO.Client
public import Lanes.Web.IO.Ops
public import Lanes.Web.Http.Trace
public import Lanes.Lib.Otlp.Metrics
public import Lanes.Lib.Otlp.Logs
public import Lanes.Outside.Environment

/-!
An exporter of spans, metrics and log records to an OpenTelemetry collector over OTLP/HTTP, in
Protocol Buffers. What it keeps, when it sends, what it drops and what it tries again are
`Lanes.Otlp.Batch.step`'s, pure and proved; what an answer means is `Http.Trace.classify`'s; the bodies
are `Otlp.traces`, `Otlp.metrics` and `Otlp.logs`. Here it only performs: one thread sends what the
machine emits, ticks it, and every `metrics_ms` exports the server's metrics.

Nothing runs and nothing is kept until `Exporter.start`: a program that configures none pays
nothing. `record` and `log` never wait.
-/

public section

namespace Lanes.Otel

open Std.Async

structure Config where
  /-- The collector's origin, `http://host:port`: exports go to `/v1/traces`, `/v1/metrics` and
  `/v1/logs` there. -/
  collector : Http.Client.Call
  /-- `service.name`. -/
  service : String := "lanes"
  /-- More attributes of the process. -/
  resource : List (String × String) := []
  /-- Sent with every export: a collector's key, say. -/
  headers : List (String × Secret) := []
  spans : Otlp.Batch.Limits := {}
  logs : Otlp.Batch.Limits := {}
  limits : Otlp.Limits := {}
  /-- How often the server's metrics are exported; `0`: never. -/
  metrics_ms : Nat := 60000
  /-- How often the queues are looked at: an export that waits for time waits up to this late. -/
  tick_ms : Nat := 100
  client : Http.Client.Config := { timeout_ms := 10000 }

/-- `key=value` pairs separated by commas, as `OTEL_RESOURCE_ATTRIBUTES` and
`OTEL_EXPORTER_OTLP_HEADERS` write them. -/
def pairs (s : String) : Except String (List (String × String)) :=
  ((s.splitOn ",").filter (·.trimAscii.toString != "")).mapM fun pair =>
    match pair.splitOn "=" with
    | key :: value :: rest =>
      let key := key.trimAscii.toString
      if key.isEmpty then .error s!"an empty key in {pair}"
      else .ok (key, ("=".intercalate (value :: rest)).trimAscii.toString)
    | [] | [_] => .error s!"not key=value: {pair}"

open Environment in
/-- The exporter's configuration from OpenTelemetry's variables: none when
`OTEL_EXPORTER_OTLP_ENDPOINT` is not set. -/
def reader : Environment.Reader (Option Config) := do
  let collector ← field
    { name := "OTEL_EXPORTER_OTLP_ENDPOINT"
      doc := "The OpenTelemetry collector, http://host:port or https://host:port; unset, nothing is exported." }
    fun url => match Http.Client.Call.at url { method := .post, path := [] } with
      | some call => .ok call
      | none => .error "not http://host[:port] or https://host[:port]"
  let service ← get "OTEL_SERVICE_NAME" "lanes" (doc := "The service.name of what is exported.")
  let resource ← field
    { name := "OTEL_RESOURCE_ATTRIBUTES", doc := "More attributes of the process: key=value,…" }
    pairs
  let headers ← secret? "OTEL_EXPORTER_OTLP_HEADERS"
    (doc := "Headers sent with every export, key=value,…: a collector's key.")
  let headers ← match headers.map (pairs ·.reveal) with
    | some (.ok hs) => pure (hs.map fun (k, v) => (k.toLower, Secret.mk v))
    | some (.error why) => do complain "OTEL_EXPORTER_OTLP_HEADERS" (.invalid "…" why); pure []
    | none => pure []
  return collector.map fun collector =>
    { collector, service, resource := resource.getD [], headers }

/-- One signal's queue: the machine, and the export it emitted on a thread that does not send,
which the exporter's thread takes. -/
structure Queue (α : Type) where
  limits : Otlp.Batch.Limits
  state : IO.Ref (Otlp.Batch.State α)
  handed : IO.Ref (Option (Nat × List α))

def Queue.new {α : Type} (limits : Otlp.Batch.Limits) : BaseIO (Queue α) :=
  return { limits, state := ← IO.mkRef {}, handed := ← IO.mkRef none }

/-- `x` of about `bytes` bytes, queued or dropped, without waiting. -/
def Queue.add {α : Type} (q : Queue α) (x : α) (bytes : Nat) : BaseIO Unit := do
  let now_ms ← IO.monoMsNow
  if let some sent ← q.state.modifyGet fun s =>
      (Otlp.Batch.step q.limits s (.add x bytes now_ms)).swap then
    q.handed.set (some sent)

def Queue.dropped {α : Type} (q : Queue α) : BaseIO Nat := return (← q.state.get).dropped

structure Exporter where
  private mk ::
  config : Config
  private spans : Queue Otlp.Span
  private logs : Queue Otlp.LogRecord
  private source : IO.Ref (Option (BaseIO (List Metrics.Family)))
  private stopping : IO.Ref Bool
  private done : IO.Promise Unit

namespace Exporter

def resource (c : Config) : Otlp.Resource :=
  { attributes := ({ key := "service.name", value := .str c.service } :: c.resource.map fun (k, v) =>
      { key := k, value := .str v }) }

def scope : Otlp.Scope := { name := "lanes" }

def post (c : Config) (signal : String) (body : ByteArray) : Http.Client.Call :=
  { c.collector with request := {
      method := .post, path := ["v1", signal], body
      headers := [("content-type", "application/x-protobuf")] ++
        c.headers.map fun (k, v) => (k, v.reveal) } }

/-- The collector's answer; none when there is none, the client's error among them. -/
def exchange (c : Config) (signal : String) (body : ByteArray) : BaseIO (Option Http.Response) := do
  let run : IO (Option Http.Response) := do
    match ← IO.wait (← (Http.Client.exchange (post c signal body) c.client).asTask) with
    | .ok answer => return answer
    | .error e => throw e
  match ← run.toBaseIO with
  | .ok answer => return answer
  | .error _ => return none

/-- A turn of one queue on the exporter's thread: what was handed over, or what a tick at
`now_ms` emits, is sent, and the machine told what became of it. -/
def turn {α : Type} (c : Config) (q : Queue α) (signal : String) (body : List α → ByteArray)
    (now_ms : Nat) : BaseIO Unit := do
  let handed ← q.handed.modifyGet fun h => (h, none)
  let ticked ← q.state.modifyGet fun s => (Otlp.Batch.step q.limits s (.tick now_ms)).swap
  if let some (number, items) := handed <|> ticked then
    let answer ← exchange c signal (body items)
    let answered_ms ← IO.monoMsNow
    if let some next ← q.state.modifyGet fun s =>
        (Otlp.Batch.step q.limits s (.answered number (Http.Trace.classify answer) answered_ms)).swap then
      q.handed.set (some next)

/-- Every `bytes` an item is measured at: its texts, and room for its ids and numbers. -/
def spanBytes (s : Otlp.Span) : Nat :=
  s.name.utf8ByteSize + 64 + (s.attributes.map fun a => a.key.utf8ByteSize + 16 +
    match a.value with
    | .str v => v.utf8ByteSize
    | .bool _ | .int _ | .double _ => 8).sum

def recordBytes (r : Otlp.LogRecord) : Nat :=
  r.body.utf8ByteSize + 64 + (r.attributes.map fun a => a.key.utf8ByteSize + 16 +
    match a.value with
    | .str v => v.utf8ByteSize
    | .bool _ | .int _ | .double _ => 8).sum

/-- A span ended, within the limits, queued for export or dropped and counted: never waited for. -/
def record (e : Exporter) (s : Otlp.Span) : BaseIO Unit :=
  let s := s.bounded e.config.limits
  e.spans.add s (spanBytes s)

/-- A log record, queued for export or dropped and counted. -/
def log (e : Exporter) (r : Otlp.LogRecord) : BaseIO Unit :=
  e.logs.add r (recordBytes r)

/-- A sink of log lines that exports each line's record, beside writing it to `also`. A line that
is not a record (`Otlp.LogRecord.ofLine`) is only written. -/
def sink (e : Exporter) (also : Log.Sink := .stderr) : Log.Sink :=
  .call fun line => do
    also.write line
    if let some r := Otlp.LogRecord.ofLine (← Http.Ops.wallNs).toUInt64 line then e.log r

/-- Spans and log records dropped at the limits since the start. -/
def dropped (e : Exporter) : BaseIO (Nat × Nat) :=
  return (← e.spans.dropped, ← e.logs.dropped)

/-- What the server gives the exporter (`OpsConfig.telemetry`). -/
def telemetry (e : Exporter) : Http.Telemetry where
  span := e.record
  metrics source := e.source.set (some source)
  limits := e.config.limits

/-- Make `call` as a child of `parent`, the span of the request or job that makes it: its
`traceparent` names a span of the client's, which is recorded with what came back. -/
def call (e : Exporter) (parent : Trace.Parent) (call : Http.Client.Call)
    (config : Http.Client.Config) : Async (Option Http.Response) := do
  let fresh ← Http.Ops.freshSpan
  let start ← IO.monoNanosNow
  let start_ns ← Http.Ops.wallNs
  let call := { call with request := { call.request with
    headers := Http.Trace.outbound parent fresh.span call.request.headers } }
  let response ← Http.Client.exchange call config
  let end_ns := start_ns + ((← IO.monoNanosNow) - start)
  e.record (Http.Trace.clientSpan parent fresh.span call.request.method call.host
    (response.map (·.status)) start_ns.toUInt64 end_ns.toUInt64)
  return response

/-- Start the exporter's thread. -/
def start (c : Config) : IO Exporter := do
  let e : Exporter := {
    config := c, spans := ← Queue.new c.spans, logs := ← Queue.new c.logs
    source := ← IO.mkRef none, stopping := ← IO.mkRef false, done := ← IO.Promise.new }
  let start_ns ← Http.Ops.wallNs
  let res := resource c
  discard <| IO.asTask (prio := .dedicated) do
    let mut lastMetrics_ms ← IO.monoMsNow
    repeat
      let stopping ← e.stopping.get
      -- Past every interval at the stop, so that what is queued is sent once.
      let mono ← IO.monoMsNow
      let now_ms := if stopping then mono + 2 ^ 62 else mono
      turn c e.spans "traces" (Otlp.traces res scope) now_ms
      turn c e.logs "logs" (Otlp.logs res scope) now_ms
      if 0 < c.metrics_ms && (lastMetrics_ms + c.metrics_ms ≤ now_ms || stopping) then
        lastMetrics_ms := now_ms
        if let some source ← e.source.get then
          let body := Otlp.metrics res scope start_ns.toUInt64 (← Http.Ops.wallNs).toUInt64
            ((← source).map Otlp.Metric.ofFamily)
          discard <| exchange c "metrics" body
      if stopping then break
      IO.sleep c.tick_ms.toUInt32
    e.done.resolve ()
  return e

/-- Send what is queued, once, and stop the thread. -/
def stop (e : Exporter) : IO Unit := do
  e.stopping.set true
  IO.wait e.done.result!

end Exporter

end Lanes.Otel
