/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Tests.Web
import Tests.Gate
import Tests.Live

/-!
The exporter (`Lanes/Web/IO/Otel.lean`) against a fake collector, a server that keeps what it is
sent: a request's span continues the client's trace, the request handed on names it, a call out
is a child of its parent and the server it reaches a child of the call, metrics and log records
are exported, and a collector that refuses or is full makes the exporter drop and count, never
wait. Then the configuration read from the environment.
-/

namespace Tests.Otel

open Lanes Lanes.Http Std Std.Async Tests.Live

/-- What a collector was sent: the path and the body of each request. -/
abbrev Received := IO.Ref (Array (List String × List (String × String) × ByteArray))

/-- A server that answers every request `status` and keeps it. -/
def collector (received : Received) (status : Nat := 200) : IO Running :=
  Http.serve (.actors (Server.system Tests.Gate.echo) Tests.Gate.bridge)
    { port := 0, arrive := some fun r => do
        received.modify (·.push (r.path, r.headers, r.body))
        return .error { status } }

def sub (fs : List Protobuf.Field) (n : Nat) : List ByteArray :=
  fs.filterMap fun f => if f.num == n then
    match f.wire with
    | .bytes b => some b
    | _ => none
  else none

def read (b : ByteArray) : List Protobuf.Field := (Protobuf.read b).getD []

/-- A span as the collector reads it: trace, span and parent in hex, name and kind. -/
structure Seen where
  trace : String
  span : String
  parent : String
  name : String
  kind : Nat
  deriving DecidableEq, Repr

def seen (fs : List Protobuf.Field) : Seen :=
  let hex n := ((sub fs n).head?.map Bytes.hex).getD ""
  let kind := (fs.findSome? fun f => if f.num == 6 then
    match f.wire with
    | .varint k => some k.toNat
    | _ => none
    else none).getD 0
  let name := ((sub fs 5).head?.bind String.fromUTF8?).getD ""
  { trace := hex 1, span := hex 2, parent := hex 4, name, kind }

def spans (body : ByteArray) : List Seen :=
  (sub (read body) 1).flatMap fun rs => (sub (read rs) 2).flatMap fun ss =>
    (sub (read ss) 2).map fun sp => seen (read sp)

def p0 : String := "00-0af7651916cd43dd8448eb211c80319c-b7ad6b7169203331-01"

def hexOf (p : Lanes.Trace.Parent) : String × String :=
  (String.ofList (Lanes.Trace.hexOf 32 p.trace.val), String.ofList (Lanes.Trace.hexOf 16 p.span.val))

def config (port : UInt16) : Otel.Config :=
  { collector := { host := "127.0.0.1", port, request := { method := .post, path := [] } }
    service := "otel-test", spans := { interval_ms := 50 }, logs := { interval_ms := 50 }
    metrics_ms := 100, tick_ms := 10, client := { timeout_ms := 2000 } }

def linksTest : Async (List (String × Bool)) := do
  let received : Received ← IO.mkRef #[]
  let coll ← collector received
  let some cport := coll.port | return [("otel: the collector reports its port", false)]
  let e ← Otel.Exporter.start (config cport)
  let entered ← IO.mkRef (#[] : Array (Option String))
  let app ← Http.serve (.actors (Server.system Tests.Gate.echo) Tests.Gate.bridge)
    { port := 0, ops := { telemetry := some e.telemetry }
      arrive := some fun r => do entered.modify (·.push (r.header? "traceparent")); return .ok r }
  let some port := app.port | return [("otel: the app reports its port", false)]
  discard <| Tests.Web.fetch port "/orders" (headers := s!"traceparent: {p0}\r\n")
  discard <| Tests.Web.fetch port "/fresh"
  let some outer := Lanes.Trace.Parent.parse? p0 | return [("otel: W3C's example reads", false)]
  let called ← e.call outer { host := "127.0.0.1", port, request := { method := .get, path := ["out"] } }
    { timeout_ms := 2000 }
  (e.sink .off).write (Log.render { time_ms := 1, level := .warn, msg := "careful", requestId := some "r1" })
  for _ in [0:300] do
    let got ← received.get
    let traced := (got.filter (·.1 == ["v1", "traces"])).toList.flatMap (spans ·.2.2)
    if traced.length ≥ 4 && got.any (·.1 == ["v1", "logs"]) && got.any (·.1 == ["v1", "metrics"]) then
      break
    IO.sleep 10
  e.stop
  app.stop
  coll.stop
  let got ← received.get
  let traced := (got.filter (·.1 == ["v1", "traces"])).toList.flatMap (spans ·.2.2)
  let seen ← entered.get
  let (t0, s0) := hexOf outer
  let server := traced.filter (·.kind == 2)
  let first := server.find? fun s => s.trace == t0 && s.parent == s0
  let client := traced.find? (·.kind == 3)
  let entering := seen.toList.filterMap (·.bind Lanes.Trace.Parent.parse?)
  return [
    ("otel: a request's span continues the client's trace as a child of the client's span",
      first.isSome && first.map (·.name) == some "GET"),
    ("otel: the request handed on names the server's span",
      first.any fun f => entering.any fun p => hexOf p == (f.trace, f.span)),
    ("otel: a request with no traceparent starts a trace, and its span has no parent",
      server.any fun s => s.trace != t0 && s.parent == ""),
    ("otel: a call out is a child of its parent, and the server it reaches a child of the call",
      called.isSome && client.any (fun c => c.trace == t0 && c.parent == s0)
        && client.any fun c => server.any fun s => s.parent == c.span && s.trace == t0),
    ("otel: exports are protobuf, with the service's metrics and log records",
      got.all (·.2.1.contains ("content-type", "application/x-protobuf"))
        && got.any (·.1 == ["v1", "metrics"]) && got.any (·.1 == ["v1", "logs"])) ]

/-- A collector that answers `503`: one span is tried `maxRetries + 1` times, then dropped and
counted; and spans past the queue are dropped at once, never waited for. -/
def refusedTest : Async (List (String × Bool)) := do
  let received : Received ← IO.mkRef #[]
  let coll ← collector received 503
  let some cport := coll.port | return [("otel: the collector reports its port", false)]
  let some outer := Lanes.Trace.Parent.parse? p0 | return [("otel: W3C's example reads", false)]
  let span : Otlp.Span := { trace := outer.trace, span := outer.span, name := "s", start_ns := 1, end_ns := 2 }
  let once ← Otel.Exporter.start { config cport with
    spans := { maxBatch := 1, interval_ms := 20, maxRetries := 1, backoff_ms := 10 } }
  once.record span
  for _ in [0:300] do
    if (← once.dropped).1 ≥ 1 then break
    IO.sleep 10
  once.stop
  let posts := (← received.get).filter (·.1 == ["v1", "traces"])
  let sameSpan := posts.all fun p => (spans p.2.2).map (·.span) == [(hexOf outer).2]
  let (onceDropped, _) ← once.dropped
  let full ← Otel.Exporter.start { config cport with
    spans := { maxBatch := 2, maxQueue := 100, interval_ms := 20, maxRetries := 1, backoff_ms := 10 } }
  let start ← IO.monoMsNow
  for _ in [0:10000] do full.record span
  let took_ms := (← IO.monoMsNow) - start
  full.stop
  coll.stop
  let (dropped, _) ← full.dropped
  return [
    ("otel: a span refused with 503 is tried again once, then dropped and counted",
      posts.size == 2 && sameSpan && onceDropped == 1),
    ("otel: spans past the queue are dropped and counted, without waiting",
      dropped ≥ 9900 && took_ms < 2000) ]

def wide : Otlp.Span where
  trace := ⟨1, by decide, by decide⟩
  span := ⟨1, by decide, by decide⟩
  name := "abcdef"
  start_ns := 0
  end_ns := 0
  attributes := (List.range 5).map fun i => { key := s!"k{i}", value := .str "vvvvvv" }

/-! ## A request, its store's call, and the job its transaction wrote -/

def jobsQueue : Db.Jobs.Queue String :=
  { name := "otel_jobs", payload := { encode := id, decode := some, decode_encode := fun _ => rfl } }

def jobsConfig : Db.Worker.Config Bool :=
  { jobs := { batch_max := 4, attempts_max := 3, lease_ms := 2000, backoff_ms := 10 }
    attempt_ms := 1000, claim_ms := 1000
    classify := fun ok => if ok then .ok else .retry "refused" }

/-- The application enqueues a job whose work is the `traceparent` its request was handed on with. -/
def jobsHandler : Db.Handler (String ⊕ Db.Jobs.Req) (Db.Jobs.Queue.Enqueued ⊕ Db.Jobs.Ans String) :=
  Db.Jobs.beside { ids := 1, txnAt := fun c work => jobsQueue.enqueue (c.id 0) work work 0 }
    (jobsQueue.handler jobsConfig.jobs)

def jobsProgram : Db.Program (String ⊕ Db.Jobs.Req) (Db.Jobs.Queue.Enqueued ⊕ Db.Jobs.Ans String) :=
  { schema := [jobsQueue.table], handler := jobsHandler
    queries := Db.Jobs.besideQueries (fun _ => none) (jobsQueue.queries jobsConfig.jobs)
    kind := fun
      | .inl _ => "enqueue"
      | .inr _ => "jobs" }

def jobsBridge : Bridge (Db.Relay.sig (String ⊕ Db.Jobs.Req) (Db.Jobs.Queue.Enqueued ⊕ Db.Jobs.Ans String)) where
  decode id r := .ok (.request id (.inl ((r.header? "traceparent").getD "")))
  encode
    | .answered id _ => some (id, .text "ok")
    | .failed id => some (id, .text "failed" 503)
    | .unknown id => some (id, .text "unknown" 503)
    | .call _ => none

def jobsTest : Async (List (String × Bool)) := do
  let received : Received ← IO.mkRef #[]
  let coll ← collector received
  let some cport := coll.port | return [("otel: the collector reports its port", false)]
  let e ← Otel.Exporter.start (config cport)
  let store ← Db.Memory.Database.new
  let .ok started ← Http.start store jobsProgram | return [("otel: the program starts", false)]
  let app ← Http.serve (Http.App.store started jobsBridge)
    { port := 0, ops := { telemetry := some e.telemetry } }
  let some port := app.port | return [("otel: the app reports its port", false)]
  let performed ← IO.mkRef 0
  let worker ← Db.Worker.start jobsConfig jobsQueue started.calls rfl
    (fun _ _ _ => do performed.modify (· + 1); return some true) (poll_ms := 20)
    (telemetry := some e.telemetry) (trace := Lanes.Trace.Parent.parse?)
  let answered ← Tests.Web.fetch port "/orders" "POST" (headers := s!"traceparent: {p0}\r\n")
  let some outer := Lanes.Trace.Parent.parse? p0 | return [("otel: W3C's example reads", false)]
  let (t0, s0) := hexOf outer
  let traced : IO (List Seen) := do
    return ((← received.get).filter (·.1 == ["v1", "traces"])).toList.flatMap (spans ·.2.2)
  for _ in [0:300] do
    if ((← traced).filter (·.trace == t0)).length ≥ 3 then break
    IO.sleep 10
  worker.stop
  app.stop
  e.stop
  coll.stop
  let all ← traced
  let request := all.find? fun s => s.kind == 2 && s.trace == t0 && s.parent == s0
  let store := all.find? fun s => s.kind == 3 && s.name == "enqueue"
  let job := all.find? fun s => s.kind == 5
  return [
    ("otel: the request is answered and its job performed",
      answered.startsWith "HTTP/1.1 200" && (← performed.get) ≥ 1),
    ("otel: the store's call is a span, a child of the request's",
      request.any fun r => store.any fun c => c.parent == r.span && c.trace == t0),
    ("otel: the job its transaction wrote is a span, a child of the request's, in the same trace",
      request.any fun r => job.any fun j => j.parent == r.span && j.trace == t0) ]

def environmentTests : List (String × Bool) :=
  let read (vars : Environment.Vars) := Environment.read Otel.reader vars
  [ ("otel: no endpoint is no exporter", match read [] with | .ok none => true | _ => false),
    ("otel: the endpoint, service, resource and headers are read",
      match read [("OTEL_EXPORTER_OTLP_ENDPOINT", "https://collector.example:4318"),
          ("OTEL_SERVICE_NAME", "shop"), ("OTEL_RESOURCE_ATTRIBUTES", "deployment.environment=prod, team = a"),
          ("OTEL_EXPORTER_OTLP_HEADERS", "X-Key=s3cret=1")] with
      | .ok (some c) => c.collector.host == "collector.example" && c.collector.port == 4318
          && c.collector.scheme == .https && c.service == "shop"
          && c.resource == [("deployment.environment", "prod"), ("team", "a")]
          && c.headers.map (fun (k, v) => (k, v.reveal)) == [("x-key", "s3cret=1")]
      | _ => false),
    ("otel: an endpoint's path is kept, and the signals' paths appended to it",
      match read [("OTEL_EXPORTER_OTLP_ENDPOINT", "https://gateway.example/otlp")] with
      | .ok (some c) => c.base == ["otlp"] && (Otel.Exporter.post c "traces" .empty).request.path
          == ["otlp", "v1", "traces"] && c.collector.port == 443
      | _ => false),
    ("otel: header values are percent-decoded",
      match read [("OTEL_EXPORTER_OTLP_ENDPOINT", "http://c:4318"),
          ("OTEL_EXPORTER_OTLP_HEADERS", "Authorization=Basic%20eHk=")] with
      | .ok (some c) => c.headers.map (fun (k, v) => (k, v.reveal)) == [("authorization", "Basic eHk=")]
      | _ => false),
    ("otel: headers not key=value are refused, and the complaint holds none of them",
      match read [("OTEL_EXPORTER_OTLP_ENDPOINT", "http://c:4318"),
          ("OTEL_EXPORTER_OTLP_HEADERS", "api-key=abc,s3cretpart")] with
      | .error problems => !(problems.any fun p => (p.render.splitOn "s3cret").length > 1)
      | .ok _ => false),
    ("otel: an endpoint with a query is refused",
      (read [("OTEL_EXPORTER_OTLP_ENDPOINT", "http://c:4318/?x=1")]).toOption.isNone),
    ("otel: a collector's answer is taken, tried again or refused",
      Trace.classify (some { status := 200 }) == .ok && Trace.classify none == .retry
        && Trace.classify (some { status := 503 }) == .retry
        && Trace.classify (some { status := 429 }) == .retry
        && Trace.classify (some { status := 400 }) == .refused),
    ("otel: a span past its limits keeps the first attributes and counts the rest",
      let b := wide.bounded { attributes_max := 3, text_max := 4 }
      b.attributes.length == 3 && b.droppedAttributes == 2 && b.name == "abcd"
        && b.attributes.all fun a => match a.value with
          | .str v => v == "vvvv"
          | _ => false) ]

def live : Async (List (String × Bool)) := do
  return (← linksTest) ++ (← refusedTest) ++ (← jobsTest)

end Tests.Otel
