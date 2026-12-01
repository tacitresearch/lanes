/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Otlp.Batch
public import Lanes.Lib.Otlp.Trace
public import Lanes.Web.Http.Ops
public import Lanes.Db.Retry

/-!
The traces of HTTP, as pure functions: the span context a request carries in, the context of the
server's span for it, the request handed on with that context in its `traceparent` (so that what
it reaches, a store's call or a job it writes, is a child of it), the span itself, the header a
call to another service carries out, and what an exporter makes of a collector's answer.

The server's span continues the client's trace, as a child of the client's span
(`Trace.serving_trace`), or starts one; the request handed on names the server's span
(`Trace.parent?_withParent`).
-/

@[expose] public section

namespace Lanes.Http.Trace

open Lanes.Trace

/-- The span context a request carries in, read once: none when it carries none or one that is
not well formed. -/
def parent? (r : Request) : Option Parent :=
  (r.header? "traceparent").bind Parent.parse?

/-- The ids an exporter draws for a span, and for its trace when it starts one. -/
structure Fresh where
  trace : TraceId
  span : SpanId

/-- The context of the server's span: the client's trace and flags, or a new trace, sampled. -/
def serving (incoming : Option Parent) (fresh : Fresh) : Parent :=
  match incoming with
  | some p => { trace := p.trace, span := fresh.span, flags := p.flags }
  | none => { trace := fresh.trace, span := fresh.span, flags := 1 }

theorem serving_trace (p : Parent) (fresh : Fresh) :
    (serving (some p) fresh).trace = p.trace ∧ (serving (some p) fresh).span = fresh.span := by
  simp [serving]

def setHeader (name value : String) (headers : List (String × String)) : List (String × String) :=
  headers.filter (·.1 != name) ++ [(name, value)]

/-- The request with `traceparent` naming `p`, in place of what the client sent. -/
def withParent (p : Parent) (r : Request) : Request :=
  { r with headers := setHeader "traceparent" p.render r.headers }

theorem parent?_withParent (p : Parent) (r : Request) : parent? (withParent p r) = some p := by
  have : (withParent p r).header? "traceparent" = some p.render := by
    simp only [withParent, Request.header?, setHeader]
    rw [List.find?_append, List.find?_eq_none.mpr (by simp), Option.none_or]
    simp
  simp [parent?, this, Parent.parse?_render]

/-- A call to another service, as a child of `p`: `traceparent` names the client's span `span`. -/
def outbound (p : Parent) (span : SpanId) (headers : List (String × String)) :
    List (String × String) :=
  setHeader "traceparent" { p with span }.render headers

/-- The server's span of a request: its method, path and status, an error from `500` on. -/
def serverSpan (incoming : Option Parent) (ctx : Parent) (r : Request) (status : Nat)
    (start_ns end_ns : UInt64) : Otlp.Span :=
  { trace := ctx.trace, span := ctx.span, parent := incoming.map (·.span)
    name := Ops.methodName r.method, kind := .server, start_ns, end_ns
    attributes := [
      { key := "http.request.method", value := .str (Ops.methodName r.method) },
      { key := "url.path", value := .str (Ops.pathText r.path) },
      { key := "http.response.status_code", value := .int (Int64.ofNat status) }]
    status := if 500 ≤ status then { code := .error } else {} }

/-- The client's span of a call to another service, as a child of `p`. -/
def clientSpan (p : Parent) (span : SpanId) (method : Method) (host : String) (status : Option Nat)
    (start_ns end_ns : UInt64) : Otlp.Span :=
  { trace := p.trace, span, parent := some p.span, name := Ops.methodName method, kind := .client
    start_ns, end_ns
    attributes := [
      { key := "http.request.method", value := .str (Ops.methodName method) },
      { key := "server.address", value := .str host }] ++
      (status.map fun s => { key := "http.response.status_code", value := .int (Int64.ofNat s) }).toList
    status := match status with
      | some s => if 500 ≤ s then { code := .error } else {}
      | none => { code := .error, message := "no response" } }

/-- How a store's call ended, as the counts name it (`Db.Tally.outcomes`). -/
def outcome {A : Type} : Db.Result A → String
  | .committed _ => "committed"
  | .failed .conflict => "conflict"
  | .failed .unavailable => "unavailable"
  | .failed (.aborted _) => "aborted"
  | .failed (.error _) => "error"
  | .unknown => "unknown"

/-- The span of a store's call made for a request, as a child of the request's span `p`: the
kind of request the program names, and how it ended, an error unless it committed or aborted. -/
def storeSpan (p : Parent) (span : SpanId) (kind outcome : String) (start_ns end_ns : UInt64) :
    Otlp.Span :=
  { trace := p.trace, span, parent := some p.span, name := kind, kind := .client, start_ns, end_ns
    attributes := [{ key := "lanes.store.outcome", value := .str outcome }]
    status := if outcome == "committed" || outcome == "aborted" then {} else { code := .error } }

/-- The span of a job's attempt, as a child of the span `p` of the request whose transaction
wrote it. -/
def jobSpan (p : Parent) (span : SpanId) (name : String) (job run : Int64) (ok : Bool)
    (start_ns end_ns : UInt64) : Otlp.Span :=
  { trace := p.trace, span, parent := some p.span, name, kind := .consumer, start_ns, end_ns
    attributes := [{ key := "lanes.job.id", value := .int job },
      { key := "lanes.job.run", value := .int run }]
    status := if ok then {} else { code := .error } }

/-- What an exporter makes of the collector's answer to an export (OTLP/HTTP, "Failures"):
taken on `2xx`; tried again on `429`, `502`, `503`, `504` or no answer; never taken on any
other. -/
def classify : Option Response → Otlp.Batch.Outcome
  | none => .retry
  | some r =>
    if 200 ≤ r.status ∧ r.status < 300 then .ok
    else if r.status == 429 || r.status == 502 || r.status == 503 || r.status == 504 then .retry
    else .refused

end Lanes.Http.Trace
