/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Otlp.Basic

/-!
Spans, and the body of an OTLP/HTTP export of them: `ExportTraceServiceRequest` of
`opentelemetry-proto`'s `trace_service.proto` and `trace.proto`, as Protocol Buffers. One export is
one resource and one scope, the process and Lanes. A span's events and links are not written.
-/

@[expose] public section

namespace Lanes.Otlp

open Lanes.Protobuf

inductive Kind where
  | internal | server | client | producer | consumer
  deriving DecidableEq, Repr, Inhabited

def Kind.code : Kind → UInt64
  | .internal => 1
  | .server => 2
  | .client => 3
  | .producer => 4
  | .consumer => 5

inductive Code where
  | unset | ok | error
  deriving DecidableEq, Repr

def Code.code : Code → UInt64
  | .unset => 0
  | .ok => 1
  | .error => 2

structure Status where
  code : Code := .unset
  message : String := ""
  deriving DecidableEq, Repr

structure Span where
  trace : Trace.TraceId
  span : Trace.SpanId
  traceState : String := ""
  parent : Option Trace.SpanId := none
  name : String
  kind : Kind := .internal
  start_ns : UInt64
  end_ns : UInt64
  attributes : List Attribute := []
  /-- Attributes the limits left out. -/
  droppedAttributes : UInt32 := 0
  status : Status := {}

def Status.fields (s : Status) : List Field := str 2 s.message ++ uvarint 3 s.code.code

def Span.fields (s : Span) : List Field :=
  raw 1 (traceId s.trace) ++ raw 2 (spanId s.span) ++ str 3 s.traceState
    ++ (match s.parent with | some p => raw 4 (spanId p) | none => [])
    ++ str 5 s.name ++ uvarint 6 s.kind.code ++ fixed64 7 s.start_ns ++ fixed64 8 s.end_ns
    ++ attrs 9 s.attributes ++ uvarint 10 s.droppedAttributes.toUInt64
    ++ (if s.status == {} then [] else msg 15 s.status.fields)

/-- The body of a `POST` to `/v1/traces`. -/
def traces (resource : Resource) (scope : Scope) (spans : List Span) : ByteArray :=
  encode <| msg 1 <| msg 1 resource.fields ++
    msg 2 (msg 1 scope.fields ++ spans.flatMap fun s => msg 2 s.fields)

end Lanes.Otlp
