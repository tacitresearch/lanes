/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Encoding.Protobuf
public import Lanes.Lib.Trace.Context

/-!
What every OTLP message shares, as `opentelemetry-proto`'s `common.proto` and `resource.proto`
define it: an attribute's value, an attribute, a resource and an instrumentation scope, written
as Protocol Buffers fields. A field of proto3 whose value is its default is not written, and the
fields are in the order of their numbers, as the reference serializer writes them.
-/

@[expose] public section

namespace Lanes.Otlp

open Lanes.Protobuf

/-- An attribute's value: one of `AnyValue`'s scalars. -/
inductive Value where
  | str (s : String)
  | bool (b : Bool)
  | int (i : Int64)
  | double (f : Float)

structure Attribute where
  key : String
  value : Value

/-- Of the process that sends: `service.name` and the like. -/
structure Resource where
  attributes : List Attribute := []

structure Scope where
  name : String := ""
  version : String := ""

/-! The fields, each left out at its default. -/

def str (num : Nat) (s : String) : List Field :=
  if s.isEmpty then [] else [⟨num, .bytes s.toUTF8⟩]

def raw (num : Nat) (b : ByteArray) : List Field :=
  if b.size == 0 then [] else [⟨num, .bytes b⟩]

def uvarint (num : Nat) (n : UInt64) : List Field :=
  if n == 0 then [] else [⟨num, .varint n⟩]

def fixed64 (num : Nat) (n : UInt64) : List Field :=
  if n == 0 then [] else [⟨num, .fixed64 n⟩]

/-- A message field, written whatever it holds. -/
def msg (num : Nat) (fields : List Field) : List Field := [⟨num, .bytes (encode fields)⟩]

/-- `n` in `k` bytes, most significant first. -/
def bigEndian (k n : Nat) : ByteArray := ⟨(le k n).reverse.toArray⟩

def traceId (t : Trace.TraceId) : ByteArray := bigEndian 16 t.val

def spanId (s : Trace.SpanId) : ByteArray := bigEndian 8 s.val

def Value.fields : Value → List Field
  | .str s => [⟨1, .bytes s.toUTF8⟩]
  | .bool b => [⟨2, .varint (if b then 1 else 0)⟩]
  | .int i => [⟨3, .varint i.toUInt64⟩]
  | .double f => [⟨4, .fixed64 f.toBits⟩]

def Attribute.fields (a : Attribute) : List Field :=
  str 1 a.key ++ msg 2 a.value.fields

def attrs (num : Nat) (as : List Attribute) : List Field :=
  as.flatMap fun a => msg num a.fields

def Resource.fields (r : Resource) : List Field := attrs 1 r.attributes

def Scope.fields (s : Scope) : List Field := str 1 s.name ++ str 2 s.version

end Lanes.Otlp
