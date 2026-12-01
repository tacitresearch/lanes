/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Metrics
public import Lanes.Lib.Otlp.Basic

/-!
Metrics, and the body of an OTLP/HTTP export of them: `ExportMetricsServiceRequest` of
`opentelemetry-proto`'s `metrics_service.proto` and `metrics.proto`, as Protocol Buffers.
`Metric.ofFamily` reads a family of the metrics page (`Lanes/Lib/Metrics.lean`): a counter is a
monotonic cumulative sum, a gauge a gauge, and a histogram a cumulative histogram whose buckets
count what each bound adds, so that an export and the page are the same counts.
-/

@[expose] public section

namespace Lanes.Otlp

open Lanes.Protobuf

inductive Number where
  | int (i : Int64)
  | double (f : Float)

structure NumberPoint where
  attributes : List Attribute := []
  value : Number

structure HistogramPoint where
  attributes : List Attribute := []
  count : UInt64
  sum : Float
  /-- One more than the bounds: what lies at or below each bound and not the one before, and
  what lies above the last. -/
  buckets : List UInt64
  bounds : List Float

inductive Data where
  | gauge (points : List NumberPoint)
  | sum (monotonic : Bool) (points : List NumberPoint)
  | histogram (points : List HistogramPoint)

structure Metric where
  name : String
  description : String := ""
  unit : String := ""
  data : Data

/-- `AGGREGATION_TEMPORALITY_CUMULATIVE`: each point counts from the start of the process. -/
def cumulative : UInt64 := 2

/-- A packed field of 64-bit values, left out when empty. -/
def packed64 (num : Nat) (vs : List UInt64) : List Field :=
  if vs.isEmpty then [] else [⟨num, .bytes ⟨(vs.flatMap fun v => le 8 v.toNat).toArray⟩⟩]

def NumberPoint.fields (start_ns time_ns : UInt64) (p : NumberPoint) : List Field :=
  fixed64 2 start_ns ++ fixed64 3 time_ns
    ++ (match p.value with
      | .double f => [⟨4, .fixed64 f.toBits⟩]
      | .int i => [⟨6, .fixed64 i.toUInt64⟩])
    ++ attrs 7 p.attributes

def HistogramPoint.fields (start_ns time_ns : UInt64) (p : HistogramPoint) : List Field :=
  fixed64 2 start_ns ++ fixed64 3 time_ns ++ fixed64 4 p.count ++ [⟨5, .fixed64 p.sum.toBits⟩]
    ++ packed64 6 p.buckets ++ packed64 7 (p.bounds.map Float.toBits) ++ attrs 9 p.attributes

def Metric.fields (start_ns time_ns : UInt64) (m : Metric) : List Field :=
  str 1 m.name ++ str 2 m.description ++ str 3 m.unit ++
    match m.data with
    | .gauge ps => msg 5 (ps.flatMap fun p => msg 1 (p.fields start_ns time_ns))
    | .sum monotonic ps =>
      msg 7 (ps.flatMap (fun p => msg 1 (p.fields start_ns time_ns)) ++ uvarint 2 cumulative
        ++ uvarint 3 (if monotonic then 1 else 0))
    | .histogram ps =>
      msg 9 (ps.flatMap (fun p => msg 1 (p.fields start_ns time_ns)) ++ uvarint 2 cumulative)

/-- The body of a `POST` to `/v1/metrics`: every point counts from `start_ns` to `time_ns`. -/
def metrics (resource : Resource) (scope : Scope) (start_ns time_ns : UInt64)
    (ms : List Metric) : ByteArray :=
  encode <| msg 1 <| msg 1 resource.fields ++
    msg 2 (msg 1 scope.fields ++ ms.flatMap fun m => msg 2 (m.fields start_ns time_ns))

/-! ## From the metrics page -/

/-- What each count adds to the one before: the cumulative buckets of a histogram of the page,
taken apart. -/
def increments : Nat → List Nat → List Nat
  | _, [] => []
  | prev, n :: ns => (n - prev) :: increments n ns

theorem sum_increments {prev : Nat} {ns : List Nat} (h : (prev :: ns).Pairwise (· ≤ ·)) :
    (increments prev ns).sum = ns.getLast?.getD prev - prev ∧ prev ≤ ns.getLast?.getD prev := by
  induction ns generalizing prev with
  | nil => simp [increments]
  | cons n ns ih =>
    obtain ⟨hall, hrest⟩ := List.pairwise_cons.mp h
    have hle : prev ≤ n := hall n (by simp)
    obtain ⟨hsum, hlast⟩ := ih hrest
    have hget : (n :: ns).getLast?.getD prev = ns.getLast?.getD n := by
      cases ns with
      | nil => simp
      | cons m ms =>
        rw [List.getLast?_cons_cons]
        cases hl : (m :: ms).getLast? with
        | none => simp at hl
        | some x => rfl
    simp only [increments, List.sum_cons, hsum, hget]
    omega

/-- With ascending bounds, the buckets of an export add up to the count of the histogram it is
read from. -/
theorem sum_increments_buckets {bounds : List Nat} (vs : List Nat)
    (sorted : bounds.Pairwise (· ≤ ·)) :
    (increments 0 (Metrics.Histogram.observeAll bounds vs).buckets).sum =
      (Metrics.Histogram.observeAll bounds vs).count := by
  have hp := Metrics.Histogram.buckets_pairwise vs sorted
  have hchain : (0 :: (Metrics.Histogram.observeAll bounds vs).buckets).Pairwise (· ≤ ·) :=
    List.pairwise_cons.mpr ⟨fun _ _ => Nat.zero_le _, hp⟩
  rw [(sum_increments hchain).1, Metrics.Histogram.buckets_getLast]
  simp

def scaled (scale n : Nat) : Float := Float.ofNat n / Float.ofNat (10 ^ scale)

def labels (ls : Metrics.Labels) : List Attribute :=
  ls.map fun (k, v) => { key := k, value := .str v }

def int64 (n : Nat) : Int64 := Int64.ofNat (min n (2 ^ 63 - 1))

def Metric.ofFamily (f : Metrics.Family) : Metric :=
  { name := f.name, description := f.help
    data := match f.series with
      | .counter ss => .sum true <| ss.map fun (ls, n) =>
        { attributes := labels ls
          value := if f.scale = 0 then .int (int64 n) else .double (scaled f.scale n) }
      | .gauge ss => .gauge <| ss.map fun (ls, v) =>
        { attributes := labels ls
          value := if f.scale = 0 then .int (Int64.ofInt v) else
            .double (if v < 0 then -scaled f.scale v.natAbs else scaled f.scale v.toNat) }
      | .histogram bounds ss => .histogram <| ss.map fun (ls, h) =>
        { attributes := labels ls, count := h.count.toUInt64, sum := scaled f.scale h.sum
          buckets := (increments 0 h.buckets).map Nat.toUInt64
          bounds := bounds.map (scaled f.scale) } }

end Lanes.Otlp
