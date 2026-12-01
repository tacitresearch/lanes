/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Metrics
public import Lanes.Lib.Otlp.Basic

/-! Metrics as OTLP's `ExportMetricsServiceRequest`, and the families of the metrics page as metrics. -/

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

/-- What each count adds to the one before: the page's cumulative buckets taken apart. -/
def increments : Nat → List Nat → List Nat
  | _, [] => []
  | prev, n :: ns => (n - prev) :: increments n ns

/-- The running sums from `acc`: what a reader of an export makes of its buckets. -/
def runningSums : Nat → List Nat → List Nat
  | _, [] => []
  | acc, n :: ns => (acc + n) :: runningSums (acc + n) ns

theorem runningSums_increments {prev : Nat} {ns : List Nat} (h : (prev :: ns).Pairwise (· ≤ ·)) :
    runningSums prev (increments prev ns) = ns := by
  induction ns generalizing prev with
  | nil => rfl
  | cons n ns ih =>
    obtain ⟨hall, hrest⟩ := List.pairwise_cons.mp h
    have hle : prev ≤ n := hall n (by simp)
    have : prev + (n - prev) = n := by omega
    simp only [increments, runningSums, this, ih hrest]

private theorem le_of_mem_increments {prev d : Nat} {ns : List Nat} (h : d ∈ increments prev ns) :
    ∃ b ∈ ns, d ≤ b := by
  induction ns generalizing prev with
  | nil => simp [increments] at h
  | cons n ns ih =>
    simp only [increments, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨n, by simp, by omega⟩
    · obtain ⟨b, hb, hd⟩ := ih h
      exact ⟨b, by simp [hb], hd⟩

/-- `n`, or the largest `UInt64` past it. -/
def saturate64 (n : Nat) : UInt64 := (min n (2 ^ 64 - 1)).toUInt64

/-- `v`, or the nearest `Int64` past either end. -/
def saturateInt64 (v : Int) : Int64 := Int64.ofInt (max (-2 ^ 63) (min v (2 ^ 63 - 1)))

theorem toNat_saturate64 {n : Nat} (h : n < 2 ^ 64) : (saturate64 n).toNat = n := by
  rw [saturate64, Nat.min_eq_left (by omega : n ≤ 2 ^ 64 - 1)]
  simp [Nat.mod_eq_of_lt h]

def scaled (scale n : Nat) : Float := Float.ofNat n / Float.ofNat (10 ^ scale)

def labels (ls : Metrics.Labels) : List Attribute :=
  ls.map fun (k, v) => { key := k, value := .str v }

def HistogramPoint.ofHistogram (scale : Nat) {bounds : List Nat} (ls : Metrics.Labels)
    (h : Metrics.Histogram bounds) : HistogramPoint :=
  { attributes := labels ls, count := saturate64 h.count, sum := scaled scale h.sum
    buckets := (increments 0 h.buckets).map saturate64, bounds := bounds.map (scaled scale) }

def Metric.ofFamily (f : Metrics.Family) : Metric :=
  { name := f.name, description := f.help
    data := match f.series with
      | .counter ss => .sum true <| ss.map fun (ls, n) =>
        { attributes := labels ls
          value := if f.scale = 0 then .int (saturateInt64 n) else .double (scaled f.scale n) }
      | .gauge ss => .gauge <| ss.map fun (ls, v) =>
        { attributes := labels ls
          value := if f.scale = 0 then .int (saturateInt64 v) else
            .double (if v < 0 then -scaled f.scale v.natAbs else scaled f.scale v.toNat) }
      | .histogram _ ss => .histogram <| ss.map fun (ls, h) => .ofHistogram f.scale ls h }

theorem ofFamily_histogram (name help : String) (scale : Nat) (bounds : List Nat)
    (ss : List (Metrics.Labels × Metrics.Histogram bounds)) :
    (Metric.ofFamily { name, help, scale, series := .histogram bounds ss }).data =
      .histogram (ss.map fun (ls, h) => .ofHistogram scale ls h) := rfl

/-- A histogram's export reads back as its buckets: their running sums are the page's cumulative
counts, for observations below `2 ^ 64` in number and ascending bounds. -/
theorem runningSums_ofHistogram {bounds : List Nat} (scale : Nat) (ls : Metrics.Labels)
    (vs : List Nat) (sorted : bounds.Pairwise (· ≤ ·)) (few : vs.length < 2 ^ 64) :
    runningSums 0 ((HistogramPoint.ofHistogram scale ls (Metrics.Histogram.observeAll bounds vs)).buckets.map
      UInt64.toNat) = (Metrics.Histogram.observeAll bounds vs).buckets ∧
    (HistogramPoint.ofHistogram scale ls (Metrics.Histogram.observeAll bounds vs)).count.toNat =
      vs.length := by
  let h := Metrics.Histogram.observeAll bounds vs
  have hp : h.buckets.Pairwise (· ≤ ·) := Metrics.Histogram.buckets_pairwise vs sorted
  have hcount : h.count = vs.length := by
    simp [h, Metrics.Histogram.observeAll_eq]
  have hle : ∀ b ∈ h.buckets, b ≤ h.count := by
    intro b hb
    simp only [Metrics.Histogram.buckets, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · have := hp
      simp only [Metrics.Histogram.buckets, List.pairwise_append] at this
      exact this.2.2 b hb h.count (by simp)
    · exact Nat.le_refl _
  have hchain : (0 :: h.buckets).Pairwise (· ≤ ·) :=
    List.pairwise_cons.mpr ⟨fun _ _ => Nat.zero_le _, hp⟩
  refine ⟨?_, ?_⟩
  · simp only [HistogramPoint.ofHistogram, List.map_map]
    rw [List.map_congr_left (g := id) fun d hd => by
      obtain ⟨b, hb, hd⟩ := le_of_mem_increments hd
      have := hle b hb
      simp only [Function.comp, id]
      exact toNat_saturate64 (by omega)]
    rw [List.map_id]
    exact runningSums_increments hchain
  · have hc : (Metrics.Histogram.observeAll bounds vs).count = vs.length := hcount
    simp only [HistogramPoint.ofHistogram]
    rw [hc, toNat_saturate64 few]

end Lanes.Otlp
