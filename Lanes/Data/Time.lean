/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Int64
public import Lanes.Lib.Encoding.Json.Classes

/-!
# Typed wall time (`Instant`) and time spans (`Duration`)

`Instant` is a point in time in milliseconds since the Unix epoch (`1970-01-01T00:00:00Z`), stored
as `Int64`. `Duration` is a signed millisecond span (`Int64`) for timeouts, leases, TTLs, and
differences between instants.

Keeping the two types distinct makes unit-mixing and nonsensical arithmetic (`Instant + Instant`)
compile-time type errors:
- shift an instant by a duration: `t + d : Instant`, `t - d : Instant`
- measure the span between two instants: `a - b : Duration`
- combine or scale durations: `d₁ + d₂`, `d₁ - d₂`, `-d`, `n * d`
- overflow-safe arithmetic: `checkedAdd`/`checkedSub`/`checkedDiff`/`checkedScale` (returns `Option`)
  and `saturatingAdd`/`saturatingSub`/`saturatingDiff`/`saturatingScale` (clamps to `Int64` bounds)

Both types implement `ToJson`, `FromJson`, `LawfulJson`, `NonNullJson`, `PlainJson`, and
(in `Lanes.Db.Columns`) `Db.Scalar` and `Db.Int64Scalar`, so they can be used directly in
`lanes_data` row columns, JSON payloads, config records, and `DbM` queries (`DbM.now`).
-/

@[expose] public section

namespace Lanes

/-- Checked conversion from `Int` to `Int64`, returning `none` on overflow or underflow. -/
def checkedInt64 (n : Int) : Option Int64 :=
  if Int64.minValue.toInt ≤ n ∧ n ≤ Int64.maxValue.toInt then
    some (Int64.ofInt n)
  else
    none

/-- Saturating conversion from `Int` to `Int64`, clamping to `[Int64.minValue, Int64.maxValue]`. -/
def clampInt64 (n : Int) : Int64 :=
  if n < Int64.minValue.toInt then Int64.minValue
  else if Int64.maxValue.toInt < n then Int64.maxValue
  else Int64.ofInt n

/-- A signed span of time in milliseconds (`Int64`).
Use `Duration` for timeouts, leases, TTLs, backoff windows, and differences between two
`Instant`s (`a - b`). Distinct from `Instant` so adding two timestamps is a compile-time
type error. -/
structure Duration where
  ms : Int64
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- A point in time in milliseconds since the Unix epoch (`1970-01-01T00:00:00Z`), stored as
`Int64`. Distinct from `Duration` so `Instant + Instant` is a compile-time type error; shift an
`Instant` by a `Duration` (`t + d`, `t - d`) and measure the span between two instants with
`a - b : Duration`. -/
structure Instant where
  ms : Int64
  deriving DecidableEq, Repr, Hashable, Inhabited

namespace Duration

/-- Zero duration (`0ms`). -/
def zero : Duration := ⟨0⟩

/-- Construct a `Duration` from signed milliseconds. -/
def ofMs (ms : Int64) : Duration := ⟨ms⟩

/-- Construct a `Duration` from a natural number of milliseconds (wrapping modulo `2^64`). -/
def ofNatMs (ms : Nat) : Duration := ⟨Int64.ofNat ms⟩

/-- Construct a `Duration` from whole seconds (`s * 1000` ms). -/
def ofSeconds (s : Int64) : Duration := ⟨s * 1000⟩

/-- Construct a `Duration` from whole minutes (`m * 60_000` ms). -/
def ofMinutes (m : Int64) : Duration := ⟨m * 60000⟩

/-- Construct a `Duration` from whole hours (`h * 3_600_000` ms). -/
def ofHours (h : Int64) : Duration := ⟨h * 3600000⟩

/-- Construct a `Duration` from whole days (`d * 86_400_000` ms). -/
def ofDays (d : Int64) : Duration := ⟨d * 86400000⟩

/-- Parse a unit-tagged duration string such as `"500ms"`, `"30s"`, `"5m"`, `"2h"`, or `"1d"`
(leading `-` allowed). Rejects bare numbers without units and rejects values that overflow `Int64`
milliseconds. -/
def parse? (s : String) : Option Duration := do
  let s := s.trimAscii.toString
  let (numStr, mult) ←
    if s.endsWith "ms" then some ((s.dropEnd 2).toString, (1 : Int))
    else if s.endsWith "s" then some ((s.dropEnd 1).toString, (1000 : Int))
    else if s.endsWith "m" then some ((s.dropEnd 1).toString, (60000 : Int))
    else if s.endsWith "h" then some ((s.dropEnd 1).toString, (3600000 : Int))
    else if s.endsWith "d" then some ((s.dropEnd 1).toString, (86400000 : Int))
    else none
  let n ← numStr.toInt?
  let ms ← checkedInt64 (n * mult)
  some ⟨ms⟩

/-- Whole seconds (truncating toward zero). -/
def toSeconds (d : Duration) : Int64 := d.ms / 1000

/-- Non-negative milliseconds, clamping negative durations to `0`. -/
def toNatMs (d : Duration) : Nat := d.ms.toNatClampNeg

/-- Non-negative whole seconds, clamping negative durations to `0`. -/
def toNatSeconds (d : Duration) : Nat := d.toNatMs / 1000

/-- Negate a duration (wrapping modulo `2^64`). -/
def neg (d : Duration) : Duration := ⟨-d.ms⟩

/-- Add two durations (wrapping modulo `2^64`). -/
def add (a b : Duration) : Duration := ⟨a.ms + b.ms⟩

/-- Subtract two durations (wrapping modulo `2^64`). -/
def sub (a b : Duration) : Duration := ⟨a.ms - b.ms⟩

/-- Scale a duration by a natural number (wrapping modulo `2^64`). -/
def scale (n : Nat) (d : Duration) : Duration := ⟨Int64.ofNat n * d.ms⟩

/-- Checked negation, returning `none` if `-d.ms` overflows `Int64` (i.e. `d.ms = Int64.minValue`). -/
def checkedNeg (d : Duration) : Option Duration :=
  Duration.mk <$> checkedInt64 (-d.ms.toInt)

/-- Checked addition, returning `none` on `Int64` overflow or underflow. -/
def checkedAdd (a b : Duration) : Option Duration :=
  Duration.mk <$> checkedInt64 (a.ms.toInt + b.ms.toInt)

/-- Checked subtraction, returning `none` on `Int64` overflow or underflow. -/
def checkedSub (a b : Duration) : Option Duration :=
  Duration.mk <$> checkedInt64 (a.ms.toInt - b.ms.toInt)

/-- Checked scaling by a natural number, returning `none` on `Int64` overflow or underflow. -/
def checkedScale (n : Nat) (d : Duration) : Option Duration :=
  Duration.mk <$> checkedInt64 ((n : Int) * d.ms.toInt)

/-- Saturating negation, clamping `-Int64.minValue` to `Int64.maxValue`. -/
def saturatingNeg (d : Duration) : Duration := ⟨clampInt64 (-d.ms.toInt)⟩

/-- Saturating addition, clamping to `[Int64.minValue, Int64.maxValue]`. -/
def saturatingAdd (a b : Duration) : Duration := ⟨clampInt64 (a.ms.toInt + b.ms.toInt)⟩

/-- Saturating subtraction, clamping to `[Int64.minValue, Int64.maxValue]`. -/
def saturatingSub (a b : Duration) : Duration := ⟨clampInt64 (a.ms.toInt - b.ms.toInt)⟩

/-- Saturating scaling by a natural number, clamping to `[Int64.minValue, Int64.maxValue]`. -/
def saturatingScale (n : Nat) (d : Duration) : Duration := ⟨clampInt64 ((n : Int) * d.ms.toInt)⟩

instance : Ord Duration := ⟨fun a b => compare a.ms b.ms⟩
instance : LT Duration := ⟨fun a b => a.ms < b.ms⟩
instance : LE Duration := ⟨fun a b => a.ms ≤ b.ms⟩
instance (a b : Duration) : Decidable (a < b) := inferInstanceAs (Decidable (a.ms < b.ms))
instance (a b : Duration) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.ms ≤ b.ms))
instance : Add Duration := ⟨Duration.add⟩
instance : Sub Duration := ⟨Duration.sub⟩
instance : Neg Duration := ⟨Duration.neg⟩
instance : HMul Nat Duration Duration := ⟨Duration.scale⟩
instance : HMul Duration Nat Duration := ⟨fun d n => Duration.scale n d⟩
instance : ToString Duration := ⟨fun d => s!"{d.ms}ms"⟩

instance : ToJson Duration := ⟨fun d => toJson d.ms⟩
instance : FromJson Duration := ⟨fun j => Duration.mk <$> fromJson? j⟩

instance : LawfulJson Duration where
  fromJson?_toJson d := by
    change (Duration.mk <$> (fromJson? (toJson d.ms) : Except String Int64)) = .ok d
    rw [fromJson?_toJson]
    rfl

instance : NonNullJson Duration := ⟨fun _ => nofun⟩

instance : PlainJson Duration := ⟨fun d => toJson_plain d.ms⟩

@[ext] theorem ext {a b : Duration} (h : a.ms = b.ms) : a = b := by
  cases a; cases b; cases h; rfl

@[simp] theorem zero_ms : Duration.zero.ms = 0 := rfl
@[simp] theorem ofMs_ms (ms : Int64) : (Duration.ofMs ms).ms = ms := rfl
@[simp] theorem ofNatMs_ms (ms : Nat) : (Duration.ofNatMs ms).ms = Int64.ofNat ms := rfl
@[simp] theorem ofSeconds_ms (s : Int64) : (Duration.ofSeconds s).ms = s * 1000 := rfl
@[simp] theorem ofMinutes_ms (m : Int64) : (Duration.ofMinutes m).ms = m * 60000 := rfl
@[simp] theorem ofHours_ms (h : Int64) : (Duration.ofHours h).ms = h * 3600000 := rfl
@[simp] theorem ofDays_ms (d : Int64) : (Duration.ofDays d).ms = d * 86400000 := rfl
@[simp] theorem add_ms (a b : Duration) : (a + b).ms = a.ms + b.ms := rfl
@[simp] theorem sub_ms (a b : Duration) : (a - b).ms = a.ms - b.ms := rfl
@[simp] theorem neg_ms (d : Duration) : (-d).ms = -d.ms := rfl
@[simp] theorem scale_ms (n : Nat) (d : Duration) : (n * d).ms = Int64.ofNat n * d.ms := rfl
@[simp] theorem scale_right_ms (d : Duration) (n : Nat) : (d * n).ms = Int64.ofNat n * d.ms := rfl
@[simp] theorem lt_iff (a b : Duration) : a < b ↔ a.ms < b.ms := Iff.rfl
@[simp] theorem le_iff (a b : Duration) : a ≤ b ↔ a.ms ≤ b.ms := Iff.rfl
@[simp] theorem compare_eq (a b : Duration) : compare a b = compare a.ms b.ms := rfl
@[simp] theorem toJson_eq (d : Duration) : toJson d = .num d.ms.toInt := rfl

@[simp] theorem add_zero (d : Duration) : d + Duration.zero = d := by
  apply ext; simp

@[simp] theorem zero_add (d : Duration) : Duration.zero + d = d := by
  apply ext; simp

@[simp] theorem sub_zero (d : Duration) : d - Duration.zero = d := by
  apply ext; simp

@[simp] theorem sub_self (d : Duration) : d - d = Duration.zero := by
  apply ext; simp

@[simp] theorem zero_mul (d : Duration) : (0 : Nat) * d = Duration.zero := by
  apply ext; simp

@[simp] theorem one_mul (d : Duration) : (1 : Nat) * d = d := by
  apply ext; simp

theorem add_comm (a b : Duration) : a + b = b + a := by
  apply ext; exact Int64.add_comm a.ms b.ms

theorem add_assoc (a b c : Duration) : (a + b) + c = a + (b + c) := by
  apply ext; exact Int64.add_assoc a.ms b.ms c.ms

theorem le_refl (a : Duration) : a ≤ a := Int64.le_refl a.ms

theorem le_trans {a b c : Duration} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c :=
  Int64.le_trans hab hbc

theorem le_antisymm {a b : Duration} (hab : a ≤ b) (hba : b ≤ a) : a = b :=
  ext (Int64.le_antisymm hab hba)

theorem lt_irrefl (a : Duration) : ¬ (a < a) := @Int64.lt_irrefl a.ms

theorem lt_trans {a b c : Duration} (hab : a < b) (hbc : b < c) : a < c :=
  Int64.lt_trans hab hbc

theorem le_of_lt {a b : Duration} (h : a < b) : a ≤ b := Int64.le_of_lt h

theorem not_lt {a b : Duration} : ¬ (a < b) ↔ b ≤ a := Int64.not_lt

end Duration

namespace Instant

/-- Unix epoch (`1970-01-01T00:00:00Z`, `0` ms). -/
def zero : Instant := ⟨0⟩

/-- Construct an `Instant` from signed epoch milliseconds. -/
def ofMs (ms : Int64) : Instant := ⟨ms⟩

/-- Construct an `Instant` from a natural number of epoch milliseconds (wrapping modulo `2^64`). -/
def ofNatMs (ms : Nat) : Instant := ⟨Int64.ofNat ms⟩

/-- Construct an `Instant` from whole epoch seconds (`s * 1000` ms). -/
def ofSeconds (s : Int64) : Instant := ⟨s * 1000⟩

/-- Whole seconds since the Unix epoch (truncating toward zero). -/
def toSeconds (t : Instant) : Int64 := t.ms / 1000

/-- Non-negative epoch milliseconds, clamping pre-epoch instants to `0`. -/
def toNatMs (t : Instant) : Nat := t.ms.toNatClampNeg

/-- Non-negative whole epoch seconds, clamping pre-epoch instants to `0`. -/
def toNatSeconds (t : Instant) : Nat := t.toNatMs / 1000

/-- Advance an instant by a duration (wrapping modulo `2^64`). -/
def add (t : Instant) (d : Duration) : Instant := ⟨t.ms + d.ms⟩

/-- Shift an instant backwards by a duration (wrapping modulo `2^64`). -/
def sub (t : Instant) (d : Duration) : Instant := ⟨t.ms - d.ms⟩

/-- Signed duration from `b` to `a` (`a.ms - b.ms`, wrapping modulo `2^64`). -/
def diff (a b : Instant) : Duration := ⟨a.ms - b.ms⟩

/-- Checked addition of a duration, returning `none` on `Int64` overflow or underflow. -/
def checkedAdd (t : Instant) (d : Duration) : Option Instant :=
  Instant.mk <$> checkedInt64 (t.ms.toInt + d.ms.toInt)

/-- Checked subtraction of a duration, returning `none` on `Int64` overflow or underflow. -/
def checkedSub (t : Instant) (d : Duration) : Option Instant :=
  Instant.mk <$> checkedInt64 (t.ms.toInt - d.ms.toInt)

/-- Checked signed difference `a - b`, returning `none` on `Int64` overflow or underflow. -/
def checkedDiff (a b : Instant) : Option Duration :=
  Duration.mk <$> checkedInt64 (a.ms.toInt - b.ms.toInt)

/-- Saturating addition of a duration, clamping to `[Int64.minValue, Int64.maxValue]`. -/
def saturatingAdd (t : Instant) (d : Duration) : Instant :=
  ⟨clampInt64 (t.ms.toInt + d.ms.toInt)⟩

/-- Saturating subtraction of a duration, clamping to `[Int64.minValue, Int64.maxValue]`. -/
def saturatingSub (t : Instant) (d : Duration) : Instant :=
  ⟨clampInt64 (t.ms.toInt - d.ms.toInt)⟩

/-- Saturating signed difference `a - b`, clamping to `[Int64.minValue, Int64.maxValue]`. -/
def saturatingDiff (a b : Instant) : Duration :=
  ⟨clampInt64 (a.ms.toInt - b.ms.toInt)⟩

instance : Ord Instant := ⟨fun a b => compare a.ms b.ms⟩
instance : LT Instant := ⟨fun a b => a.ms < b.ms⟩
instance : LE Instant := ⟨fun a b => a.ms ≤ b.ms⟩
instance (a b : Instant) : Decidable (a < b) := inferInstanceAs (Decidable (a.ms < b.ms))
instance (a b : Instant) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.ms ≤ b.ms))
instance : HAdd Instant Duration Instant := ⟨Instant.add⟩
instance : HSub Instant Duration Instant := ⟨Instant.sub⟩
instance : HSub Instant Instant Duration := ⟨Instant.diff⟩
instance : ToString Instant := ⟨fun t => s!"{t.ms}"⟩

instance : ToJson Instant := ⟨fun t => toJson t.ms⟩
instance : FromJson Instant := ⟨fun j => Instant.mk <$> fromJson? j⟩

instance : LawfulJson Instant where
  fromJson?_toJson t := by
    change (Instant.mk <$> (fromJson? (toJson t.ms) : Except String Int64)) = .ok t
    rw [fromJson?_toJson]
    rfl

instance : NonNullJson Instant := ⟨fun _ => nofun⟩

instance : PlainJson Instant := ⟨fun t => toJson_plain t.ms⟩

@[ext] theorem ext {a b : Instant} (h : a.ms = b.ms) : a = b := by
  cases a; cases b; cases h; rfl

@[simp] theorem zero_ms : Instant.zero.ms = 0 := rfl
@[simp] theorem ofMs_ms (ms : Int64) : (Instant.ofMs ms).ms = ms := rfl
@[simp] theorem ofNatMs_ms (ms : Nat) : (Instant.ofNatMs ms).ms = Int64.ofNat ms := rfl
@[simp] theorem ofSeconds_ms (s : Int64) : (Instant.ofSeconds s).ms = s * 1000 := rfl
@[simp] theorem add_ms (t : Instant) (d : Duration) : (t + d).ms = t.ms + d.ms := rfl
@[simp] theorem sub_ms (t : Instant) (d : Duration) : (t - d).ms = t.ms - d.ms := rfl
@[simp] theorem diff_ms (a b : Instant) : (a - b).ms = a.ms - b.ms := rfl
@[simp] theorem lt_iff (a b : Instant) : a < b ↔ a.ms < b.ms := Iff.rfl
@[simp] theorem le_iff (a b : Instant) : a ≤ b ↔ a.ms ≤ b.ms := Iff.rfl
@[simp] theorem compare_eq (a b : Instant) : compare a b = compare a.ms b.ms := rfl
@[simp] theorem toJson_eq (t : Instant) : toJson t = .num t.ms.toInt := rfl

@[simp] theorem add_zero (t : Instant) : t + Duration.zero = t := by
  apply ext; simp

@[simp] theorem sub_zero (t : Instant) : t - Duration.zero = t := by
  apply ext; simp

@[simp] theorem diff_self (t : Instant) : t - t = Duration.zero := by
  apply Duration.ext; simp

@[simp] theorem add_sub_cancel (t : Instant) (d : Duration) : (t + d) - d = t := by
  apply ext; change (t.ms + d.ms) - d.ms = t.ms
  rw [Int64.sub_eq_add_neg, Int64.add_assoc, Int64.add_right_neg, Int64.add_zero]

@[simp] theorem sub_add_cancel (t : Instant) (d : Duration) : (t - d) + d = t := by
  apply ext; simp [Int64.sub_add_cancel]

@[simp] theorem add_diff_cancel_left (t : Instant) (d : Duration) : (t + d) - t = d := by
  apply Duration.ext; change (t.ms + d.ms) - t.ms = d.ms
  rw [Int64.add_comm, Int64.sub_eq_add_neg, Int64.add_assoc, Int64.add_right_neg, Int64.add_zero]

@[simp] theorem add_diff_cancel_right (a b : Instant) : b + (a - b) = a := by
  apply ext
  change b.ms + (a.ms - b.ms) = a.ms
  rw [Int64.add_comm, Int64.sub_add_cancel]

theorem add_assoc (t : Instant) (d₁ d₂ : Duration) : (t + d₁) + d₂ = t + (d₁ + d₂) := by
  apply ext; exact Int64.add_assoc t.ms d₁.ms d₂.ms

theorem le_refl (a : Instant) : a ≤ a := Int64.le_refl a.ms

theorem le_trans {a b c : Instant} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c :=
  Int64.le_trans hab hbc

theorem le_antisymm {a b : Instant} (hab : a ≤ b) (hba : b ≤ a) : a = b :=
  ext (Int64.le_antisymm hab hba)

theorem lt_irrefl (a : Instant) : ¬ (a < a) := @Int64.lt_irrefl a.ms

theorem lt_trans {a b c : Instant} (hab : a < b) (hbc : b < c) : a < c :=
  Int64.lt_trans hab hbc

theorem le_of_lt {a b : Instant} (h : a < b) : a ≤ b := Int64.le_of_lt h

theorem not_lt {a b : Instant} : ¬ (a < b) ↔ b ≤ a := Int64.not_lt

end Instant

end Lanes
