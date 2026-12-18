/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Mem.Breaker
public import Lanes.Model.Mem

/-!
# Soundness of the circuit breaker (`Mem.breaker`)

No call goes while it is open, its count of failures stays below the threshold, that many
failures in a row open it, a call goes when it is not open, and a call that succeeds closes it.
-/

@[expose] public section

namespace Lanes.Mem.Breaker

variable {cfg : Config}

@[simp] theorem breaker_init : (breaker cfg).init = .closed 0 := rfl
@[simp] theorem breaker_step {β : Type} (s : State) (op : Op β) :
    (breaker cfg).step s op = step cfg s op := rfl

/-- **No call goes while the breaker is open**: asked at a time it is shut, it answers `false`
and stays as it was. -/
theorem allow_shut {s : State} {now_ms : Nat} (h : s.Shut now_ms) :
    step cfg s (.allow now_ms) = (false, s) := by
  cases s <;> simp_all [State.Shut, step]

/-- **A call goes when the breaker is not open.** -/
theorem allow_open {s : State} {now_ms : Nat} (h : ¬ s.Shut now_ms) :
    (step cfg s (.allow now_ms)).1 = true := by
  cases s with
  | closed => rfl
  | opened u | trying u => simp only [State.Shut] at h; simp [step, h]

@[simp] theorem allow_closed (n now_ms : Nat) : step cfg (.closed n) (.allow now_ms) = (true, .closed n) :=
  rfl

/-- A call that goes after the breaker was open tries the service, and holds it shut for
`open_ms`: no other call goes before then. -/
theorem allow_trying {s : State} {now_ms : Nat} (hs : ∀ n, s ≠ .closed n) (h : ¬ s.Shut now_ms) :
    (step cfg s (.allow now_ms)).2 = .trying (now_ms + cfg.open_ms) := by
  cases s with
  | closed n => exact absurd rfl (hs n)
  | opened u | trying u => simp only [State.Shut] at h; simp [step, h]

/-- A call that succeeds closes the breaker. -/
@[simp] theorem report_ok (s : State) (now_ms : Nat) : step cfg s (.report now_ms true) = ((), .closed 0) := by
  simp [step]

/-- **That many failures in a row open it**: from `n` failures, one more that reaches the
threshold opens it for `open_ms`. -/
theorem report_opens {n now_ms : Nat} (h : cfg.threshold ≤ n + 1) :
    step cfg (.closed n) (.report now_ms false) = ((), .opened (now_ms + cfg.open_ms)) := by
  simp [step, Nat.not_lt.mpr h]

/-- A failure below the threshold is counted. -/
theorem report_counts {n now_ms : Nat} (h : n + 1 < cfg.threshold) :
    step cfg (.closed n) (.report now_ms false) = ((), .closed (n + 1)) := by
  simp [step, h]

/-- The call that tried the service failed: the breaker opens again for `open_ms`. -/
@[simp] theorem report_trying_fails (until_ms now_ms : Nat) :
    step cfg (.trying until_ms) (.report now_ms false) = ((), .opened (now_ms + cfg.open_ms)) := by
  simp [step]

/-- The count of failures stays below the threshold. -/
def Bounded (cfg : Config) : State → Prop
  | .closed n => n < cfg.threshold
  | .opened _ | .trying _ => True

theorem threshold_pos (cfg : Config) : 0 < cfg.threshold :=
  Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_right _ _)

/-- A breaker set to open after at least one failure opens after that many. -/
theorem threshold_of_pos {cfg : Config} (h : 0 < cfg.failures) : cfg.threshold = cfg.failures :=
  Nat.max_eq_left h

/-- **The breaker's count of failures stays below its threshold**, in every state it reaches. -/
theorem preserves_bounded : (breaker cfg).Preserves (Bounded cfg) where
  init := threshold_pos cfg
  step s op hs := by
    cases op with
    | allow now_ms =>
      cases s with
      | closed n => exact hs
      | opened u | trying u => by_cases h : now_ms < u <;> simp [step, h, Bounded]
    | report now_ms ok =>
      cases ok with
      | true => simp [Bounded, threshold_pos]
      | false =>
        cases s with
        | closed n => by_cases h : n + 1 < cfg.threshold <;> simp [step, h, Bounded]
        | opened _ | trying _ => simp [step, Bounded]

end Lanes.Mem.Breaker
