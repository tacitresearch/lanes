/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Mem.Breaker
public import Lanes.Model.Mem

/-!
# Soundness of the circuit breaker (`Mem.breaker`)

No call goes while it is open, a call goes with the breaker's ticket when it is not, its count of
failures stays below the threshold, that many failures in a row open it, a call that succeeds
closes it, and a report of an earlier round changes nothing.
-/

@[expose] public section

namespace Lanes.Mem.Breaker

variable {cfg : Config}

@[simp] theorem breaker_init : (breaker cfg).init = ⟨0, .closed 0⟩ := rfl
@[simp] theorem breaker_step {β : Type} (s : State) (op : Op β) :
    (breaker cfg).step s op = step cfg s op := rfl

/-- **No call goes while the breaker is open**: asked at a time it is shut, it gives no ticket
and stays as it was. -/
theorem allow_shut {s : State} {now_ms : Nat} (h : s.Shut now_ms) :
    step cfg s (.allow now_ms) = (Option.none, s) := by
  rcases s with ⟨r, _ | u | u⟩ <;> simp_all [State.Shut, step]

/-- **A call goes when the breaker is not open**, with the ticket of the breaker as it leaves it. -/
theorem allow_open {s : State} {now_ms : Nat} (h : ¬ s.Shut now_ms) :
    (step cfg s (.allow now_ms)).1 = some (step cfg s (.allow now_ms)).2.ticket := by
  rcases s with ⟨r, _ | u | u⟩
  · rfl
  all_goals simp only [State.Shut] at h; simp [step, h, State.ticket]

/-- A closed breaker lets a call go with its ticket and stays as it was. -/
theorem allow_closed {s : State} {n now_ms : Nat} (hs : s.phase = .closed n) :
    step cfg s (.allow now_ms) = (some s.ticket, s) := by
  rcases s with ⟨r, p⟩; subst hs; rfl

/-- A call that goes after the breaker was open tries the service, in a round of its own, and
holds it shut for `open_ms`: no other call goes before then. -/
theorem allow_trying {s : State} {now_ms : Nat} (hs : ∀ n, s.phase ≠ .closed n) (h : ¬ s.Shut now_ms) :
    (step cfg s (.allow now_ms)).2 = ⟨s.round + 1, .trying (now_ms + cfg.open_ms)⟩ := by
  rcases s with ⟨r, n | u | u⟩
  · exact absurd rfl (hs n)
  all_goals simp only [State.Shut] at h; simp [step, h]

/-- A breaker that let a call go is not open. -/
theorem allow_open_phase {s : State} {now_ms : Nat} (h : ¬ s.Shut now_ms) (u : Nat) :
    (step cfg s (.allow now_ms)).2.phase ≠ .opened u := by
  rcases s with ⟨r, _ | v | v⟩
  · simp [step]
  all_goals simp only [State.Shut] at h; simp [step, h]

/-- **A report of an earlier round changes nothing**: a call that went before the breaker last
opened or last tried the service neither closes it nor counts against it. -/
theorem report_stale {s : State} {t : Ticket} {now_ms : Nat} {outcome : Outcome} (h : t ≠ s.ticket) :
    step cfg s (.report t now_ms outcome) = ((), s) := by
  simp [step, h]

/-- A call of this round that the service answers closes the breaker. -/
theorem report_answered {s : State} (hs : ∀ u, s.phase ≠ .opened u) (now_ms : Nat) :
    step cfg s (.report s.ticket now_ms .answered) = ((), { s with phase := .closed 0 }) := by
  rcases s with ⟨r, _ | u | u⟩
  · simp [step]
  · exact absurd rfl (hs u)
  · simp [step]

/-- **That many failures in a row open it**: from `n` failures, one more that reaches the
threshold opens it for `open_ms`, in a round of its own. -/
theorem report_opens {s : State} {n now_ms : Nat} (hs : s.phase = .closed n) (h : cfg.threshold ≤ n + 1) :
    step cfg s (.report s.ticket now_ms .unanswered) = ((), ⟨s.round + 1, .opened (now_ms + cfg.open_ms)⟩) := by
  rcases s with ⟨r, p⟩; subst hs; simp [step, Nat.not_lt.mpr h]

/-- A failure below the threshold is counted. -/
theorem report_counts {s : State} {n now_ms : Nat} (hs : s.phase = .closed n) (h : n + 1 < cfg.threshold) :
    step cfg s (.report s.ticket now_ms .unanswered) = ((), { s with phase := .closed (n + 1) }) := by
  rcases s with ⟨r, p⟩; subst hs; simp [step, h]

/-- The service did not answer the call that tried it: the breaker opens again for `open_ms`. -/
theorem report_trying_fails {s : State} {until_ms : Nat} (hs : s.phase = .trying until_ms) (now_ms : Nat) :
    step cfg s (.report s.ticket now_ms .unanswered) = ((), ⟨s.round + 1, .opened (now_ms + cfg.open_ms)⟩) := by
  rcases s with ⟨r, p⟩; subst hs; simp [step]

/-- The count of failures stays below the threshold. -/
def Bounded (cfg : Config) (s : State) : Prop :=
  match s.phase with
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
    rcases s with ⟨r, p⟩
    cases op with
    | allow now_ms =>
      cases p with
      | closed n => exact hs
      | opened u | trying u => by_cases h : now_ms < u <;> simp [step, h, Bounded]
    | report t now_ms outcome =>
      by_cases ht : t = ⟨r⟩
      · subst ht
        cases p <;> cases outcome
        case closed.unanswered n =>
          by_cases h : n + 1 < cfg.threshold <;> simp [step, State.ticket, h, Bounded]
        all_goals simp [step, State.ticket, Bounded, threshold_pos]
      · simpa [step, State.ticket, ht] using hs

end Lanes.Mem.Breaker
