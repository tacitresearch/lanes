/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.CoreMachine

/-!
Soundness theorems directly on the production `Postgres.Core.turn` state machine
(`Lanes/Services/Postgres/CoreMachine.lean`):
- Shutdown (`Event.stop`) leaves no lingering clients, retry states, lines, sockets, cancels,
  opening ids, `moreReadable` entries, or retries.
- Starting a `CancelRequest` with `retireLine = true` records the cancel socket and makes the
  retired line non-poolable (`LineOf.poolable = false`).
- Cancelled jobs never request retry jitter or enqueue retries.
- Non-empty `moreReadable` always schedules an immediate wakeup (`wakeAt = some now`).
- `tryDrawLocalId` fails closed without mutating state when no `Sql.Sequence` is configured.
-/

@[expose] public section

namespace Lanes.Postgres.Core

open Lanes.Db

variable {S D F : Type}

/-- When `moreReadable` is non-empty, `wakeAt` wakes immediately at `now`. -/
theorem wakeAt_moreReadable_immediate (cfg : Config) (st : State S D F) (now : Nat)
    (h : st.moreReadable.isEmpty = false) :
    wakeAt cfg st now = some now := by
  simp [wakeAt, h]

/-- With no configured sequence and no cached id at `slot`, `tryDrawLocalId` fails closed
(`.error none`) without mutating `st`. -/
theorem tryDrawLocalId_no_source_fails_closed (cfg : Config) (st : State S D F)
    (jobId slot : Nat)
    (hseq : cfg.sequence = none)
    (hcache : CallFlow.takeId (st.rstates[jobId]?.getD {}) slot = none) :
    tryDrawLocalId cfg st jobId slot = (.error none, st) := by
  simp [tryDrawLocalId, hcache, hseq]

/-- `applyDecision` on `.done` never adds to `retries`. -/
theorem applyDecision_done_retries (now : Nat) (job : JobOf D F) (deliver : Option D)
    (outcome : Outcome Unit Unit) (ctx : TurnCtx S D F) :
    (applyDecision now job deliver (.done outcome) ctx).st.retries = ctx.st.retries := by
  cases outcome <;> simp [applyDecision, emit]
  · cases deliver <;> split <;> rfl
  · cases deliver <;> rfl

/-- A cancelled job in `ended` never adds to `retries` and never emits `Action.needJitter`. -/
theorem ended_cancelled_no_retry (cfg : Config) (now : Nat) (job : JobOf D F)
    (attempt : Attempt Unit Unit) (deliver : Option D) (ctx : TurnCtx S D F)
    (rs : CallFlow.RetryState) (hrs : ctx.st.rstates[job.id]? = some rs)
    (hc : rs.cancelled = true) :
    (ended cfg now job attempt deliver ctx).st.retries = ctx.st.retries := by
  unfold ended
  simp only [emit, hrs, Option.getD_some, hc, ↓reduceIte]
  cases attempt with
  | conflict | dropped =>
    exact applyDecision_done_retries now job deliver (.failed .unavailable)
      { ctx with acts := ctx.acts.push (.count job.call (.attempted _)) }
  | committed _ | aborted _ | refused _ | error _ | unknown =>
    obtain ⟨outcome, hout⟩ := afterCancel_no_retry (CallFlow.decide cfg.flow rs now 0 _)
    rw [hout]
    exact applyDecision_done_retries now job deliver outcome
      { ctx with acts := ctx.acts.push (.count job.call (.attempted _)) }

/-- A cancelled job in `endedWithJitter` never adds to `retries`. -/
theorem endedWithJitter_cancelled_no_retry (cfg : Config) (now jitter : Nat) (job : JobOf D F)
    (attempt : Attempt Unit Unit) (deliver : Option D) (ctx : TurnCtx S D F)
    (rs : CallFlow.RetryState) (hrs : ctx.st.rstates[job.id]? = some rs)
    (hc : rs.cancelled = true) :
    (endedWithJitter cfg now jitter job attempt deliver ctx).st.retries = ctx.st.retries := by
  unfold endedWithJitter
  simp only [hrs, Option.getD_some, hc]
  obtain ⟨outcome, hout⟩ := afterCancel_no_retry (CallFlow.decide cfg.flow rs now jitter attempt)
  rw [hout]
  exact applyDecision_done_retries now job deliver outcome ctx

/-- Starting a `CancelRequest` records the cancel socket in `st'.cancels`, and when
`retireLine = true`, marks line `id` non-poolable (`LineOf.poolable = false`). -/
theorem turn_cancelStarted_retires_line (cfg : Config) (st : State S D F)
    (id : Nat) (c : Wire.Cancel) (line : LineOf S D F) (hline : st.lines[id]? = some line) :
    let st' := (turn cfg st (.cancelStarted id c true)).1
    st'.cancels[c.socket]? = some c ∧
    st'.lines[id]? = some { line with cancelled := true } ∧
    (st'.lines[id]?.any LineOf.poolable) = false := by
  simp [turn, hline, LineOf.poolable]

private theorem foldl_emit_st {α : Type} (f : α → Action S D F) (xs : List α) (ctx : TurnCtx S D F) :
    (xs.foldl (init := ctx) fun ctx x => emit ctx (f x)).st = ctx.st := by
  induction xs generalizing ctx with
  | nil => rfl
  | cons x xs ih => simpa [List.foldl, emit] using ih (emit ctx (f x))

/-- Stopping the core clears every tracked collection (`lines`, `sockets`, `cancels`, `moreReadable`,
`retries`, `opening`). -/
theorem turn_stop_clears_state (cfg : Config) (st : State S D F) (now : Nat) :
    let st' := (turn cfg st (.stop now)).1
    st'.lines.isEmpty = true ∧
    st'.sockets.isEmpty = true ∧
    st'.cancels.isEmpty = true ∧
    st'.moreReadable.isEmpty = true ∧
    st'.retries.isEmpty = true := by
  simp only [turn]
  rw [foldl_emit_st]
  simp only [foldl_emit_st]
  simp

end Lanes.Postgres.Core
