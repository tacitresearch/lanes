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
  opening ids, `moreReadable` entries, `pending` work, or retries.
- Starting a `CancelRequest` with `retireLine = true` records the cancel socket and makes the
  retired line non-poolable (`LineOf.poolable = false`).
- Cancelled jobs never request retry jitter (`Action.needJitter`) or enqueue retries.
- Non-empty `moreReadable` or `pending` always schedules an immediate wakeup (`wakeAt = some now`).
- `tryDrawLocalId` fails closed without mutating state when no `Sql.Sequence` is configured.
-/

@[expose] public section

namespace Lanes.Postgres.Core

open Lanes.Db

variable {S D F : Type}

/-- Predicate recognizing `Action.needJitter`. -/
def Action.isNeedJitter : Action S D F → Bool
  | .needJitter .. => true
  | _ => false

/-- When `moreReadable` is non-empty, `wakeAt` wakes immediately at `now`. -/
theorem wakeAt_moreReadable_immediate (cfg : Config) (st : State S D F) (now : Nat)
    (h : st.moreReadable.isEmpty = false) :
    wakeAt cfg st now = some now := by
  simp [wakeAt, h]

/-- When `pending` is non-empty, `wakeAt` wakes immediately at `now`. -/
theorem wakeAt_pending_immediate (cfg : Config) (st : State S D F) (now : Nat)
    (h : st.pending.isEmpty = false) :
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

private theorem applyDecision_done_acts_suffix (now : Nat) (job : JobOf D F) (deliver : Option D)
    (outcome : Outcome Unit Unit) (ctx : TurnCtx S D F) (a : Action S D F)
    (ha : a.isNeedJitter = false) :
    ((applyDecision now job deliver (.done outcome) (emit ctx a)).acts.toList.drop ctx.acts.size).all
      (!Action.isNeedJitter ·) = true := by
  cases outcome with
  | ok _ =>
    cases deliver with
    | none =>
      simp only [applyDecision, emit]
      split <;> (simp [Action.isNeedJitter]; exact ha)
    | some _ =>
      simp only [applyDecision, emit]
      split <;> (simp [Action.isNeedJitter]; exact ha)
  | aborted _ =>
    cases deliver <;> (simp [applyDecision, emit, Action.isNeedJitter]; exact ha)
  | failed _ =>
    simp [applyDecision, emit, Action.isNeedJitter]; exact ha
  | unknown _ =>
    simp [applyDecision, emit, Action.isNeedJitter]; exact ha

/-- A cancelled job in `ended` never adds to `retries` and never emits `Action.needJitter`. -/
theorem ended_cancelled_no_retry (cfg : Config) (now : Nat) (job : JobOf D F)
    (attempt : Attempt Unit Unit) (deliver : Option D) (ctx : TurnCtx S D F)
    (rs : CallFlow.RetryState) (hrs : ctx.st.rstates[job.id]? = some rs)
    (hc : rs.cancelled = true) :
    let ctx' := ended cfg now job attempt deliver ctx
    ctx'.st.retries = ctx.st.retries ∧
    (ctx'.acts.toList.drop ctx.acts.size).all (!Action.isNeedJitter ·) = true := by
  unfold ended
  dsimp only
  have hst : (emit ctx (.count job.call (.attempted attempt))).st = ctx.st := rfl
  simp only [hst, hrs, Option.getD_some, hc, Bool.true_or, ↓reduceIte]
  cases h : attempt with
  | conflict | dropped =>
    constructor
    · exact applyDecision_done_retries now job deliver (.failed .unavailable)
        (emit ctx (.count job.call (.attempted _)))
    · exact applyDecision_done_acts_suffix now job deliver (.failed .unavailable) ctx
        (.count job.call (.attempted _)) rfl
  | committed _ | aborted _ | refused _ | error _ | unknown =>
    obtain ⟨outcome, hout⟩ := afterCancel_no_retry (CallFlow.decide cfg.flow rs now 0 attempt)
    simp only [h] at hout
    rw [hout]
    constructor
    · exact applyDecision_done_retries now job deliver outcome
        (emit ctx (.count job.call (.attempted _)))
    · exact applyDecision_done_acts_suffix now job deliver outcome ctx
        (.count job.call (.attempted _)) rfl

/-- A cancelled job in `endedWithJitter` never adds to `retries`. -/
theorem endedWithJitter_cancelled_no_retry (cfg : Config) (now jitter : Nat) (job : JobOf D F)
    (attempt : Attempt Unit Unit) (deliver : Option D) (ctx : TurnCtx S D F)
    (rs : CallFlow.RetryState) (hrs : ctx.st.rstates[job.id]? = some rs)
    (hc : rs.cancelled = true) :
    (endedWithJitter cfg now jitter job attempt deliver ctx).st.retries = ctx.st.retries := by
  unfold endedWithJitter
  dsimp only
  split
  · rfl
  · simp only [hrs, hc, ↓reduceIte]
    exact applyDecision_done_retries now job deliver (.failed .unavailable) _

/-- Once the pool is closed (e.g. after `Event.stop`), a late `Event.retryJitter` is a pure
no-op on `rstates`, `retries`, `pool.closed`, and emitted actions. -/
theorem retryJitter_after_stop_noop (cfg : Config) (st : State S D F)
    (job : JobOf D F) (attempt : Attempt Unit Unit) (jitter now : Nat)
    (hclosed : st.pool.closed = true) :
    let res := turn cfg st (.retryJitter job attempt jitter now)
    res.1.pool.closed = true ∧
    res.1.rstates = st.rstates ∧
    res.1.retries = st.retries ∧
    res.2 = #[] := by
  simp [turn, endedWithJitter, hclosed]

/-- A cancelled job arriving at `Event.retryJitter` while the pool is still open never
schedules a retry, erases its `rstates` and `jittering` entries, and fails `.unavailable`. -/
theorem retryJitter_cancelled_no_retry (cfg : Config) (st : State S D F)
    (job : JobOf D F) (attempt : Attempt Unit Unit) (jitter now : Nat)
    (hopen : st.pool.closed = false)
    (rs : CallFlow.RetryState) (hrs : st.rstates[job.id]? = some rs)
    (hc : rs.cancelled = true) :
    let res := turn cfg st (.retryJitter job attempt jitter now)
    res.1.retries = st.retries ∧
    res.1.rstates[job.id]? = none ∧
    res.1.jittering[job.id]? = none ∧
    res.2 = #[.count job.call (.ended (.failed .unavailable)),
              .fail job.onFail (.failed .unavailable)] := by
  simp [turn, endedWithJitter, hopen, hrs, hc, applyDecision, emit]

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

private def isPoolOnlyTodo (todo : Array (TodoOf D F)) : Prop :=
  ∀ item ∈ todo.toList, ∃ ev, item = .pool ev

private def hasClearedJobState (st : State S D F) : Prop :=
  st.clients = {} ∧ st.rstates = {} ∧ st.opening = []

private theorem pushTodo_pool_only (ctx : TurnCtx S D F) (ev : Lanes.Pool.Event)
    (h : isPoolOnlyTodo ctx.todo) :
    isPoolOnlyTodo (pushTodo ctx (.pool ev)).todo := by
  intro item hmem
  simp only [pushTodo, Array.toList_push, List.mem_append, List.mem_singleton] at hmem
  rcases hmem with hmem | rfl
  · exact h item hmem
  · exact ⟨ev, rfl⟩

private theorem pooled_preserves_cleared (cfg : Config) (now : Nat) (ev : Lanes.Pool.Event)
    (ctx : TurnCtx S D F) (hclr : hasClearedJobState ctx.st) (hp : isPoolOnlyTodo ctx.todo) :
    hasClearedJobState (pooled cfg now ev ctx).st ∧ isPoolOnlyTodo (pooled cfg now ev ctx).todo := by
  rcases hclr with ⟨hcli, hrs, hop⟩
  unfold pooled
  dsimp only
  suffices ∀ (acts : List Lanes.Pool.Action) (c : TurnCtx S D F),
      hasClearedJobState c.st → isPoolOnlyTodo c.todo →
      let c' := acts.foldl (init := c) fun ctx action =>
        match action with
        | .connect => emit ctx .dial
        | .give client conn =>
          let clients := ctx.st.clients
          let st : State S D F := { ctx.st with clients := {} }
          match clients[client]? with
          | some (want, _) =>
            let clients := clients.erase client
            let ctx := { ctx with st := { st with clients } }
            if want.job?.any (fun job => isCancelled ctx.st job.id) then
              refused want (pushTodo ctx (.pool (.checkin conn true)))
            else
              let (sent, ctx) := submitOnLine cfg now conn want ctx
              if sent then ctx
              else refused want (pushTodo ctx (.pool (.checkin conn false)))
          | none =>
            pushTodo { ctx with st := { st with clients } } (.pool (.checkin conn true))
        | .refuse client _ =>
          let clients := ctx.st.clients
          let st : State S D F := { ctx.st with clients := {} }
          match clients[client]? with
          | some (want, _) =>
            let clients := clients.erase client
            refused want { ctx with st := { st with clients } }
          | none => { ctx with st := { st with clients } }
        | .close conn =>
          let lines := ctx.st.lines
          let st : State S D F := { ctx.st with lines := {} }
          match lines[conn]? with
          | some line =>
            let lines := lines.erase conn
            let sockets := st.sockets
            let st : State S D F := { st with sockets := {} }
            let sockets := sockets.erase line.wire.socket
            emit { ctx with st := { st with lines, sockets } } (.dropWire conn line.wire)
          | none => { ctx with st := { st with lines } }
      hasClearedJobState c'.st ∧ isPoolOnlyTodo c'.todo by
    exact this (Lanes.Pool.step cfg.policy ctx.st.pool ev).2
      { ctx with st := { ctx.st with pool := (Lanes.Pool.step cfg.policy ctx.st.pool ev).1 } }
      ⟨hcli, hrs, hop⟩ hp
  intro acts
  induction acts with
  | nil => intro c hc hp'; exact ⟨hc, hp'⟩
  | cons act acts ih =>
    intro c ⟨hc1, hc2, hc3⟩ hp'
    apply ih
    · cases act with
      | connect => exact ⟨hc1, hc2, hc3⟩
      | give client conn =>
        simp [hc1, hasClearedJobState, pushTodo, hc2, hc3]
      | refuse client _ =>
        simp [hc1, hasClearedJobState, hc2, hc3]
      | close conn =>
        dsimp only
        cases h : c.st.lines[conn]? <;> simp [hasClearedJobState, emit, hc1, hc2, hc3]
    · cases act with
      | connect => exact hp'
      | give client conn =>
        simp only [hc1, Std.HashMap.getElem?_empty]
        exact pushTodo_pool_only _ _ hp'
      | refuse client _ =>
        simp only [hc1, Std.HashMap.getElem?_empty]
        exact hp'
      | close conn =>
        dsimp only
        cases h : c.st.lines[conn]? <;> exact hp'

private theorem drainLoop_pool_only_preserves_cleared (cfg : Config) (now : Nat) :
    ∀ (fuel : Nat) (ctx : TurnCtx S D F),
      hasClearedJobState ctx.st → isPoolOnlyTodo ctx.todo →
      hasClearedJobState (drainLoop cfg now fuel ctx).st
  | 0, ctx, hclr, _ => by
    unfold drainLoop
    split
    · exact hclr
    · exact hclr
  | fuel + 1, ctx, hclr, hp => by
    unfold drainLoop
    split
    · exact hclr
    · have hbatch : ∀ (items : List (TodoOf D F)) (c : TurnCtx S D F),
          (∀ x ∈ items, ∃ ev, x = .pool ev) →
          hasClearedJobState c.st → isPoolOnlyTodo c.todo →
          let c' := items.foldl (init := c) fun ctx item =>
            match item with
            | .pool ev => pooled cfg now ev ctx
            | .start job => stepJob cfg now job job.startStep ctx
            | .step job next => stepJob cfg now job next ctx
            | .advanceLine id job next =>
              let lines := ctx.st.lines
              match lines[id]? with
              | none => ctx
              | some line =>
                let st : State S D F := { ctx.st with lines := {} }
                let lines := lines.erase id
                let (line', handedOff, ctx') :=
                  advanceOnLine cfg now id job 64 line next { ctx with st := { st with lines } }
                if handedOff then ctx'
                else if line'.wire.closed && !line'.wire.opened then
                  let sockets := ctx'.st.sockets
                  let st : State S D F := { ctx'.st with sockets := {} }
                  { ctx' with st := { st with sockets := sockets.erase line'.wire.socket } }
                else
                  let lines := ctx'.st.lines
                  let st : State S D F := { ctx'.st with lines := {} }
                  { ctx' with st := { st with lines := lines.insert id line' } }
            | .ended job attempt deliver => ended cfg now job attempt deliver ctx
          hasClearedJobState c'.st ∧ isPoolOnlyTodo c'.todo := by
        intro items
        induction items with
        | nil => intro c _ hc hp'; exact ⟨hc, hp'⟩
        | cons x xs ih =>
          intro c hxs hc hp'
          obtain ⟨ev, rfl⟩ := hxs x (by simp)
          have ⟨hc1, hp1⟩ := pooled_preserves_cleared cfg now ev c hc hp'
          exact ih _ (fun y hy => hxs y (by simp [hy])) hc1 hp1
      have hres := hbatch ctx.todo.toList { ctx with todo := #[] } hp hclr (by intro _ h; simp at h)
      dsimp only
      rw [← Array.foldl_toList]
      exact drainLoop_pool_only_preserves_cleared cfg now fuel _ hres.1 hres.2

private theorem drain_pool_only_preserves_cleared (cfg : Config) (now : Nat)
    (ctx : TurnCtx S D F) (hclr : hasClearedJobState ctx.st)
    (hp : isPoolOnlyTodo ctx.todo) (hpend : ctx.st.pending = #[]) :
    hasClearedJobState (drain cfg now ctx).st := by
  unfold drain
  simp only [hpend, Array.isEmpty_empty, ↓reduceIte]
  exact drainLoop_pool_only_preserves_cleared cfg now _ ctx hclr hp

private theorem foldl_pushTodo_pool_only {α : Type} (ev : Lanes.Pool.Event) (xs : List α)
    (ctx : TurnCtx S D F) (hclr : hasClearedJobState ctx.st) (hp : isPoolOnlyTodo ctx.todo)
    (hpend : ctx.st.pending = #[]) :
    let ctx' := xs.foldl (init := ctx) fun ctx _ => pushTodo ctx (.pool ev)
    hasClearedJobState ctx'.st ∧ isPoolOnlyTodo ctx'.todo ∧ ctx'.st.pending = #[] := by
  induction xs generalizing ctx with
  | nil => exact ⟨hclr, hp, hpend⟩
  | cons _ xs ih =>
    exact ih (pushTodo ctx (.pool ev)) hclr (pushTodo_pool_only ctx ev hp) hpend

private theorem foldl_emit_todo {α : Type} (f : TurnCtx S D F → α → TurnCtx S D F)
    (hf : ∀ c x, (f c x).todo = c.todo) (xs : List α) (ctx : TurnCtx S D F) :
    (xs.foldl f ctx).todo = ctx.todo := by
  induction xs generalizing ctx with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [List.foldl]
    rw [ih (f ctx x), hf ctx x]

/-- Stopping the core clears every tracked collection (`lines`, `sockets`, `cancels`, `moreReadable`,
`retries`, `pending`, `clients`, `rstates`, `jittering`, `opening`). -/
theorem turn_stop_clears_state (cfg : Config) (st : State S D F) (now : Nat) :
    let st' := (turn cfg st (.stop now)).1
    st'.lines.isEmpty = true ∧
    st'.sockets.isEmpty = true ∧
    st'.cancels.isEmpty = true ∧
    st'.moreReadable.isEmpty = true ∧
    st'.retries.isEmpty = true ∧
    st'.pending.isEmpty = true ∧
    st'.clients.isEmpty = true ∧
    st'.rstates.isEmpty = true ∧
    st'.jittering.isEmpty = true ∧
    st'.opening.isEmpty = true := by
  unfold turn
  dsimp only
  generalize hfin : collectStopFinishes st.lines.toList st.clients.toList st.retries st.pending
    st.jittering.toList = fin
  rcases fin with ⟨finishes, clearedPrune⟩
  dsimp only
  let ctx1 : TurnCtx S D F := if clearedPrune then emit { st } .pruneFinished else { st }
  let ctx2 : TurnCtx S D F := finishes.foldl (init := ctx1) fun ctx (job, res) =>
    emit (emit ctx (.count job.call (.endedEmpty res))) (.fail job.onFail res)
  have htodo2 : ctx2.todo = #[] := by
    have h1 : ctx1.todo = #[] := by
      dsimp only [ctx1]
      split <;> rfl
    exact (foldl_emit_todo (fun ctx (p : JobOf D F × Outcome Empty Empty) =>
      emit (emit ctx (.count p.1.call (.endedEmpty p.2))) (.fail p.1.onFail p.2))
      (fun _ _ => rfl) finishes ctx1).trans h1
  let ctx3 : TurnCtx S D F :=
    { ctx2 with st := { ctx2.st with clients := {}, rstates := {}, jittering := {}, opening := [], pending := #[] } }
  let ctx4 := pushTodo ctx3 (.pool .close)
  let ctx5 := ctx2.st.opening.foldl (init := ctx4) fun ctx _ => pushTodo ctx (.pool .failed)
  have h5 := foldl_pushTodo_pool_only .failed ctx2.st.opening ctx4 ⟨rfl, rfl, rfl⟩
    (pushTodo_pool_only ctx3 .close (by intro _ h; simp [ctx3, htodo2] at h)) rfl
  have hdrain : hasClearedJobState (drain cfg now ctx5).st :=
    drain_pool_only_preserves_cleared cfg now ctx5 h5.1 h5.2.1 h5.2.2
  rw [foldl_emit_st]
  dsimp only
  have hdrop : (List.foldl (fun ctx x => emit ctx (Action.dropWire x.1 x.2.wire))
      { drain cfg now ctx5 with st := { (drain cfg now ctx5).st with lines := {}, sockets := {} } }
      (drain cfg now ctx5).st.lines.toList).st =
      { (drain cfg now ctx5).st with lines := {}, sockets := {} } :=
    foldl_emit_st (fun x : Nat × LineOf S D F => Action.dropWire x.1 x.2.wire) _ _
  change let st' := { (List.foldl (fun ctx x => emit ctx (Action.dropWire x.1 x.2.wire))
      { drain cfg now ctx5 with st := { (drain cfg now ctx5).st with lines := {}, sockets := {} } }
      (drain cfg now ctx5).st.lines.toList).st with
      cancels := {}, moreReadable := #[], retries := #[], pending := #[], jittering := {} }; _
  rw [hdrop]
  rcases hdrain with ⟨hcli, hrs, hop⟩
  simp [hcli, hrs, hop]

end Lanes.Postgres.Core
