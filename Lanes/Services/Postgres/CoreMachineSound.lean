/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Postgres.CoreMachine
import all Init.Data.Array.Basic

/-!
Soundness theorems directly on the production `Postgres.Core.turn` state machine
(`Lanes/Services/Postgres/CoreMachine.lean`):
- **Pool bounds & closed permanence (universal across every `Event`):**
  `turn` preserves `st.pool.size ≤ cfg.policy.max`, `st.pool.waiting.length ≤ cfg.policy.waiting_max`,
  and `st.pool.closed = true`; once closed, no `Event` ever emits `Action.dial`; `Event.stop`
  closes the pool and clears all ten tracked collections; and `Event.start` on a closed core with
  no deferred `pending` work never retries, never requests jitter, and never dials or runs a wire.
- **Cancellation & line retirement:**
  `Event.cancel` with no matching waiting/active/queued/jittering work is a pure no-op; with no
  waiting client, it drops every queued retry and pending step for `reqId` (other than
  `advanceLine`) and marks active `jittering` jobs cancelled; `retire` and `Event.cancelStarted`
  with `retireLine = true` mark lines non-poolable (`LineOf.poolable = false`); cancelled jobs
  never request retry jitter (`Action.needJitter`) or enqueue retries.
- **Line, dial, and wire signal lifecycle:**
  `Event.dialed none` records pool failure without adding sockets/opening entries; `Event.dialed
  (some ..)` allocates a fresh line id, registers its socket and opening entry, and emits
  `Action.runWire`; `Event.wireDone` on a closed unopened line erases its socket without inserting
  a phantom line or `moreReadable` entry; `handleSignal` ignores replies on idle lines or with
  mismatched request numbers, erases opening entries on `.failed`, and checks in `.closed` lines
  as non-reusable; `submitOnLine` on an unknown line id is a no-op.
- **Deadlines & wakeup scheduling:**
  `collectStaleCancels`, `collectLateClients`, and `collectSlowLines` characterize exactly the
  timed-out cancels, expired clients, and overdue lines; `nextRetryAt`, `nextCancelDeadline`, and
  `nextDeadline` lower-bound every scheduled retry, cancel socket, waiting client, and active or
  opening line; non-empty `moreReadable` or `pending` schedules an immediate wakeup (`wakeAt = some now`).
- **Local ID pool (`tryDrawLocalId`, `recordFetchedId`):**
  Cached IDs replay without mutating state; missing `Sql.Sequence` fails closed without mutation;
  drawing from an available lane returns `lane.next`, advances `lane.next` by 1, rotates the lane,
  and records the ID for retry replay; an empty/under-populated supply requests a sequence fetch
  without mutating state; `recordFetchedId` refills the supply and records the fetched ID.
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

/-! ## Local ID pool (`tryDrawLocalId`, `recordFetchedId`) -/

/-- When `jobId` already cached an ID at `slot`, `tryDrawLocalId` replays it without mutating `st`. -/
theorem tryDrawLocalId_cached (cfg : Config) (st : State S D F) (jobId slot : Nat)
    (cached : Int64)
    (hcache : CallFlow.takeId (st.rstates[jobId]?.getD {}) slot = some cached) :
    tryDrawLocalId cfg st jobId slot = (.ok cached, st) := by
  simp [tryDrawLocalId, hcache]

/-- When `st.supply` holds at least `cfg.policy.max` lanes and the head lane has an available ID
(`lane.next + 1 ≤ lane.limit`), `tryDrawLocalId` returns `Int64.ofNat lane.next`, advances
`lane.next` by 1, rotates the lane to the back, and records the drawn ID in `rstates[jobId]`. -/
theorem tryDrawLocalId_draws_one (cfg : Config) (st : State S D F) (jobId slot : Nat)
    (seq : Sql.Sequence) (lane : Ids.Block) (rest : List Ids.Block)
    (hseq : cfg.sequence = some seq)
    (hcache : CallFlow.takeId (st.rstates[jobId]?.getD {}) slot = none)
    (hlanes : st.supply.lanes = lane :: rest)
    (hfull : cfg.policy.max ≤ (lane :: rest).length)
    (havail : lane.next + 1 ≤ lane.limit) :
    let res := tryDrawLocalId cfg st jobId slot
    res.1 = .ok (Int64.ofNat lane.next) ∧
    res.2.supply = { lanes := rest ++ [{ lane with next := lane.next + 1 }] } ∧
    res.2.rstates[jobId]? =
      some (CallFlow.recordId (st.rstates[jobId]?.getD {}) (Int64.ofNat lane.next)) := by
  have hnotlt : ¬ (lane :: rest).length < cfg.policy.max := by omega
  simp only [tryDrawLocalId, hcache, hseq, Ids.Supply.take, hlanes, hnotlt, havail,
    ↓reduceIte, Std.HashMap.getElem?_insert_self, and_self]

/-- When `st.supply.lanes` is empty and a sequence is configured, `tryDrawLocalId` requests a
sequence fetch (`.error (some seq)`) without mutating `st`. -/
theorem tryDrawLocalId_empty_requests_fetch (cfg : Config) (st : State S D F) (jobId slot : Nat)
    (seq : Sql.Sequence)
    (hseq : cfg.sequence = some seq)
    (hcache : CallFlow.takeId (st.rstates[jobId]?.getD {}) slot = none)
    (hempty : st.supply.lanes = []) :
    tryDrawLocalId cfg st jobId slot = (.error (some seq), st) := by
  simp [tryDrawLocalId, hcache, hseq, Ids.Supply.take, hempty]

/-- `recordFetchedId` returns `Int64.ofNat first`, refills `supply` with the remaining block, and
records the drawn ID in `rstates[jobId]`. -/
theorem recordFetchedId_records_and_refills (cfg : Config) (st : State S D F)
    (jobId first block : Nat) :
    let res := recordFetchedId cfg st jobId first block
    res.1 = Int64.ofNat first ∧
    res.2.supply = st.supply.refill cfg.policy.max first block 1 ∧
    res.2.rstates[jobId]? =
      some (CallFlow.recordId (st.rstates[jobId]?.getD {}) (Int64.ofNat first)) := by
  simp [recordFetchedId]

/-! ## Universal pool invariants across every `Event` -/

private theorem tryDrawLocalId_pool (cfg : Config) (st : State S D F) (jobId slot : Nat) :
    (tryDrawLocalId cfg st jobId slot).2.pool = st.pool := by
  unfold tryDrawLocalId
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

private theorem advanceOnLine_pool (cfg : Config) (now id : Nat) (job : JobOf D F) :
    ∀ (fuel : Nat) (line : LineOf S D F) (step : StepOf D) (ctx : TurnCtx S D F),
      (advanceOnLine cfg now id job fuel line step ctx).2.2.st.pool = ctx.st.pool
  | 0, _, _, _ => rfl
  | fuel + 1, line, step, ctx => by
    unfold advanceOnLine
    cases step with
    | send req onReply isCommit =>
      dsimp only; split <;> simp [giveUpOnLine, pushTodo, emit]
    | needId slot onId inTx =>
      dsimp only
      split
      · simp [giveUpOnLine, pushTodo]
      · have hpool := tryDrawLocalId_pool cfg ctx.st job.id slot
        cases hdraw : (tryDrawLocalId cfg ctx.st job.id slot).1 with
        | ok freshId =>
          simpa [hpool] using advanceOnLine_pool cfg now id job fuel line (onId freshId)
            { ctx with st := (tryDrawLocalId cfg ctx.st job.id slot).2 }
        | error e =>
          cases e <;> simp [emit, hpool]
    | done attempt deliver =>
      simp [pushTodo]

private theorem handleSignal_pool (cfg : Config) (now id : Nat) (line : LineOf S D F)
    (sig : Wire.Signal) (ctx : TurnCtx S D F) :
    (handleSignal cfg now id line sig ctx).2.2.st.pool = ctx.st.pool := by
  unfold handleSignal
  cases sig with
  | redialed _ _ => rfl
  | opened => rfl
  | reply replied reply =>
    cases line.use with
    | idle => rfl
    | ids job slot onId awaited =>
      dsimp only
      split
      · repeat (first | split | rfl)
        all_goals simp [pushTodo, recordFetchedId]
      · rfl
    | idsInTx job slot onId awaited =>
      dsimp only
      split
      · cases hseq : cfg.sequence with
        | none =>
          dsimp only
          exact advanceOnLine_pool cfg now id job 64 { line with use := .idle } _ ctx
        | some seq =>
          cases hrows : Sql.rowsOf reply with
          | none =>
            dsimp only
            exact advanceOnLine_pool cfg now id job 64 { line with use := .idle } _ ctx
          | some r =>
            dsimp only
            cases hfetch : Sql.Sequence.fetched r with
            | none =>
              dsimp only
              exact advanceOnLine_pool cfg now id job 64 { line with use := .idle } _ ctx
            | some first =>
              dsimp only
              split
              · simp [giveUpOnLine, pushTodo]
              · simpa [recordFetchedId] using
                  advanceOnLine_pool cfg now id job 64 { line with use := .idle }
                    (onId (recordFetchedId cfg ctx.st job.id first seq.block).1)
                    { ctx with st := (recordFetchedId cfg ctx.st job.id first seq.block).2 }
      · rfl
    | attempt job onReply isCommit awaited =>
      dsimp only
      split
      · exact advanceOnLine_pool cfg now id job 64 { line with use := .idle } (onReply reply) ctx
      · rfl
    | prune awaited =>
      dsimp only
      split <;> rfl
  | failed why =>
    rcases line with ⟨w, u, c⟩
    cases why <;> cases u <;> (dsimp only; split <;> simp [emit, pushTodo])
    all_goals split <;> rfl
  | closed _ =>
    dsimp only; split <;> rfl

private theorem submitOnLine_pool (cfg : Config) (now conn : Nat) (want : WantOf D F)
    (ctx : TurnCtx S D F) :
    (submitOnLine cfg now conn want ctx).2.st.pool = ctx.st.pool := by
  unfold submitOnLine
  dsimp only
  split
  · rfl
  · split <;> rfl

private theorem refused_pool (want : WantOf D F) (ctx : TurnCtx S D F) :
    (refused want ctx).st.pool = ctx.st.pool := by
  cases want <;> rfl

private theorem stepJob_pool (cfg : Config) (now : Nat) (job : JobOf D F) (s : StepOf D)
    (ctx : TurnCtx S D F) :
    (stepJob cfg now job s ctx).st.pool = ctx.st.pool := by
  unfold stepJob
  cases s with
  | done _ _ => rfl
  | send _ _ _ => dsimp only; split <;> rfl
  | needId slot onId _ =>
    dsimp only
    split
    · rfl
    · have hpool := tryDrawLocalId_pool cfg ctx.st job.id slot
      cases hdraw : (tryDrawLocalId cfg ctx.st job.id slot).1 with
      | ok _ => exact hpool
      | error e => cases e <;> exact hpool

private theorem applyDecision_pool (now : Nat) (job : JobOf D F) (deliver : Option D)
    (d : CallFlow.Decision Unit Unit) (ctx : TurnCtx S D F) :
    (applyDecision now job deliver d ctx).st.pool = ctx.st.pool := by
  cases d with
  | retry _ _ => rfl
  | done outcome =>
    cases outcome with
    | ok _ =>
      simp only [applyDecision, emit]
      cases deliver <;> split <;> rfl
    | aborted _ =>
      simp only [applyDecision, emit]
      cases deliver <;> rfl
    | failed _ | unknown _ => rfl

private theorem ended_pool (cfg : Config) (now : Nat) (job : JobOf D F)
    (attempt : Attempt Unit Unit) (deliver : Option D) (ctx : TurnCtx S D F) :
    (ended cfg now job attempt deliver ctx).st.pool = ctx.st.pool := by
  unfold ended
  dsimp only
  cases attempt with
  | conflict | dropped =>
    dsimp only
    split
    · exact applyDecision_pool now job deliver _ _
    · rfl
  | committed _ | aborted _ | refused _ | error _ | unknown =>
    exact applyDecision_pool now job deliver _ _

private theorem endedWithJitter_pool (cfg : Config) (now jitter : Nat) (job : JobOf D F)
    (attempt : Attempt Unit Unit) (deliver : Option D) (ctx : TurnCtx S D F) :
    (endedWithJitter cfg now jitter job attempt deliver ctx).st.pool = ctx.st.pool := by
  unfold endedWithJitter
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split <;> exact applyDecision_pool now job deliver _ _

private theorem pooled_pool_eq (cfg : Config) (now : Nat) (ev : Lanes.Pool.Event)
    (ctx : TurnCtx S D F) :
    (pooled cfg now ev ctx).st.pool = (Lanes.Pool.step cfg.policy ctx.st.pool ev).1 := by
  unfold pooled
  dsimp only
  suffices ∀ (acts : List Lanes.Pool.Action) (c : TurnCtx S D F),
      (acts.foldl (init := c) fun ctx action =>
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
          | none => { ctx with st := { st with lines } }).st.pool = c.st.pool by
    exact this _ _
  intro acts
  induction acts with
  | nil => intro c; rfl
  | cons act acts ih =>
    intro c
    rw [List.foldl, ih]
    cases act with
    | connect => rfl
    | give client conn =>
      dsimp only
      cases hc : c.st.clients[client]? with
      | none => rfl
      | some p =>
        rcases p with ⟨want, until_ms⟩
        dsimp only
        split
        · exact refused_pool _ _
        · have hs := submitOnLine_pool cfg now conn want
            { c with st := { c.st with clients := c.st.clients.erase client } }
          split
          · exact hs
          · rw [refused_pool]; exact hs
    | refuse client _ =>
      dsimp only
      split
      · exact refused_pool _ _
      · rfl
    | close conn =>
      dsimp only
      split <;> rfl

private theorem pooled_preserves_pool_inv (cfg : Config) (now : Nat)
    (P : Lanes.Pool.State → Prop)
    (hstep : ∀ p e, P p → P (Lanes.Pool.step cfg.policy p e).1)
    (ev : Lanes.Pool.Event) (ctx : TurnCtx S D F) (hp : P ctx.st.pool) :
    P (pooled cfg now ev ctx).st.pool := by
  rw [pooled_pool_eq]
  exact hstep ctx.st.pool ev hp

private theorem drainLoop_preserves_pool_inv (cfg : Config) (now : Nat)
    (P : Lanes.Pool.State → Prop)
    (hstep : ∀ p e, P p → P (Lanes.Pool.step cfg.policy p e).1) :
    ∀ (fuel : Nat) (ctx : TurnCtx S D F), P ctx.st.pool → P (drainLoop cfg now fuel ctx).st.pool
  | 0, ctx, hp => by
    unfold drainLoop; split <;> exact hp
  | fuel + 1, ctx, hp => by
    unfold drainLoop
    split
    · exact hp
    · have hbatch : ∀ (items : List (TodoOf D F)) (c : TurnCtx S D F),
          P c.st.pool →
          P (items.foldl (init := c) fun ctx item =>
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
            | .ended job attempt deliver => ended cfg now job attempt deliver ctx).st.pool := by
        intro items
        induction items with
        | nil => intro c hc; exact hc
        | cons item items ih =>
          intro c hc
          apply ih
          cases item with
          | pool ev => exact pooled_preserves_pool_inv cfg now P hstep ev c hc
          | start job => rw [stepJob_pool]; exact hc
          | step job next => rw [stepJob_pool]; exact hc
          | advanceLine id job next =>
            dsimp only
            cases hl : c.st.lines[id]? with
            | none => exact hc
            | some line =>
              dsimp only
              have ha := advanceOnLine_pool cfg now id job 64 line next
                { c with st := { c.st with lines := c.st.lines.erase id } }
              split
              · rw [ha]; exact hc
              · split
                · simp only [ha]; exact hc
                · simp only [ha]; exact hc
          | ended job attempt deliver => rw [ended_pool]; exact hc
      dsimp only
      rw [← Array.foldl_toList]
      exact drainLoop_preserves_pool_inv cfg now P hstep fuel _ (hbatch ctx.todo.toList { ctx with todo := #[] } hp)

private theorem drain_preserves_pool_inv (cfg : Config) (now : Nat)
    (P : Lanes.Pool.State → Prop)
    (hstep : ∀ p e, P p → P (Lanes.Pool.step cfg.policy p e).1)
    (ctx : TurnCtx S D F) (hp : P ctx.st.pool) :
    P (drain cfg now ctx).st.pool := by
  unfold drain
  dsimp only
  apply drainLoop_preserves_pool_inv cfg now P hstep
  split <;> exact hp

private theorem foldl_preserves_pool {α : Type} (f : TurnCtx S D F → α → TurnCtx S D F)
    (hf : ∀ c x, (f c x).st.pool = c.st.pool) (xs : List α) (ctx : TurnCtx S D F) :
    (xs.foldl f ctx).st.pool = ctx.st.pool := by
  induction xs generalizing ctx with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [List.foldl]
    rw [ih (f ctx x), hf ctx x]

private theorem turn_preserves_pool_inv (cfg : Config)
    (P : Lanes.Pool.State → Prop)
    (hstep : ∀ p e, P p → P (Lanes.Pool.step cfg.policy p e).1)
    (st : State S D F) (ev : Event S D F) (hp : P st.pool) :
    P (turn cfg st ev).1.pool := by
  unfold turn
  dsimp only
  cases ev with
  | start reqId call step onFail now =>
    exact drain_preserves_pool_inv cfg now P hstep _ hp
  | dialed opened now =>
    cases opened with
    | none => exact drain_preserves_pool_inv cfg now P hstep _ hp
    | some _ => exact hp
  | wireDone id line w' sigs hitCap flags now =>
    apply drain_preserves_pool_inv cfg now P hstep
    have h1 : (if hitCap && !w'.closed then
        let moreReadable := st.moreReadable
        let st' : State S D F := { st with moreReadable := #[] }
        ({ st := { st' with moreReadable := moreReadable.push (w'.socket, flags) } } : TurnCtx S D F)
      else { st }).st.pool = st.pool := by
      split <;> rfl
    have hfold : ∀ (xs : List Wire.Signal) (l : LineOf S D F) (b : Bool) (c : TurnCtx S D F),
        (xs.foldl (init := (l, b, c)) fun (line, handedOff, ctx) sig =>
          let (line', sentNow, ctx') := handleSignal cfg now id line sig ctx
          (line', handedOff || sentNow, ctx')).2.2.st.pool = c.st.pool := by
      intro xs
      induction xs with
      | nil => intro _ _ _; rfl
      | cons sig xs ih =>
        intro l b c
        dsimp only [List.foldl]
        rw [ih, handleSignal_pool]
    have h2 : (sigs.foldl (init := ({ line with wire := w' }, false,
        if hitCap && !w'.closed then
          let moreReadable := st.moreReadable
          let st' : State S D F := { st with moreReadable := #[] }
          ({ st := { st' with moreReadable := moreReadable.push (w'.socket, flags) } } : TurnCtx S D F)
        else { st })) fun (line, handedOff, ctx) sig =>
        let (line', sentNow, ctx') := handleSignal cfg now id line sig ctx
        (line', handedOff || sentNow, ctx')).2.2.st.pool = st.pool := by
      rw [← Array.foldl_toList, hfold, h1]
    generalize hres : sigs.foldl (init := ({ line with wire := w' }, false,
        if hitCap && !w'.closed then
          let moreReadable := st.moreReadable
          let st' : State S D F := { st with moreReadable := #[] }
          ({ st := { st' with moreReadable := moreReadable.push (w'.socket, flags) } } : TurnCtx S D F)
        else { st })) (fun (line, handedOff, ctx) sig =>
        let (line', sentNow, ctx') := handleSignal cfg now id line sig ctx
        (line', handedOff || sentNow, ctx')) = res at h2 ⊢
    rcases res with ⟨l', b', c'⟩
    dsimp only at h2 ⊢
    split
    · rw [h2]; exact hp
    · split
      · change P c'.st.pool; rw [h2]; exact hp
      · change P c'.st.pool; rw [h2]; exact hp
  | retryJitter job attempt jitter now =>
    rw [endedWithJitter_pool]; exact hp
  | cancelStarted id c retireLine =>
    dsimp only; split <;> exact hp
  | tick now =>
    apply drain_preserves_pool_inv cfg now P hstep
    rw [foldl_preserves_pool (hf := fun c' id => by
      cases h : c'.st.lines[id]? with
      | none => rfl
      | some line =>
        rcases line with ⟨w, u, c⟩
        dsimp only
        cases u <;> cases w.opened <;> cases w.conn.cancelBytes <;> rfl)]
    rw [foldl_preserves_pool (fun ctx client => pushTodo ctx (.pool (.expire client))) (fun _ _ => rfl)]
    split
    · rw [foldl_preserves_pool
        (fun ctx sock => emit { ctx with st := { ctx.st with cancels := ctx.st.cancels.erase sock } } (.closeSocket sock))
        (fun _ _ => rfl)]
      exact hp
    · rw [← Array.foldl_toList,
          foldl_preserves_pool (fun ctx (p : Nat × TodoOf D F) => pushTodo ctx p.2) (fun _ _ => rfl)]
      dsimp only
      rw [foldl_preserves_pool
        (fun ctx sock => emit { ctx with st := { ctx.st with cancels := ctx.st.cancels.erase sock } } (.closeSocket sock))
        (fun _ _ => rfl)]
      exact hp
  | startPrune now =>
    exact drain_preserves_pool_inv cfg now P hstep _ hp
  | cancel reqId now =>
    dsimp only
    split
    · rw [foldl_preserves_pool (hf := fun c' p => by
        cases p.2.wire.conn.cancelBytes <;> rfl)]
      rw [foldl_preserves_pool (fun ctx client => pushTodo ctx (.pool (.expire client))) (fun _ _ => rfl)]
      exact hp
    · apply drain_preserves_pool_inv cfg now P hstep
      rw [foldl_preserves_pool (hf := fun c' p => by
        cases p.2.wire.conn.cancelBytes <;> rfl)]
      rw [foldl_preserves_pool (fun ctx client => pushTodo ctx (.pool (.expire client))) (fun _ _ => rfl)]
      exact hp
  | stop now =>
    dsimp only
    rw [foldl_emit_st]
    dsimp only
    rw [foldl_emit_st]
    dsimp only
    apply drain_preserves_pool_inv cfg now P hstep
    rw [foldl_preserves_pool (fun ctx _ => pushTodo ctx (.pool .failed)) (fun _ _ => rfl)]
    dsimp only [pushTodo]
    rw [foldl_preserves_pool (fun ctx (p : JobOf D F × Outcome Empty Empty) =>
      emit (emit ctx (.count p.1.call (.endedEmpty p.2))) (.fail p.1.onFail p.2)) (fun _ _ => rfl)]
    split <;> exact hp

/-- Every `turn` transition preserves the pool connection bound `st.pool.size ≤ cfg.policy.max`. -/
theorem turn_pool_size_le (cfg : Config) (st : State S D F) (ev : Event S D F)
    (h : st.pool.size ≤ cfg.policy.max) :
    (turn cfg st ev).1.pool.size ≤ cfg.policy.max :=
  turn_preserves_pool_inv cfg (·.size ≤ cfg.policy.max) (Lanes.Pool.step_size cfg.policy) st ev h

/-- Every `turn` transition preserves the pool waiter queue bound
`st.pool.waiting.length ≤ cfg.policy.waiting_max`. -/
theorem turn_pool_waiting_le (cfg : Config) (st : State S D F) (ev : Event S D F)
    (h : st.pool.waiting.length ≤ cfg.policy.waiting_max) :
    (turn cfg st ev).1.pool.waiting.length ≤ cfg.policy.waiting_max :=
  turn_preserves_pool_inv cfg (·.waiting.length ≤ cfg.policy.waiting_max)
    (Lanes.Pool.step_waiting cfg.policy) st ev h

/-- Once the core's pool is closed (`st.pool.closed = true`), every subsequent `turn` event keeps
`st'.pool.closed = true`. -/
theorem turn_closed_stays_closed (cfg : Config) (st : State S D F) (ev : Event S D F)
    (h : st.pool.closed = true) :
    (turn cfg st ev).1.pool.closed = true :=
  turn_preserves_pool_inv cfg (·.closed = true)
    (fun p e hp => (Lanes.Pool.step_closed cfg.policy p e hp).1) st ev h

/-- Stopping the core (`Event.stop`) closes its pool (`st'.pool.closed = true`). -/
theorem turn_stop_closes_pool (cfg : Config) (st : State S D F) (now : Nat) :
    (turn cfg st (.stop now)).1.pool.closed = true := by
  unfold turn
  dsimp only
  generalize hfin : collectStopFinishes st.lines.toList st.clients.toList st.retries st.pending
    st.jittering.toList = fin
  rcases fin with ⟨finishes, clearedPrune⟩
  dsimp only
  rw [foldl_emit_st]
  dsimp only
  rw [foldl_emit_st]
  dsimp only
  let ctx1 : TurnCtx S D F := if clearedPrune then emit { st } .pruneFinished else { st }
  let ctx2 : TurnCtx S D F := finishes.foldl (init := ctx1) fun ctx (job, res) =>
    emit (emit ctx (.count job.call (.endedEmpty res))) (.fail job.onFail res)
  have htodo2 : ctx2.todo = #[] := by
    have h1 : ctx1.todo = #[] := by dsimp only [ctx1]; split <;> rfl
    exact (foldl_emit_todo (fun ctx (p : JobOf D F × Outcome Empty Empty) =>
      emit (emit ctx (.count p.1.call (.endedEmpty p.2))) (.fail p.1.onFail p.2))
      (fun _ _ => rfl) finishes ctx1).trans h1
  let ctx3 : TurnCtx S D F :=
    { ctx2 with st := { ctx2.st with clients := {}, rstates := {}, jittering := {}, opening := [], pending := #[] } }
  let ctx4 := pushTodo ctx3 (.pool .close)
  let ctx5 := ctx2.st.opening.foldl (init := ctx4) fun ctx _ => pushTodo ctx (.pool .failed)
  have h5pend : ctx5.st.pending = #[] := by
    have h := foldl_pushTodo_pool_only .failed ctx2.st.opening ctx4 ⟨rfl, rfl, rfl⟩
      (pushTodo_pool_only ctx3 .close (by intro _ h; simp [ctx3, htodo2] at h)) rfl
    exact h.2.2
  have hhead : ∃ rest, ctx5.todo.toList = .pool .close :: rest := by
    have haux : ∀ (xs : List Nat) (c : TurnCtx S D F) (r : List (TodoOf D F)),
        c.todo.toList = .pool .close :: r →
        ∃ r', (xs.foldl (init := c) fun ctx _ => pushTodo ctx (.pool .failed)).todo.toList =
          .pool .close :: r' := by
      intro xs
      induction xs with
      | nil => intro c r hr; exact ⟨r, hr⟩
      | cons _ xs ih =>
        intro c r hr
        apply ih (pushTodo c (.pool .failed)) (r ++ [.pool .failed])
        simp [pushTodo, hr]
    exact haux ctx2.st.opening ctx4 [] (by simp [ctx4, ctx3, pushTodo, htodo2])
  rcases hhead with ⟨rest, hrest⟩
  change (drain cfg now ctx5).st.pool.closed = true
  unfold drain
  simp only [h5pend, Array.isEmpty_empty, ↓reduceIte]
  have hfuel : ∃ f, max 256 (ctx5.st.clients.size * 4 + ctx5.st.lines.size * 4 +
      ctx5.st.retries.size * 4 + 256) = f + 1 := by
    refine ⟨max 256 (ctx5.st.clients.size * 4 + ctx5.st.lines.size * 4 +
      ctx5.st.retries.size * 4 + 256) - 1, ?_⟩
    omega
  rcases hfuel with ⟨f, hf⟩
  rw [hf]
  unfold drainLoop
  have hne : ctx5.todo.isEmpty = false := by
    have hsz : ctx5.todo.size = (.pool .close :: rest).length := by
      rw [← Array.length_toList, hrest]
    simp [Array.isEmpty, hsz]
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [← Array.foldl_toList, hrest]
  dsimp only [List.foldl]
  have hclosed1 : (pooled cfg now .close { ctx5 with todo := #[] }).st.pool.closed = true := by
    rw [pooled_pool_eq]
    exact (Lanes.Pool.close_closed cfg.policy ctx5.st.pool).1
  apply drainLoop_preserves_pool_inv cfg now (·.closed = true)
    (fun p e hp => (Lanes.Pool.step_closed cfg.policy p e hp).1) f
  have hrest_pres : ∀ (items : List (TodoOf D F)) (c : TurnCtx S D F),
      c.st.pool.closed = true →
      (items.foldl (init := c) fun ctx item =>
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
        | .ended job attempt deliver => ended cfg now job attempt deliver ctx).st.pool.closed = true := by
    intro items
    induction items with
    | nil => intro c hc; exact hc
    | cons item items ih =>
      intro c hc
      apply ih
      cases item with
      | pool ev =>
        exact pooled_preserves_pool_inv cfg now (·.closed = true)
          (fun p e hp => (Lanes.Pool.step_closed cfg.policy p e hp).1) ev c hc
      | start job => rw [stepJob_pool]; exact hc
      | step job next => rw [stepJob_pool]; exact hc
      | advanceLine id job next =>
        dsimp only
        cases hl : c.st.lines[id]? with
        | none => exact hc
        | some line =>
          dsimp only
          have ha := advanceOnLine_pool cfg now id job 64 line next
            { c with st := { c.st with lines := c.st.lines.erase id } }
          split
          · rw [ha]; exact hc
          · split
            · simp only [ha]; exact hc
            · simp only [ha]; exact hc
      | ended job attempt deliver => rw [ended_pool]; exact hc
  exact hrest_pres rest _ hclosed1

/-! ## Closed-core no-dial and closed-start soundness -/

/-- Predicate recognizing `Action.dial`. -/
def Action.isDial : Action S D F → Bool
  | .dial => true
  | _ => false

private def NoDial (acts : Array (Action S D F)) : Prop :=
  ∀ a ∈ acts.toList, a.isDial = false

private theorem emit_noDial {ctx : TurnCtx S D F} {a : Action S D F}
    (h : NoDial ctx.acts) (ha : a.isDial = false) : NoDial (emit ctx a).acts := by
  intro x hx
  simp only [emit, Array.toList_push, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact h x hx
  · exact ha

private theorem foldl_preserves_prop {α : Type} (P : TurnCtx S D F → Prop)
    (f : TurnCtx S D F → α → TurnCtx S D F)
    (hf : ∀ c x, P c → P (f c x)) (xs : List α) (ctx : TurnCtx S D F) (h : P ctx) :
    P (xs.foldl f ctx) := by
  induction xs generalizing ctx with
  | nil => exact h
  | cons x xs ih => exact ih (f ctx x) (hf ctx x h)

private theorem advanceOnLine_noDial (cfg : Config) (now id : Nat) (job : JobOf D F) :
    ∀ (fuel : Nat) (line : LineOf S D F) (step : StepOf D) (ctx : TurnCtx S D F),
      NoDial ctx.acts → NoDial (advanceOnLine cfg now id job fuel line step ctx).2.2.acts
  | 0, _, _, _, h => h
  | fuel + 1, line, step, ctx, h => by
    unfold advanceOnLine
    cases step with
    | send req onReply isCommit =>
      dsimp only; split
      · exact h
      · exact emit_noDial h rfl
    | needId slot onId inTx =>
      dsimp only; split
      · exact h
      · cases hdraw : (tryDrawLocalId cfg ctx.st job.id slot).1 with
        | ok freshId =>
          exact advanceOnLine_noDial cfg now id job fuel line (onId freshId)
            { ctx with st := (tryDrawLocalId cfg ctx.st job.id slot).2 } h
        | error e =>
          cases e <;> exact emit_noDial h rfl
    | done _ _ => exact h

private theorem handleSignal_noDial (cfg : Config) (now id : Nat) (line : LineOf S D F)
    (sig : Wire.Signal) (ctx : TurnCtx S D F) (h : NoDial ctx.acts) :
    NoDial (handleSignal cfg now id line sig ctx).2.2.acts := by
  unfold handleSignal
  cases sig with
  | redialed _ _ => exact h
  | opened => exact h
  | reply replied reply =>
    cases line.use with
    | idle => exact h
    | ids job slot onId awaited =>
      dsimp only; split
      · repeat (first | split | exact h)
      · exact h
    | idsInTx job slot onId awaited =>
      dsimp only; split
      · cases hseq : cfg.sequence with
        | none =>
          dsimp only
          exact advanceOnLine_noDial cfg now id job 64 { line with use := .idle } _ ctx h
        | some seq =>
          cases hrows : Sql.rowsOf reply with
          | none =>
            dsimp only
            exact advanceOnLine_noDial cfg now id job 64 { line with use := .idle } _ ctx h
          | some r =>
            dsimp only
            cases hfetch : Sql.Sequence.fetched r with
            | none =>
              dsimp only
              exact advanceOnLine_noDial cfg now id job 64 { line with use := .idle } _ ctx h
            | some first =>
              dsimp only; split
              · exact h
              · exact advanceOnLine_noDial cfg now id job 64 { line with use := .idle }
                  (onId (recordFetchedId cfg ctx.st job.id first seq.block).1)
                  { ctx with st := (recordFetchedId cfg ctx.st job.id first seq.block).2 } h
      · exact h
    | attempt job onReply isCommit awaited =>
      dsimp only; split
      · exact advanceOnLine_noDial cfg now id job 64 { line with use := .idle } (onReply reply) ctx h
      · exact h
    | prune awaited =>
      dsimp only; split
      · exact emit_noDial h rfl
      · exact h
  | failed why =>
    rcases line with ⟨w, u, c⟩
    cases why <;> cases u <;>
      (dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; split <;>
        first | exact h | exact emit_noDial h rfl)
  | closed _ =>
    dsimp only; split
    · exact emit_noDial h rfl
    · exact h

private theorem refused_noDial (want : WantOf D F) (ctx : TurnCtx S D F) (h : NoDial ctx.acts) :
    NoDial (refused want ctx).acts := by
  cases want with
  | ids _ _ _ | attempt _ _ _ _ => exact h
  | prune => exact emit_noDial h rfl

private theorem stepJob_noDial (cfg : Config) (now : Nat) (job : JobOf D F) (s : StepOf D)
    (ctx : TurnCtx S D F) (h : NoDial ctx.acts) :
    NoDial (stepJob cfg now job s ctx).acts := by
  unfold stepJob
  cases s with
  | done _ _ => exact h
  | send _ _ _ => dsimp only; split <;> exact h
  | needId slot onId _ =>
    dsimp only; split
    · exact h
    · cases hdraw : (tryDrawLocalId cfg ctx.st job.id slot).1 with
      | ok _ => exact h
      | error e => cases e <;> exact h

private theorem applyDecision_noDial (now : Nat) (job : JobOf D F) (deliver : Option D)
    (d : CallFlow.Decision Unit Unit) (ctx : TurnCtx S D F) (h : NoDial ctx.acts) :
    NoDial (applyDecision now job deliver d ctx).acts := by
  cases d with
  | retry _ _ => exact h
  | done outcome =>
    cases outcome with
    | ok _ =>
      simp only [applyDecision]
      have h1 : NoDial (emit { ctx with st := { ctx.st with rstates := ctx.st.rstates.erase job.id } }
          (.count job.call (.ended (.ok ())))).acts := emit_noDial h rfl
      cases deliver with
      | none =>
        dsimp only; split
        · exact emit_noDial h1 rfl
        · exact h1
      | some d =>
        dsimp only; split
        · exact emit_noDial (emit_noDial h1 rfl) rfl
        · exact emit_noDial h1 rfl
    | aborted _ =>
      simp only [applyDecision]
      have h1 : NoDial (emit { ctx with st := { ctx.st with rstates := ctx.st.rstates.erase job.id } }
          (.count job.call (.ended (.aborted ())))).acts := emit_noDial h rfl
      cases deliver with
      | none => exact h1
      | some d => exact emit_noDial h1 rfl
    | failed _ =>
      exact emit_noDial (emit_noDial h rfl) rfl
    | unknown _ =>
      exact emit_noDial (emit_noDial h rfl) rfl

private theorem ended_noDial (cfg : Config) (now : Nat) (job : JobOf D F)
    (attempt : Attempt Unit Unit) (deliver : Option D) (ctx : TurnCtx S D F) (h : NoDial ctx.acts) :
    NoDial (ended cfg now job attempt deliver ctx).acts := by
  unfold ended
  dsimp only
  have h1 : NoDial (emit ctx (.count job.call (.attempted attempt))).acts := emit_noDial h rfl
  cases attempt with
  | conflict | dropped =>
    dsimp only; split
    · exact applyDecision_noDial now job deliver _ _ h1
    · exact emit_noDial h1 rfl
  | committed _ | aborted _ | refused _ | error _ | unknown =>
    exact applyDecision_noDial now job deliver _ _ h1

private theorem endedWithJitter_noDial (cfg : Config) (now jitter : Nat) (job : JobOf D F)
    (attempt : Attempt Unit Unit) (deliver : Option D) (ctx : TurnCtx S D F) (h : NoDial ctx.acts) :
    NoDial (endedWithJitter cfg now jitter job attempt deliver ctx).acts := by
  unfold endedWithJitter
  dsimp only; split
  · exact h
  · split
    · exact h
    · split <;> exact applyDecision_noDial now job deliver _ _ h

private theorem pooled_closed_noDial (cfg : Config) (now : Nat) (ev : Lanes.Pool.Event)
    (ctx : TurnCtx S D F) (hclosed : ctx.st.pool.closed = true) (hnd : NoDial ctx.acts) :
    (pooled cfg now ev ctx).st.pool.closed = true ∧ NoDial (pooled cfg now ev ctx).acts := by
  have hpool : (pooled cfg now ev ctx).st.pool.closed = true :=
    pooled_preserves_pool_inv cfg now (·.closed = true)
      (fun p e hp => (Lanes.Pool.step_closed cfg.policy p e hp).1) ev ctx hclosed
  refine ⟨hpool, ?_⟩
  unfold pooled
  dsimp only
  have hacts := (Lanes.Pool.step_closed cfg.policy ctx.st.pool ev hclosed).2
  suffices ∀ (acts : List Lanes.Pool.Action) (c : TurnCtx S D F),
      (∀ a ∈ acts, (∃ w why, a = .refuse w why) ∨ ∃ conn, a = .close conn) →
      NoDial c.acts →
      NoDial (acts.foldl (init := c) fun ctx action =>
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
          | none => { ctx with st := { st with lines } }).acts by
    exact this _ _ hacts hnd
  intro acts
  induction acts with
  | nil => intro c _ hc; exact hc
  | cons act acts ih =>
    intro c ha hc
    apply ih _ (fun x hx => ha x (List.mem_cons_of_mem _ hx))
    rcases ha act (List.mem_cons_self ..) with ⟨w, why, rfl⟩ | ⟨conn, rfl⟩
    · dsimp only
      cases c.st.clients[w]? with
      | none => exact hc
      | some p => exact refused_noDial p.1 _ hc
    · dsimp only
      cases c.st.lines[conn]? with
      | none => exact hc
      | some line => exact emit_noDial hc rfl

private theorem drainLoop_closed_noDial (cfg : Config) (now : Nat) :
    ∀ (fuel : Nat) (ctx : TurnCtx S D F),
      ctx.st.pool.closed = true → NoDial ctx.acts →
      (drainLoop cfg now fuel ctx).st.pool.closed = true ∧ NoDial (drainLoop cfg now fuel ctx).acts
  | 0, ctx, hc, hnd => by
    unfold drainLoop; split <;> exact ⟨hc, hnd⟩
  | fuel + 1, ctx, hc, hnd => by
    unfold drainLoop
    split
    · exact ⟨hc, hnd⟩
    · have hbatch : ∀ (items : List (TodoOf D F)) (c : TurnCtx S D F),
          c.st.pool.closed = true → NoDial c.acts →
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
          c'.st.pool.closed = true ∧ NoDial c'.acts := by
        intro items
        induction items with
        | nil => intro c hc' hnd'; exact ⟨hc', hnd'⟩
        | cons item items ih =>
          intro c hc' hnd'
          apply ih
          · cases item with
            | pool ev => exact (pooled_closed_noDial cfg now ev c hc' hnd').1
            | start job => rw [stepJob_pool]; exact hc'
            | step job next => rw [stepJob_pool]; exact hc'
            | advanceLine id job next =>
              dsimp only
              cases c.st.lines[id]? with
              | none => exact hc'
              | some line =>
                dsimp only
                have ha := advanceOnLine_pool cfg now id job 64 line next
                  { c with st := { c.st with lines := c.st.lines.erase id } }
                split
                · rw [ha]; exact hc'
                · split <;> (simp only [ha]; exact hc')
            | ended job attempt deliver => rw [ended_pool]; exact hc'
          · cases item with
            | pool ev => exact (pooled_closed_noDial cfg now ev c hc' hnd').2
            | start job => exact stepJob_noDial cfg now job job.startStep c hnd'
            | step job next => exact stepJob_noDial cfg now job next c hnd'
            | advanceLine id job next =>
              dsimp only
              cases c.st.lines[id]? with
              | none => exact hnd'
              | some line =>
                dsimp only
                have ha := advanceOnLine_noDial cfg now id job 64 line next
                  { c with st := { c.st with lines := c.st.lines.erase id } } hnd'
                split
                · exact ha
                · split <;> exact ha
            | ended job attempt deliver => exact ended_noDial cfg now job attempt deliver c hnd'
      dsimp only
      rw [← Array.foldl_toList]
      have hres := hbatch ctx.todo.toList { ctx with todo := #[] } hc hnd
      exact drainLoop_closed_noDial cfg now fuel _ hres.1 hres.2

private theorem drain_closed_noDial (cfg : Config) (now : Nat) (ctx : TurnCtx S D F)
    (hc : ctx.st.pool.closed = true) (hnd : NoDial ctx.acts) :
    (drain cfg now ctx).st.pool.closed = true ∧ NoDial (drain cfg now ctx).acts := by
  unfold drain
  dsimp only
  apply drainLoop_closed_noDial cfg now
  · split <;> exact hc
  · split <;> exact hnd

/-- Once the core's pool is closed (`st.pool.closed = true`), no `Event` ever emits `Action.dial`. -/
theorem turn_closed_no_dial (cfg : Config) (st : State S D F) (ev : Event S D F)
    (hclosed : st.pool.closed = true) :
    ∀ a ∈ (turn cfg st ev).2.toList, a.isDial = false := by
  have hnd0 : NoDial (#[] : Array (Action S D F)) := by intro _ h; simp at h
  unfold turn
  dsimp only
  cases ev with
  | start reqId call step onFail now =>
    apply (drain_closed_noDial cfg now _ _ _).2
    · exact hclosed
    · exact emit_noDial hnd0 rfl
  | dialed opened now =>
    cases opened with
    | none => exact (drain_closed_noDial cfg now _ hclosed hnd0).2
    | some _ => exact emit_noDial hnd0 rfl
  | wireDone id line w' sigs hitCap flags now =>
    have hfold : ∀ (xs : List Wire.Signal) (l : LineOf S D F) (b : Bool) (c : TurnCtx S D F),
        c.st.pool.closed = true → NoDial c.acts →
        let r := xs.foldl (init := (l, b, c)) fun (line, handedOff, ctx) sig =>
          let (line', sentNow, ctx') := handleSignal cfg now id line sig ctx
          (line', handedOff || sentNow, ctx')
        r.2.2.st.pool.closed = true ∧ NoDial r.2.2.acts := by
      intro xs
      induction xs with
      | nil => intro _ _ _ hc hnd; exact ⟨hc, hnd⟩
      | cons sig xs ih =>
        intro l b c hc hnd
        dsimp only [List.foldl]
        apply ih
        · rw [handleSignal_pool]; exact hc
        · exact handleSignal_noDial cfg now id l sig c hnd
    cases hhit : (hitCap && !w'.closed)
    · simp only [hhit, Bool.false_eq_true, ↓reduceIte]
      have hres := hfold sigs.toList { line with wire := w' } false { st } hclosed hnd0
      rw [Array.foldl_toList] at hres
      apply (drain_closed_noDial cfg now _ _ _).2
      · split
        · exact hres.1
        · split <;> exact hres.1
      · split
        · exact hres.2
        · split <;> exact hres.2
    · simp only [hhit, ↓reduceIte]
      have hres := hfold sigs.toList { line with wire := w' } false
        { st := { st with moreReadable := st.moreReadable.push (w'.socket, flags) } } hclosed hnd0
      rw [Array.foldl_toList] at hres
      apply (drain_closed_noDial cfg now _ _ _).2
      · split
        · exact hres.1
        · split <;> exact hres.1
      · split
        · exact hres.2
        · split <;> exact hres.2
  | retryJitter job attempt jitter now =>
    exact endedWithJitter_noDial cfg now jitter job attempt none { st } hnd0
  | cancelStarted id c retireLine =>
    exact hnd0
  | tick now =>
    have h1 : ∀ (c : TurnCtx S D F), c.st.pool.closed = true ∧ NoDial c.acts →
        ∀ (xs : List UInt32),
        let c' := xs.foldl (init := c) fun ctx sock =>
          let cancels := ctx.st.cancels
          let st : State S D F := { ctx.st with cancels := {} }
          emit { ctx with st := { st with cancels := cancels.erase sock } } (.closeSocket sock)
        c'.st.pool.closed = true ∧ NoDial c'.acts := by
      intro c h xs
      apply foldl_preserves_prop (fun x => x.st.pool.closed = true ∧ NoDial x.acts)
      · intro _ _ ⟨hc, hnd⟩; exact ⟨hc, emit_noDial hnd rfl⟩
      · exact h
    have h2 : ∀ (c : TurnCtx S D F), c.st.pool.closed = true ∧ NoDial c.acts →
        ∀ (xs : List (Nat × TodoOf D F)),
        let c' := xs.foldl (init := c) fun ctx x => pushTodo ctx x.2
        c'.st.pool.closed = true ∧ NoDial c'.acts := by
      intro c h xs
      apply foldl_preserves_prop (fun x => x.st.pool.closed = true ∧ NoDial x.acts)
      · intro _ _ hc; exact hc
      · exact h
    have h3 : ∀ (c : TurnCtx S D F), c.st.pool.closed = true ∧ NoDial c.acts →
        ∀ (xs : List Nat),
        let c' := xs.foldl (init := c) fun ctx client => pushTodo ctx (.pool (.expire client))
        c'.st.pool.closed = true ∧ NoDial c'.acts := by
      intro c h xs
      apply foldl_preserves_prop (fun x => x.st.pool.closed = true ∧ NoDial x.acts)
      · intro _ _ hc; exact hc
      · exact h
    have h4 : ∀ (c : TurnCtx S D F), c.st.pool.closed = true ∧ NoDial c.acts →
        ∀ (xs : List Nat),
        let c' := xs.foldl (init := c) fun ctx id =>
          let lines := ctx.st.lines
          let st : State S D F := { ctx.st with lines := {} }
          match lines[id]? with
          | none => { ctx with st := { st with lines } }
          | some line =>
            let lines := lines.erase id
            let ctx : TurnCtx S D F := { ctx with st := { st with lines } }
            let ctx : TurnCtx S D F :=
              if line.wire.opened && !(line.use matches .idle) then
                match line.wire.conn.cancelBytes with
                | some bytes =>
                  emit ctx (.fireCancel id line.wire.peerAddr line.wire.peerPort bytes false)
                | none => ctx
              else ctx
            let (w', connActs) := Wire.stepConn line.wire .deadline
            emit ctx (.runWire id { line with wire := w' } connActs)
        c'.st.pool.closed = true ∧ NoDial c'.acts := by
      intro c h xs
      apply foldl_preserves_prop (fun x => x.st.pool.closed = true ∧ NoDial x.acts) _ _ xs c h
      intro c' id ⟨hc, hnd⟩
      dsimp only
      cases c'.st.lines[id]? with
      | none => exact ⟨hc, hnd⟩
      | some line =>
        dsimp only
        cases h1 : (line.wire.opened && !(line.use matches .idle)) with
        | false => exact ⟨hc, emit_noDial hnd rfl⟩
        | true =>
          cases h2 : line.wire.conn.cancelBytes with
          | none => exact ⟨hc, emit_noDial hnd rfl⟩
          | some bytes => exact ⟨hc, emit_noDial (emit_noDial hnd rfl) rfl⟩
    have hc1 := h1 { st } ⟨hclosed, hnd0⟩ (collectStaleCancels now st.cancels)
    apply (drain_closed_noDial cfg now _ _ _).2
    · exact (h4 _ (h3 _ (by
        split
        · exact hc1
        · rw [← Array.foldl_toList]
          apply h2; exact ⟨hc1.1, hc1.2⟩) _) _).1
    · exact (h4 _ (h3 _ (by
        split
        · exact hc1
        · rw [← Array.foldl_toList]
          apply h2; exact ⟨hc1.1, hc1.2⟩) _) _).2
  | startPrune now =>
    exact (drain_closed_noDial cfg now _ hclosed hnd0).2
  | cancel reqId now =>
    have h1 : ∀ (c : TurnCtx S D F), c.st.pool.closed = true ∧ NoDial c.acts →
        ∀ (xs : List Nat),
        let c' := xs.foldl (init := c) fun ctx client => pushTodo ctx (.pool (.expire client))
        c'.st.pool.closed = true ∧ NoDial c'.acts := by
      intro c h xs
      apply foldl_preserves_prop (fun x => x.st.pool.closed = true ∧ NoDial x.acts)
      · intro _ _ hc; exact hc
      · exact h
    have h2 : ∀ (c : TurnCtx S D F), c.st.pool.closed = true ∧ NoDial c.acts →
        ∀ (xs : List (Nat × LineOf S D F)),
        let c' := xs.foldl (init := c) fun ctx (id, line) =>
          match line.wire.conn.cancelBytes with
          | some bytes => emit ctx (.fireCancel id line.wire.peerAddr line.wire.peerPort bytes true)
          | none => ctx
        c'.st.pool.closed = true ∧ NoDial c'.acts := by
      intro c h xs
      apply foldl_preserves_prop (fun x => x.st.pool.closed = true ∧ NoDial x.acts) _ _ xs c h
      intro c' p ⟨hc, hnd⟩
      dsimp only
      cases p.2.wire.conn.cancelBytes with
      | none => exact ⟨hc, hnd⟩
      | some _ => exact ⟨hc, emit_noDial hnd rfl⟩
    dsimp only
    split
    · exact (h2 _ (h1 _ ⟨hclosed, hnd0⟩ _) _).2
    · apply (drain_closed_noDial cfg now _ _ _).2
      · exact (h2 _ (h1 _ ⟨hclosed, hnd0⟩ _) _).1
      · exact (h2 _ (h1 _ ⟨hclosed, hnd0⟩ _) _).2
  | stop now =>
    dsimp only
    generalize hfin : collectStopFinishes st.lines.toList st.clients.toList st.retries st.pending
      st.jittering.toList = fin
    rcases fin with ⟨finishes, clearedPrune⟩
    dsimp only
    have h1 : NoDial (if clearedPrune then emit { st } .pruneFinished else { st }).acts := by
      split
      · exact emit_noDial hnd0 rfl
      · exact hnd0
    have h2 := foldl_preserves_prop (fun c : TurnCtx S D F => NoDial c.acts)
      (fun ctx (p : JobOf D F × Outcome Empty Empty) =>
        emit (emit ctx (.count p.1.call (.endedEmpty p.2))) (.fail p.1.onFail p.2))
      (fun _ _ h => emit_noDial (emit_noDial h rfl) rfl) finishes _ h1
    apply foldl_preserves_prop (fun c : TurnCtx S D F => NoDial c.acts)
      (fun ctx (p : UInt32 × Wire.Cancel) => emit ctx (.closeSocket p.1))
      (fun _ _ h => emit_noDial h rfl)
    apply foldl_preserves_prop (fun c : TurnCtx S D F => NoDial c.acts)
      (fun ctx (p : Nat × LineOf S D F) => emit ctx (.dropWire p.1 p.2.wire))
      (fun _ _ h => emit_noDial h rfl)
    apply (drain_closed_noDial cfg now _ _ _).2
    · rw [foldl_preserves_pool (fun ctx _ => pushTodo ctx (.pool .failed)) (fun _ _ => rfl)]
      dsimp only [pushTodo]
      rw [foldl_preserves_pool (fun ctx (p : JobOf D F × Outcome Empty Empty) =>
        emit (emit ctx (.count p.1.call (.endedEmpty p.2))) (.fail p.1.onFail p.2)) (fun _ _ => rfl)]
      split <;> exact hclosed
    · apply foldl_preserves_prop (fun c : TurnCtx S D F => NoDial c.acts)
        (fun ctx _ => pushTodo ctx (.pool .failed)) (fun _ _ h => h)
      exact h2

/-- Predicate recognizing actions that open or touch a connection or request retry jitter:
`Action.dial`, `Action.runWire`, or `Action.needJitter`. -/
def Action.isStartSideEffect : Action S D F → Bool
  | .dial | .runWire .. | .needJitter .. => true
  | _ => false

private def ClosedStartInv (r0 : Array (Nat × TodoOf D F)) (j0 : Std.HashMap Nat (JobOf D F))
    (ctx : TurnCtx S D F) : Prop :=
  ctx.st.pool.closed = true ∧
  ctx.st.retries = r0 ∧
  ctx.st.jittering = j0 ∧
  (∀ item ∈ ctx.todo.toList, ∀ id job next, item ≠ .advanceLine id job next) ∧
  (∀ a ∈ ctx.acts.toList, a.isStartSideEffect = false)

private theorem emit_closedStartInv {r0 : Array (Nat × TodoOf D F)}
    {j0 : Std.HashMap Nat (JobOf D F)} {ctx : TurnCtx S D F} {a : Action S D F}
    (h : ClosedStartInv r0 j0 ctx) (ha : a.isStartSideEffect = false) :
    ClosedStartInv r0 j0 (emit ctx a) := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  intro x hx
  simp only [emit, Array.toList_push, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact h.2.2.2.2 x hx
  · exact ha

private theorem pushTodo_closedStartInv {r0 : Array (Nat × TodoOf D F)}
    {j0 : Std.HashMap Nat (JobOf D F)} {ctx : TurnCtx S D F} {item : TodoOf D F}
    (h : ClosedStartInv r0 j0 ctx) (hi : ∀ id job next, item ≠ .advanceLine id job next) :
    ClosedStartInv r0 j0 (pushTodo ctx item) := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
  intro x hx
  simp only [pushTodo, Array.toList_push, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact h.2.2.2.1 x hx
  · exact hi

private theorem CallFlow.decide_nonretry_done (cfg : CallFlow.Config) (rs : CallFlow.RetryState)
    (now jitter : Nat) (attempt : Attempt Unit Unit)
    (h1 : attempt ≠ .conflict) (h2 : attempt ≠ .dropped) :
    ∃ outcome, CallFlow.decide cfg rs now jitter attempt = .done outcome := by
  cases attempt with
  | committed _ => exact ⟨.ok (), rfl⟩
  | aborted _ => exact ⟨.aborted (), rfl⟩
  | refused why => exact ⟨.failed (.refused why), rfl⟩
  | error code => exact ⟨.failed (.error code), rfl⟩
  | unknown => exact ⟨.unknown Outcome.lostCommit, rfl⟩
  | conflict => exact absurd rfl h1
  | dropped => exact absurd rfl h2

private theorem applyDecision_done_closedStartInv {r0 : Array (Nat × TodoOf D F)}
    {j0 : Std.HashMap Nat (JobOf D F)} (now : Nat) (job : JobOf D F) (deliver : Option D)
    (outcome : Outcome Unit Unit) (ctx : TurnCtx S D F) (h : ClosedStartInv r0 j0 ctx) :
    ClosedStartInv r0 j0 (applyDecision now job deliver (.done outcome) ctx) := by
  have h0 : ClosedStartInv r0 j0
      (emit { ctx with st := { ctx.st with rstates := ctx.st.rstates.erase job.id } }
        (.count job.call (.ended outcome))) :=
    emit_closedStartInv ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩ rfl
  cases outcome with
  | ok _ =>
    simp only [applyDecision]
    cases deliver with
    | none =>
      dsimp only; split
      · exact emit_closedStartInv h0 rfl
      · exact h0
    | some d =>
      dsimp only; split
      · exact emit_closedStartInv (emit_closedStartInv h0 rfl) rfl
      · exact emit_closedStartInv h0 rfl
  | aborted _ =>
    simp only [applyDecision]
    cases deliver with
    | none => exact h0
    | some d => exact emit_closedStartInv h0 rfl
  | failed _ =>
    exact emit_closedStartInv h0 rfl
  | unknown _ =>
    exact emit_closedStartInv h0 rfl

private theorem drainLoop_closedStartInv (cfg : Config) (now : Nat)
    (r0 : Array (Nat × TodoOf D F)) (j0 : Std.HashMap Nat (JobOf D F)) :
    ∀ (fuel : Nat) (ctx : TurnCtx S D F),
      ClosedStartInv r0 j0 ctx → ClosedStartInv r0 j0 (drainLoop cfg now fuel ctx)
  | 0, ctx, h => by
    unfold drainLoop; split
    · exact h
    · exact ⟨h.1, h.2.1, h.2.2.1, fun _ hx => by simp at hx, h.2.2.2.2⟩
  | fuel + 1, ctx, h => by
    unfold drainLoop
    split
    · exact h
    · have hbatch : ∀ (items : List (TodoOf D F)) (c : TurnCtx S D F),
          (∀ item ∈ items, ∀ id job next, item ≠ .advanceLine id job next) →
          ClosedStartInv r0 j0 c →
          ClosedStartInv r0 j0 (items.foldl (init := c) fun ctx item =>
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
            | .ended job attempt deliver => ended cfg now job attempt deliver ctx) := by
        intro items
        induction items with
        | nil => intro c _ hc; exact hc
        | cons item items ih =>
          intro c hitems hc
          apply ih _ (fun x hx => hitems x (List.mem_cons_of_mem _ hx))
          cases item with
          | pool ev =>
            unfold pooled
            dsimp only
            have hstep := Lanes.Pool.step_closed cfg.policy c.st.pool ev hc.1
            have hc0 : ClosedStartInv r0 j0
                { c with st := { c.st with pool := (Lanes.Pool.step cfg.policy c.st.pool ev).1 } } :=
              ⟨hstep.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩
            suffices ∀ (acts : List Lanes.Pool.Action) (x : TurnCtx S D F),
                (∀ a ∈ acts, (∃ w why, a = .refuse w why) ∨ ∃ conn, a = .close conn) →
                ClosedStartInv r0 j0 x →
                ClosedStartInv r0 j0 (acts.foldl (init := x) fun ctx action =>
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
                    | none => { ctx with st := { st with lines } }) by
              exact this _ _ hstep.2 hc0
            intro acts
            induction acts with
            | nil => intro x _ hx; exact hx
            | cons act acts iha =>
              intro x ha hx
              apply iha _ (fun a hmem => ha a (List.mem_cons_of_mem _ hmem))
              rcases ha act (List.mem_cons_self ..) with ⟨w, why, rfl⟩ | ⟨conn, rfl⟩
              · dsimp only
                cases x.st.clients[w]? with
                | none => exact hx
                | some p =>
                  rcases p with ⟨want, _⟩
                  cases want with
                  | ids _ _ _ | attempt _ _ _ _ =>
                    simp only [refused]
                    apply pushTodo_closedStartInv
                    · exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2⟩
                    · intro _ _ _ h; cases h
                  | prune =>
                    simp only [refused]
                    apply emit_closedStartInv
                    · exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2⟩
                    · rfl
              · dsimp only
                cases x.st.lines[conn]? with
                | none => exact hx
                | some line =>
                  apply emit_closedStartInv
                  · exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2⟩
                  · rfl
          | start job =>
            rcases job with ⟨jid, jreq, jcall, jstep, jonFail⟩
            unfold stepJob
            cases jstep with
            | done _ _ =>
              apply pushTodo_closedStartInv hc; intro _ _ _ h; cases h
            | send _ _ _ =>
              dsimp only; split
              · apply pushTodo_closedStartInv hc; intro _ _ _ h; cases h
              · unfold checkout; dsimp only
                apply pushTodo_closedStartInv
                · exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩
                · intro _ _ _ h; cases h
            | needId slot onId _ =>
              dsimp only; split
              · apply pushTodo_closedStartInv hc; intro _ _ _ h; cases h
              · have hst : (tryDrawLocalId cfg c.st jid slot).2.pool.closed = true ∧
                    (tryDrawLocalId cfg c.st jid slot).2.retries = r0 ∧
                    (tryDrawLocalId cfg c.st jid slot).2.jittering = j0 := by
                  unfold tryDrawLocalId
                  dsimp only
                  split
                  · exact ⟨hc.1, hc.2.1, hc.2.2.1⟩
                  · split
                    · exact ⟨hc.1, hc.2.1, hc.2.2.1⟩
                    · split <;> exact ⟨hc.1, hc.2.1, hc.2.2.1⟩
                cases (tryDrawLocalId cfg c.st jid slot).1 with
                | ok _ =>
                  apply pushTodo_closedStartInv
                  · exact ⟨hst.1, hst.2.1, hst.2.2, hc.2.2.2.1, hc.2.2.2.2⟩
                  · intro _ _ _ h; cases h
                | error e =>
                  cases e with
                  | none =>
                    apply pushTodo_closedStartInv
                    · exact ⟨hst.1, hst.2.1, hst.2.2, hc.2.2.2.1, hc.2.2.2.2⟩
                    · intro _ _ _ h; cases h
                  | some _ =>
                    unfold checkout; dsimp only
                    apply pushTodo_closedStartInv
                    · exact ⟨hst.1, hst.2.1, hst.2.2, hc.2.2.2.1, hc.2.2.2.2⟩
                    · intro _ _ _ h; cases h
          | step job next =>
            unfold stepJob
            cases next with
            | done _ _ =>
              apply pushTodo_closedStartInv hc; intro _ _ _ h; cases h
            | send _ _ _ =>
              dsimp only; split
              · apply pushTodo_closedStartInv hc; intro _ _ _ h; cases h
              · unfold checkout; dsimp only
                apply pushTodo_closedStartInv
                · exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩
                · intro _ _ _ h; cases h
            | needId slot onId _ =>
              dsimp only; split
              · apply pushTodo_closedStartInv hc; intro _ _ _ h; cases h
              · have hst : (tryDrawLocalId cfg c.st job.id slot).2.pool.closed = true ∧
                    (tryDrawLocalId cfg c.st job.id slot).2.retries = r0 ∧
                    (tryDrawLocalId cfg c.st job.id slot).2.jittering = j0 := by
                  unfold tryDrawLocalId
                  dsimp only
                  split
                  · exact ⟨hc.1, hc.2.1, hc.2.2.1⟩
                  · split
                    · exact ⟨hc.1, hc.2.1, hc.2.2.1⟩
                    · split <;> exact ⟨hc.1, hc.2.1, hc.2.2.1⟩
                cases (tryDrawLocalId cfg c.st job.id slot).1 with
                | ok _ =>
                  apply pushTodo_closedStartInv
                  · exact ⟨hst.1, hst.2.1, hst.2.2, hc.2.2.2.1, hc.2.2.2.2⟩
                  · intro _ _ _ h; cases h
                | error e =>
                  cases e with
                  | none =>
                    apply pushTodo_closedStartInv
                    · exact ⟨hst.1, hst.2.1, hst.2.2, hc.2.2.2.1, hc.2.2.2.2⟩
                    · intro _ _ _ h; cases h
                  | some _ =>
                    unfold checkout; dsimp only
                    apply pushTodo_closedStartInv
                    · exact ⟨hst.1, hst.2.1, hst.2.2, hc.2.2.2.1, hc.2.2.2.2⟩
                    · intro _ _ _ h; cases h
          | advanceLine id job next =>
            exact absurd rfl (hitems (.advanceLine id job next) (List.mem_cons_self ..) id job next)
          | ended job attempt deliver =>
            unfold ended
            dsimp only
            have hc1 : ClosedStartInv r0 j0 (emit c (.count job.call (.attempted attempt))) :=
              emit_closedStartInv hc rfl
            cases h : attempt with
            | conflict | dropped =>
              have hcl : (emit c (.count job.call (.attempted attempt))).st.pool.closed = true := hc.1
              simp only [h] at hcl hc1
              simp only [hcl, Bool.or_true, ↓reduceIte]
              exact applyDecision_done_closedStartInv now job deliver (.failed .unavailable) _ hc1
            | committed _ | aborted _ | refused _ | error _ | unknown =>
              obtain ⟨outcome, hout⟩ :=
                CallFlow.decide_nonretry_done cfg.flow
                  ((emit c (.count job.call (.attempted attempt))).st.rstates[job.id]?.getD { started_ms := now })
                  now 0 attempt (by simp [h]) (by simp [h])
              simp only [h] at hout hc1
              rw [hout, afterCancel_done]
              exact applyDecision_done_closedStartInv now job deliver outcome _ hc1
      dsimp only
      rw [← Array.foldl_toList]
      exact drainLoop_closedStartInv cfg now r0 j0 fuel _
        (hbatch ctx.todo.toList { ctx with todo := #[] } h.2.2.2.1
          ⟨h.1, h.2.1, h.2.2.1, fun _ hx => by simp at hx, h.2.2.2.2⟩)

private theorem closedStartInv_elim {r0 : Array (Nat × TodoOf D F)}
    {j0 : Std.HashMap Nat (JobOf D F)} {ctx : TurnCtx S D F}
    (h : ClosedStartInv r0 j0 ctx) :
    ctx.st.pool.closed = true ∧
    ctx.st.retries = r0 ∧
    ctx.st.jittering = j0 ∧
    ∀ a ∈ ctx.acts.toList, a.isStartSideEffect = false :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

/-- Submitting a new job (`Event.start`) to a closed core with no deferred `pending` work keeps
`pool.closed = true`, never adds to `retries` or `jittering`, and never emits `Action.dial`,
`Action.runWire`, or `Action.needJitter`. -/
theorem turn_start_closed_no_retry_no_dial (cfg : Config) (st : State S D F)
    (reqId : ReqId) (call : CallKind) (step : StepOf D) (onFail : F) (now : Nat)
    (hclosed : st.pool.closed = true) (hpend : st.pending = #[]) :
    let res := turn cfg st (.start reqId call step onFail now)
    res.1.pool.closed = true ∧
    res.1.retries = st.retries ∧
    res.1.jittering = st.jittering ∧
    ∀ a ∈ res.2.toList, a.isStartSideEffect = false := by
  unfold turn
  dsimp only
  unfold drain
  simp only [pushTodo, emit, freshNum, hpend, Array.isEmpty_empty, ↓reduceIte]
  apply closedStartInv_elim
  apply drainLoop_closedStartInv cfg now st.retries st.jittering _
  refine ⟨hclosed, rfl, rfl, ?_, ?_⟩
  · intro item hmem
    simp only [Array.toList_push, List.mem_append, List.mem_singleton,
      List.not_mem_nil, false_or] at hmem
    subst hmem; intro _ _ _ h; cases h
  · intro a ha
    simp only [Array.toList_push, List.mem_append, List.mem_singleton,
      List.not_mem_nil, false_or] at ha
    subst ha; rfl

/-! ## Line, dial, and wire signal lifecycle -/

/-- The awaited request number of an active `UseOf`, or `none` when idle. -/
def UseOf.awaited? : UseOf D F → Option Nat
  | .idle => none
  | .ids _ _ _ a | .idsInTx _ _ _ a | .attempt _ _ _ a | .prune a => some a

/-- `submitOnLine` on an unknown connection id is a pure no-op returning `false`. -/
theorem submitOnLine_unknown_noop (cfg : Config) (now conn : Nat) (want : WantOf D F)
    (ctx : TurnCtx S D F) (hnone : ctx.st.lines[conn]? = none) :
    submitOnLine cfg now conn want ctx = (false, ctx) := by
  simp [submitOnLine, hnone]

/-- A `Wire.Signal.reply` arriving on an idle line is a pure no-op. -/
theorem handleSignal_reply_idle_noop (cfg : Config) (now id replied : Nat)
    (line : LineOf S D F) (reply : Reply) (ctx : TurnCtx S D F)
    (hidle : line.use = .idle) :
    handleSignal cfg now id line (.reply replied reply) ctx = (line, false, ctx) := by
  simp [handleSignal, hidle]

/-- A `Wire.Signal.reply` whose request number does not match the line's awaited request number is
a pure no-op across all active `UseOf` variants. -/
theorem handleSignal_reply_mismatch_noop (cfg : Config) (now id replied awaited : Nat)
    (line : LineOf S D F) (reply : Reply) (ctx : TurnCtx S D F)
    (hawait : line.use.awaited? = some awaited) (hne : replied ≠ awaited) :
    handleSignal cfg now id line (.reply replied reply) ctx = (line, false, ctx) := by
  have hbeq : (replied == awaited) = false := beq_false_of_ne hne
  cases hu : line.use <;> simp [UseOf.awaited?, hu] at hawait
  all_goals subst hawait; simp [handleSignal, hu, hbeq]

/-- A `Wire.Signal.closed` signal always checks line `id` back into the pool as non-reusable
(`.pool (.checkin id false)`), and resets `.prune` lines to `.idle` while emitting `.pruneFinished`. -/
theorem handleSignal_closed_checkins_nonreusable (cfg : Config) (now id : Nat)
    (line : LineOf S D F) (why : Closing) (ctx : TurnCtx S D F) :
    let res := handleSignal cfg now id line (.closed why) ctx
    res.2.1 = false ∧
    res.2.2.todo = ctx.todo.push (.pool (.checkin id false)) ∧
    (∀ a, line.use = .prune a →
      res.1 = { line with use := .idle } ∧
      res.2.2.acts = ctx.acts.push .pruneFinished) := by
  unfold handleSignal
  cases hu : line.use <;> simp [pushTodo, emit]

/-- A `Wire.Signal.failed` signal for a line in `opening` removes `id` from `opening`, enqueues
`.pool .failed`, and records `lastFailure = some w` when `why = some w`. -/
theorem handleSignal_failed_erases_opening (cfg : Config) (now id : Nat)
    (line : LineOf S D F) (why : Option Closing) (ctx : TurnCtx S D F)
    (hopen : ctx.st.opening.contains id = true) :
    let res := handleSignal cfg now id line (.failed why) ctx
    res.2.1 = false ∧
    res.2.2.st.opening = ctx.st.opening.erase id ∧
    res.2.2.todo = ctx.todo.push (.pool .failed) ∧
    (∀ w, why = some w → res.2.2.st.lastFailure = some w) := by
  have hmem : id ∈ ctx.st.opening := List.contains_iff_mem.mp hopen
  rcases line with ⟨w, u, c⟩
  unfold handleSignal
  cases why with
  | none =>
    cases u <;> simp [hmem, pushTodo, emit]
  | some err =>
    cases u <;> simp [hmem, pushTodo, emit]

/-- `Event.dialed (some (w, initActs))` allocates `id = st.fresh`, registers `w.socket ↦ id` in
`sockets`, adds `id` to `opening`, and emits `Action.runWire id { wire := w } initActs`. -/
theorem turn_dialed_some_opens (cfg : Config) (st : State S D F)
    (w : Wire.LineOf S) (initActs : List Conn.Action) (now : Nat) :
    let res := turn cfg st (.dialed (some (w, initActs)) now)
    res.1.fresh = st.fresh + 1 ∧
    res.1.sockets[w.socket]? = some st.fresh ∧
    res.1.opening = st.fresh :: st.opening ∧
    res.2 = #[.runWire st.fresh { wire := w } initActs] := by
  simp [turn, freshNum, emit]

/-- `Event.wireDone` with no signals on a closed, unopened wire (`w'.closed = true`,
`w'.opened = false`) and empty `pending` erases `w'.socket` from `sockets`, inserts no phantom
line into `lines`, and appends nothing to `moreReadable`. -/
theorem turn_wireDone_closed_unopened_erases_socket (cfg : Config) (st : State S D F)
    (id : Nat) (line : LineOf S D F) (w' : Wire.LineOf S)
    (hitCap : Bool) (flags : UInt64) (now : Nat)
    (hclosed : w'.closed = true) (hunopened : w'.opened = false)
    (hpend : st.pending = #[]) :
    let res := turn cfg st (.wireDone id line w' #[] hitCap flags now)
    res.1.sockets[w'.socket]? = none ∧
    res.1.lines = st.lines ∧
    res.1.moreReadable = st.moreReadable ∧
    res.2 = #[] := by
  unfold turn
  dsimp only
  simp only [hclosed, hunopened, Bool.not_true, Bool.and_false, Bool.not_false, Bool.and_true,
    Bool.false_eq_true, ↓reduceIte, Array.foldl_empty]
  unfold drain
  simp only [hpend, Array.isEmpty_empty, ↓reduceIte]
  have hfuel : ∃ f, max 256 (st.clients.size * 4 + st.lines.size * 4 + st.retries.size * 4 + 256) = f + 1 := by
    refine ⟨max 256 (st.clients.size * 4 + st.lines.size * 4 + st.retries.size * 4 + 256) - 1, ?_⟩
    omega
  rcases hfuel with ⟨f, hf⟩
  rw [hf]
  unfold drainLoop
  simp

/-- Every line id in `ids` present in `lines` becomes non-poolable (`LineOf.poolable = false`)
after `retire ids lines`. -/
theorem retire_marks_non_poolable (ids : List Nat) (lines : Std.HashMap Nat (LineOf S D F))
    (id : Nat) (line : LineOf S D F) (hmem : id ∈ ids) (hline : lines[id]? = some line) :
    ((retire ids lines)[id]?.any LineOf.poolable) = false := by
  have hpres : ∀ (xs : List Nat) (m : Std.HashMap Nat (LineOf S D F)),
      (∃ l, m[id]? = some l ∧ l.cancelled = true) →
      ∃ l', (xs.foldl (fun lines k => lines.modify k ({ · with cancelled := true })) m)[id]? = some l' ∧
        l'.cancelled = true := by
    intro xs
    induction xs with
    | nil => intro m hm; exact hm
    | cons x xs ih =>
      intro m ⟨l, hml, hlc⟩
      apply ih
      by_cases hx : x = id
      · subst hx
        exact ⟨{ l with cancelled := true }, by simp [hml], rfl⟩
      · have hbeq : (x == id) = false := beq_false_of_ne hx
        exact ⟨l, by simp [Std.HashMap.getElem?_modify, hbeq, hml], hlc⟩
  have hgo : ∀ (xs : List Nat) (m : Std.HashMap Nat (LineOf S D F)),
      id ∈ xs → (∃ l, m[id]? = some l) →
      ∃ l', (xs.foldl (fun lines k => lines.modify k ({ · with cancelled := true })) m)[id]? = some l' ∧
        l'.cancelled = true := by
    intro xs
    induction xs with
    | nil => intro _ h; cases h
    | cons x xs ih =>
      intro m hmem ⟨l, hml⟩
      by_cases hx : x = id
      · subst hx
        exact hpres xs _ ⟨{ l with cancelled := true }, by simp [hml], rfl⟩
      · have hmem' : id ∈ xs := by
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact absurd rfl hx
          · exact hmem'
        have hbeq : (x == id) = false := beq_false_of_ne hx
        exact ih _ hmem' ⟨l, by simp [Std.HashMap.getElem?_modify, hbeq, hml]⟩
  obtain ⟨l', hl', hc'⟩ := hgo ids lines hmem ⟨line, hline⟩
  simp [retire, hl', LineOf.poolable, hc']

/-! ## Cancellation (`Event.cancel`) -/

/-- Whether a `TodoOf` item is a queued start/step/ended work item for `reqId` (dropped on cancel). -/
def TodoOf.droppedOnCancel (reqId : ReqId) : TodoOf D F → Bool
  | .start job | .step job _ | .ended job _ _ => job.reqId == reqId
  | .advanceLine _ _ _ | .pool _ => false

private theorem array_partition_fst_mem {α : Type} (p : α → Bool) (arr : Array α) (x : α)
    (hx : x ∈ (arr.partition p).1.toList) : p x = true := by
  have hmem : ∀ (xs : List α) (a b : Array α),
      (∀ y ∈ a.toList, p y = true) →
      ∀ y ∈ (Id.run (forIn xs (a, b) fun e s =>
        if p e then pure (.yield (s.1.push e, s.2)) else pure (.yield (s.1, s.2.push e)))).1.toList,
        p y = true := by
    intro xs
    induction xs with
    | nil => intro a b ha y hy; exact ha y hy
    | cons z zs ih =>
      intro a b ha y hy
      by_cases hpz : p z = true
      · simp only [List.forIn_cons, hpz, ↓reduceIte, Id.run_bind, Id.run_pure] at hy
        apply ih (a.push z) b _ y hy
        intro w hw
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact ha w hw
        · exact hpz
      · simp only [List.forIn_cons, hpz, Id.run_bind] at hy
        exact ih a (b.push z) ha y hy
  unfold Array.partition at hx
  simp only [Id.run_bind, Id.run_pure, ← Array.forIn_toList] at hx
  exact hmem arr.toList #[] #[] (by intro _ h; simp at h) x hx

private theorem foldl_preserves_st {α : Type} (f : TurnCtx S D F → α → TurnCtx S D F)
    (hf : ∀ c x, (f c x).st = c.st) (xs : List α) (ctx : TurnCtx S D F) :
    (xs.foldl f ctx).st = ctx.st := by
  induction xs generalizing ctx with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [List.foldl]
    rw [ih (f ctx x), hf ctx x]

/-- When no client in `st.clients` is waiting for `reqId`, `Event.cancel reqId` removes every
`.start`/`.step`/`.ended` item for `reqId` from both `st'.retries` and `st'.pending`. -/
theorem turn_cancel_drops_queued (cfg : Config) (st : State S D F) (reqId : ReqId) (now : Nat)
    (hwait : clientsMatchingReq reqId st.clients = []) :
    let st' := (turn cfg st (.cancel reqId now)).1
    (∀ r ∈ st'.retries.toList, TodoOf.droppedOnCancel reqId r.2 = false) ∧
    (∀ p ∈ st'.pending.toList, TodoOf.droppedOnCancel reqId p = false) := by
  unfold turn
  simp only [hwait, List.isEmpty_nil, ↓reduceIte, List.foldl_nil]
  rw [foldl_preserves_st (hf := fun c' x => by cases x.2.wire.conn.cancelBytes <;> rfl)]
  constructor
  · intro r hr
    have h := array_partition_fst_mem _ st.retries r hr
    cases hitem : r.2 with
    | start job | step job _ | ended job _ _ =>
      simp only [hitem, bne_iff_ne, ne_eq] at h
      simp [TodoOf.droppedOnCancel, beq_false_of_ne h]
    | advanceLine _ _ _ | pool _ =>
      simp [TodoOf.droppedOnCancel]
  · intro p hp
    have h := array_partition_fst_mem _ st.pending p hp
    cases p with
    | start job | step job _ | ended job _ _ =>
      simp only [bne_iff_ne, ne_eq] at h
      simp [TodoOf.droppedOnCancel, beq_false_of_ne h]
    | advanceLine _ _ _ | pool _ =>
      simp [TodoOf.droppedOnCancel]

/-! ## Deadlines & wakeup scheduling -/

private theorem foldl_filter_cons_mem {α β : Type} (p : α → Bool) (f : α → β) :
    ∀ (xs : List α) (acc : List β) (y : β),
      y ∈ xs.foldl (init := acc) (fun acc x => if p x then f x :: acc else acc) ↔
      y ∈ acc ∨ ∃ x ∈ xs, p x = true ∧ f x = y
  | [], acc, y => by simp
  | x :: xs, acc, y => by
    dsimp only [List.foldl]
    rw [foldl_filter_cons_mem p f xs]
    by_cases hpx : p x = true
    · simp only [hpx, ↓reduceIte, List.mem_cons]
      constructor
      · rintro ((rfl | hacc) | ⟨z, hzs, hpz, rfl⟩)
        · exact .inr ⟨x, Or.inl rfl, hpx, rfl⟩
        · exact .inl hacc
        · exact .inr ⟨z, Or.inr hzs, hpz, rfl⟩
      · rintro (hacc | ⟨z, rfl | hzs, hpz, rfl⟩)
        · exact .inl (.inr hacc)
        · exact .inl (.inl rfl)
        · exact .inr ⟨z, hzs, hpz, rfl⟩
    · have hpxf : p x = false := Bool.eq_false_iff.mpr hpx
      simp only [hpxf, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (hacc | ⟨z, hzs, hpz, rfl⟩)
        · exact .inl hacc
        · exact .inr ⟨z, List.mem_cons_of_mem _ hzs, hpz, rfl⟩
      · rintro (hacc | ⟨z, hz, hpz, rfl⟩)
        · exact .inl hacc
        · rcases List.mem_cons.mp hz with rfl | hzs
          · exact absurd hpz hpx
          · exact .inr ⟨z, hzs, hpz, rfl⟩

/-- `collectStaleCancels now cancels` contains exactly the sockets whose `Wire.Cancel` has timed
out at `now`. -/
theorem collectStaleCancels_mem (now : Nat) (cancels : Std.HashMap UInt32 Wire.Cancel)
    (sock : UInt32) :
    sock ∈ collectStaleCancels now cancels ↔
    ∃ c, cancels[sock]? = some c ∧ c.timedOut now = true := by
  unfold collectStaleCancels
  rw [Std.HashMap.fold_eq_foldl_toList]
  have h := foldl_filter_cons_mem (fun p : UInt32 × Wire.Cancel => p.2.timedOut now)
    (fun p => p.1) cancels.toList [] sock
  simp only [List.not_mem_nil, false_or] at h
  rw [h]
  constructor
  · rintro ⟨⟨k, c⟩, hmem, hto, rfl⟩
    exact ⟨c, (Std.HashMap.mem_toList_iff_getElem?_eq_some).mp hmem, hto⟩
  · rintro ⟨c, hget, hto⟩
    exact ⟨(sock, c), (Std.HashMap.mem_toList_iff_getElem?_eq_some).mpr hget, hto, rfl⟩

/-- `collectLateClients now clients` contains exactly the waiting clients whose checkout deadline
has passed (`until_ms ≤ now`). -/
theorem collectLateClients_mem (now : Nat)
    (clients : Std.HashMap Nat (WantOf D F × Nat)) (client : Nat) :
    client ∈ collectLateClients now clients ↔
    ∃ want until_ms, clients[client]? = some (want, until_ms) ∧ until_ms ≤ now := by
  unfold collectLateClients
  rw [Std.HashMap.fold_eq_foldl_toList]
  have h := foldl_filter_cons_mem (fun p : Nat × (WantOf D F × Nat) => decide (p.2.2 ≤ now))
    (fun p => p.1) clients.toList [] client
  simp only [List.not_mem_nil, false_or, decide_eq_true_eq] at h
  rw [h]
  constructor
  · rintro ⟨⟨k, want, until_ms⟩, hmem, hle, rfl⟩
    exact ⟨want, until_ms, (Std.HashMap.mem_toList_iff_getElem?_eq_some).mp hmem, hle⟩
  · rintro ⟨want, until_ms, hget, hle⟩
    exact ⟨(client, (want, until_ms)), (Std.HashMap.mem_toList_iff_getElem?_eq_some).mpr hget, hle, rfl⟩

/-- `collectSlowLines cfg now lines` contains exactly the open/opening non-closed, non-idle lines
whose deadline (`since_ms + allowedTimeoutMs`) has passed at `now`. -/
theorem collectSlowLines_mem (cfg : Client.Config) (now : Nat)
    (lines : Std.HashMap Nat (LineOf S D F)) (id : Nat) :
    id ∈ collectSlowLines cfg now lines ↔
    ∃ line, lines[id]? = some line ∧
      line.wire.closed = false ∧
      (!line.wire.opened || !(line.use matches .idle)) = true ∧
      line.wire.since_ms + Wire.allowedTimeoutMs cfg line.wire.opened ≤ now := by
  unfold collectSlowLines
  rw [Std.HashMap.fold_eq_foldl_toList]
  dsimp only
  rw [foldl_filter_cons_mem (f := fun b : Nat × LineOf S D F => b.1)]
  simp only [List.not_mem_nil, false_or, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨⟨k, line⟩, hmem, ⟨⟨hcl, hw⟩, hle⟩, rfl⟩
    refine ⟨line, (Std.HashMap.mem_toList_iff_getElem?_eq_some).mp hmem, hcl, ?_, hle⟩
    cases huse : line.use <;> simp [huse] at hw ⊢
    exact hw
  · rintro ⟨line, hget, hcl, hw, hle⟩
    refine ⟨(id, line), (Std.HashMap.mem_toList_iff_getElem?_eq_some).mpr hget, ⟨⟨hcl, ?_⟩, hle⟩, rfl⟩
    cases huse : line.use <;> simp [huse] at hw ⊢
    exact hw

private theorem foldl_min_option_le {α : Type} (key : α → Nat) :
    ∀ (xs : List α) (init : Option Nat),
      (∀ t0, init = some t0 → ∃ t, xs.foldl (fun acc x => some (min (acc.getD (key x)) (key x))) init = some t ∧ t ≤ t0) ∧
      (∀ x ∈ xs, ∃ t, xs.foldl (fun acc x => some (min (acc.getD (key x)) (key x))) init = some t ∧ t ≤ key x)
  | [], init => by
    constructor
    · intro t0 h; exact ⟨t0, h, Nat.le_refl _⟩
    · intro _ h; cases h
  | x :: xs, init => by
    dsimp only [List.foldl]
    have ih := foldl_min_option_le key xs (some (min (init.getD (key x)) (key x)))
    constructor
    · intro t0 h0
      obtain ⟨t, ht, hle⟩ := ih.1 _ rfl
      refine ⟨t, ht, ?_⟩
      subst h0
      simp only [Option.getD_some] at hle
      exact Nat.le_trans hle (Nat.min_le_left _ _)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hys
      · obtain ⟨t, ht, hle⟩ := ih.1 _ rfl
        exact ⟨t, ht, Nat.le_trans hle (Nat.min_le_right _ _)⟩
      · exact ih.2 y hys

/-- `nextRetryAt` never oversleeps any scheduled retry in `retries`. -/
theorem nextRetryAt_le (retries : Array (Nat × TodoOf D F)) (r : Nat × TodoOf D F)
    (hmem : r ∈ retries.toList) :
    ∃ t, nextRetryAt retries = some t ∧ t ≤ r.1 := by
  unfold nextRetryAt
  rw [← Array.foldl_toList]
  exact (foldl_min_option_le (fun x : Nat × TodoOf D F => x.1) retries.toList none).2 r hmem

/-- `nextCancelDeadline` never oversleeps any in-flight `CancelRequest` socket in `cancels`. -/
theorem nextCancelDeadline_le (cancels : Std.HashMap UInt32 Wire.Cancel)
    (sock : UInt32) (c : Wire.Cancel) (hget : cancels[sock]? = some c) :
    ∃ t, nextCancelDeadline cancels = some t ∧ t ≤ c.deadline := by
  unfold nextCancelDeadline
  rw [Std.HashMap.fold_eq_foldl_toList]
  exact (foldl_min_option_le (fun p : UInt32 × Wire.Cancel => p.2.deadline) cancels.toList none).2
    (sock, c) ((Std.HashMap.mem_toList_iff_getElem?_eq_some).mpr hget)

private theorem wakeAt_foldl_le (a b c : Option Nat) :
    let w := [a, b, c].foldl (fun earliest at_ =>
      match earliest, at_ with
      | some e, some x => some (min e x)
      | none, x | x, none => x) none
    (∀ t, a = some t → ∃ u, w = some u ∧ u ≤ t) ∧
    (∀ t, b = some t → ∃ u, w = some u ∧ u ≤ t) ∧
    (∀ t, c = some t → ∃ u, w = some u ∧ u ≤ t) := by
  cases a <;> cases b <;> cases c <;> simp <;> omega

/-- When `moreReadable` and `pending` are empty, `wakeAt` wakes no later than any scheduled retry. -/
theorem wakeAt_le_retry (cfg : Config) (st : State S D F) (now : Nat)
    (r : Nat × TodoOf D F) (hmem : r ∈ st.retries.toList)
    (hmr : st.moreReadable.isEmpty = true) (hpend : st.pending.isEmpty = true) :
    ∃ t, wakeAt cfg st now = some t ∧ t ≤ r.1 := by
  obtain ⟨tr, htr, hle⟩ := nextRetryAt_le st.retries r hmem
  unfold wakeAt
  simp only [hmr, hpend, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨u, hu, hule⟩ := (wakeAt_foldl_le (nextRetryAt st.retries)
    (nextDeadline cfg.client st.clients st.lines) (nextCancelDeadline st.cancels)).1 tr htr
  exact ⟨u, hu, Nat.le_trans hule hle⟩

/-- When `moreReadable` and `pending` are empty, `wakeAt` wakes no later than any in-flight
`CancelRequest` deadline. -/
theorem wakeAt_le_cancel (cfg : Config) (st : State S D F) (now : Nat)
    (sock : UInt32) (c : Wire.Cancel) (hget : st.cancels[sock]? = some c)
    (hmr : st.moreReadable.isEmpty = true) (hpend : st.pending.isEmpty = true) :
    ∃ t, wakeAt cfg st now = some t ∧ t ≤ c.deadline := by
  obtain ⟨tc, htc, hle⟩ := nextCancelDeadline_le st.cancels sock c hget
  unfold wakeAt
  simp only [hmr, hpend, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨u, hu, hule⟩ := (wakeAt_foldl_le (nextRetryAt st.retries)
    (nextDeadline cfg.client st.clients st.lines) (nextCancelDeadline st.cancels)).2.2 tc htc
  exact ⟨u, hu, Nat.le_trans hule hle⟩

end Lanes.Postgres.Core
