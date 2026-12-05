/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.JobsSound
public import Lanes.Db.Worker
public import Lanes.Proof.Outputs

/-!
What the worker (`Lanes/Db/Worker.lean`) does beside the store's model and a service's, in every
run, under every environment model (lost, repeated and reordered messages, crashes of the
worker, restarts of the process), with the application's transactions running on the same
database at any moment:

- **No effect is sent for a transaction that did not commit** (`Worker.committed_only`). Every
  attempt the worker hands to an adapter is of a job, with that job's work, in every database
  the store may hold after the run, also once any call still outstanding or lost takes effect.
  A transaction of the application whose `COMMIT` was lost may or may not have taken effect;
  the worker performs its effect only once a claim, a transaction that committed after it, has
  read it.
- **Each effect takes effect at most once, with a receiver that honours idempotency keys**
  (`Worker.once_each`). Every attempt is under its job's run (`Worker.runPort`), however often
  it is made: after a lost answer, a lease that ran out, a restart. Behind
  `Idempotent.server`, no two effects the service may have had are under one run of a job. A
  claim of the worker keeps a job's run, and of the worker's transactions only a counted success
  of a schedule moves it to the next (`Queue.claimed_run`, `Queue.finish_run`); `Queue.Has`
  bounds every attempt's run by the job's current `runs`, so `Queue.Keeps` prevents any
  transaction from lowering `runs`. Two runs never share a key (`Run.key_inj`). An adapter's
  answers may say more than the model's: `read` says what the model makes of each
  (`Rpc.Server.read`), and is `.answer` for an adapter that answers as the model does.

What the store must be given: an application whose transactions keep the table
(`Jobs.Queue.Keeps`: they may add jobs, and leave those there alone), as `enqueue` does
(`Jobs.Queue.enqueue_keeps`), and a start whose table has no id twice.

The worker attempts every job it is given: the answer to a claim it holds, committed with a job,
starts the attempt in the step that reads it (`Worker.claimed_runs`), and every attempt is of
such a job (`Worker.stored_runs`). A claim out holds one of the worker's `batch_max` places,
which the attempt takes over, and the places taken never pass `batch_max` (`Worker.within`).
With the facts of
`Lanes/Db/JobsSound.lean` (a listing short of its limit lists every job due,
`Queue.listDue_all`; a claim of a job due takes it, `Queue.claim_takes`; a lease that runs out
makes a job due again; attempts are bounded) and the worker's choice of the earliest jobs once
in every `spread` listings (`Worker.chosen_earliest`), that is why a committed job is attempted
until it is done or given up. An attempt's answer is kept until a transaction that records it
commits or the store refuses it for good (`Worker.finished`), and a second record of it changes
nothing (`Queue.finish_once`).
That all this happens in every fair run, with the assumptions it needs, is the contract of jobs
(`Lanes/Semantics/JobContract.lean`, proved by `Lanes.Db.Jobs.Contract.worker_atLeastOnce`).
-/

@[expose] public section

namespace Lanes.Db.Worker

open Jobs

variable {Q A W R : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R]

/-! ## At most once -/

theorem filter_key_le {S' K : Type} [DecidableEq K] {f : S' → Option K} :
    ∀ (l : List S'), (l.filterMap f).Nodup → ∀ id, (l.filter fun x => f x == some id).length ≤ 1 := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons x l ih =>
    intro hnd id
    cases hx : f x with
    | none =>
      simp only [List.filterMap_cons, hx] at hnd
      simp only [List.filter_cons, hx]
      simpa using ih hnd id
    | some k =>
      simp only [List.filterMap_cons, hx, List.nodup_cons] at hnd
      simp only [List.filter_cons, hx]
      by_cases hk : k = id
      · subst hk
        simp only [beq_self_eq_true, ↓reduceIte, List.length_cons]
        have : l.filter (fun x => f x == some k) = [] := by
          refine List.filter_eq_nil_iff.mpr fun y hy hfy => hnd.1 ?_
          exact List.mem_filterMap.mpr ⟨y, hy, by simpa using hfy⟩
        simp [this]
      · have : (some k == some id) = false := by simpa using hk
        simp only [this, Bool.false_eq_true, ↓reduceIte]
        exact ih hnd.2 id

/-- **At most once.** Beside a service that honours idempotency keys (`Idempotent.server`),
whatever the inner service does, at most one effect the service may have had is under the key
of each run of a job, in every run the model allows: an attempt made again, after an answer
lost, a lease run out or a restart, has no second effect. -/
theorem once_each {D S E M : Type} [DecidableEq M] (clients : Outside (sig Q A W R) D) (dbcfg : Db.Config)
    (h : Handler (Q ⊕ Req) (A ⊕ Ans W)) (start : Db) (inner : Rpc.Server S W M E)
    (refusal : M → Bool) (read : R → Rpc.Reply M) {event : Q → Option E}
    {ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx h.ids)} {events : List (Event (sig Q A W R))}
    {d : (D × Db.State (Q ⊕ Req) (A ⊕ Ans W)) × Rpc.State (Idempotent.State Jobs.Run W M S)}
    (hd : (world clients dbcfg h start ((Idempotent.server inner refusal).read read) event ctxs).after
      events = some d)
    (run : Jobs.Run) : (d.2.server.slots.filter fun slot => slot.key == some run).length ≤ 1 :=
  filter_key_le _ (Idempotent.keys_nodup ((runPort event).read read) inner refusal
    (Rpc.outside_read .. ▸ (Outside.after_both _ _ _ hd).2)) run

/-! ## Only what committed -/

variable (cfg : Config R) (q : Queue W) (app : Handler Q A)

/-- The store's handler: the application's transactions beside the worker's. -/
abbrev handler : Handler (Q ⊕ Req) (A ⊕ Ans W) := beside app (q.handler cfg.jobs)

/-- The table holds the job of this run with this work, and no id twice. -/
def Holding (run : Jobs.Run) (w : W) (db : Db) : Prop := q.Functional db ∧ q.Has db run w

/-- Of a world: no id twice, and each claim that took effect answers a job the
table holds. -/
def Claims (wd : Db.World (Q ⊕ Req) (A ⊕ Ans W)) : Prop :=
  q.Functional wd.db ∧ ∀ p ∈ wd.done, ∀ j, p.2 = .inr (.claimed (some j)) → q.Has wd.db j.run j.work

variable {cfg q app} {ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx app.ids)}

omit [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R] in
theorem holding_preserves (happ : ∀ c x, q.Keeps (app.txnAt c x)) (id : Jobs.Run) (w : W) :
    Preserves (handler cfg q app) (Holding q id w) := by
  intro c x db a db' ⟨hF, hh⟩ hrun
  obtain ⟨hF', hk⟩ := Queue.keeps_beside happ cfg.jobs c x db a db' hF hrun
  exact ⟨hF', hk id w hh⟩

omit [DecidableEq R] in
theorem claims_inv (happ : ∀ c x, q.Keeps (app.txnAt c x)) : WorldInv (handler cfg q app) ctxs (Claims q) where
  effects wd hwd wd' hmem := by
    obtain ⟨hF, hdone⟩ := hwd
    rcases World.mem_effects hmem with ⟨c, -, at_, -, a, hrun, hd⟩ | ⟨x, -, at_, -, a, hrun, hd⟩
    · obtain ⟨hF', hk⟩ := Queue.keeps_beside happ cfg.jobs at_ c.request _ _ _ hF hrun
      refine ⟨hF', fun p hp j hj => ?_⟩
      rw [hd] at hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hk _ _ (hdone p hp j hj)
      · simp only [List.mem_singleton] at hp
        subst hp
        simp only at hj
        subst hj
        exact Queue.claimed_has app cfg.jobs at_ c.request hF hrun
    · obtain ⟨hF', hk⟩ := Queue.keeps_beside happ cfg.jobs at_ x.request _ _ _ hF hrun
      refine ⟨hF', fun p hp j hj => ?_⟩
      rw [hd] at hp
      exact hk _ _ (hdone p hp j hj)
  answer wd r hwd wd' hmem := by
    obtain ⟨hF, hdone⟩ := hwd
    have hdb := World.answer_db wd r wd' hmem
    refine ⟨hdb ▸ hF, fun p hp j hj => ?_⟩
    rw [hdb]
    exact hdone p (World.answer_done hmem p hp) j hj
  send dbcfg wd c hwd := by
    obtain ⟨hdb, hdone⟩ := World.send_done dbcfg wd c
    obtain ⟨hF, hd⟩ := hwd
    exact ⟨hdb ▸ hF, fun p hp j hj => hdb ▸ hd p (hdone ▸ hp) j hj⟩

/-- What holds of the worker beside its outsides: every world's claims answer jobs the table
holds; every committed claim in flight to the worker, and every attempt waiting to go out, is of
a job every world's table holds; and the worker has no timer. -/
structure Inv {D S : Type} (c : SysState (system (Q := Q) (A := A) (W := W) cfg))
    (d : (D × Db.State (Q ⊕ Req) (A ⊕ Ans W)) × Rpc.State S) : Prop where
  worlds : WorldHolds (handler cfg q app) ctxs (Claims q) d.1.2
  replies : ∀ e ∈ c.net, ∀ r j, e.msg = .store r → r.result = .committed (.inr (.claimed (some j))) →
    Db.Holds (handler cfg q app) ctxs (Holding q j.run j.work) d.1.2
  outbox : ∀ run lease dl w, Out.run run lease dl w ∈ c.outbox →
    Db.Holds (handler cfg q app) ctxs (Holding q run w) d.1.2
  timers : c.timers () = []

/-- An effect that is a call to the store. -/
def IsCall (e : Eff Q A W R) : Prop := ∃ c, e = .emit (.store c)

theorem claimNext_effects (s : State) : ∀ e ∈ (claimNext (Q := Q) (A := A) (W := W) cfg s).2, IsCall e := by
  intro e he
  unfold claimNext at he
  split at he
  · split at he
    · cases he
    · simp only [List.mem_singleton] at he
      exact ⟨_, he⟩
  · cases he

theorem enlisted_effects (s : State) (r : Db.Reply (A ⊕ Ans W)) :
    ∀ e ∈ (enlisted (Q := Q) cfg s r).2, IsCall e := by
  intro e he
  unfold enlisted at he
  split at he
  · exact claimNext_effects _ e he
  · cases he

theorem flush_effects (s : State) : ∀ e ∈ (flush (Q := Q) (A := A) (W := W) cfg s).2, IsCall e := by
  intro e he
  unfold flush at he
  split at he
  · cases he
  · simp only [List.mem_singleton] at he
    exact ⟨_, he⟩

theorem flushReady_effects (s : State) :
    ∀ e ∈ (flushReady (Q := Q) (A := A) (W := W) cfg s).2, IsCall e := by
  intro e he
  unfold flushReady at he
  split at he
  · exact flush_effects s e he
  · cases he

theorem finished_effects (s : State) (r : Db.Reply (A ⊕ Ans W)) :
    ∀ e ∈ (finished (Q := Q) cfg s r).2, IsCall e := by
  intro e he
  unfold finished at he
  split at he
  · split at he
    · cases he
    · exact flushReady_effects _ e he
  · exact flushReady_effects _ e he

theorem list_effects (s : State) : ∀ e ∈ (list (Q := Q) (A := A) (W := W) cfg s).2, IsCall e := by
  intro e he
  unfold list at he
  split at he
  · cases he
  · simp only [List.mem_singleton] at he
    exact ⟨_, he⟩

/-- An attempt the worker starts on a result is of the job of a committed claim. -/
theorem started_runs (s : State) (since_ms : Int64) (res : Db.Result (A ⊕ Ans W)) :
    ∀ e ∈ (started (Q := Q) cfg s since_ms res).2,
      ∃ j, res = .committed (.inr (.claimed (some j))) ∧ e = attempt cfg j := by
  intro e he
  unfold started at he
  split at he
  · next j =>
    simp only [List.mem_singleton] at he
    exact ⟨j, rfl, he⟩
  · cases he

theorem claimed_effects (s : State) (r : Db.Reply (A ⊕ Ans W)) : ∀ e ∈ (claimed (Q := Q) cfg s r).2,
    (∃ j, r.result = .committed (.inr (.claimed (some j))) ∧ e = attempt cfg j) ∨ IsCall e := by
  intro e he
  unfold claimed at he
  split at he
  · rcases List.mem_append.mp he with he | he
    · exact .inl (started_runs _ _ r.result e he)
    · exact .inr (claimNext_effects _ e he)
  · cases he

theorem stored_effects (s : State) (r : Db.Reply (A ⊕ Ans W)) : ∀ e ∈ (stored (Q := Q) cfg s r).2,
    (∃ j, r.result = .committed (.inr (.claimed (some j))) ∧ e = attempt cfg j) ∨ IsCall e := by
  intro e he
  simp only [stored, List.mem_append] at he
  rcases he with (he | he) | he
  · exact claimed_effects s r e he
  · exact .inr (enlisted_effects _ r e he)
  · exact .inr (finished_effects _ r e he)

/-- **A committed claim is attempted.** The answer to a claim the worker holds, committed with
a job, starts the attempt at that job in the step that reads it, whatever else the worker
holds. -/
theorem claimed_runs (s : State) (r : Db.Reply (A ⊕ Ans W)) {j : Job W} {c : Nat × Int64}
    (hheld : c ∈ s.claims) (hcall : c.1 = r.id)
    (hres : r.result = .committed (.inr (.claimed (some j)))) :
    attempt cfg j ∈ (step (Q := Q) cfg s (.store r)).2 := by
  obtain ⟨c', hfind⟩ : ∃ c', s.claims.find? (·.1 == r.id) = some c' := by
    cases h : s.claims.find? (·.1 == r.id) with
    | some c' => exact ⟨c', rfl⟩
    | none => exact absurd (by simpa using hcall) (List.find?_eq_none.mp h c hheld)
  simp [step, stored, claimed, hfind, started, hres]

/-! ## The places are within `batch_max` -/

section Within

theorem flush_held (s : State) : held (flush (Q := Q) (A := A) (W := W) cfg s).1 ≤ held s := by
  unfold flush
  split
  · exact Nat.le_refl _
  · simp only [held, call, List.length_take, List.length_drop]
    omega

theorem flushReady_held (s : State) :
    held (flushReady (Q := Q) (A := A) (W := W) cfg s).1 ≤ held s := by
  unfold flushReady
  split
  · exact flush_held s
  · exact Nat.le_refl _

theorem unsent_held (s : State) : held (unsent s) = held s := by
  simp only [unsent, held, List.length_append, List.length_nil]
  omega

theorem finished_held (s : State) (r : Db.Reply (A ⊕ Ans W)) :
    held (finished (Q := Q) cfg s r).1 ≤ held s := by
  unfold finished
  split
  · split
    · exact Nat.le_of_eq (unsent_held s)
    · refine Nat.le_trans (flushReady_held _) ?_
      simp only [held, List.length_nil]
      omega
  · exact flushReady_held s

theorem list_held (s : State) : held (list (Q := Q) (A := A) (W := W) cfg s).1 = held s := by
  unfold list
  split <;> rfl

theorem claimNext_within (s : State) (h : Within cfg s) :
    Within cfg (claimNext (Q := Q) (A := A) (W := W) cfg s).1 := by
  unfold claimNext
  split
  · split
    · exact h
    · next hfree =>
      simp only [Within, held, free, call, List.length_append, List.length_singleton] at h hfree ⊢
      omega
  · exact h

theorem enlisted_within (s : State) (r : Db.Reply (A ⊕ Ans W)) (h : Within cfg s) :
    Within cfg (enlisted (Q := Q) cfg s r).1 := by
  unfold enlisted
  split
  · refine claimNext_within _ ?_
    split <;> exact h
  · exact h

theorem claimed_within (s : State) (r : Db.Reply (A ⊕ Ans W)) (h : Within cfg s) :
    Within cfg (claimed (Q := Q) cfg s r).1 := by
  unfold claimed
  split
  · next c hfind =>
    have hc := List.mem_of_find?_eq_some hfind
    have hlen := List.length_erase_of_mem hc
    have hpos := List.length_pos_of_mem hc
    refine claimNext_within _ ?_
    unfold started
    split <;>
      simp only [Within, held, List.length_append, List.length_singleton, hlen] at h ⊢ <;> omega
  · exact h

theorem stored_within (s : State) (r : Db.Reply (A ⊕ Ans W)) (h : Within cfg s) :
    Within cfg (stored (Q := Q) cfg s r).1 :=
  Nat.le_trans (finished_held _ r) (enlisted_within _ r (claimed_within s r h))

theorem ran_within (s : State) (id lease : Int64) (reply : Rpc.Reply R) (h : Within cfg s) :
    Within cfg (ran (Q := Q) (A := A) (W := W) cfg s id lease reply).1 := by
  have hfilter := List.length_filter_le (fun a : Attempt => !(a.id = id ∧ a.lease = lease)) s.running
  simp only [ran]
  split
  · refine Nat.le_trans (flushReady_held _) ?_
    simp only [Within, held] at h ⊢
    omega
  · next hfree =>
    refine Nat.le_trans (flushReady_held _) ?_
    simp only [Within, held, free, List.length_append, List.length_singleton] at h hfree ⊢
    omega

theorem tick_within (s : State) (now_ms : Int64) (salt : Nat) (h : Within cfg s) :
    Within cfg (tick (Q := Q) (A := A) (W := W) cfg s now_ms salt).1 := by
  have hr := List.length_filter_le (fun a : Attempt => leased cfg now_ms a.since_ms) s.running
  have hc := List.length_filter_le (fun c : Nat × Int64 => leased cfg now_ms c.2) s.claims
  have hexp : held { expire cfg s now_ms with now_ms, salt } ≤ cfg.jobs.batch_max := by
    simp only [Within, held, expire] at h ⊢
    omega
  simp only [tick, Within]
  rw [list_held]
  refine Nat.le_trans (flush_held _) ?_
  split
  · exact hexp
  · rw [unsent_held]; exact hexp

end Within

/-- **The worker's places are within `batch_max`**, in every state it reaches: attempts out,
claims out and answers not yet recorded together. -/
theorem within : (machine (Q := Q) (A := A) (W := W) cfg).Invariant (Within cfg) :=
  Machine.Inductive.invariant
    { init := Nat.zero_le _
      step := fun _ s m h => by
        cases m with
        | tick now_ms salt => exact tick_within s now_ms salt h
        | store r => exact stored_within s r h
        | ran id lease reply => exact ran_within s id lease reply h
        | submit x => exact h
      recover := fun _ _ _ => Nat.zero_le _ }

/-- Every effect of a step that is not the answer to a call to the store is a call to it. -/
theorem step_calls (s : State) (msg : In Q A W R) (hmsg : ∀ r, msg ≠ .store r) :
    ∀ e ∈ (step cfg s msg).2, IsCall e := by
  intro e he
  cases msg with
  | tick now salt =>
    simp only [step, tick, List.mem_append] at he
    rcases he with he | he
    · exact flush_effects _ e he
    · exact list_effects _ e he
  | store r => exact absurd rfl (hmsg r)
  | ran id lease reply =>
    simp only [step, ran] at he
    split at he <;> exact flushReady_effects _ e he
  | submit x =>
    simp only [step, call, List.mem_singleton] at he
    exact ⟨_, he⟩

/-- Every attempt the worker emits on a message is of the job of a committed claim it reads. -/
theorem stored_runs (s : State) (msg : In Q A W R) {run : Jobs.Run} {lease : Int64} {w : W} {dl : Nat}
    (h : Effect.emit (Out.run run lease dl w) ∈ (step cfg s msg).2) :
    ∃ r j, msg = .store r ∧ r.result = .committed (.inr (.claimed (some j))) ∧ j.run = run ∧ j.work = w := by
  by_cases hmsg : ∃ r, msg = .store r
  · obtain ⟨r, rfl⟩ := hmsg
    rcases stored_effects s r _ h with ⟨j, hres, he⟩ | ⟨c, he⟩
    · simp only [attempt, Effect.emit.injEq, Out.run.injEq] at he
      obtain ⟨rfl, -, -, rfl⟩ := he
      exact ⟨r, j, rfl, hres, rfl, rfl⟩
    · cases he
  · obtain ⟨c, he⟩ := step_calls s msg (fun r hr => hmsg ⟨r, hr⟩) _ h
    cases he

theorem step_effects (s : State) (msg : In Q A W R) : ∀ e ∈ (step cfg s msg).2, ∃ out, e = .emit out := by
  intro e he
  by_cases hmsg : ∃ r, msg = .store r
  · obtain ⟨r, rfl⟩ := hmsg
    rcases stored_effects s r e he with ⟨j, -, he⟩ | ⟨c, he⟩
    · exact ⟨_, he⟩
    · exact ⟨_, he⟩
  · obtain ⟨c, he⟩ := step_calls s msg (fun r hr => hmsg ⟨r, hr⟩) e he
    exact ⟨_, he⟩

theorem sends_nil {effs : List (Eff Q A W R)} (h : ∀ e ∈ effs, ∃ out, e = .emit out) :
    Effect.sends (σ := sig Q A W R) () effs = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun e he => ?_
  obtain ⟨-, hm⟩ := Effect.mem_sends.mp he
  obtain ⟨out, ho⟩ := h _ hm
  cases ho

theorem armed_nil {effs : List (Eff Q A W R)} (h : ∀ e ∈ effs, ∃ out, e = .emit out) :
    Effect.armed (σ := sig Q A W R) effs = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun m hm => ?_
  obtain ⟨delay, hd⟩ := Effect.mem_armed.mp hm
  obtain ⟨out, ho⟩ := h _ hd
  cases ho

variable {D S E : Type} {clients : Outside (sig Q A W R) D} {dbcfg : Db.Config} {start : Db}
  {svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E} {event : Q → Option E}

omit [DecidableEq R] in
/-- A committed claim the store's model allows answers a job every world's table holds. -/
theorem holding_of_allow (happ : ∀ c x, q.Keeps (app.txnAt c x)) {s s' : Db.State (Q ⊕ Req) (A ⊕ Ans W)}
    {r : Db.Reply (A ⊕ Ans W)} {j : Job W} (hw : WorldHolds (handler cfg q app) ctxs (Claims q) s)
    (hs : s.allow (handler cfg q app) ctxs r = some s') (hr : r.result = .committed (.inr (.claimed (some j)))) :
    Db.Holds (handler cfg q app) ctxs (Holding q j.run j.work) s' := by
  obtain ⟨rid, res⟩ := r
  simp only at hr
  subst hr
  simp only [State.allow] at hs
  split at hs
  · cases hs
  · simp only [Option.some.injEq] at hs
    subst hs
    intro w hw' w' hw''
    have hw' := List.mem_eraseDups.mp hw'
    simp only [List.mem_flatMap] at hw'
    obtain ⟨v, hv, u, hu, hans⟩ := hw'
    obtain ⟨hdone, hdb⟩ := World.answer_committed hans
    obtain ⟨hF, hc⟩ := hw v hv u hu
    have : Holding q j.run j.work w.db := hdb ▸ ⟨hF, hc _ hdone j rfl⟩
    exact World.expand_inv (holding_preserves happ j.run j.work) _ w this w' hw''

/-- What the worker's outsides allow keeps what the store holds in every world. -/
theorem holds_allow {I : Db → Prop} (hI : Preserves (handler cfg q app) I)
    {d d' : (D × Db.State (Q ⊕ Req) (A ⊕ Ans W)) × Rpc.State S} {x : In Q A W R}
    (hallow : (world clients dbcfg (handler cfg q app) start svc event ctxs).allow d x = some d')
    (hd : Db.Holds (handler cfg q app) ctxs I d.1.2) : Db.Holds (handler cfg q app) ctxs I d'.1.2 := by
  simp only [world, Outside.both] at hallow
  split at hallow
  · obtain ⟨d₁, hd₁, rfl⟩ := Option.map_eq_some_iff.mp hallow
    split at hd₁
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hd₁
      exact hd
    · obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.mp hd₁
      simp only [Db.outside, Option.bind_eq_some_iff] at hs'
      obtain ⟨r, -, hs⟩ := hs'
      exact allow_holds hI hd hs
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hallow
    exact hd

/-- Which outside an input went to, and what it left the store's model. -/
theorem allow_cases {d d' : (D × Db.State (Q ⊕ Req) (A ⊕ Ans W)) × Rpc.State S} {x : In Q A W R}
    (hallow : (world clients dbcfg (handler cfg q app) start svc event ctxs).allow d x = some d') :
    d'.1.2 = d.1.2 ∧ (∀ r, x ≠ .store r) ∨
      ∃ r, x = .store r ∧ d.1.2.allow (handler cfg q app) ctxs r = some d'.1.2 := by
  simp only [world, Outside.both] at hallow
  split at hallow
  · obtain ⟨d₁, hd₁, rfl⟩ := Option.map_eq_some_iff.mp hallow
    split at hd₁
    · next hx =>
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hd₁
      refine .inl ⟨rfl, fun r hr => ?_⟩
      subst hr
      simp [isClient] at hx
    · obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.mp hd₁
      simp only [Db.outside, Option.bind_eq_some_iff] at hs'
      obtain ⟨r, hr, hs⟩ := hs'
      refine .inr ⟨r, ?_, hs⟩
      cases x <;> simp [storePort] at hr
      exact congrArg _ hr
  · next hx =>
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hallow
    refine .inl ⟨rfl, fun r hr => ?_⟩
    subst hr
    simp [isStored] at hx

theorem holds_observe {I : Db → Prop} (hI : Preserves (handler cfg q app) I) (out : Out Q W)
    {d : (D × Db.State (Q ⊕ Req) (A ⊕ Ans W)) × Rpc.State S}
    (hd : Db.Holds (handler cfg q app) ctxs I d.1.2) :
    Db.Holds (handler cfg q app) ctxs I ((world clients dbcfg (handler cfg q app) start svc event ctxs).observe d out).1.2 := by
  simp only [world, Outside.both, Db.outside]
  split
  · exact observe_holds dbcfg hI _ hd
  · exact hd

theorem worlds_observe (happ : ∀ c x, q.Keeps (app.txnAt c x)) (out : Out Q W)
    {d : (D × Db.State (Q ⊕ Req) (A ⊕ Ans W)) × Rpc.State S}
    (hd : WorldHolds (handler cfg q app) ctxs (Claims q) d.1.2) :
    WorldHolds (handler cfg q app) ctxs (Claims q)
      ((world clients dbcfg (handler cfg q app) start svc event ctxs).observe d out).1.2 := by
  simp only [world, Outside.both, Db.outside]
  split
  · exact (claims_inv happ).observe dbcfg _ hd
  · exact hd

theorem inv_beside (happ : ∀ c x, q.Keeps (app.txnAt c x)) (hstart : q.Functional start) (env : EnvModel (sig Q A W R)) :
    (world clients dbcfg (handler cfg q app) start svc event ctxs).Beside (system cfg) env
      (Inv (cfg := cfg) (q := q) (app := app) (ctxs := ctxs)) where
  blank := by
    refine ⟨?_, by simp [SysState.blank], by simp [SysState.blank], rfl⟩
    intro w hw w' hw'
    simp only [world, Outside.both, Db.outside, List.mem_singleton] at hw
    subst hw
    exact (claims_inv happ).expand _ _ ⟨hstart, by simp⟩ w' hw'
  below c c' d h hb := by
    refine ⟨h.worlds, fun e he => h.replies e (hb.net e he), fun id lease dl w ho =>
      h.outbox id lease dl w (hb.outbox _ ho), ?_⟩
    exact List.eq_nil_iff_forall_not_mem.mpr fun m hm => by
      have := hb.timers () m hm
      rw [h.timers] at this
      cases this
  input c d x d' h hallow := by
    have hold : ∀ {I : Db → Prop}, Preserves (handler cfg q app) I →
        Db.Holds (handler cfg q app) ctxs I d.1.2 → Db.Holds (handler cfg q app) ctxs I d'.1.2 :=
      fun hI hd => holds_allow hI hallow hd
    rcases allow_cases hallow with ⟨hsame, hx⟩ | ⟨r, rfl, hs⟩
    · refine ⟨hsame ▸ h.worlds, fun e he r j hm hres => ?_,
        fun id lease dl w ho => hold (holding_preserves happ id w) (h.outbox id lease dl w ho), h.timers⟩
      rcases List.mem_append.mp he with he | he
      · exact hold (holding_preserves happ _ _) (h.replies e he r j hm hres)
      · simp only [List.mem_singleton] at he
        subst he
        exact absurd hm (hx r)
    · refine ⟨(claims_inv happ).allow h.worlds hs, fun e he r' j hm hres => ?_,
        fun id lease dl w ho => hold (holding_preserves happ id w) (h.outbox id lease dl w ho), h.timers⟩
      rcases List.mem_append.mp he with he | he
      · exact hold (holding_preserves happ _ _) (h.replies e he r' j hm hres)
      · simp only [List.mem_singleton] at he
        subst he
        obtain rfl : r = r' := by simpa using hm
        exact holding_of_allow happ h.worlds hs hres
  output c d out h hout := by
    refine ⟨worlds_observe happ out h.worlds, fun e he r j hm hres =>
      holds_observe (holding_preserves happ _ _) out (h.replies e he r j hm hres),
      fun id lease dl w ho => holds_observe (holding_preserves happ _ _) out
        (h.outbox id lease dl w (List.mem_of_mem_erase ho)), h.timers⟩
  step c d i msg _ h hpending ctx := by
    cases i
    have heffs : ∀ e ∈ ((machine (Q := Q) (A := A) (W := W) cfg).stepAt ctx (c.state ()) msg).2,
        ∃ out, e = .emit out := step_effects (cfg := cfg) (c.state ()) msg
    simp only [SysState.grow]
    rw [sends_nil heffs, armed_nil heffs]
    refine ⟨h.worlds, fun e he => h.replies e (by simpa using he), fun id lease dl w ho => ?_, by simp [h.timers]⟩
    rcases List.mem_append.mp ho with ho | ho
    · exact h.outbox id lease dl w ho
    · obtain ⟨r, j, rfl, hres, rfl, rfl⟩ := stored_runs (cfg := cfg) (c.state ()) msg (Effect.mem_emits.mp ho)
      rcases hpending with ⟨src, he⟩ | hm
      · exact h.replies _ he r j rfl hres
      · rw [h.timers] at hm; cases hm
  recover c d i h t := by
    cases i
    have : (machine (Q := Q) (A := A) (W := W) cfg).recoverAt t (c.state ())
        = ({ now_ms := (c.state ()).now_ms, nextCall := (c.state ()).nextCall, salt := (c.state ()).salt }, []) := rfl
    simp only [SysState.grow, this, Effect.sends, Effect.armed, Effect.emits, List.filterMap_nil,
      List.append_nil]
    exact ⟨h.worlds, h.replies, h.outbox, by simp [h.timers]⟩
  restart _ c d _ h := by
    refine ⟨h.worlds, fun e he => ?_, fun id lease dl w ho => ?_, ?_⟩ <;>
      simp [SysState.init, SysState.startMachine, SysState.settle, SysState.performAll,
        SysState.blank, machine] at *

/-- **No effect for a transaction that did not commit.** In every run of the worker, under every
environment model, beside any clients, the store's model with the application's transactions
beside the worker's, and any service: every attempt the worker hands over is of a job, with that
job's work, in every database the store may hold, also once any call still outstanding or lost
takes effect. -/
theorem committed_only (happ : ∀ c x, q.Keeps (app.txnAt c x)) (hstart : q.Functional start)
    (env : EnvModel (sig Q A W R)) {events : List (Event (sig Q A W R))}
    {c : SysState (system (Q := Q) (A := A) (W := W) cfg)}
    (hrun : (SysState.init (system cfg) env).run env events = some c)
    {d : (D × Db.State (Q ⊕ Req) (A ⊕ Ans W)) × Rpc.State S}
    (hd : (world clients dbcfg (handler cfg q app) start svc event ctxs).after events = some d) :
    ∀ run lease dl w, Event.output (Out.run run lease dl w) ∈ events →
      Db.Holds (handler cfg q app) ctxs (Holding q run w) d.1.2 := by
  have hb := inv_beside (clients := clients) (dbcfg := dbcfg) (svc := svc) (event := event) (cfg := cfg)
    (ctxs := ctxs) happ hstart env
  refine ((world clients dbcfg (handler cfg q app) start svc event ctxs).run_induction
    (P := fun events c d => Inv (cfg := cfg) (q := q) (app := app) (ctxs := ctxs) c d ∧
      ∀ id lease dl w, Event.output (Out.run id lease dl w) ∈ events →
        Db.Holds (handler cfg q app) ctxs (Holding q id w) d.1.2)
    ⟨hb.init, by simp⟩ ?_ hrun hd).2
  intro evs c d ev c' d' hc ⟨hinv, hran⟩ hstep hsee
  have hkeep : ∀ id w, Db.Holds (handler cfg q app) ctxs (Holding q id w) d.1.2 →
      Db.Holds (handler cfg q app) ctxs (Holding q id w) d'.1.2 := by
    intro id w hh
    cases ev with
    | input x => exact holds_allow (holding_preserves happ id w) hsee hh
    | output out =>
      simp only [Outside.see, Option.some.injEq] at hsee
      subst hsee
      exact holds_observe (holding_preserves happ id w) out hh
    | _ => simp only [Outside.see, Option.some.injEq] at hsee; subst hsee; exact hh
  refine ⟨hb.keeps hc hinv hstep hsee, fun id lease dl w ho => ?_⟩
  rcases List.mem_append.mp ho with ho | ho
  · exact hkeep id w (hran id lease dl w ho)
  · simp only [List.mem_singleton] at ho
    subst ho
    exact hkeep id w (hinv.outbox id lease dl w (SysState.step_output.mp hstep).1)

/-- **What the service may have had, committed.** Behind a service that honours keys, every
effect the service may have had is under the key of a run of a job, and of that job's work, in
every database the store may hold, and a job that runs once is still at that run. -/
theorem slots_held {S' M : Type} [DecidableEq M] (happ : ∀ c x, q.Keeps (app.txnAt c x))
    (hstart : q.Functional start) (env : EnvModel (sig Q A W R)) {inner : Rpc.Server S' W M E}
    {refusal : M → Bool} {read : R → Rpc.Reply M}
    {events : List (Event (sig Q A W R))} {c : SysState (system (Q := Q) (A := A) (W := W) cfg)}
    (hrun : (SysState.init (system cfg) env).run env events = some c)
    {d : (D × Db.State (Q ⊕ Req) (A ⊕ Ans W)) × Rpc.State (Idempotent.State Jobs.Run W M S')}
    (hd : (world clients dbcfg (handler cfg q app) start ((Idempotent.server inner refusal).read read) event
      ctxs).after events = some d) :
    ∀ slot ∈ d.2.server.slots, ∃ run, slot.key = some run ∧
      Db.Holds (handler cfg q app) ctxs (Holding q run slot.request) d.1.2 := by
  have hc := committed_only (cfg := cfg) happ hstart env hrun hd
  have hh := Idempotent.holds ((runPort event).read read) inner refusal
    (fun r => ∃ id, r.1 = some id ∧ Db.Holds (handler cfg q app) ctxs (Holding q id r.2) d.1.2)
    (fun out hout call hcall => by
      have hout := (List.mem_filter.mp hout).1
      cases out with
      | run id lease dl w =>
        simp only [Rpc.Port.read, runPort, Option.some.injEq] at hcall
        subst hcall
        exact ⟨id, rfl, hc id lease dl w hout⟩
      | store _ => simp [Rpc.Port.read, runPort] at hcall)
    (Rpc.outside_read .. ▸ (Outside.after_both _ _ _ hd).2)
  intro slot hslot
  exact hh.2 (slot.key, slot.request) (List.mem_map.mpr ⟨slot, hslot, rfl⟩)

/-- **At most once for each job.** Where no job of the table runs again (`Queue.Once`), at most
one effect a service that honours keys may have had is of each job. -/
theorem once_per_job {S' M : Type} [DecidableEq M] (happ : ∀ c x, q.Keeps (app.txnAt c x))
    (honce : ∀ c x, q.KeepsFixed Queue.Once (app.txnAt c x)) (hstart : q.Functional start)
    (hstart' : q.Fixed Queue.Once start) (env : EnvModel (sig Q A W R)) {inner : Rpc.Server S' W M E}
    {refusal : M → Bool} {read : R → Rpc.Reply M}
    {events : List (Event (sig Q A W R))} {c : SysState (system (Q := Q) (A := A) (W := W) cfg)}
    (hrun : (SysState.init (system cfg) env).run env events = some c)
    {d : (D × Db.State (Q ⊕ Req) (A ⊕ Ans W)) × Rpc.State (Idempotent.State Jobs.Run W M S')}
    (hd : (world clients dbcfg (handler cfg q app) start ((Idempotent.server inner refusal).read read) event
      ctxs).after events = some d) (id : Int64) :
    (d.2.server.slots.filter fun slot => slot.key.any (·.job == id)).length ≤ 1 := by
  have hslots := slots_held (cfg := cfg) happ hstart env hrun hd
  have hstore := (Outside.after_both _ _ _ (Outside.after_both _ _ _ hd).1).2
  have hpre : Preserves (handler cfg q app) (q.Fixed Queue.Once) := by
    intro c x db a db' hP hrun
    cases x with
    | inl x => exact Queue.KeepsFixed.map _ (honce c x) db a db' hP hrun
    | inr r =>
      obtain ⟨b, hb, -⟩ := Queue.run_map _ _ hrun
      exact Queue.handler_fixed Queue.once_stable cfg.jobs r db b db' hP hb
  have hfixed := Db.invariant dbcfg storePort hstart' hpre hstore
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (Db.worlds_ne_nil dbcfg storePort hstore)
  have hself := expand_self (h := handler cfg q app) (ctxs := ctxs) w w.fuel
  have hof : ∀ slot ∈ d.2.server.slots, slot.key.any (·.job == id) →
      q.Functional w.db ∧ ∃ j ∈ q.jobs w.db, j.id = id ∧ slot.key = some j.run := by
    intro slot hslot hid
    obtain ⟨run, hkey, hh⟩ := hslots slot hslot
    obtain ⟨hF, j, hj, hjob, -, -, hruns⟩ := hh w hw w hself
    simp only [hkey, Option.any_some, beq_iff_eq] at hid
    have hzero : j.every_ms = 0 := hfixed w hw w hself j hj
    refine ⟨hF, j, hj, hjob.trans hid, ?_⟩
    rw [hkey, Job.run, hjob, hruns (by simp [hzero])]
  cases hfilter : d.2.server.slots.filter (fun slot => slot.key.any (·.job == id)) with
  | nil => simp
  | cons s _ =>
    have hs : s ∈ d.2.server.slots.filter (fun slot => slot.key.any (·.job == id)) := by simp [hfilter]
    obtain ⟨hs, hsid⟩ := List.mem_filter.mp hs
    obtain ⟨hF, j, hj, hid, hkey⟩ := hof s hs hsid
    rw [← hfilter]
    refine Nat.le_trans ?_ (once_each clients dbcfg (handler cfg q app) start inner refusal read hd j.run)
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    refine List.countP_mono_left fun x hx hxid => ?_
    obtain ⟨-, j', hj', hid', hkey'⟩ := hof x hx hxid
    simp [hkey', hF j' hj' j hj (hid'.trans hid.symm)]

/-- **A call is named by its process and its count.** Below `2 ^ 64` calls, two calls of one
number are the same call of processes that drew the same salt. -/
theorem callNumber_inj {a b n m : Nat} (hn : n < 2 ^ 64) (hm : m < 2 ^ 64)
    (h : callNumber a n = callNumber b m) : a = b ∧ n = m := by
  simp only [callNumber] at h
  omega

/-- Every store call emitted by a step is numbered by `callNumber (s'.salt.getD 0) k` with
`s.nextCall ≤ k < s'.nextCall`, and distinct calls in one step carry distinct numbers. -/
def Numbered (s s' : State) (effs : List (Eff Q A W R)) : Prop :=
  s.nextCall ≤ s'.nextCall ∧
  (∀ c, .emit (.store c) ∈ effs →
    ∃ k, s.nextCall ≤ k ∧ k < s'.nextCall ∧ c.id = callNumber (s'.salt.getD 0) k) ∧
  (effs.filterMap fun | .emit (.store c) => some c.id | _ => none).Nodup

private theorem Numbered.nil {s s' : State} (h : s.nextCall ≤ s'.nextCall) :
    Numbered (Q := Q) (A := A) (W := W) (R := R) s s' [] :=
  ⟨h, by simp, by simp⟩

private theorem Numbered.of_eq_nextCall {s₁ s₂ s' : State} {effs : List (Eff Q A W R)}
    (h : s₁.nextCall = s₂.nextCall) (hn : Numbered s₂ s' effs) :
    Numbered s₁ s' effs :=
  ⟨h ▸ hn.1, fun c hc => by obtain ⟨k, hlo, hhi, hid⟩ := hn.2.1 c hc; exact ⟨k, h ▸ hlo, hhi, hid⟩, hn.2.2⟩

private theorem Numbered.trans {s₀ s₁ s₂ : State} {e₁ e₂ : List (Eff Q A W R)}
    (h₁ : Numbered s₀ s₁ e₁) (h₂ : Numbered s₁ s₂ e₂) (hsalt : s₁.salt = s₂.salt) :
    Numbered s₀ s₂ (e₁ ++ e₂) := by
  refine ⟨Nat.le_trans h₁.1 h₂.1, ?_, ?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with h | h
    · obtain ⟨k, hlo, hhi, hid⟩ := h₁.2.1 c h
      exact ⟨k, hlo, Nat.lt_of_lt_of_le hhi h₂.1, hsalt ▸ hid⟩
    · obtain ⟨k, hlo, hhi, hid⟩ := h₂.2.1 c h
      exact ⟨k, Nat.le_trans h₁.1 hlo, hhi, hid⟩
  · rw [List.filterMap_append, List.nodup_append]
    refine ⟨h₁.2.2, h₂.2.2, fun id₁ hmem₁ id₂ hmem₂ heq => ?_⟩
    subst heq
    obtain ⟨e₁', he₁', hmap₁⟩ := List.mem_filterMap.mp hmem₁
    obtain ⟨e₂', he₂', hmap₂⟩ := List.mem_filterMap.mp hmem₂
    cases e₁' with
    | emit out₁ =>
      cases out₁ with
      | store c₁ =>
        cases e₂' with
        | emit out₂ =>
          cases out₂ with
          | store c₂ =>
            simp only [Option.some.injEq] at hmap₁ hmap₂
            obtain ⟨k₁, _, hk₁, hid₁⟩ := h₁.2.1 c₁ he₁'
            obtain ⟨k₂, hk₂, _, hid₂⟩ := h₂.2.1 c₂ he₂'
            have hck : callNumber (s₁.salt.getD 0) k₁ = callNumber (s₁.salt.getD 0) k₂ := by
              rw [← hid₁, hmap₁, ← hmap₂, hid₂, hsalt]
            simp only [callNumber] at hck
            omega
          | run _ _ _ => cases hmap₂
        | send _ _ | after _ _ | cancel _ | stop => cases hmap₂
      | run _ _ _ => cases hmap₁
    | send _ _ | after _ _ | cancel _ | stop => cases hmap₁

private theorem flush_numbered (s : State) :
    Numbered (Q := Q) (A := A) (W := W) (R := R) s
      (flush (Q := Q) (A := A) (W := W) cfg s).1 (flush (Q := Q) (A := A) (W := W) cfg s).2
      ∧ (flush (Q := Q) (A := A) (W := W) cfg s).1.salt = s.salt := by
  unfold flush
  split
  · exact ⟨Numbered.nil (Nat.le_refl _), rfl⟩
  · refine ⟨⟨Nat.le_succ _, ?_, by simp [call]⟩, rfl⟩
    intro c hc
    simp only [call, List.mem_singleton, Effect.emit.injEq, Out.store.injEq] at hc
    subst hc
    exact ⟨s.nextCall, Nat.le_refl _, Nat.lt_succ_self _, rfl⟩

private theorem flushReady_numbered (s : State) :
    Numbered (Q := Q) (A := A) (W := W) (R := R) s
      (flushReady (Q := Q) (A := A) (W := W) cfg s).1 (flushReady (Q := Q) (A := A) (W := W) cfg s).2
      ∧ (flushReady (Q := Q) (A := A) (W := W) cfg s).1.salt = s.salt := by
  unfold flushReady
  split
  · exact flush_numbered s
  · exact ⟨Numbered.nil (Nat.le_refl _), rfl⟩

private theorem list_numbered (s : State) :
    Numbered (Q := Q) (A := A) (W := W) (R := R) s
      (list (Q := Q) (A := A) (W := W) cfg s).1 (list (Q := Q) (A := A) (W := W) cfg s).2
      ∧ (list (Q := Q) (A := A) (W := W) cfg s).1.salt = s.salt := by
  unfold list
  split
  · exact ⟨Numbered.nil (Nat.le_refl _), rfl⟩
  · refine ⟨⟨Nat.le_succ _, ?_, by simp [call]⟩, rfl⟩
    intro c hc
    simp only [call, List.mem_singleton, Effect.emit.injEq, Out.store.injEq] at hc
    subst hc
    exact ⟨s.nextCall, Nat.le_refl _, Nat.lt_succ_self _, rfl⟩

private theorem claimNext_numbered (s : State) :
    Numbered (Q := Q) (A := A) (W := W) (R := R) s
      (claimNext (Q := Q) (A := A) (W := W) cfg s).1 (claimNext (Q := Q) (A := A) (W := W) cfg s).2
      ∧ (claimNext (Q := Q) (A := A) (W := W) cfg s).1.salt = s.salt := by
  unfold claimNext
  split
  · split
    · exact ⟨Numbered.nil (Nat.le_refl _), rfl⟩
    · refine ⟨⟨Nat.le_succ _, ?_, by simp [call]⟩, rfl⟩
      intro c hc
      simp only [call, List.mem_singleton, Effect.emit.injEq, Out.store.injEq] at hc
      subst hc
      exact ⟨s.nextCall, Nat.le_refl _, Nat.lt_succ_self _, rfl⟩
  · exact ⟨Numbered.nil (Nat.le_refl _), rfl⟩

private theorem started_numbered (s : State) (since_ms : Int64) (r : Db.Result (A ⊕ Ans W)) :
    Numbered (Q := Q) (A := A) (W := W) (R := R) s
      (started (Q := Q) cfg s since_ms r).1 (started (Q := Q) cfg s since_ms r).2
      ∧ (started (Q := Q) cfg s since_ms r).1.salt = s.salt := by
  unfold started
  split
  · refine ⟨⟨Nat.le_refl _, ?_, by simp [attempt]⟩, rfl⟩
    intro c hc
    simp [attempt] at hc
  · exact ⟨Numbered.nil (Nat.le_refl _), rfl⟩

private theorem claimed_numbered (s : State) (r : Db.Reply (A ⊕ Ans W)) :
    Numbered (Q := Q) (A := A) (W := W) (R := R) s
      (claimed (Q := Q) cfg s r).1 (claimed (Q := Q) cfg s r).2
      ∧ (claimed (Q := Q) cfg s r).1.salt = s.salt := by
  unfold claimed
  split
  · rename_i c _
    have h₁ := started_numbered (cfg := cfg) (Q := Q) (A := A) (W := W) (R := R)
      { s with claims := s.claims.erase c } c.2 r.result
    have h₂ := claimNext_numbered (cfg := cfg) (Q := Q) (A := A) (W := W) (R := R)
      (started (Q := Q) cfg { s with claims := s.claims.erase c } c.2 r.result).1
    exact ⟨h₁.1.trans h₂.1 h₂.2.symm, h₂.2.trans h₁.2⟩
  · exact ⟨Numbered.nil (Nat.le_refl _), rfl⟩

private theorem enlisted_numbered (s : State) (r : Db.Reply (A ⊕ Ans W)) :
    Numbered (Q := Q) (A := A) (W := W) (R := R) s
      (enlisted (Q := Q) cfg s r).1 (enlisted (Q := Q) cfg s r).2
      ∧ (enlisted (Q := Q) cfg s r).1.salt = s.salt := by
  unfold enlisted
  split
  · cases r.result with
    | committed x =>
      cases x with
      | inl _ => exact claimNext_numbered { s with listing := none }
      | inr a =>
        cases a with
        | due ids => exact claimNext_numbered { s with listing := none, listed := chosen cfg s ids, turn := s.turn + 1 }
        | claimed _ | finished _ => exact claimNext_numbered { s with listing := none }
    | failed _ | unknown => exact claimNext_numbered { s with listing := none }
  · exact ⟨Numbered.nil (Nat.le_refl _), rfl⟩

private theorem finished_numbered (s : State) (r : Db.Reply (A ⊕ Ans W)) :
    Numbered (Q := Q) (A := A) (W := W) (R := R) s
      (finished (Q := Q) cfg s r).1 (finished (Q := Q) cfg s r).2
      ∧ (finished (Q := Q) cfg s r).1.salt = s.salt := by
  unfold finished
  split
  · split
    · exact ⟨Numbered.nil (Nat.le_refl _), rfl⟩
    · exact flushReady_numbered { s with finish := none, sent := [] }
  · exact flushReady_numbered s

/-- **Every store call a step emits is numbered by `callNumber` and its process's salt**, advancing
`nextCall` without reuse; an attempt answer arriving before the first tick emits no store call. -/
theorem step_calls_numbered (s : State) (x : In Q A W R) :
    Numbered s (step cfg s x).1 (step cfg s x).2 ∧
    (s.salt = none → ∀ id lease reply, x = .ran id lease reply →
      ∀ c, .emit (.store c) ∉ (step cfg s x).2) := by
  cases x with
  | tick now_ms salt =>
    refine ⟨?_, by intro _ _ _ _ h; cases h⟩
    simp only [step, tick]
    let s0 : State := { expire cfg s now_ms with now_ms, salt := some salt }
    let s0' : State := if waiting cfg s0.finish now_ms then s0 else unsent s0
    have hs0' : s.nextCall = s0'.nextCall := by
      by_cases h : waiting cfg s.finish now_ms <;> simp [s0', s0, expire, unsent, h]
    have h₁ := flush_numbered (cfg := cfg) (Q := Q) (A := A) (W := W) (R := R) s0'
    have h₂ := list_numbered (cfg := cfg) (Q := Q) (A := A) (W := W) (R := R)
      (flush (Q := Q) (A := A) (W := W) cfg s0').1
    exact Numbered.of_eq_nextCall hs0' (h₁.1.trans h₂.1 h₂.2.symm)
  | store r =>
    refine ⟨?_, by intro _ _ _ _ h; cases h⟩
    simp only [step, stored]
    have h₁ := claimed_numbered (cfg := cfg) (Q := Q) (A := A) (W := W) (R := R) s r
    have h₂ := enlisted_numbered (cfg := cfg) (Q := Q) (A := A) (W := W) (R := R) (claimed (Q := Q) cfg s r).1 r
    have h₃ := finished_numbered (cfg := cfg) (Q := Q) (A := A) (W := W) (R := R)
      (enlisted (Q := Q) cfg (claimed (Q := Q) cfg s r).1 r).1 r
    exact (h₁.1.trans h₂.1 h₂.2.symm).trans h₃.1 h₃.2.symm
  | ran id lease reply =>
    simp only [step, ran]
    constructor
    · split
      · refine Numbered.of_eq_nextCall ?_ (flushReady_numbered (cfg := cfg) (Q := Q) (A := A) (W := W) (R := R) _).1
        rfl
      · refine Numbered.of_eq_nextCall ?_ (flushReady_numbered (cfg := cfg) (Q := Q) (A := A) (W := W) (R := R) _).1
        rfl
    · intro hnone _ _ _ _ c hc
      split at hc
      · simp only [flushReady, flush, hnone, Option.isNone_none, Bool.true_or, ↓reduceIte, ite_self] at hc
        cases hc
      · simp only [flushReady, flush, hnone, Option.isNone_none, Bool.true_or, ↓reduceIte, ite_self] at hc
        cases hc
  | submit q =>
    refine ⟨⟨Nat.le_succ _, ?_, by simp [step, call]⟩, by intro _ _ _ _ h; cases h⟩
    intro c hc
    simp only [step, call, List.mem_singleton, Effect.emit.injEq, Out.store.injEq] at hc
    subst hc
    exact ⟨s.nextCall, Nat.le_refl _, Nat.lt_succ_self _, rfl⟩

/-- **A crash keeps `nextCall` and `salt`.** -/
theorem recover_keeps_call (s : State) :
    ((machine (Q := Q) (A := A) (W := W) cfg).recover s).1.nextCall = s.nextCall ∧
    ((machine (Q := Q) (A := A) (W := W) cfg).recover s).1.salt = s.salt :=
  ⟨rfl, rfl⟩

/-! ## Two workers on one table -/

private theorem stored_runs_lease (s : State) (msg : In Q A W R) {run : Jobs.Run} {lease : Int64}
    {w : W} {dl : Nat} (h : Effect.emit (Out.run run lease dl w) ∈ (step cfg s msg).2) :
    ∃ r j, msg = .store r ∧ r.result = .committed (.inr (.claimed (some j))) ∧
      j.id = run.job ∧ j.lease = lease := by
  by_cases hmsg : ∃ r, msg = .store r
  · obtain ⟨r, rfl⟩ := hmsg
    rcases stored_effects s r _ h with ⟨j, hres, he⟩ | ⟨c, he⟩
    · simp only [attempt, Effect.emit.injEq, Out.run.injEq] at he
      obtain ⟨hrun, rfl, -, -⟩ := he
      exact ⟨r, j, rfl, hres, (congrArg Jobs.Run.job hrun).symm, rfl⟩
    · cases he
  · obtain ⟨c, he⟩ := step_calls s msg (fun r hr => hmsg ⟨r, hr⟩) _ h
    cases he

private theorem not_nodup_filterMap_of_distinct {α β : Type} {f : α → Option β} {a b : α} {y : β}
    (hne : a ≠ b) (ha : f a = some y) (hb : f b = some y) :
    ∀ {l : List α}, a ∈ l → b ∈ l → ¬ (l.filterMap f).Nodup
  | [], h, _, _ => nomatch h
  | x :: xs, hma, hmb, hnd => by
    rcases List.mem_cons.mp hma with rfl | hma'
    · rcases List.mem_cons.mp hmb with hba | hmb'
      · exact hne hba.symm
      · simp only [List.filterMap_cons, ha, List.nodup_cons] at hnd
        exact hnd.1 (List.mem_filterMap.mpr ⟨b, hmb', hb⟩)
    · rcases List.mem_cons.mp hmb with rfl | hmb'
      · simp only [List.filterMap_cons, hb, List.nodup_cons] at hnd
        exact hnd.1 (List.mem_filterMap.mpr ⟨a, hma', ha⟩)
      · simp only [List.filterMap_cons] at hnd
        cases hfx : f x with
        | none =>
          rw [hfx] at hnd
          exact not_nodup_filterMap_of_distinct hne ha hb hma' hmb' hnd
        | some z =>
          rw [hfx, List.nodup_cons] at hnd
          exact not_nodup_filterMap_of_distinct hne ha hb hma' hmb' hnd.2

section TwoWorkers

variable {R₁ R₂ : Type} [DecidableEq R₁] [DecidableEq R₂]

abbrev twoSig (Q A W R₁ R₂ : Type) [DecidableEq Q] [DecidableEq A] [DecidableEq W]
    [DecidableEq R₁] [DecidableEq R₂] :=
  joinSig (sig Q A W R₁) (sig Q A W R₂)

private def TwoHeard (cfg₁ : Config R₁) (cfg₂ : Config R₂)
    (c : SysState (System.join (system (Q := Q) (A := A) (W := W) cfg₁)
                               (system (Q := Q) (A := A) (W := W) cfg₂)))
    (inputs : List (In Q A W R₁ ⊕ In Q A W R₂)) : Prop :=
  (∀ e ∈ c.net, match e.dst, e.msg with
    | .inl (), m => .inl m ∈ inputs
    | .inr (), m => .inr m ∈ inputs) ∧
  (∀ i, c.timers i = []) ∧
  (∀ run lease dl w, Sum.inl (Out.run run lease dl w) ∈ c.outbox →
    ∃ r j, Sum.inl (In.store r) ∈ inputs ∧ r.result = .committed (.inr (.claimed (some j))) ∧
      j.id = run.job ∧ j.lease = lease) ∧
  (∀ run lease dl w, Sum.inr (Out.run run lease dl w) ∈ c.outbox →
    ∃ r j, Sum.inr (In.store r) ∈ inputs ∧ r.result = .committed (.inr (.claimed (some j))) ∧
      j.id = run.job ∧ j.lease = lease)

private theorem twoHeard_beside (cfg₁ : Config R₁) (cfg₂ : Config R₂)
    (env : EnvModel (twoSig Q A W R₁ R₂)) :
    (Outside.heard (σ := twoSig Q A W R₁ R₂)).Beside
      (System.join (system (Q := Q) (A := A) (W := W) cfg₁)
                   (system (Q := Q) (A := A) (W := W) cfg₂))
      env (TwoHeard cfg₁ cfg₂) where
  blank := ⟨by simp [SysState.blank], fun _ => rfl, by simp [SysState.blank], by simp [SysState.blank]⟩
  below c c' inputs h hb := by
    obtain ⟨hnet, htim, houtL, houtR⟩ := h
    refine ⟨fun e he => hnet e (hb.net e he), fun i => ?_, fun _ _ _ _ ho => houtL _ _ _ _ (hb.outbox _ ho),
      fun _ _ _ _ ho => houtR _ _ _ _ (hb.outbox _ ho)⟩
    exact List.eq_nil_iff_forall_not_mem.mpr fun m hm => by
      have := hb.timers i m hm; rw [htim i] at this; cases this
  input c inputs x _ h hallow := by
    simp only [Outside.heard, Option.some.injEq] at hallow
    subst hallow
    obtain ⟨hnet, htim, houtL, houtR⟩ := h
    refine ⟨fun e he => ?_, htim, fun _ _ _ _ ho => ?_, fun _ _ _ _ ho => ?_⟩
    · rcases List.mem_append.mp he with he | he
      · have := hnet e he
        rcases e with ⟨src, dst, msg⟩
        cases dst with
        | inl u => cases u; exact List.mem_cons_of_mem _ this
        | inr u => cases u; exact List.mem_cons_of_mem _ this
      · simp only [List.mem_singleton] at he
        subst he
        cases x with
        | inl m => exact List.mem_cons_self
        | inr m => exact List.mem_cons_self
    · obtain ⟨r, j, hm, hres, hid, hle⟩ := houtL _ _ _ _ ho
      exact ⟨r, j, List.mem_cons_of_mem _ hm, hres, hid, hle⟩
    · obtain ⟨r, j, hm, hres, hid, hle⟩ := houtR _ _ _ _ ho
      exact ⟨r, j, List.mem_cons_of_mem _ hm, hres, hid, hle⟩
  output c inputs out h _ := by
    letI : BEq (Out Q W ⊕ Out Q W) := instBEqOfDecidableEq
    exact ⟨h.1, h.2.1, fun _ _ _ _ ho => h.2.2.1 _ _ _ _ (List.mem_of_mem_erase ho),
      fun _ _ _ _ ho => h.2.2.2 _ _ _ _ (List.mem_of_mem_erase ho)⟩
  step c inputs i msg _ h hpending ctx := by
    obtain ⟨hnet, htim, houtL, houtR⟩ := h
    cases i with
    | inl u =>
      cases u
      have heffs : ∀ e ∈ ((System.join (system (Q := Q) (A := A) (W := W) cfg₁)
          (system (Q := Q) (A := A) (W := W) cfg₂)).machine (.inl ())).stepAt ctx (c.state (.inl ())) msg |>.2,
          ∃ out, e = .emit (Sum.inl out) := by
        intro e he
        simp only [System.join, Machine.mapEff, Machine.mapSrc, machine, List.mem_flatMap] at he
        obtain ⟨eff, heff, he⟩ := he
        obtain ⟨out, rfl⟩ := step_effects (cfg := cfg₁) (c.state (.inl ())) msg eff heff
        simp only [Wiring.left, List.mem_singleton] at he
        exact ⟨out, he⟩
      have hsends : Effect.sends (σ := twoSig Q A W R₁ R₂) (.inl ())
          (((System.join (system (Q := Q) (A := A) (W := W) cfg₁)
            (system (Q := Q) (A := A) (W := W) cfg₂)).machine (.inl ())).stepAt ctx (c.state (.inl ())) msg).2 = [] := by
        refine List.eq_nil_iff_forall_not_mem.mpr fun e he => ?_
        obtain ⟨-, hm⟩ := Effect.mem_sends.mp he
        obtain ⟨_, ho⟩ := heffs _ hm; cases ho
      have harmed : Effect.armed (σ := twoSig Q A W R₁ R₂)
          (((System.join (system (Q := Q) (A := A) (W := W) cfg₁)
            (system (Q := Q) (A := A) (W := W) cfg₂)).machine (.inl ())).stepAt ctx (c.state (.inl ())) msg).2 = [] := by
        refine List.eq_nil_iff_forall_not_mem.mpr fun m hm => ?_
        obtain ⟨_, hd⟩ := Effect.mem_armed.mp hm
        obtain ⟨_, ho⟩ := heffs _ hd; cases ho
      simp only [SysState.grow]
      rw [hsends, harmed]
      refine ⟨fun e he => hnet e (by simpa using he), fun j => ?_,
        fun run lease dl w ho => ?_, fun run lease dl w ho => ?_⟩
      · by_cases hj : j = .inl ()
        · subst hj; simp [update, htim]
        · simp [update, hj, htim]
      · rcases List.mem_append.mp ho with ho | ho
        · exact houtL run lease dl w ho
        · have he := Effect.mem_emits.mp ho
          simp only [System.join, Machine.mapEff, Machine.mapSrc, machine, List.mem_flatMap] at he
          obtain ⟨eff, heff, he⟩ := he
          obtain ⟨out, rfl⟩ := step_effects (cfg := cfg₁) (c.state (.inl ())) msg eff heff
          simp only [Wiring.left, List.mem_singleton, Effect.emit.injEq, Sum.inl.injEq] at he
          subst he
          obtain ⟨r, j, rfl, hres, hid, hle⟩ := stored_runs_lease (cfg := cfg₁) (c.state (.inl ())) msg heff
          rcases hpending with ⟨src, he'⟩ | hm
          · exact ⟨r, j, hnet _ he', hres, hid, hle⟩
          · rw [htim (.inl ())] at hm; cases hm
      · rcases List.mem_append.mp ho with ho | ho
        · exact houtR run lease dl w ho
        · obtain ⟨out, heq⟩ := heffs _ (Effect.mem_emits.mp ho)
          cases heq
    | inr u =>
      cases u
      have heffs : ∀ e ∈ ((System.join (system (Q := Q) (A := A) (W := W) cfg₁)
          (system (Q := Q) (A := A) (W := W) cfg₂)).machine (.inr ())).stepAt ctx (c.state (.inr ())) msg |>.2,
          ∃ out, e = .emit (Sum.inr out) := by
        intro e he
        simp only [System.join, Machine.mapEff, Machine.mapSrc, machine, List.mem_flatMap] at he
        obtain ⟨eff, heff, he⟩ := he
        obtain ⟨out, rfl⟩ := step_effects (cfg := cfg₂) (c.state (.inr ())) msg eff heff
        simp only [Wiring.right, List.mem_singleton] at he
        exact ⟨out, he⟩
      have hsends : Effect.sends (σ := twoSig Q A W R₁ R₂) (.inr ())
          (((System.join (system (Q := Q) (A := A) (W := W) cfg₁)
            (system (Q := Q) (A := A) (W := W) cfg₂)).machine (.inr ())).stepAt ctx (c.state (.inr ())) msg).2 = [] := by
        refine List.eq_nil_iff_forall_not_mem.mpr fun e he => ?_
        obtain ⟨-, hm⟩ := Effect.mem_sends.mp he
        obtain ⟨_, ho⟩ := heffs _ hm; cases ho
      have harmed : Effect.armed (σ := twoSig Q A W R₁ R₂)
          (((System.join (system (Q := Q) (A := A) (W := W) cfg₁)
            (system (Q := Q) (A := A) (W := W) cfg₂)).machine (.inr ())).stepAt ctx (c.state (.inr ())) msg).2 = [] := by
        refine List.eq_nil_iff_forall_not_mem.mpr fun m hm => ?_
        obtain ⟨_, hd⟩ := Effect.mem_armed.mp hm
        obtain ⟨_, ho⟩ := heffs _ hd; cases ho
      simp only [SysState.grow]
      rw [hsends, harmed]
      refine ⟨fun e he => hnet e (by simpa using he), fun j => ?_,
        fun run lease dl w ho => ?_, fun run lease dl w ho => ?_⟩
      · by_cases hj : j = .inr ()
        · subst hj; simp [update, htim]
        · simp [update, hj, htim]
      · rcases List.mem_append.mp ho with ho | ho
        · exact houtL run lease dl w ho
        · obtain ⟨out, heq⟩ := heffs _ (Effect.mem_emits.mp ho)
          cases heq
      · rcases List.mem_append.mp ho with ho | ho
        · exact houtR run lease dl w ho
        · have he := Effect.mem_emits.mp ho
          simp only [System.join, Machine.mapEff, Machine.mapSrc, machine, List.mem_flatMap] at he
          obtain ⟨eff, heff, he⟩ := he
          obtain ⟨out, rfl⟩ := step_effects (cfg := cfg₂) (c.state (.inr ())) msg eff heff
          simp only [Wiring.right, List.mem_singleton, Effect.emit.injEq, Sum.inr.injEq] at he
          subst he
          obtain ⟨r, j, rfl, hres, hid, hle⟩ := stored_runs_lease (cfg := cfg₂) (c.state (.inr ())) msg heff
          rcases hpending with ⟨src, he'⟩ | hm
          · exact ⟨r, j, hnet _ he', hres, hid, hle⟩
          · rw [htim (.inr ())] at hm; cases hm
  recover c inputs i h t := by
    cases i with
    | inl u =>
      cases u
      simp only [SysState.grow, System.join, Machine.mapEff, Machine.mapSrc, machine,
        List.flatMap_nil, Effect.sends, Effect.armed, Effect.emits, List.filterMap_nil, List.append_nil]
      refine ⟨h.1, fun j => ?_, h.2.2.1, h.2.2.2⟩
      by_cases hj : j = .inl ()
      · subst hj; simp [update, h.2.1]
      · simp [update, hj, h.2.1]
    | inr u =>
      cases u
      simp only [SysState.grow, System.join, Machine.mapEff, Machine.mapSrc, machine,
        List.flatMap_nil, Effect.sends, Effect.armed, Effect.emits, List.filterMap_nil, List.append_nil]
      refine ⟨h.1, fun j => ?_, h.2.2.1, h.2.2.2⟩
      by_cases hj : j = .inr ()
      · subst hj; simp [update, h.2.1]
      · simp [update, hj, h.2.1]
  restart _ c inputs _ h := by
    refine ⟨by simp [SysState.init, SysState.startMachine, SysState.settle, SysState.performAll,
      SysState.blank, System.join, Machine.mapEff, Machine.mapSrc, machine], fun i => ?_,
      by simp [SysState.init, SysState.startMachine, SysState.settle, SysState.performAll,
        SysState.blank, System.join, Machine.mapEff, Machine.mapSrc, machine],
      by simp [SysState.init, SysState.startMachine, SysState.settle, SysState.performAll,
        SysState.blank, System.join, Machine.mapEff, Machine.mapSrc, machine]⟩
    cases i <;> simp [SysState.init, SysState.startMachine, SysState.settle, SysState.performAll,
      SysState.blank, System.join, Machine.mapEff, Machine.mapSrc, machine]

private theorem two_workers_attempts_of_claimed (cfg₁ : Config R₁) (cfg₂ : Config R₂)
    (env : EnvModel (twoSig Q A W R₁ R₂)) {events : List (Event (twoSig Q A W R₁ R₂))}
    {c : SysState (System.join (system (Q := Q) (A := A) (W := W) cfg₁)
                               (system (Q := Q) (A := A) (W := W) cfg₂))}
    (hrun : (SysState.init (System.join (system (Q := Q) (A := A) (W := W) cfg₁)
                                        (system (Q := Q) (A := A) (W := W) cfg₂)) env).run env events = some c) :
    (∀ run lease dl w, Event.output (Sum.inl (Out.run run lease dl w)) ∈ events →
      ∃ r j, Event.input (Sum.inl (In.store r)) ∈ events ∧
        r.result = .committed (.inr (.claimed (some j))) ∧ j.id = run.job ∧ j.lease = lease) ∧
    (∀ run lease dl w, Event.output (Sum.inr (Out.run run lease dl w)) ∈ events →
      ∃ r j, Event.input (Sum.inr (In.store r)) ∈ events ∧
        r.result = .committed (.inr (.claimed (some j))) ∧ j.id = run.job ∧ j.lease = lease) := by
  have hheard : ∃ inputs, (Outside.heard (σ := twoSig Q A W R₁ R₂)).after events = some inputs := by
    have hgo : ∀ (evs : List (Event (twoSig Q A W R₁ R₂))) (acc : List (In Q A W R₁ ⊕ In Q A W R₂)),
        ∃ inputs, evs.foldlM (Outside.heard (σ := twoSig Q A W R₁ R₂)).see acc = some inputs := by
      intro evs
      induction evs with
      | nil => intro acc; exact ⟨acc, rfl⟩
      | cons ev rest ih =>
        intro acc
        cases ev <;> simpa [Outside.see, Outside.heard] using ih _
    exact hgo events []
  obtain ⟨inputs, hinputs⟩ := hheard
  have hb := twoHeard_beside cfg₁ cfg₂ env
  have hind := (Outside.heard (σ := twoSig Q A W R₁ R₂)).run_induction
    (P := fun evs st ins =>
      TwoHeard cfg₁ cfg₂ st ins ∧
      (∀ x ∈ ins, Event.input x ∈ evs) ∧
      (∀ run lease dl w, Event.output (Sum.inl (Out.run run lease dl w)) ∈ evs →
        ∃ r j, Event.input (Sum.inl (In.store r)) ∈ evs ∧
          r.result = .committed (.inr (.claimed (some j))) ∧ j.id = run.job ∧ j.lease = lease) ∧
      (∀ run lease dl w, Event.output (Sum.inr (Out.run run lease dl w)) ∈ evs →
        ∃ r j, Event.input (Sum.inr (In.store r)) ∈ evs ∧
          r.result = .committed (.inr (.claimed (some j))) ∧ j.id = run.job ∧ j.lease = lease))
    ⟨hb.init, by simp [Outside.heard], by simp, by simp⟩
    (fun evs st ins ev st' ins' hreach ⟨hth, hmem, houtL, houtR⟩ hstep hsee => by
      refine ⟨hb.keeps hreach hth hstep hsee, fun x hx => ?_, fun run lease dl w ho => ?_,
        fun run lease dl w ho => ?_⟩
      · cases ev with
        | input y =>
          simp only [Outside.see, Outside.heard, Option.some.injEq] at hsee
          subst hsee
          rcases List.mem_cons.mp hx with rfl | hx
          · exact List.mem_append_right _ List.mem_cons_self
          · exact List.mem_append_left _ (hmem x hx)
        | _ =>
          simp only [Outside.see, Outside.heard, Option.some.injEq] at hsee
          subst hsee
          exact List.mem_append_left _ (hmem x hx)
      · rcases List.mem_append.mp ho with ho | ho
        · obtain ⟨r, j, hi, hres, hid, hle⟩ := houtL run lease dl w ho
          exact ⟨r, j, List.mem_append_left _ hi, hres, hid, hle⟩
        · simp only [List.mem_singleton] at ho
          subst ho
          obtain ⟨r, j, hi, hres, hid, hle⟩ := hth.2.2.1 run lease dl w (SysState.step_output.mp hstep).1
          exact ⟨r, j, List.mem_append_left _ (hmem _ hi), hres, hid, hle⟩
      · rcases List.mem_append.mp ho with ho | ho
        · obtain ⟨r, j, hi, hres, hid, hle⟩ := houtR run lease dl w ho
          exact ⟨r, j, List.mem_append_left _ hi, hres, hid, hle⟩
        · simp only [List.mem_singleton] at ho
          subst ho
          obtain ⟨r, j, hi, hres, hid, hle⟩ := hth.2.2.2 run lease dl w (SysState.step_output.mp hstep).1
          exact ⟨r, j, List.mem_append_left _ (hmem _ hi), hres, hid, hle⟩)
    hrun hinputs
  exact ⟨hind.2.2.1, hind.2.2.2⟩

/-- **Multi-worker lease mutual exclusion.** Two workers sharing one jobs table through `Db.outside`
(with any port that forwards both workers' replies with their results intact, such as distinct
salts or even/odd call numbering), beside an application that only adds jobs with `lease = 0`,
below `2 ^ 63` total lease increments, never both attempt the same job under the same lease — even
with crashes, restarts, duplicate/reordered messages, and colliding claims from the same listing. -/
theorem two_workers_mutex (cfg₁ : Config R₁) (cfg₂ : Config R₂) (jobsCfg : Jobs.Config)
    {q : Queue W} {app : Handler Q A}
    (happ : ∀ c x, (app.txnAt c x).All (q.Adds fun j => j.lease = 0))
    (dbcfg : Db.Config)
    (port : Db.Port (twoSig Q A W R₁ R₂) (Q ⊕ Req) (A ⊕ Ans W))
    (hrepL : ∀ r : Db.Reply (A ⊕ Ans W), ∃ r', port.replied (Sum.inl (In.store r)) = some r' ∧ r'.result = r.result)
    (hrepR : ∀ r : Db.Reply (A ⊕ Ans W), ∃ r', port.replied (Sum.inr (In.store r)) = some r' ∧ r'.result = r.result)
    {start : Db} (hF : q.Functional start) (hU : q.KeyUnique start) {M₀ : Nat}
    (hlease : ∀ j ∈ q.jobs start, 0 ≤ j.lease.toInt ∧ j.lease.toInt ≤ M₀)
    {ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx app.ids)}
    (env : EnvModel (twoSig Q A W R₁ R₂))
    {events : List (Event (twoSig Q A W R₁ R₂))}
    (hfit : M₀ + Queue.totalBumps port events < 2 ^ 63)
    {c : SysState (System.join (system (Q := Q) (A := A) (W := W) cfg₁)
                               (system (Q := Q) (A := A) (W := W) cfg₂))}
    (hrun : (SysState.init (System.join (system (Q := Q) (A := A) (W := W) cfg₁)
                                        (system (Q := Q) (A := A) (W := W) cfg₂)) env).run env events = some c)
    {s : Db.State (Q ⊕ Req) (A ⊕ Ans W)}
    (hdb : (Db.outside dbcfg (beside app (q.handler jobsCfg)) start port ctxs).after events = some s)
    {run₁ run₂ : Jobs.Run} {lease : Int64} {dl₁ dl₂ : Nat} {w₁ w₂ : W}
    (h₁ : Event.output (Sum.inl (Out.run run₁ lease dl₁ w₁)) ∈ events)
    (h₂ : Event.output (Sum.inr (Out.run run₂ lease dl₂ w₂)) ∈ events) :
    run₁.job ≠ run₂.job := by
  intro heq
  have hnodup := Queue.claims_nodup happ jobsCfg dbcfg port hF hU hlease hfit hdb
  obtain ⟨hL, hR⟩ := two_workers_attempts_of_claimed cfg₁ cfg₂ env hrun
  obtain ⟨r₁, j₁, hin₁, hres₁, hid₁, hle₁⟩ := hL run₁ lease dl₁ w₁ h₁
  obtain ⟨r₂, j₂, hin₂, hres₂, hid₂, hle₂⟩ := hR run₂ lease dl₂ w₂ h₂
  obtain ⟨⟨id₁', res₁'⟩, hpr₁, hrr₁⟩ := hrepL r₁
  obtain ⟨⟨id₂', res₂'⟩, hpr₂, hrr₂⟩ := hrepR r₂
  simp only at hrr₁ hrr₂
  let f : Event (twoSig Q A W R₁ R₂) → Option (Int64 × Int64) := fun
    | .input x => match port.replied x with
      | some ⟨_, .committed (.inr (.claimed (some j)))⟩ => some (j.id, j.lease)
      | _ => none
    | _ => none
  have hf₁ : f (Event.input (Sum.inl (In.store r₁))) = some (run₁.job, lease) := by
    simp [f, hpr₁, hrr₁, hres₁, hid₁, hle₁]
  have hf₂ : f (Event.input (Sum.inr (In.store r₂))) = some (run₁.job, lease) := by
    simp [f, hpr₂, hrr₂, hres₂, hid₂, hle₂, heq]
  have hne : (Event.input (Sum.inl (In.store r₁)) : Event (twoSig Q A W R₁ R₂)) ≠
      Event.input (Sum.inr (In.store r₂)) := by simp
  have hnodup' : (events.filterMap f).Nodup := by
    have hfeq : events.filterMap f = Queue.claimedReplies port events := by
      unfold Queue.claimedReplies
      congr 1
      funext ev
      cases ev with
      | input x =>
        cases h : port.replied x with
        | none => simp [f, h]
        | some r =>
          rcases r with ⟨rid, rres⟩
          cases rres with
          | failed _ | unknown => simp [f, h]
          | committed a =>
            rcases a with _ | ans
            · simp [f, h]
            · cases ans with
              | due _ | finished _ => simp [f, h]
              | claimed opt => cases opt <;> simp [f, h]
      | _ => rfl
    rwa [hfeq]
  exact not_nodup_filterMap_of_distinct (f := f) hne hf₁ hf₂ hin₁ hin₂ hnodup'

end TwoWorkers

end Lanes.Db.Worker
