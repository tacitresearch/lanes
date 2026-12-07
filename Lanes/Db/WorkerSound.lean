/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.JobsSound
public import Lanes.Db.WorkerModel

/-!
Soundness theorems for `Lanes.Db.Worker` over `Lanes.Model.Process`, `Process.par`, and `Outside`:

- `within`: places held never exceed `batch_max` across any inputs and crashes.
- `claimed_runs` / `stored_runs`: every committed claim held starts an attempt, and every attempt
  emitted came from a committed claim.
- `step_calls_numbered` / `recover_keeps_call` / `callNumber_inj`: monotonic salt-prefixed call
  numbering preserved across crashes.
- `committed_only`: no attempt is ever emitted for a job that did not commit.
- `once_each` / `slots_held` / `once_per_job`: at-most-once execution behind `Idempotent.server`.
- `two_workers_mutex`: two workers composed via `Process.par` sharing a jobs table never attempt
  the same `(job.id, lease)`.
-/

@[expose] public section

namespace Lanes.Db.Worker

open Jobs Lanes.Model

variable {W R : Type}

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
at most one effect the service may have had is under the key of each run of a job, in every trace
the model allows. -/
theorem once_each {S' Q A D S E M : Type} [Tables S'] [DecidableEq S'] [DecidableEq Q] [DecidableEq A] [DecidableEq W]
    [DecidableEq M]
    (clients : Outside (AppIn Q A W R) (AppOut Q W) D) (dbcfg : DbM.Store.Config)
    (exec : Q ⊕ Req → TxnM S' (A ⊕ Ans W)) (start : S') (inner : Rpc.Server S W M E)
    (refusal : M → Bool) (read : R → Rpc.Reply M) {event : Q → Option E}
    {ctxs : Db.Call (Q ⊕ Req) → List DbM.Store.CallCtx}
    {tr : List (AppOut Q W ⊕ AppIn Q A W R)}
    {d : (D × DbM.Store.State S' String (Q ⊕ Req) (A ⊕ Ans W)) × Rpc.State (Idempotent.State Jobs.Run W M S)}
    (hd : (world clients dbcfg exec start ((Idempotent.server inner refusal).read read) event ctxs).after
      tr = some d)
    (run : Jobs.Run) : (d.2.server.slots.filter fun slot => slot.key == some run).length ≤ 1 :=
  filter_key_le _ (Idempotent.keys_nodup ((runPort event).read read) inner refusal
    (Rpc.outside_read .. ▸ (Outside.after_both _ _ _ hd).2)) run

/-! ## Step properties and `Within` -/

section StepProps

variable (cfg : Config R)

/-- An output that is a call to the store. -/
def IsCall (out : Out W) : Prop := ∃ c, out = .store c

theorem claimNext_outputs (s : State) : ∀ out ∈ (claimNext (W := W) cfg s).2, IsCall out := by
  intro out hout
  unfold claimNext at hout
  split at hout
  · split at hout
    · cases hout
    · simp only [List.mem_singleton] at hout
      exact ⟨_, hout⟩
  · cases hout

theorem enlisted_outputs (s : State) (r : Db.Reply (Ans W)) :
    ∀ out ∈ (enlisted cfg s r).2, IsCall out := by
  intro out hout
  unfold enlisted at hout
  split at hout
  · exact claimNext_outputs cfg _ out hout
  · cases hout

theorem flush_outputs (s : State) : ∀ out ∈ (flush (W := W) cfg s).2, IsCall out := by
  intro out hout
  unfold flush at hout
  split at hout
  · cases hout
  · simp only [List.mem_singleton] at hout
    exact ⟨_, hout⟩

theorem flushReady_outputs (s : State) : ∀ out ∈ (flushReady (W := W) cfg s).2, IsCall out := by
  intro out hout
  unfold flushReady at hout
  split at hout
  · exact flush_outputs cfg s out hout
  · cases hout

theorem finished_outputs (s : State) (r : Db.Reply (Ans W)) :
    ∀ out ∈ (finished cfg s r).2, IsCall out := by
  intro out hout
  unfold finished at hout
  split at hout
  · split at hout
    · cases hout
    · exact flushReady_outputs cfg _ out hout
  · exact flushReady_outputs cfg s out hout

theorem list_outputs (s : State) : ∀ out ∈ (list (W := W) cfg s).2, IsCall out := by
  intro out hout
  unfold list at hout
  split at hout
  · cases hout
  · simp only [List.mem_singleton] at hout
    exact ⟨_, hout⟩

/-- An attempt the worker starts on a result is of the job of a committed claim. -/
theorem started_runs (s : State) (since_ms : Int64) (res : Db.Result (Ans W)) :
    ∀ out ∈ (started cfg s since_ms res).2,
      ∃ j, res = .committed (.claimed (some j)) ∧ out = attempt cfg j := by
  intro out hout
  unfold started at hout
  split at hout
  · next j =>
    simp only [List.mem_singleton] at hout
    exact ⟨j, rfl, hout⟩
  · cases hout

theorem claimed_outputs (s : State) (r : Db.Reply (Ans W)) : ∀ out ∈ (claimed cfg s r).2,
    (∃ j, r.result = .committed (.claimed (some j)) ∧ out = attempt cfg j) ∨ IsCall out := by
  intro out hout
  unfold claimed at hout
  split at hout
  · rcases List.mem_append.mp hout with hout | hout
    · exact .inl (started_runs cfg _ _ r.result out hout)
    · exact .inr (claimNext_outputs cfg _ out hout)
  · cases hout

theorem stored_outputs (s : State) (r : Db.Reply (Ans W)) : ∀ out ∈ (stored cfg s r).2,
    (∃ j, r.result = .committed (.claimed (some j)) ∧ out = attempt cfg j) ∨ IsCall out := by
  intro out hout
  simp only [stored, List.mem_append] at hout
  rcases hout with (hout | hout) | hout
  · exact claimed_outputs cfg s r out hout
  · exact .inr (enlisted_outputs cfg _ r out hout)
  · exact .inr (finished_outputs cfg _ r out hout)

/-- **A committed claim is attempted.** The answer to a claim the worker holds, committed with
a job, starts the attempt at that job in the step that reads it. -/
theorem claimed_runs (s : State) (r : Db.Reply (Ans W)) {j : Job W} {c : Nat × Int64}
    (hheld : c ∈ s.claims) (hcall : c.1 = r.id)
    (hres : r.result = .committed (.claimed (some j))) :
    attempt cfg j ∈ (step cfg s (.store r)).2 := by
  obtain ⟨c', hfind⟩ : ∃ c', s.claims.find? (·.1 == r.id) = some c' := by
    cases h : s.claims.find? (·.1 == r.id) with
    | some c' => exact ⟨c', rfl⟩
    | none => exact absurd (by simpa using hcall) (List.find?_eq_none.mp h c hheld)
  simp [step, stored, claimed, hfind, started, hres]

/-- Every output of a non-store step is a call to the store. -/
theorem step_calls (s : State) (msg : In W R) (hmsg : ∀ r, msg ≠ .store r) :
    ∀ out ∈ (step cfg s msg).2, IsCall out := by
  intro out hout
  cases msg with
  | tick now salt =>
    simp only [step, tick, List.mem_append] at hout
    rcases hout with hout | hout
    · exact flush_outputs cfg _ out hout
    · exact list_outputs cfg _ out hout
  | store r => exact absurd rfl (hmsg r)
  | ran id lease reply =>
    simp only [step, ran] at hout
    split at hout <;> exact flushReady_outputs cfg _ out hout

/-- Every attempt the worker emits on a message is of the job of a committed claim it reads. -/
theorem stored_runs (s : State) (msg : In W R) {run : Jobs.Run} {lease : Int64} {w : W} {dl : Nat}
    (h : Out.run run lease dl w ∈ (step cfg s msg).2) :
    ∃ r j, msg = .store r ∧ r.result = .committed (.claimed (some j)) ∧
      j.run = run ∧ j.lease = lease ∧ j.work = w := by
  cases msg with
  | store r =>
    rcases stored_outputs cfg s r _ h with ⟨j, hres, hout⟩ | ⟨c, hout⟩
    · simp only [attempt, Out.run.injEq] at hout
      obtain ⟨rfl, rfl, -, rfl⟩ := hout
      exact ⟨r, j, rfl, hres, rfl, rfl, rfl⟩
    · cases hout
  | tick now salt =>
    obtain ⟨c, hc⟩ := step_calls cfg s (.tick now salt) (fun _ h => by cases h) _ h
    cases hc
  | ran id lease' reply =>
    obtain ⟨c, hc⟩ := step_calls cfg s (.ran id lease' reply) (fun _ h => by cases h) _ h
    cases hc

/-! ### Places within `batch_max` -/

theorem flush_held (s : State) : held (flush (W := W) cfg s).1 ≤ held s := by
  unfold flush
  split
  · exact Nat.le_refl _
  · simp only [held, call, List.length_take, List.length_drop]
    omega

theorem flushReady_held (s : State) : held (flushReady (W := W) cfg s).1 ≤ held s := by
  unfold flushReady
  split
  · exact flush_held cfg s
  · exact Nat.le_refl _

theorem unsent_held (s : State) : held (unsent s) = held s := by
  simp only [unsent, held, List.length_append, List.length_nil]
  omega

theorem finished_held (s : State) (r : Db.Reply (Ans W)) :
    held (finished cfg s r).1 ≤ held s := by
  unfold finished
  split
  · split
    · exact Nat.le_of_eq (unsent_held s)
    · refine Nat.le_trans (flushReady_held cfg _) ?_
      simp only [held, List.length_nil]
      omega
  · exact flushReady_held cfg s

theorem list_held (s : State) : held (list (W := W) cfg s).1 = held s := by
  unfold list
  split <;> rfl

theorem claimNext_within (s : State) (h : Within cfg s) :
    Within cfg (claimNext (W := W) cfg s).1 := by
  unfold claimNext
  split
  · split
    · exact h
    · next hfree =>
      simp only [Within, held, free, call, List.length_append, List.length_singleton] at h hfree ⊢
      omega
  · exact h

theorem enlisted_within (s : State) (r : Db.Reply (Ans W)) (h : Within cfg s) :
    Within cfg (enlisted cfg s r).1 := by
  unfold enlisted
  split
  · refine claimNext_within cfg _ ?_
    split <;> exact h
  · exact h

theorem claimed_within (s : State) (r : Db.Reply (Ans W)) (h : Within cfg s) :
    Within cfg (claimed cfg s r).1 := by
  unfold claimed
  split
  · next c hfind =>
    have hc := List.mem_of_find?_eq_some hfind
    have hlen := List.length_erase_of_mem hc
    have hpos := List.length_pos_of_mem hc
    refine claimNext_within cfg _ ?_
    unfold started
    split <;>
      simp only [Within, held, List.length_append, List.length_singleton, hlen] at h ⊢ <;> omega
  · exact h

theorem stored_within (s : State) (r : Db.Reply (Ans W)) (h : Within cfg s) :
    Within cfg (stored cfg s r).1 :=
  Nat.le_trans (finished_held cfg _ r) (enlisted_within cfg _ r (claimed_within cfg s r h))

theorem ran_within (s : State) (id lease : Int64) (reply : Rpc.Reply R) (h : Within cfg s) :
    Within cfg (ran (W := W) cfg s id lease reply).1 := by
  have hfilter := List.length_filter_le (fun a : Attempt => !(a.id = id ∧ a.lease = lease)) s.running
  simp only [ran]
  split
  · refine Nat.le_trans (flushReady_held cfg _) ?_
    simp only [Within, held] at h ⊢
    omega
  · next hfree =>
    refine Nat.le_trans (flushReady_held cfg _) ?_
    simp only [Within, held, free, List.length_append, List.length_singleton] at h hfree ⊢
    omega

theorem tick_within (s : State) (now_ms : Int64) (salt : Nat) (h : Within cfg s) :
    Within cfg (tick (W := W) cfg s now_ms salt).1 := by
  have hr := List.length_filter_le (fun a : Attempt => leased cfg now_ms a.since_ms) s.running
  have hc := List.length_filter_le (fun c : Nat × Int64 => leased cfg now_ms c.2) s.claims
  have hexp : held { expire cfg s now_ms with now_ms, salt } ≤ cfg.jobs.batch_max := by
    simp only [Within, held, expire] at h ⊢
    omega
  simp only [tick, Within]
  rw [list_held]
  refine Nat.le_trans (flush_held cfg _) ?_
  split
  · exact hexp
  · rw [unsent_held]; exact hexp

/-- **The worker's places are within `batch_max`**, in every state `Worker.process` reaches. -/
theorem within : (process (W := W) cfg).Invariant (Within cfg) :=
  Process.invariant_of_inductive (Nat.zero_le _)
    (fun s m h => by
      cases m with
      | tick now_ms salt => exact tick_within cfg s now_ms salt h
      | store r => exact stored_within cfg s r h
      | ran id lease reply => exact ran_within cfg s id lease reply h)
    (fun _ _ => Nat.zero_le _)

/-! ### Call numbering -/

/-- **A call is named by its process and its count.** Below `2 ^ 64` calls, two calls of one
number are the same call of processes that drew the same salt. -/
theorem callNumber_inj {a b n m : Nat} (hn : n < 2 ^ 64) (hm : m < 2 ^ 64)
    (h : callNumber a n = callNumber b m) : a = b ∧ n = m := by
  simp only [callNumber] at h
  omega

/-- Every store call emitted by a step is numbered by `callNumber (s'.salt.getD 0) k` with
`s.nextCall ≤ k < s'.nextCall`, and distinct calls in one step carry distinct numbers. -/
def Numbered (s s' : State) (outs : List (Out W)) : Prop :=
  s.nextCall ≤ s'.nextCall ∧
  (∀ c, Out.store c ∈ outs →
    ∃ k, s.nextCall ≤ k ∧ k < s'.nextCall ∧ c.id = callNumber (s'.salt.getD 0) k) ∧
  (outs.filterMap fun | .store c => some c.id | .run .. => none).Nodup

private theorem Numbered.nil {s s' : State} (h : s.nextCall ≤ s'.nextCall) :
    Numbered (W := W) s s' [] :=
  ⟨h, by simp, by simp⟩

private theorem Numbered.of_eq_nextCall {s₁ s₂ s' : State} {outs : List (Out W)}
    (h : s₁.nextCall = s₂.nextCall) (hn : Numbered s₂ s' outs) :
    Numbered s₁ s' outs :=
  ⟨h ▸ hn.1, fun c hc => by obtain ⟨k, hlo, hhi, hid⟩ := hn.2.1 c hc; exact ⟨k, h ▸ hlo, hhi, hid⟩, hn.2.2⟩

private theorem Numbered.trans {s₀ s₁ s₂ : State} {o₁ o₂ : List (Out W)}
    (h₁ : Numbered s₀ s₁ o₁) (h₂ : Numbered s₁ s₂ o₂) (hsalt : s₁.salt = s₂.salt) :
    Numbered s₀ s₂ (o₁ ++ o₂) := by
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
    obtain ⟨out₁, hout₁, hmap₁⟩ := List.mem_filterMap.mp hmem₁
    obtain ⟨out₂, hout₂, hmap₂⟩ := List.mem_filterMap.mp hmem₂
    cases out₁ with
    | store c₁ =>
      cases out₂ with
      | store c₂ =>
        simp only [Option.some.injEq] at hmap₁ hmap₂
        obtain ⟨k₁, _, hk₁, hid₁⟩ := h₁.2.1 c₁ hout₁
        obtain ⟨k₂, hk₂, _, hid₂⟩ := h₂.2.1 c₂ hout₂
        have hck : callNumber (s₁.salt.getD 0) k₁ = callNumber (s₁.salt.getD 0) k₂ := by
          rw [← hid₁, hmap₁, ← hmap₂, hid₂, hsalt]
        simp only [callNumber] at hck
        omega
      | run _ _ _ _ => cases hmap₂
    | run _ _ _ _ => cases hmap₁

private theorem flush_numbered (s : State) :
    Numbered (W := W) s (flush (W := W) cfg s).1 (flush (W := W) cfg s).2
      ∧ (flush (W := W) cfg s).1.salt = s.salt := by
  unfold flush
  split
  · exact ⟨Numbered.nil (Nat.le_refl _), rfl⟩
  · refine ⟨⟨Nat.le_succ _, ?_, by simp [call]⟩, rfl⟩
    intro c hc
    simp only [call, List.mem_singleton, Out.store.injEq] at hc
    subst hc
    exact ⟨s.nextCall, Nat.le_refl _, Nat.lt_succ_self _, rfl⟩

private theorem flushReady_numbered (s : State) :
    Numbered (W := W) s (flushReady (W := W) cfg s).1 (flushReady (W := W) cfg s).2
      ∧ (flushReady (W := W) cfg s).1.salt = s.salt := by
  unfold flushReady
  split
  · exact flush_numbered cfg s
  · exact ⟨Numbered.nil (Nat.le_refl _), rfl⟩

private theorem list_numbered (s : State) :
    Numbered (W := W) s (list (W := W) cfg s).1 (list (W := W) cfg s).2
      ∧ (list (W := W) cfg s).1.salt = s.salt := by
  unfold list
  split
  · exact ⟨Numbered.nil (Nat.le_refl _), rfl⟩
  · refine ⟨⟨Nat.le_succ _, ?_, by simp [call]⟩, rfl⟩
    intro c hc
    simp only [call, List.mem_singleton, Out.store.injEq] at hc
    subst hc
    exact ⟨s.nextCall, Nat.le_refl _, Nat.lt_succ_self _, rfl⟩

private theorem claimNext_numbered (s : State) :
    Numbered (W := W) s (claimNext (W := W) cfg s).1 (claimNext (W := W) cfg s).2
      ∧ (claimNext (W := W) cfg s).1.salt = s.salt := by
  unfold claimNext
  split
  · split
    · exact ⟨Numbered.nil (Nat.le_refl _), rfl⟩
    · refine ⟨⟨Nat.le_succ _, ?_, by simp [call]⟩, rfl⟩
      intro c hc
      simp only [call, List.mem_singleton, Out.store.injEq] at hc
      subst hc
      exact ⟨s.nextCall, Nat.le_refl _, Nat.lt_succ_self _, rfl⟩
  · exact ⟨Numbered.nil (Nat.le_refl _), rfl⟩

private theorem started_numbered (s : State) (since_ms : Int64) (r : Db.Result (Ans W)) :
    Numbered s (started cfg s since_ms r).1 (started cfg s since_ms r).2
      ∧ (started cfg s since_ms r).1.salt = s.salt := by
  unfold started
  split
  · refine ⟨⟨Nat.le_refl _, ?_, by simp [attempt]⟩, rfl⟩
    intro c hc
    simp [attempt] at hc
  · exact ⟨Numbered.nil (Nat.le_refl _), rfl⟩

private theorem claimed_numbered (s : State) (r : Db.Reply (Ans W)) :
    Numbered s (claimed cfg s r).1 (claimed cfg s r).2
      ∧ (claimed cfg s r).1.salt = s.salt := by
  unfold claimed
  split
  · rename_i c _
    have h₁ := started_numbered cfg { s with claims := s.claims.erase c } c.2 r.result
    have h₂ := claimNext_numbered (W := W) cfg
      (started cfg { s with claims := s.claims.erase c } c.2 r.result).1
    exact ⟨h₁.1.trans h₂.1 h₂.2.symm, h₂.2.trans h₁.2⟩
  · exact ⟨Numbered.nil (Nat.le_refl _), rfl⟩

private theorem enlisted_numbered (s : State) (r : Db.Reply (Ans W)) :
    Numbered s (enlisted cfg s r).1 (enlisted cfg s r).2
      ∧ (enlisted cfg s r).1.salt = s.salt := by
  unfold enlisted
  split
  · cases r.result with
    | committed a =>
      cases a with
      | due ids => exact claimNext_numbered (W := W) cfg { s with listing := none, listed := chosen cfg s ids, turn := s.turn + 1 }
      | claimed _ | finished _ => exact claimNext_numbered (W := W) cfg { s with listing := none }
    | failed _ | unknown => exact claimNext_numbered (W := W) cfg { s with listing := none }
  · exact ⟨Numbered.nil (Nat.le_refl _), rfl⟩

private theorem finished_numbered (s : State) (r : Db.Reply (Ans W)) :
    Numbered s (finished cfg s r).1 (finished cfg s r).2
      ∧ (finished cfg s r).1.salt = s.salt := by
  unfold finished
  split
  · split
    · exact ⟨Numbered.nil (Nat.le_refl _), rfl⟩
    · exact flushReady_numbered (W := W) cfg { s with finish := none, sent := [] }
  · exact flushReady_numbered (W := W) cfg s

/-- **Every store call a step emits is numbered by `callNumber` and its process's salt**, advancing
`nextCall` without reuse; an attempt answer arriving before the first tick emits no store call. -/
theorem step_calls_numbered (s : State) (x : In W R) :
    Numbered s (step cfg s x).1 (step cfg s x).2 ∧
    (s.salt = none → ∀ id lease reply, x = .ran id lease reply →
      ∀ c, Out.store c ∉ (step cfg s x).2) := by
  cases x with
  | tick now_ms salt =>
    refine ⟨?_, by intro _ _ _ _ h; cases h⟩
    simp only [step, tick]
    let s0 : State := { expire cfg s now_ms with now_ms, salt := some salt }
    let s0' : State := if waiting cfg s0.finish now_ms then s0 else unsent s0
    have hs0' : s.nextCall = s0'.nextCall := by
      by_cases h : waiting cfg s.finish now_ms <;> simp [s0', s0, expire, unsent, h]
    have h₁ := flush_numbered (W := W) cfg s0'
    have h₂ := list_numbered (W := W) cfg (flush (W := W) cfg s0').1
    exact Numbered.of_eq_nextCall hs0' (h₁.1.trans h₂.1 h₂.2.symm)
  | store r =>
    refine ⟨?_, by intro _ _ _ _ h; cases h⟩
    simp only [step, stored]
    have h₁ := claimed_numbered cfg s r
    have h₂ := enlisted_numbered cfg (claimed cfg s r).1 r
    have h₃ := finished_numbered cfg (enlisted cfg (claimed cfg s r).1 r).1 r
    exact (h₁.1.trans h₂.1 h₂.2.symm).trans h₃.1 h₃.2.symm
  | ran id lease reply =>
    simp only [step, ran]
    constructor
    · split
      · exact Numbered.of_eq_nextCall (s₂ := { s with running := s.running.filter (fun a => !(a.id == id && a.lease == lease)) }) rfl (flushReady_numbered (W := W) cfg _).1
      · exact Numbered.of_eq_nextCall (s₂ := { s with
          running := s.running.filter (fun a => !(a.id == id && a.lease == lease))
          answers := s.answers ++ [{ id, lease, verdict := match reply with | .answer r => cfg.classify r | .unknown => .retry "no answer by the deadline" }] }) rfl (flushReady_numbered (W := W) cfg _).1
    · intro hnone _ _ _ _ c hc
      split at hc <;>
        simp only [flushReady, flush, hnone, Option.isNone_none, Bool.true_or, ↓reduceIte, ite_self] at hc <;>
        cases hc

/-- **A crash keeps `nextCall` and `salt`.** -/
theorem recover_keeps_call (s : State) :
    ((process (W := W) cfg).recover s).1.nextCall = s.nextCall ∧
    ((process (W := W) cfg).recover s).1.salt = s.salt :=
  ⟨rfl, rfl⟩

/-- **A call that failed before commit is made again.** -/
theorem again_failed (why : String) :
    again ((Db.Outcome.failed why : Db.Outcome String (Ans W)).toResult) = true := rfl

/-- **A call whose commit is unknown is made again.** -/
theorem again_unknown (why : String) :
    again ((Db.Outcome.unknown why : Db.Outcome String (Ans W)).toResult) = true := rfl

end StepProps

/-! ## Only what committed -/

section CommittedOnly

variable {S' Q A : Type} [Tables S'] [DecidableEq S'] [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R]
variable (cfg : Config R) (q : Queue W) (ref : TableRef S' Int64 JobRow) (app : Q → TxnM S' A)
variable (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms)
variable (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) = ref.codec.of.toRow { r with due_ms := d })
variable (hdueValid : 3 < ref.table.columns.length)
variable (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status)
variable (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) = ref.codec.of.toRow { r with status := s })
variable (hstValid : 4 < ref.table.columns.length)

/-- The store's `DbM` handler: the application's transactions beside the worker's. -/
abbrev handler : Q ⊕ Req → TxnM S' (A ⊕ Ans W) :=
  besideM app (q.handlerM ref cfg.jobs hdueGet hdueSet hdueValid hstGet hstSet hstValid)

/-- The table holds the job of this run with this work, and every stored row matches its key. -/
def Holding (run : Jobs.Run) (w : W) (db : S') : Prop := Queue.IdWell ref db ∧ q.HasM ref db run w

/-- Of a world: every stored row matches its key, and each committed claim in `done` answers a job the table holds. -/
def Claims (wd : DbM.Store.World S' String (Q ⊕ Req) (A ⊕ Ans W)) : Prop :=
  Queue.IdWell ref wd.db ∧ ∀ p ∈ wd.done, ∀ j, p.2 = .ok (.inr (.claimed (some j))) → q.HasM ref wd.db j.run j.work

variable {cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid}
variable {ctxs : Db.Call (Q ⊕ Req) → List DbM.Store.CallCtx}

private theorem dbm_run_bind {eff : Effect} {S E A' B : Type} [Tables S] :
    (t : DbM eff S E A') → (k : A' → DbM eff S E B) → (m : Moment) → (ids : Nat → Int64) →
    (i : Nat) → (db : S) →
    (t.bind k).run m ids i db =
      match t.run m ids i db with
      | .error e => .error e
      | .ok (a, db', i') => (k a).run m ids i' db'
  | .pure _, _, _, _, _, _ => rfl
  | .abort _, _, _, _, _, _ => rfl
  | .moment f, k, m, ids, i, db => dbm_run_bind (f m) k m ids i db
  | .freshIdK _ f, k, m, ids, i, db => dbm_run_bind (f (ids i)) k m ids (i + 1) db
  | .read op f, k, m, ids, i, db => dbm_run_bind (f (op.eval db)) k m ids i db
  | .write _ op f, k, m, ids, i, db => dbm_run_bind (f (op.eval db).1) k m ids i (op.eval db).2
  | .bothK _ l r f, k, m, ids, i, db => by
    simp only [DbM.bind, DbM.run]
    cases hl : l.run m ids i db with
    | error e => rfl
    | ok resl =>
      rcases resl with ⟨a, db₁, i₁⟩
      simp only []
      cases hr' : r.run m ids i₁ db₁ with
      | error e => simp only []
      | ok resr =>
        rcases resr with ⟨b, db₂, i₂⟩
        exact dbm_run_bind (f (a, b)) k m ids i₂ db₂

private theorem dbm_run_map {eff : Effect} {S E A' B : Type} [Tables S]
    (g : A' → B) (t : DbM eff S E A') (m : Moment) (ids : Nat → Int64) (i : Nat) (db : S) :
    (g <$> t).run m ids i db =
      (t.run m ids i db).map fun (a, db', i') => (g a, db', i') := by
  change (t.bind fun a => .pure (g a)).run m ids i db = _
  rw [dbm_run_bind]
  cases t.run m ids i db <;> rfl

/-- A database invariant preserved by every committing transaction of `exec`. -/
def RunPreserves {S E Q' A' : Type} [Tables S] (exec : Q' → TxnME S E A') (I : S → Prop) : Prop :=
  ∀ q m ids i db a db' i', I db → (exec q).run m ids i db = .ok (a, db', i') → I db'

private theorem runPreserves_worldInv {S E Q' A' : Type} [Tables S]
    [DecidableEq S] [DecidableEq E] [DecidableEq Q'] [DecidableEq A']
    {exec : Q' → TxnME S E A'} {ctxs : Db.Call Q' → List DbM.Store.CallCtx} {I : S → Prop}
    (hpres : RunPreserves exec I) :
    DbM.Store.WorldInv exec ctxs (fun w => I w.db) where
  effects w hw w' hmem := by
    unfold DbM.Store.World.effects at hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · simp only [List.mem_flatMap, List.mem_map] at h1
      obtain ⟨c, _, ctx, _, rfl⟩ := h1
      cases hrun : DbM.Store.World.runAt (exec c.request) ctx w.db with
      | error _ => exact hw
      | ok res =>
        rcases res with ⟨a, db', n'⟩
        have hmemo := DbM.runMemo_eq_run (exec c.request) ctx.moment { next := ctx.baseId } 0 w.db (Nat.zero_le _)
        unfold DbM.Store.World.runAt at hrun
        rw [hrun] at hmemo
        exact hpres c.request ctx.moment _ 0 w.db a db' n' hw hmemo.1.symm
    · simp only [List.mem_flatMap, List.mem_filterMap] at h2
      obtain ⟨c, _, ctx, _, hstep⟩ := h2
      cases hrun : DbM.Store.World.runAt (exec c.request) ctx w.db with
      | error _ => simp [hrun] at hstep
      | ok res =>
        rcases res with ⟨a, db', n'⟩
        simp only [hrun, Option.some.injEq] at hstep; subst hstep
        have hmemo := DbM.runMemo_eq_run (exec c.request) ctx.moment { next := ctx.baseId } 0 w.db (Nat.zero_le _)
        unfold DbM.Store.World.runAt at hrun
        rw [hrun] at hmemo
        exact hpres c.request ctx.moment _ 0 w.db a db' n' hw hmemo.1.symm
  answer _ _ hw _ hm := DbM.Store.world_answer_db hm ▸ hw
  send dbcfg w c hw := (DbM.Store.world_send_done dbcfg w c).1 ▸ hw

omit [DecidableEq S'] [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R] in
private theorem besideM_keeps [q.payload.Lawful] (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    (happ : ∀ x, q.KeepsM ref (app x)) (x : Q ⊕ Req) :
    q.KeepsM ref (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid x) := by
  intro m ids i db a db' i' hwell hrun
  cases x with
  | inl qx =>
    simp only [handler, besideM, dbm_run_map] at hrun
    cases h : (app qx).run m ids i db with
    | error _ => rw [h] at hrun; simp [Except.map] at hrun
    | ok res =>
      rcases res with ⟨ax, db₁, i₁⟩
      rw [h] at hrun
      simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨-, rfl, -⟩ := hrun
      exact happ qx m ids i db ax db₁ i₁ hwell h
  | inr r =>
    simp only [handler, besideM, dbm_run_map] at hrun
    cases h : (q.handlerM ref cfg.jobs hdueGet hdueSet hdueValid hstGet hstSet hstValid r).run m ids i db with
    | error _ => rw [h] at hrun; simp [Except.map] at hrun
    | ok res =>
      rcases res with ⟨ans, db₁, i₁⟩
      rw [h] at hrun
      simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨-, rfl, -⟩ := hrun
      exact q.handlerM_keeps ref hkey cfg.jobs hdueGet hdueSet hdueValid hstGet hstSet hstValid r
        m ids i db ans db₁ i₁ hwell h

omit [DecidableEq S'] [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R] in
private theorem besideM_claimed_has [q.payload.Lawful] (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    (x : Q ⊕ Req) (m : Moment) (ids : Nat → Int64) (i : Nat) {db db' : S'} {j : Job W} {i' : Nat}
    (hwell : Queue.IdWell ref db)
    (hrun : (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid x).run m ids i db =
      .ok (.inr (.claimed (some j)), db', i')) :
    q.HasM ref db' j.run j.work := by
  cases x with
  | inl qx =>
    simp only [handler, besideM, dbm_run_map] at hrun
    cases h : (app qx).run m ids i db with
    | error _ => rw [h] at hrun; simp [Except.map] at hrun
    | ok res => rw [h] at hrun; simp [Except.map] at hrun
  | inr r =>
    simp only [handler, besideM, dbm_run_map] at hrun
    cases r with
    | due _ _ =>
      simp only [Queue.handlerM, Queue.handlerWithM, Queue.listDueM, dbm_run_map, DbM.bind_eq, dbm_run_bind,
        TableRef.scanWhere, TableRef.scanWhereOp, DbM.pure_eq, DbM.run, Except.map] at hrun
      cases hrun
    | claim id now =>
      simp only [Queue.handlerM, Queue.handlerWithM, dbm_run_map] at hrun
      cases hc : (q.claimM (E := String) ref cfg.jobs id now).run m ids i db with
      | error _ => rw [hc] at hrun; simp [Except.map] at hrun
      | ok res =>
        rcases res with ⟨opt, db₁, i₁⟩
        rw [hc] at hrun
        simp only [Except.map, Except.ok.injEq, Prod.mk.injEq, Sum.inr.injEq, Ans.claimed.injEq] at hrun
        obtain ⟨rfl, rfl, -⟩ := hrun
        exact q.claimM_has ref hkey cfg.jobs id now m ids i hwell hc
    | finish now os =>
      simp only [Queue.handlerM, Queue.handlerWithM, dbm_run_map] at hrun
      cases hf : (q.finishAllWithM (E := String) ref cfg.jobs (fun _ _ => pure ()) now os).run m ids i db with
      | error _ => rw [hf] at hrun; simp [Except.map] at hrun
      | ok res => rw [hf] at hrun; simp [Except.map] at hrun

omit [DecidableEq S'] [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R] in
theorem holding_preserves [q.payload.Lawful] (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    (happ : ∀ x, q.KeepsM ref (app x)) (id : Jobs.Run) (w : W) :
    RunPreserves (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid)
      (Holding q ref id w) := by
  intro x m ids i db a db' i' ⟨hwell, hh⟩ hrun
  obtain ⟨hwell', hk⟩ := besideM_keeps hkey happ x m ids i db a db' i' hwell hrun
  exact ⟨hwell', hk id w hh⟩

omit [DecidableEq R] in
theorem claims_inv [q.payload.Lawful] (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    (happ : ∀ x, q.KeepsM ref (app x)) :
    DbM.Store.WorldInv (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid)
      ctxs (Claims q ref) where
  effects wd hwd wd' hmem := by
    obtain ⟨hwell, hdone⟩ := hwd
    unfold DbM.Store.World.effects at hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · simp only [List.mem_flatMap, List.mem_map] at h1
      obtain ⟨c, _, ctx, _, rfl⟩ := h1
      cases hrun : DbM.Store.World.runAt
          (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid c.request) ctx wd.db with
      | error e =>
        refine ⟨hwell, fun p hp j hj => ?_⟩
        rcases List.mem_append.mp hp with hp | hp
        · exact hdone p hp j hj
        · simp only [List.mem_singleton] at hp; subst hp; cases hj
      | ok res =>
        rcases res with ⟨a, db', n'⟩
        have hmemo := DbM.runMemo_eq_run
          (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid c.request)
          ctx.moment { next := ctx.baseId } 0 wd.db (Nat.zero_le _)
        unfold DbM.Store.World.runAt at hrun
        rw [hrun] at hmemo
        obtain ⟨hwell', hk⟩ := besideM_keeps hkey happ c.request ctx.moment _ 0 wd.db a db' n' hwell hmemo.1.symm
        refine ⟨hwell', fun p hp j hj => ?_⟩
        rcases List.mem_append.mp hp with hp | hp
        · exact hk _ _ (hdone p hp j hj)
        · simp only [List.mem_singleton] at hp; subst hp
          simp only [Db.Outcome.ok.injEq] at hj; subst hj
          exact besideM_claimed_has hkey c.request ctx.moment _ 0 hwell hmemo.1.symm
    · simp only [List.mem_flatMap, List.mem_filterMap] at h2
      obtain ⟨c, _, ctx, _, hstep⟩ := h2
      cases hrun : DbM.Store.World.runAt
          (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid c.request) ctx wd.db with
      | error _ => simp [hrun] at hstep
      | ok res =>
        rcases res with ⟨a, db', n'⟩
        simp only [hrun, Option.some.injEq] at hstep; subst hstep
        have hmemo := DbM.runMemo_eq_run
          (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid c.request)
          ctx.moment { next := ctx.baseId } 0 wd.db (Nat.zero_le _)
        unfold DbM.Store.World.runAt at hrun
        rw [hrun] at hmemo
        obtain ⟨hwell', hk⟩ := besideM_keeps hkey happ c.request ctx.moment _ 0 wd.db a db' n' hwell hmemo.1.symm
        exact ⟨hwell', fun p hp j hj => hk _ _ (hdone p hp j hj)⟩
  answer wd r hwd wd' hmem := by
    obtain ⟨hwell, hdone⟩ := hwd
    have hdb := DbM.Store.world_answer_db hmem
    refine ⟨hdb ▸ hwell, fun p hp j hj => ?_⟩
    rw [hdb]
    exact hdone p (DbM.Store.world_answer_done hmem p hp) j hj
  send dbcfg wd c hwd := by
    obtain ⟨hdb, hdone⟩ := DbM.Store.world_send_done dbcfg wd c
    obtain ⟨hwell, hd⟩ := hwd
    exact ⟨hdb ▸ hwell, fun p hp j hj => hdb ▸ hd p (hdone ▸ hp) j hj⟩

omit [DecidableEq R] in
/-- A committed claim the store's model allows answers a job every world's table holds. -/
theorem holding_of_allow [q.payload.Lawful] (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    (happ : ∀ x, q.KeepsM ref (app x))
    {s s' : DbM.Store.State S' String (Q ⊕ Req) (A ⊕ Ans W)}
    {r : DbM.Store.Reply String (A ⊕ Ans W)} {j : Job W}
    (hw : DbM.Store.WorldHolds (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid)
      ctxs (Claims q ref) s)
    (hs : s.allow (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid) ctxs r = some s')
    (hr : r.outcome = .ok (.inr (.claimed (some j)))) :
    DbM.Store.Holds (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid)
      ctxs (Holding q ref j.run j.work) s' := by
  obtain ⟨rid, out⟩ := r
  simp only at hr
  subst hr
  unfold DbM.Store.State.allow at hs
  dsimp only at hs
  split at hs
  · cases hs
  · simp only [Option.some.injEq] at hs
    subst hs
    intro w hw' w' hw''
    have hw' := List.mem_eraseDups.mp hw'
    simp only [List.mem_flatMap] at hw'
    obtain ⟨v, hv, u, hu, hans⟩ := hw'
    obtain ⟨hdone, hdb⟩ := DbM.Store.world_answer_ok hans
    obtain ⟨hwell, hc⟩ := hw v hv u hu
    have : Holding q ref j.run j.work w.db := hdb ▸ ⟨hwell, hc _ hdone j rfl⟩
    exact DbM.Store.world_expand_inv (runPreserves_worldInv (holding_preserves hkey happ j.run j.work))
      _ w this w' hw''

variable {D S E : Type} {clients : Outside (AppIn Q A W R) (AppOut Q W) D} {dbcfg : DbM.Store.Config}
  {start : S'} {svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E} {event : Q → Option E}

/-- What holds of `withApp` beside `world`: every world's claims answer jobs the table holds,
every committed claim in the worker's inbox is of a job every world holds, and every attempt in
the outbox is of a job every world holds. -/
structure Inv (w : Process.World (State × Nat) (AppIn Q A W R) (AppOut Q W))
    (d : (D × DbM.Store.State S' String (Q ⊕ Req) (A ⊕ Ans W)) × Rpc.State S) : Prop where
  worlds : DbM.Store.WorldHolds (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid)
    ctxs (Claims q ref) d.1.2
  inbox : ∀ r j, Sum.inl (In.store r) ∈ w.inbox → r.result = .committed (.claimed (some j)) →
    DbM.Store.Holds (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid)
      ctxs (Holding q ref j.run j.work) d.1.2
  outbox : ∀ run lease dl work, Sum.inl (Out.run run lease dl work) ∈ w.outbox →
    DbM.Store.Holds (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid)
      ctxs (Holding q ref run work) d.1.2

omit [DecidableEq R] in
theorem holds_allow {I : S' → Prop}
    (hI : RunPreserves (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid) I)
    {d d' : (D × DbM.Store.State S' String (Q ⊕ Req) (A ⊕ Ans W)) × Rpc.State S} {x : AppIn Q A W R}
    (hallow : (world clients dbcfg (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid)
      start svc event ctxs).allow d x = some d')
    (hd : DbM.Store.Holds (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid)
      ctxs I d.1.2) :
    DbM.Store.Holds (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid)
      ctxs I d'.1.2 := by
  simp only [world, Outside.combine] at hallow
  split at hallow
  · obtain ⟨d₁, hd₁, rfl⟩ := Option.map_eq_some_iff.mp hallow
    split at hd₁
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hd₁
      exact hd
    · obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.mp hd₁
      simp only [DbM.Store.outside, Option.bind_eq_some_iff] at hs'
      obtain ⟨r, -, hs⟩ := hs'
      exact DbM.Store.worldInv_allow (runPreserves_worldInv hI) hd hs
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hallow
    exact hd

omit [DecidableEq R] in
theorem allow_cases {d d' : (D × DbM.Store.State S' String (Q ⊕ Req) (A ⊕ Ans W)) × Rpc.State S}
    {x : AppIn Q A W R}
    (hallow : (world clients dbcfg (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid)
      start svc event ctxs).allow d x = some d') :
    d'.1.2 = d.1.2 ∧ (∀ r, x ≠ .inl (.store r)) ∨
      ∃ r, storePort.replied x = some r ∧
        d.1.2.allow (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid) ctxs r = some d'.1.2 := by
  simp only [world, Outside.combine] at hallow
  split at hallow
  · obtain ⟨d₁, hd₁, rfl⟩ := Option.map_eq_some_iff.mp hallow
    split at hd₁
    · next hx =>
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hd₁
      refine .inl ⟨rfl, fun r hr => ?_⟩
      subst hr
      simp [isClient] at hx
    · obtain ⟨s', hs', rfl⟩ := Option.map_eq_some_iff.mp hd₁
      simp only [DbM.Store.outside, Option.bind_eq_some_iff] at hs'
      obtain ⟨r, hr, hs⟩ := hs'
      exact .inr ⟨r, hr, hs⟩
  · next hx =>
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hallow
    refine .inl ⟨rfl, fun r hr => ?_⟩
    subst hr
    simp [isStored] at hx

omit [DecidableEq R] in
theorem holds_observe {I : S' → Prop}
    (hI : RunPreserves (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid) I)
    (out : AppOut Q W)
    {d : (D × DbM.Store.State S' String (Q ⊕ Req) (A ⊕ Ans W)) × Rpc.State S}
    (hd : DbM.Store.Holds (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid)
      ctxs I d.1.2) :
    DbM.Store.Holds (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid) ctxs I
      ((world clients dbcfg (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid)
        start svc event ctxs).observe d out).1.2 := by
  simp only [world, Outside.combine, DbM.Store.outside]
  split
  · exact DbM.Store.worldInv_observe (runPreserves_worldInv hI) dbcfg _ hd
  · exact hd

omit [DecidableEq R] in
theorem worlds_observe [q.payload.Lawful] (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    (happ : ∀ x, q.KeepsM ref (app x)) (out : AppOut Q W)
    {d : (D × DbM.Store.State S' String (Q ⊕ Req) (A ⊕ Ans W)) × Rpc.State S}
    (hd : DbM.Store.WorldHolds (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid)
      ctxs (Claims q ref) d.1.2) :
    DbM.Store.WorldHolds (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid)
      ctxs (Claims q ref)
      ((world clients dbcfg (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid)
        start svc event ctxs).observe d out).1.2 := by
  simp only [world, Outside.combine, DbM.Store.outside]
  split
  · exact DbM.Store.worldInv_observe (claims_inv hkey happ) dbcfg _ hd
  · exact hd

/-- **No effect for a transaction that did not commit.** In every run of `Worker.withApp` beside
`Worker.world` under any fault config (crashes, restarts, reordering), every attempt emitted is of
a job, with that job's work, in every database the store may hold. -/
theorem committed_only [q.payload.Lawful] (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    (happ : ∀ x, q.KeepsM ref (app x)) (hstart : Queue.IdWell ref start)
    (fcfg : Process.FaultConfig) {evs : List (Process.Event (AppIn Q A W R) (AppOut Q W))}
    {w : Process.World (State × Nat) (AppIn Q A W R) (AppOut Q W)}
    {d : (D × DbM.Store.State S' String (Q ⊕ Req) (A ⊕ Ans W)) × Rpc.State S}
    (hrun : ((withApp cfg Q A).withOutside
      (world clients dbcfg (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid)
        start svc event ctxs) fcfg).MTr
      (Process.World.init (withApp cfg Q A),
        (world clients dbcfg (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid)
          start svc event ctxs).init) evs (w, d)) :
    ∀ run lease dl work, Process.Event.output (Sum.inl (Out.run run lease dl work)) ∈ evs →
      DbM.Store.Holds (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid)
        ctxs (Holding q ref run work) d.1.2 := by
  let h := handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid
  let o := world clients dbcfg h start svc event ctxs
  have hinit : Inv (cfg := cfg) (q := q) (ref := ref) (app := app)
      (hdueGet := hdueGet) (hdueSet := hdueSet) (hdueValid := hdueValid)
      (hstGet := hstGet) (hstSet := hstSet) (hstValid := hstValid) (ctxs := ctxs)
      (Process.World.init (withApp cfg Q A)) o.init := by
    refine ⟨?_, by simp [Process.World.init], by simp [Process.World.init]⟩
    intro wd hwd wd' hwd'
    simp only [o, world, Outside.combine, DbM.Store.outside, List.mem_singleton] at hwd
    subst hwd
    exact DbM.Store.world_expand_inv (claims_inv hkey happ) _ _ ⟨hstart, by simp⟩ wd' hwd'
  refine (o.run_induction
    (P := fun evs w d =>
      Inv (cfg := cfg) (q := q) (ref := ref) (app := app)
        (hdueGet := hdueGet) (hdueSet := hdueSet) (hdueValid := hdueValid)
        (hstGet := hstGet) (hstSet := hstSet) (hstValid := hstValid) (ctxs := ctxs) w d ∧
      ∀ run lease dl work, Process.Event.output (Sum.inl (Out.run run lease dl work)) ∈ evs →
        DbM.Store.Holds h ctxs (Holding q ref run work) d.1.2)
    ⟨hinit, by simp⟩ ?_ hrun).2
  intro evs w d ev w' d' _ ⟨hinv, hran⟩ hstep hsee
  cases ev with
  | input x =>
    simp only [Process.stepWorld] at hstep
    split at hstep
    · simp only [Option.some.injEq] at hstep; subst hstep
      have hold : ∀ {I : S' → Prop}, RunPreserves h I →
          DbM.Store.Holds h ctxs I d.1.2 → DbM.Store.Holds h ctxs I d'.1.2 :=
        fun hI hd => holds_allow hI hsee hd
      have hinv' : Inv (cfg := cfg) (q := q) (ref := ref) (app := app)
          (hdueGet := hdueGet) (hdueSet := hdueSet) (hdueValid := hdueValid)
          (hstGet := hstGet) (hstSet := hstSet) (hstValid := hstValid) (ctxs := ctxs)
          { w with inbox := w.inbox ++ [x] } d' := by
        rcases allow_cases hsee with ⟨hsame, hx⟩ | ⟨r, hr, hs⟩
        · refine ⟨hsame ▸ hinv.worlds, fun r' j hin hres => ?_,
            fun run lease dl work ho => hold (holding_preserves hkey happ run work) (hinv.outbox run lease dl work ho)⟩
          rcases List.mem_append.mp hin with hin | hin
          · exact hold (holding_preserves hkey happ _ _) (hinv.inbox r' j hin hres)
          · simp only [List.mem_singleton] at hin
            exact absurd hin.symm (hx r')
        · refine ⟨DbM.Store.worldInv_allow (claims_inv hkey happ) hinv.worlds hs, fun r' j hin hres => ?_,
            fun run lease dl work ho => hold (holding_preserves hkey happ run work) (hinv.outbox run lease dl work ho)⟩
          rcases List.mem_append.mp hin with hin | hin
          · exact hold (holding_preserves hkey happ _ _) (hinv.inbox r' j hin hres)
          · simp only [List.mem_singleton] at hin
            subst hin
            simp only [storePort, Option.some.injEq] at hr
            subst hr
            exact holding_of_allow hkey happ hinv.worlds hs (by simp [resultToOutcome, Db.Outcome.map, hres])
      refine ⟨hinv', fun run lease dl work ho => ?_⟩
      rcases List.mem_append.mp ho with ho | ho
      · exact hold (holding_preserves hkey happ run work) (hran run lease dl work ho)
      · simp at ho
    · simp at hstep
  | deliver x =>
    simp only [Outside.seeEvent, Option.some.injEq] at hsee; subst hsee
    simp only [Process.stepWorld] at hstep
    split at hstep
    · simp at hstep
    · obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp hstep
      have ⟨hmem_x, hsub_rest⟩ : x ∈ w.inbox ∧ ∀ z ∈ rest, z ∈ w.inbox := by
        split at hrest
        · split at hrest
          · next hmx =>
            simp only [Option.some.injEq] at hrest; subst hrest
            exact ⟨hmx, fun z hz => by
              generalize w.inbox = l at hz
              induction l with
              | nil => cases hz
              | cons a l ih =>
                simp only [List.erase_cons] at hz
                split at hz
                · exact List.mem_cons_of_mem _ hz
                · rcases List.mem_cons.mp hz with rfl | hz
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (ih hz)⟩
          · simp at hrest
        · cases hin : w.inbox with
          | nil => simp [hin] at hrest
          | cons y tl =>
            simp only [hin] at hrest
            split at hrest
            · next heq =>
              simp only [beq_iff_eq] at heq; subst heq
              simp only [Option.some.injEq] at hrest; subst hrest
              exact ⟨List.mem_cons_self, fun z hz => List.mem_cons_of_mem _ hz⟩
            · simp at hrest
      refine ⟨⟨hinv.worlds, fun r j hin hres => hinv.inbox r j (hsub_rest _ hin) hres,
        fun run lease dl work ho => ?_⟩, fun run lease dl work ho => ?_⟩
      · rcases List.mem_append.mp ho with ho | ho
        · exact hinv.outbox run lease dl work ho
        · cases x with
          | inl xm =>
            simp only [withApp, Process.par, process, List.mem_map] at ho
            obtain ⟨out, hout, heq⟩ := ho
            simp only [Sum.inl.injEq] at heq; subst heq
            obtain ⟨r, j, rfl, hres, rfl, -, rfl⟩ := stored_runs cfg w.state.1 xm hout
            exact hinv.inbox r j hmem_x hres
          | inr xm =>
            cases xm <;> simp [withApp, Process.par, appProcess] at ho
      · rcases List.mem_append.mp ho with ho | ho
        · exact hran run lease dl work ho
        · simp at ho
  | output out =>
    simp only [Outside.seeEvent, Option.some.injEq] at hsee; subst hsee
    simp only [Process.stepWorld] at hstep
    cases hout : w.outbox with
    | nil => simp [hout] at hstep
    | cons hd tl =>
      simp only [hout] at hstep
      split at hstep
      · next heq =>
        simp only [beq_iff_eq] at heq; subst heq
        simp only [Option.some.injEq] at hstep; subst hstep
        refine ⟨⟨worlds_observe hkey happ hd hinv.worlds,
          fun r j hin hres => holds_observe (holding_preserves hkey happ _ _) hd (hinv.inbox r j hin hres),
          fun run lease dl work ho => holds_observe (holding_preserves hkey happ _ _) hd
            (hinv.outbox run lease dl work (hout ▸ List.mem_cons_of_mem _ ho))⟩,
          fun run lease dl work ho => ?_⟩
        rcases List.mem_append.mp ho with ho | ho
        · exact holds_observe (holding_preserves hkey happ run work) hd (hran run lease dl work ho)
        · simp only [List.mem_singleton, Process.Event.output.injEq] at ho
          subst ho
          exact holds_observe (holding_preserves hkey happ run work) _
            (hinv.outbox run lease dl work (hout ▸ List.mem_cons_self))
      · simp at hstep
  | crash =>
    simp only [Outside.seeEvent, Option.some.injEq] at hsee; subst hsee
    simp only [Process.stepWorld] at hstep
    split at hstep
    · simp only [Option.some.injEq] at hstep; subst hstep
      refine ⟨⟨hinv.worlds, fun r j hin hres => ?_, fun run lease dl work ho => ?_⟩,
        fun run lease dl work ho => ?_⟩
      · cases hli : fcfg.loseInboxOnCrash
        · simp only [hli, Bool.false_eq_true, ↓reduceIte] at hin; exact hinv.inbox r j hin hres
        · simp [hli] at hin
      · cases hlo : fcfg.loseOutboxOnCrash
        · simp only [hlo, Bool.false_eq_true, ↓reduceIte] at ho; exact hinv.outbox run lease dl work ho
        · simp [hlo] at ho
      · rcases List.mem_append.mp ho with ho | ho
        · exact hran run lease dl work ho
        · simp at ho
    · simp at hstep
  | restart =>
    simp only [Outside.seeEvent, Option.some.injEq] at hsee; subst hsee
    simp only [Process.stepWorld] at hstep
    split at hstep
    · simp only [Option.some.injEq] at hstep; subst hstep
      refine ⟨⟨hinv.worlds, hinv.inbox, fun run lease dl work ho => ?_⟩,
        fun run lease dl work ho => ?_⟩
      · simp only [withApp, Process.par, process, appProcess, List.map_nil, List.append_nil] at ho
        exact hinv.outbox run lease dl work ho
      · rcases List.mem_append.mp ho with ho | ho
        · exact hran run lease dl work ho
        · simp at ho
    · simp at hstep

/-- **What the service may have had, committed.** Behind a service that honours keys, every
effect the service may have had is under the key of a run of a job, and of that job's work, in
every database the store may hold. -/
theorem slots_held [q.payload.Lawful] {S'' M : Type} [DecidableEq M]
    (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    (happ : ∀ x, q.KeepsM ref (app x)) (hstart : Queue.IdWell ref start) (fcfg : Process.FaultConfig)
    {inner : Rpc.Server S'' W M E} {refusal : M → Bool} {read : R → Rpc.Reply M}
    {evs : List (Process.Event (AppIn Q A W R) (AppOut Q W))}
    {w : Process.World (State × Nat) (AppIn Q A W R) (AppOut Q W)}
    {d : (D × DbM.Store.State S' String (Q ⊕ Req) (A ⊕ Ans W)) × Rpc.State (Idempotent.State Jobs.Run W M S'')}
    (hrun : ((withApp cfg Q A).withOutside
      (world clients dbcfg (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid) start
        ((Idempotent.server inner refusal).read read) event ctxs) fcfg).MTr
      (Process.World.init (withApp cfg Q A),
        (world clients dbcfg (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid) start
          ((Idempotent.server inner refusal).read read) event ctxs).init) evs (w, d)) :
    ∀ slot ∈ d.2.server.slots, ∃ run, slot.key = some run ∧
      DbM.Store.Holds (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid)
        ctxs (Holding q ref run slot.request) d.1.2 := by
  have hc := committed_only (cfg := cfg) hkey happ hstart fcfg hrun
  have htr := Process.withOutside_trace_after hrun
  have hh := Idempotent.holds ((runPort event).read read) inner refusal
    (fun r => ∃ id, r.1 = some id ∧
      DbM.Store.Holds (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid)
        ctxs (Holding q ref id r.2) d.1.2)
    (fun out hout call hcall => by
      have hout := (List.mem_filter.mp hout).1
      simp only [Process.Event.trace, List.mem_filterMap] at hout
      obtain ⟨ev, hev, hvis⟩ := hout
      cases ev with
      | output out' =>
        simp only [Process.Event.visible?, Option.some.injEq, Sum.inl.injEq] at hvis
        subst hvis
        cases out' with
        | inl wout =>
          cases wout with
          | run id lease dl work =>
            simp only [Model.Rpc.Port.read, runPort, Option.some.injEq] at hcall
            subst hcall
            exact ⟨id, rfl, hc id lease dl work hev⟩
          | store _ => simp [Model.Rpc.Port.read, runPort] at hcall
        | inr _ => simp [Model.Rpc.Port.read, runPort] at hcall
      | input _ | deliver _ | crash | restart => simp [Process.Event.visible?] at hvis)
    (Rpc.outside_read .. ▸ (Outside.after_both _ _ _ htr).2)
  intro slot hslot
  exact hh.2 (slot.key, slot.request) (List.mem_map.mpr ⟨slot, hslot, rfl⟩)

/-- **At most once for each job.** Where no job of the table runs again (`Queue.Once`), at most
one effect a service that honours keys may have had is of each job. -/
theorem once_per_job [q.payload.Lawful] {S'' M : Type} [DecidableEq M]
    (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    (happ : ∀ x, q.KeepsM ref (app x))
    (honce : ∀ x, q.KeepsFixedM ref Queue.Once (app x))
    (hstart : Queue.IdWell ref start)
    (hstart' : q.FixedM ref Queue.Once start) (fcfg : Process.FaultConfig)
    {inner : Rpc.Server S'' W M E} {refusal : M → Bool} {read : R → Rpc.Reply M}
    {evs : List (Process.Event (AppIn Q A W R) (AppOut Q W))}
    {w : Process.World (State × Nat) (AppIn Q A W R) (AppOut Q W)}
    {d : (D × DbM.Store.State S' String (Q ⊕ Req) (A ⊕ Ans W)) × Rpc.State (Idempotent.State Jobs.Run W M S'')}
    (hrun : ((withApp cfg Q A).withOutside
      (world clients dbcfg (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid) start
        ((Idempotent.server inner refusal).read read) event ctxs) fcfg).MTr
      (Process.World.init (withApp cfg Q A),
        (world clients dbcfg (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid) start
          ((Idempotent.server inner refusal).read read) event ctxs).init) evs (w, d))
    (id : Int64) :
    (d.2.server.slots.filter fun slot => slot.key.any (·.job == id)).length ≤ 1 := by
  have hslots := slots_held (cfg := cfg) hkey happ hstart fcfg hrun
  have htr := Process.withOutside_trace_after hrun
  have hstore := (Outside.after_both _ _ _ (Outside.after_both _ _ _ htr).1).2
  have hpre : RunPreserves (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid)
      (q.FixedM ref Queue.Once) := by
    intro x m ids i db a db' i' hP hrun'
    cases x with
    | inl qx =>
      simp only [handler, besideM, dbm_run_map] at hrun'
      cases h : (app qx).run m ids i db with
      | error _ => rw [h] at hrun'; simp [Except.map] at hrun'
      | ok res =>
        rcases res with ⟨ax, db₁, i₁⟩
        rw [h] at hrun'
        simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hrun'
        obtain ⟨-, rfl, -⟩ := hrun'
        exact honce qx m ids i db ax db₁ i₁ hP h
    | inr r =>
      simp only [handler, besideM, dbm_run_map] at hrun'
      cases h : (q.handlerM ref cfg.jobs hdueGet hdueSet hdueValid hstGet hstSet hstValid r).run m ids i db with
      | error _ => rw [h] at hrun'; simp [Except.map] at hrun'
      | ok res =>
        rcases res with ⟨ans, db₁, i₁⟩
        rw [h] at hrun'
        simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hrun'
        obtain ⟨-, rfl, -⟩ := hrun'
        exact q.handlerM_fixed_once ref cfg.jobs hdueGet hdueSet hdueValid hstGet hstSet hstValid r
          m ids i db ans db₁ i₁ hP h
  have hinv := runPreserves_worldInv (ctxs := ctxs) hpre
  have hfixed : DbM.Store.WorldHolds (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid)
      ctxs (fun w => q.FixedM ref Queue.Once w.db) d.1.2 :=
    Outside.after_invariant
      (o := DbM.Store.outside dbcfg (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid)
        start storePort ctxs)
      (good := fun _ => True)
      (P := DbM.Store.WorldHolds (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid)
        ctxs (fun w => q.FixedM ref Queue.Once w.db))
      (fun w hw w' hw' => by
        simp only [DbM.Store.outside, List.mem_singleton] at hw; subst hw
        exact DbM.Store.world_expand_inv hinv _ _ hstart' w' hw')
      (fun st x st' hst hall => by
        simp only [DbM.Store.outside, Option.bind_eq_some_iff] at hall
        obtain ⟨r, _, hallow⟩ := hall
        exact DbM.Store.worldInv_allow hinv hst hallow)
      (fun st y hst _ => by
        simp only [DbM.Store.outside]
        split
        · exact DbM.Store.worldInv_observe hinv dbcfg _ hst
        · exact hst)
      (fun _ _ => trivial)
      hstore
  obtain ⟨wd, hwd⟩ := List.exists_mem_of_ne_nil _ (DbM.Store.worlds_ne_nil hstore)
  have hself := DbM.Store.world_expand_self
    (exec := handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid) (ctxs := ctxs) wd wd.fuel
  have hof : ∀ slot ∈ d.2.server.slots, slot.key.any (·.job == id) →
      ∃ raw j, (ref.getMap wd.db).get id = some raw ∧ q.decodeJobRow raw = some j ∧ slot.key = some j.run := by
    intro slot hslot hid
    obtain ⟨run, hkey_slot, hh⟩ := hslots slot hslot
    obtain ⟨_, raw, j, hget, hdec, hjob, -, -, hruns⟩ := hh wd hwd wd hself
    simp only [hkey_slot, Option.any_some, beq_iff_eq] at hid
    have hzero : j.every_ms = 0 := hfixed wd hwd wd hself run.job raw j hget hdec
    refine ⟨raw, j, hid ▸ hget, hdec, ?_⟩
    rw [hkey_slot, Job.run, hjob, hruns (by simp [hzero])]
  cases hfilter : d.2.server.slots.filter (fun slot => slot.key.any (·.job == id)) with
  | nil => simp
  | cons s _ =>
    have hs : s ∈ d.2.server.slots.filter (fun slot => slot.key.any (·.job == id)) := by simp [hfilter]
    obtain ⟨hs, hsid⟩ := List.mem_filter.mp hs
    obtain ⟨raw, j, hget, hdec, hkey_s⟩ := hof s hs hsid
    rw [← hfilter]
    refine Nat.le_trans ?_ (once_each clients dbcfg
      (handler cfg q ref app hdueGet hdueSet hdueValid hstGet hstSet hstValid) start inner refusal read htr j.run)
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    refine List.countP_mono_left fun x hx hxid => ?_
    obtain ⟨raw', j', hget', hdec', hkey'⟩ := hof x hx hxid
    rw [hget, Option.some.injEq] at hget'; subst hget'
    rw [hdec, Option.some.injEq] at hdec'; subst hdec'
    simp [hkey']

end CommittedOnly

/-! ## Two workers on one table via `Process.par` -/

section TwoWorkers

variable [DecidableEq W]

/-- Every attempt emitted by `Worker.process cfg` under any fault config came from a committed
claim input received earlier in the run. -/
theorem attempts_of_claimed {R : Type} [DecidableEq R] (cfg : Config R) (fcfg : Process.FaultConfig)
    {evs : List (Process.Event (In W R) (Out W))} {w : Process.World State (In W R) (Out W)}
    (hrun : ((process cfg).spec fcfg).MTr (Process.World.init (process cfg)) evs w) :
    ∀ run lease dl work, Process.Event.output (Out.run run lease dl work) ∈ evs →
      ∃ r j, Process.Event.input (In.store r) ∈ evs ∧
        r.result = .committed (.claimed (some j)) ∧ j.id = run.job ∧ j.lease = lease := by
  have htr : ((process cfg).withOutside (Outside.heard (In W R) (Out W)) fcfg).MTr
      (Process.World.init (process cfg), []) evs (w, ((Process.Event.trace evs).filterMap Sum.getRight?).reverse) := by
    suffices ∀ {w₀ w₁ : Process.World State (In W R) (Out W)} {evs : List (Process.Event (In W R) (Out W))}
        (acc : List (In W R)),
        ((process cfg).spec fcfg).MTr w₀ evs w₁ →
        ((process cfg).withOutside (Outside.heard (In W R) (Out W)) fcfg).MTr
          (w₀, acc) evs (w₁, ((Process.Event.trace evs).filterMap Sum.getRight?).reverse ++ acc) by
      simpa using this [] hrun
    intro w₀ w₁ evs acc hm
    induction hm generalizing acc with
    | refl => exact .refl
    | @step s₁ s₂ s₃ ev rest hstep _ ih =>
      cases ev with
      | input x =>
        have hstep' : ((process cfg).withOutside (Outside.heard (In W R) (Out W)) fcfg).Tr
            (s₁, acc) (.input x) (s₂, x :: acc) := ⟨hstep, rfl⟩
        simpa [Process.Event.trace, Process.Event.visible?, List.reverse_cons, List.append_assoc] using
          Spec.MTr.step hstep' (ih (x :: acc))
      | output y =>
        have hstep' : ((process cfg).withOutside (Outside.heard (In W R) (Out W)) fcfg).Tr
            (s₁, acc) (.output y) (s₂, acc) := ⟨hstep, rfl⟩
        exact Spec.MTr.step hstep' (ih acc)
      | deliver x =>
        have hstep' : ((process cfg).withOutside (Outside.heard (In W R) (Out W)) fcfg).Tr
            (s₁, acc) (.deliver x) (s₂, acc) := ⟨hstep, rfl⟩
        exact Spec.MTr.step hstep' (ih acc)
      | crash =>
        have hstep' : ((process cfg).withOutside (Outside.heard (In W R) (Out W)) fcfg).Tr
            (s₁, acc) .crash (s₂, acc) := ⟨hstep, rfl⟩
        exact Spec.MTr.step hstep' (ih acc)
      | restart =>
        have hstep' : ((process cfg).withOutside (Outside.heard (In W R) (Out W)) fcfg).Tr
            (s₁, acc) .restart (s₂, acc) := ⟨hstep, rfl⟩
        exact Spec.MTr.step hstep' (ih acc)
  let o := Outside.heard (In W R) (Out W)
  have hind := o.run_induction
    (P := fun evs w ins =>
      (∀ x ∈ w.inbox, x ∈ ins) ∧
      (∀ x ∈ ins, Process.Event.input x ∈ evs) ∧
      (∀ run lease dl work, Out.run run lease dl work ∈ w.outbox →
        ∃ r j, In.store r ∈ ins ∧ r.result = .committed (.claimed (some j)) ∧
          j.id = run.job ∧ j.lease = lease) ∧
      (∀ run lease dl work, Process.Event.output (Out.run run lease dl work) ∈ evs →
        ∃ r j, Process.Event.input (In.store r) ∈ evs ∧
          r.result = .committed (.claimed (some j)) ∧ j.id = run.job ∧ j.lease = lease))
    ⟨by simp [Process.World.init], by simp [o, Outside.heard], by simp [Process.World.init], by simp⟩
    (fun evs w ins ev w' ins' _ ⟨hin, hmem, hout, hemi⟩ hstep hsee => by
      cases ev with
      | input x =>
        simp only [o, Outside.seeEvent, Outside.heard, Option.some.injEq] at hsee; subst hsee
        simp only [Process.stepWorld] at hstep
        split at hstep
        · simp only [Option.some.injEq] at hstep; subst hstep
          refine ⟨fun y hy => ?_, fun y hy => ?_, fun run lease dl work ho => ?_, fun run lease dl work ho => ?_⟩
          · rcases List.mem_append.mp hy with hy | hy
            · exact List.mem_cons_of_mem _ (hin y hy)
            · simp only [List.mem_singleton] at hy; subst hy; exact List.mem_cons_self
          · rcases List.mem_cons.mp hy with rfl | hy
            · exact List.mem_append_right _ List.mem_cons_self
            · exact List.mem_append_left _ (hmem y hy)
          · obtain ⟨r, j, hi, hres, hid, hle⟩ := hout run lease dl work ho
            exact ⟨r, j, List.mem_cons_of_mem _ hi, hres, hid, hle⟩
          · rcases List.mem_append.mp ho with ho | ho
            · obtain ⟨r, j, hi, hres, hid, hle⟩ := hemi run lease dl work ho
              exact ⟨r, j, List.mem_append_left _ hi, hres, hid, hle⟩
            · simp at ho
        · simp at hstep
      | deliver x =>
        simp only [Outside.seeEvent, Option.some.injEq] at hsee; subst hsee
        simp only [Process.stepWorld] at hstep
        split at hstep
        · simp at hstep
        · obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp hstep
          have ⟨hmx, hsub⟩ : x ∈ w.inbox ∧ ∀ z ∈ rest, z ∈ w.inbox := by
            split at hrest
            · split at hrest
              · next hmx =>
                simp only [Option.some.injEq] at hrest; subst hrest
                exact ⟨hmx, fun _ h => List.mem_of_mem_erase h⟩
              · simp at hrest
            · cases hw : w.inbox with
              | nil => simp [hw] at hrest
              | cons y tl =>
                simp only [hw] at hrest
                split at hrest
                · next heq =>
                  simp only [beq_iff_eq] at heq; subst heq
                  simp only [Option.some.injEq] at hrest; subst hrest
                  exact ⟨List.mem_cons_self, fun _ h => List.mem_cons_of_mem _ h⟩
                · simp at hrest
          refine ⟨fun y hy => hin y (hsub y hy), fun y hy => List.mem_append_left _ (hmem y hy),
            fun run lease dl work ho => ?_, fun run lease dl work ho => ?_⟩
          · rcases List.mem_append.mp ho with ho | ho
            · exact hout run lease dl work ho
            · obtain ⟨r, j, rfl, hres, hrun_eq, hle, -⟩ := stored_runs cfg w.state x ho
              exact ⟨r, j, hin _ hmx, hres, (congrArg Jobs.Run.job hrun_eq), hle⟩
          · rcases List.mem_append.mp ho with ho | ho
            · obtain ⟨r, j, hi, hres, hid, hle⟩ := hemi run lease dl work ho
              exact ⟨r, j, List.mem_append_left _ hi, hres, hid, hle⟩
            · simp at ho
      | output out =>
        simp only [o, Outside.seeEvent, Outside.heard, Option.some.injEq] at hsee; subst hsee
        simp only [Process.stepWorld] at hstep
        cases hw : w.outbox with
        | nil => simp [hw] at hstep
        | cons hd tl =>
          simp only [hw] at hstep
          split at hstep
          · next heq =>
            simp only [beq_iff_eq] at heq; subst heq
            simp only [Option.some.injEq] at hstep; subst hstep
            refine ⟨hin, fun y hy => List.mem_append_left _ (hmem y hy),
              fun run lease dl work ho => hout run lease dl work (hw ▸ List.mem_cons_of_mem _ ho),
              fun run lease dl work ho => ?_⟩
            rcases List.mem_append.mp ho with ho | ho
            · obtain ⟨r, j, hi, hres, hid, hle⟩ := hemi run lease dl work ho
              exact ⟨r, j, List.mem_append_left _ hi, hres, hid, hle⟩
            · simp only [List.mem_singleton, Process.Event.output.injEq] at ho
              subst ho
              obtain ⟨r, j, hi, hres, hid, hle⟩ := hout run lease dl work (hw ▸ List.mem_cons_self)
              exact ⟨r, j, List.mem_append_left _ (hmem _ hi), hres, hid, hle⟩
          · simp at hstep
      | crash =>
        simp only [Outside.seeEvent, Option.some.injEq] at hsee; subst hsee
        simp only [Process.stepWorld] at hstep
        split at hstep
        · simp only [Option.some.injEq] at hstep; subst hstep
          refine ⟨fun y hy => ?_, fun y hy => List.mem_append_left _ (hmem y hy),
            fun run lease dl work ho => ?_, fun run lease dl work ho => ?_⟩
          · cases hli : fcfg.loseInboxOnCrash
            · simp only [hli, Bool.false_eq_true, ↓reduceIte] at hy; exact hin y hy
            · simp [hli] at hy
          · cases hlo : fcfg.loseOutboxOnCrash
            · simp only [hlo, Bool.false_eq_true, ↓reduceIte] at ho; exact hout run lease dl work ho
            · simp [hlo] at ho
          · rcases List.mem_append.mp ho with ho | ho
            · obtain ⟨r, j, hi, hres, hid, hle⟩ := hemi run lease dl work ho
              exact ⟨r, j, List.mem_append_left _ hi, hres, hid, hle⟩
            · simp at ho
        · simp at hstep
      | restart =>
        simp only [Outside.seeEvent, Option.some.injEq] at hsee; subst hsee
        simp only [Process.stepWorld] at hstep
        split at hstep
        · simp only [Option.some.injEq] at hstep; subst hstep
          refine ⟨hin, fun y hy => List.mem_append_left _ (hmem y hy),
            fun run lease dl work ho => hout run lease dl work (by simpa [process] using ho),
            fun run lease dl work ho => ?_⟩
          rcases List.mem_append.mp ho with ho | ho
          · obtain ⟨r, j, hi, hres, hid, hle⟩ := hemi run lease dl work ho
            exact ⟨r, j, List.mem_append_left _ hi, hres, hid, hle⟩
          · simp at ho
        · simp at hstep)
    htr
  exact hind.2.2.2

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

private theorem filterMap_getLeft_erase {I₁ I₂ : Type}
    {instS : BEq (I₁ ⊕ I₂)} [LawfulBEq (I₁ ⊕ I₂)] {inst₁ : BEq I₁} [LawfulBEq I₁]
    (l : List (I₁ ⊕ I₂)) (a : I₁) :
    (l.erase (Sum.inl a)).filterMap Sum.getLeft? = (l.filterMap Sum.getLeft?).erase a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | inl y =>
      by_cases h : y = a
      · subst h; simp
      · have hne : (Sum.inl y : I₁ ⊕ I₂) ≠ Sum.inl a := fun heq => h (Sum.inl.inj heq)
        simp [beq_iff_eq, h, hne, ih]
    | inr b =>
      have hne : (Sum.inr b : I₁ ⊕ I₂) ≠ Sum.inl a := by simp
      simp only [List.erase_cons, beq_iff_eq, hne, ↓reduceIte]
      exact ih

private theorem filterMap_getLeft_erase_inr {I₁ I₂ : Type}
    {instS : BEq (I₁ ⊕ I₂)} [LawfulBEq (I₁ ⊕ I₂)]
    (l : List (I₁ ⊕ I₂)) (b : I₂) :
    (l.erase (Sum.inr b)).filterMap Sum.getLeft? = l.filterMap Sum.getLeft? := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | inl y =>
      have hne : (Sum.inl y : I₁ ⊕ I₂) ≠ Sum.inr b := by simp
      simp [beq_iff_eq, hne, ih]
    | inr c =>
      by_cases h : c = b
      · subst h
        simp only [List.erase_cons, beq_self_eq_true, ↓reduceIte]
        rfl
      · have hne : (Sum.inr c : I₁ ⊕ I₂) ≠ Sum.inr b := fun heq => h (Sum.inr.inj heq)
        simp only [List.erase_cons, beq_iff_eq, hne, ↓reduceIte]
        exact ih

private theorem filterMap_getRight_erase {I₁ I₂ : Type}
    {instS : BEq (I₁ ⊕ I₂)} [LawfulBEq (I₁ ⊕ I₂)] {inst₂ : BEq I₂} [LawfulBEq I₂]
    (l : List (I₁ ⊕ I₂)) (b : I₂) :
    (l.erase (Sum.inr b)).filterMap Sum.getRight? = (l.filterMap Sum.getRight?).erase b := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | inl a =>
      have hne : (Sum.inl a : I₁ ⊕ I₂) ≠ Sum.inr b := by simp
      simp only [List.erase_cons, beq_iff_eq, hne, ↓reduceIte]
      exact ih
    | inr y =>
      by_cases h : y = b
      · subst h; simp
      · have hne : (Sum.inr y : I₁ ⊕ I₂) ≠ Sum.inr b := fun heq => h (Sum.inr.inj heq)
        simp [beq_iff_eq, h, hne, ih]

private theorem filterMap_getRight_erase_inl {I₁ I₂ : Type}
    {instS : BEq (I₁ ⊕ I₂)} [LawfulBEq (I₁ ⊕ I₂)]
    (l : List (I₁ ⊕ I₂)) (a : I₁) :
    (l.erase (Sum.inl a)).filterMap Sum.getRight? = l.filterMap Sum.getRight? := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | inr y =>
      have hne : (Sum.inr y : I₁ ⊕ I₂) ≠ Sum.inl a := by simp
      simp [beq_iff_eq, hne, ih]
    | inl c =>
      by_cases h : c = a
      · subst h
        simp only [List.erase_cons, beq_self_eq_true, ↓reduceIte]
        rfl
      · have hne : (Sum.inl c : I₁ ⊕ I₂) ≠ Sum.inl a := fun heq => h (Sum.inl.inj heq)
        simp only [List.erase_cons, beq_iff_eq, hne, ↓reduceIte]
        exact ih

private theorem par_mem_output_fst {S₁ S₂ I₁ I₂ O₁ O₂ : Type}
    [DecidableEq I₁] [DecidableEq I₂] [DecidableEq O₁] [DecidableEq O₂]
    {p₁ : Process S₁ I₁ O₁} {p₂ : Process S₂ I₂ O₂} {fcfg : Process.FaultConfig}
    {w w' : Process.World (S₁ × S₂) (I₁ ⊕ I₂) (O₁ ⊕ O₂)}
    {evs : List (Process.Event (I₁ ⊕ I₂) (O₁ ⊕ O₂))}
    (h : ((p₁.par p₂).spec fcfg).MTr w evs w') :
    ∃ evs₁, (p₁.spec fcfg).MTr w.projFst evs₁ w'.projFst ∧
      (∀ y, Process.Event.output (Sum.inl y) ∈ evs → Process.Event.output y ∈ evs₁) ∧
      (∀ x, Process.Event.input x ∈ evs₁ → Process.Event.input (Sum.inl x) ∈ evs) := by
  induction h with
  | refl => exact ⟨[], .refl, by simp, by simp⟩
  | @step s₁ s₂ s₃ ev rest htr _ ih =>
    obtain ⟨evs₁, hmtr₁, hout, hin⟩ := ih
    cases ev with
    | input z =>
      cases z with
      | inl x =>
        simp only [Process.spec, Process.stepWorld] at htr
        split at htr
        · next hlen =>
          simp only [Option.some.injEq] at htr; subst htr
          have h1 : (p₁.spec fcfg).Tr s₁.projFst (.input x)
              ({ s₁ with inbox := s₁.inbox ++ [Sum.inl x] } : Process.World _ _ _).projFst := by
            have hfm : fcfg.maxInbox.all ((s₁.inbox.filterMap Sum.getLeft?).length < ·) = true := by
              cases hm : fcfg.maxInbox with
              | none => rfl
              | some n =>
                simp only [hm, Option.all_some, decide_eq_true_eq] at hlen ⊢
                exact Nat.lt_of_le_of_lt (List.length_filterMap_le _ _) hlen
            simp [Process.spec, Process.stepWorld, Process.World.projFst, hfm]
          refine ⟨.input x :: evs₁, .step h1 hmtr₁, fun y hy => ?_, fun x' hx' => ?_⟩
          · rcases List.mem_cons.mp hy with h | h
            · cases h
            · exact List.mem_cons_of_mem _ (hout y h)
          · rcases List.mem_cons.mp hx' with h | h
            · cases h; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hin x' h)
        · simp at htr
      | inr b =>
        simp only [Process.spec, Process.stepWorld] at htr
        split at htr
        · simp only [Option.some.injEq] at htr; subst htr
          have hproj_eq : ({ s₁ with inbox := s₁.inbox ++ [Sum.inr b] } : Process.World _ _ _).projFst = s₁.projFst := by
            simp [Process.World.projFst]
          rw [hproj_eq] at hmtr₁
          exact ⟨evs₁, hmtr₁, fun y hy => hout y (by rcases List.mem_cons.mp hy with h | h; cases h; exact h),
            fun x' hx' => List.mem_cons_of_mem _ (hin x' hx')⟩
        · simp at htr
    | output z =>
      cases z with
      | inl y =>
        simp only [Process.spec, Process.stepWorld] at htr
        cases ho : s₁.outbox with
        | nil => simp [ho] at htr
        | cons hd tl =>
          simp only [ho] at htr
          split at htr
          · next heq =>
            simp only [beq_iff_eq] at heq; subst heq
            simp only [Option.some.injEq] at htr; subst htr
            have h1 : (p₁.spec fcfg).Tr s₁.projFst (.output y) ({ s₁ with outbox := tl }.projFst) := by
              simp [Process.spec, Process.stepWorld, Process.World.projFst, ho]
            refine ⟨.output y :: evs₁, .step h1 hmtr₁, fun y' hy' => ?_, fun x' hx' => ?_⟩
            · rcases List.mem_cons.mp hy' with h | h
              · cases h; exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hout y' h)
            · rcases List.mem_cons.mp hx' with h | h
              · cases h
              · exact List.mem_cons_of_mem _ (hin x' h)
          · simp at htr
      | inr b =>
        simp only [Process.spec, Process.stepWorld] at htr
        cases ho : s₁.outbox with
        | nil => simp [ho] at htr
        | cons hd tl =>
          simp only [ho] at htr
          split at htr
          · next heq =>
            simp only [beq_iff_eq] at heq; subst heq
            simp only [Option.some.injEq] at htr; subst htr
            have hproj_eq : ({ s₁ with outbox := tl } : Process.World _ _ _).projFst = s₁.projFst := by
              dsimp only [Process.World.projFst]; rw [ho]; rfl
            rw [hproj_eq] at hmtr₁
            exact ⟨evs₁, hmtr₁, fun y' hy' => hout y' (by rcases List.mem_cons.mp hy' with h | h; cases h; exact h),
              fun x' hx' => List.mem_cons_of_mem _ (hin x' hx')⟩
          · simp at htr
    | deliver z =>
      simp only [Process.spec, Process.stepWorld] at htr
      split at htr
      · simp at htr
      · next hup =>
        obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp htr
        cases z with
        | inl a =>
          have h1 : (p₁.spec fcfg).Tr s₁.projFst (.deliver a)
              ({ s₁ with
                state := ((p₁.par p₂).step s₁.state (.inl a)).1
                inbox := rest
                outbox := s₁.outbox ++ ((p₁.par p₂).step s₁.state (.inl a)).2 } : Process.World _ _ _).projFst := by
            have hL : ∀ xs : List O₁, xs.filterMap (Sum.getLeft? (β := O₂) ∘ Sum.inl) = xs := by
              intro xs; induction xs <;> simp [*]
            have hup' : (!s₁.up) = false := by simpa using hup
            simp only [Process.spec, Process.stepWorld, Process.World.projFst, hup', Bool.false_eq_true,
              ↓reduceIte, Process.par, List.filterMap_append, List.filterMap_map, hL]
            cases hmr : fcfg.mayReorder
            · simp only [hmr, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
              cases hi : s₁.inbox with
              | nil => simp [hi] at hrest
              | cons hd tl =>
                simp only [hi] at hrest
                split at hrest
                · next heq =>
                  simp only [beq_iff_eq] at heq; subst heq
                  simp only [Option.some.injEq] at hrest; subst hrest
                  simp
                · simp at hrest
            · simp only [hmr, ↓reduceIte] at hrest ⊢
              split at hrest
              · next hmem =>
                simp only [Option.some.injEq] at hrest; subst hrest
                have hmem' : a ∈ s₁.inbox.filterMap Sum.getLeft? := List.mem_filterMap.mpr ⟨.inl a, hmem, rfl⟩
                simp [hmem', filterMap_getLeft_erase]
              · simp at hrest
          exact ⟨.deliver a :: evs₁, .step h1 hmtr₁,
            fun y hy => List.mem_cons_of_mem _ (hout y (by rcases List.mem_cons.mp hy with h | h; cases h; exact h)),
            fun x' hx' => List.mem_cons_of_mem _ (hin x' (by rcases List.mem_cons.mp hx' with h | h; cases h; exact h))⟩
        | inr b =>
          have hproj_eq : ({ s₁ with
                state := ((p₁.par p₂).step s₁.state (.inr b)).1
                inbox := rest
                outbox := s₁.outbox ++ ((p₁.par p₂).step s₁.state (.inr b)).2 } : Process.World _ _ _).projFst = s₁.projFst := by
            have hrest' : rest.filterMap Sum.getLeft? = s₁.inbox.filterMap Sum.getLeft? := by
              cases hmr : fcfg.mayReorder
              · simp only [hmr, Bool.false_eq_true, ↓reduceIte] at hrest
                cases hi : s₁.inbox with
                | nil => simp [hi] at hrest
                | cons hd tl =>
                  simp only [hi] at hrest
                  split at hrest
                  · next heq =>
                    simp only [beq_iff_eq] at heq; subst heq
                    simp only [Option.some.injEq] at hrest; subst hrest
                    rw [List.filterMap_cons_none rfl]
                  · simp at hrest
              · simp only [hmr, ↓reduceIte] at hrest
                split at hrest
                · simp only [Option.some.injEq] at hrest; subst hrest
                  exact filterMap_getLeft_erase_inr (instS := instBEqOfDecidableEq) s₁.inbox b
                · simp at hrest
            have hR : ∀ xs : List O₂, xs.filterMap (Sum.getLeft? (α := O₁) ∘ Sum.inr) = [] := by
              intro xs; induction xs <;> simp [*]
            simp [Process.World.projFst, Process.par, hrest', List.filterMap_append, List.filterMap_map, hR]
          rw [hproj_eq] at hmtr₁
          exact ⟨evs₁, hmtr₁,
            fun y hy => hout y (by rcases List.mem_cons.mp hy with h | h; cases h; exact h),
            fun x' hx' => List.mem_cons_of_mem _ (hin x' hx')⟩
    | crash =>
      have h1 : (p₁.spec fcfg).Tr s₁.projFst .crash s₂.projFst := by
        simp only [Process.spec, Process.stepWorld] at htr ⊢
        split at htr
        · next hcond =>
          simp only [Option.some.injEq] at htr; subst htr
          simp only [Process.World.projFst, hcond, ↓reduceIte]
          cases fcfg.loseInboxOnCrash <;> cases fcfg.loseOutboxOnCrash <;> simp
        · simp at htr
      exact ⟨.crash :: evs₁, .step h1 hmtr₁,
        fun y hy => List.mem_cons_of_mem _ (hout y (by rcases List.mem_cons.mp hy with h | h; cases h; exact h)),
        fun x' hx' => List.mem_cons_of_mem _ (hin x' (by rcases List.mem_cons.mp hx' with h | h; cases h; exact h))⟩
    | restart =>
      have h1 : (p₁.spec fcfg).Tr s₁.projFst .restart s₂.projFst := by
        simp only [Process.spec, Process.stepWorld] at htr ⊢
        split at htr
        · next hdown =>
          simp only [Option.some.injEq] at htr; subst htr
          have hup : s₁.up = false := by simpa using hdown
          simp only [Process.World.projFst, Process.par, hup, Bool.not_false, ↓reduceIte,
            List.filterMap_append, List.filterMap_map]
          have hL : ∀ xs : List O₁, xs.filterMap (Sum.getLeft? (β := O₂) ∘ Sum.inl) = xs := by
            intro xs; induction xs <;> simp [*]
          have hR : ∀ xs : List O₂, xs.filterMap (Sum.getLeft? (α := O₁) ∘ Sum.inr) = [] := by
            intro xs; induction xs <;> simp [*]
          simp [hL, hR]
        · simp at htr
      exact ⟨.restart :: evs₁, .step h1 hmtr₁,
        fun y hy => List.mem_cons_of_mem _ (hout y (by rcases List.mem_cons.mp hy with h | h; cases h; exact h)),
        fun x' hx' => List.mem_cons_of_mem _ (hin x' (by rcases List.mem_cons.mp hx' with h | h; cases h; exact h))⟩

private theorem par_mem_output_snd {S₁ S₂ I₁ I₂ O₁ O₂ : Type}
    [DecidableEq I₁] [DecidableEq I₂] [DecidableEq O₁] [DecidableEq O₂]
    {p₁ : Process S₁ I₁ O₁} {p₂ : Process S₂ I₂ O₂} {fcfg : Process.FaultConfig}
    {w w' : Process.World (S₁ × S₂) (I₁ ⊕ I₂) (O₁ ⊕ O₂)}
    {evs : List (Process.Event (I₁ ⊕ I₂) (O₁ ⊕ O₂))}
    (h : ((p₁.par p₂).spec fcfg).MTr w evs w') :
    ∃ evs₂, (p₂.spec fcfg).MTr w.projSnd evs₂ w'.projSnd ∧
      (∀ y, Process.Event.output (Sum.inr y) ∈ evs → Process.Event.output y ∈ evs₂) ∧
      (∀ x, Process.Event.input x ∈ evs₂ → Process.Event.input (Sum.inr x) ∈ evs) := by
  induction h with
  | refl => exact ⟨[], .refl, by simp, by simp⟩
  | @step s₁ s₂ s₃ ev rest htr _ ih =>
    obtain ⟨evs₂, hmtr₂, hout, hin⟩ := ih
    cases ev with
    | input z =>
      cases z with
      | inl a =>
        simp only [Process.spec, Process.stepWorld] at htr
        split at htr
        · simp only [Option.some.injEq] at htr; subst htr
          have hproj_eq : ({ s₁ with inbox := s₁.inbox ++ [Sum.inl a] } : Process.World _ _ _).projSnd = s₁.projSnd := by
            simp [Process.World.projSnd]
          rw [hproj_eq] at hmtr₂
          exact ⟨evs₂, hmtr₂, fun y hy => hout y (by rcases List.mem_cons.mp hy with h | h; cases h; exact h),
            fun x' hx' => List.mem_cons_of_mem _ (hin x' hx')⟩
        · simp at htr
      | inr x =>
        simp only [Process.spec, Process.stepWorld] at htr
        split at htr
        · next hlen =>
          simp only [Option.some.injEq] at htr; subst htr
          have h2 : (p₂.spec fcfg).Tr s₁.projSnd (.input x)
              ({ s₁ with inbox := s₁.inbox ++ [Sum.inr x] } : Process.World _ _ _).projSnd := by
            have hfm : fcfg.maxInbox.all ((s₁.inbox.filterMap Sum.getRight?).length < ·) = true := by
              cases hm : fcfg.maxInbox with
              | none => rfl
              | some n =>
                simp only [hm, Option.all_some, decide_eq_true_eq] at hlen ⊢
                exact Nat.lt_of_le_of_lt (List.length_filterMap_le _ _) hlen
            simp [Process.spec, Process.stepWorld, Process.World.projSnd, hfm]
          refine ⟨.input x :: evs₂, .step h2 hmtr₂, fun y hy => ?_, fun x' hx' => ?_⟩
          · rcases List.mem_cons.mp hy with h | h
            · cases h
            · exact List.mem_cons_of_mem _ (hout y h)
          · rcases List.mem_cons.mp hx' with h | h
            · cases h; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hin x' h)
        · simp at htr
    | output z =>
      cases z with
      | inl a =>
        simp only [Process.spec, Process.stepWorld] at htr
        cases ho : s₁.outbox with
        | nil => simp [ho] at htr
        | cons hd tl =>
          simp only [ho] at htr
          split at htr
          · next heq =>
            simp only [beq_iff_eq] at heq; subst heq
            simp only [Option.some.injEq] at htr; subst htr
            have hproj_eq : ({ s₁ with outbox := tl } : Process.World _ _ _).projSnd = s₁.projSnd := by
              dsimp only [Process.World.projSnd]; rw [ho]; rfl
            rw [hproj_eq] at hmtr₂
            exact ⟨evs₂, hmtr₂, fun y' hy' => hout y' (by rcases List.mem_cons.mp hy' with h | h; cases h; exact h),
              fun x' hx' => List.mem_cons_of_mem _ (hin x' hx')⟩
          · simp at htr
      | inr y =>
        simp only [Process.spec, Process.stepWorld] at htr
        cases ho : s₁.outbox with
        | nil => simp [ho] at htr
        | cons hd tl =>
          simp only [ho] at htr
          split at htr
          · next heq =>
            simp only [beq_iff_eq] at heq; subst heq
            simp only [Option.some.injEq] at htr; subst htr
            have h2 : (p₂.spec fcfg).Tr s₁.projSnd (.output y) ({ s₁ with outbox := tl }.projSnd) := by
              simp [Process.spec, Process.stepWorld, Process.World.projSnd, ho]
            refine ⟨.output y :: evs₂, .step h2 hmtr₂, fun y' hy' => ?_, fun x' hx' => ?_⟩
            · rcases List.mem_cons.mp hy' with h | h
              · cases h; exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hout y' h)
            · rcases List.mem_cons.mp hx' with h | h
              · cases h
              · exact List.mem_cons_of_mem _ (hin x' h)
          · simp at htr
    | deliver z =>
      simp only [Process.spec, Process.stepWorld] at htr
      split at htr
      · simp at htr
      · next hup =>
        obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp htr
        cases z with
        | inl a =>
          have hproj_eq : ({ s₁ with
                state := ((p₁.par p₂).step s₁.state (.inl a)).1
                inbox := rest
                outbox := s₁.outbox ++ ((p₁.par p₂).step s₁.state (.inl a)).2 } : Process.World _ _ _).projSnd = s₁.projSnd := by
            have hrest' : rest.filterMap Sum.getRight? = s₁.inbox.filterMap Sum.getRight? := by
              cases hmr : fcfg.mayReorder
              · simp only [hmr, Bool.false_eq_true, ↓reduceIte] at hrest
                cases hi : s₁.inbox with
                | nil => simp [hi] at hrest
                | cons hd tl =>
                  simp only [hi] at hrest
                  split at hrest
                  · next heq =>
                    simp only [beq_iff_eq] at heq; subst heq
                    simp only [Option.some.injEq] at hrest; subst hrest
                    rw [List.filterMap_cons_none rfl]
                  · simp at hrest
              · simp only [hmr, ↓reduceIte] at hrest
                split at hrest
                · simp only [Option.some.injEq] at hrest; subst hrest
                  exact filterMap_getRight_erase_inl (instS := instBEqOfDecidableEq) s₁.inbox a
                · simp at hrest
            have hL : ∀ xs : List O₁, xs.filterMap (Sum.getRight? (β := O₂) ∘ Sum.inl) = [] := by
              intro xs; induction xs <;> simp [*]
            simp [Process.World.projSnd, Process.par, hrest', List.filterMap_append, List.filterMap_map, hL]
          rw [hproj_eq] at hmtr₂
          exact ⟨evs₂, hmtr₂,
            fun y hy => hout y (by rcases List.mem_cons.mp hy with h | h; cases h; exact h),
            fun x' hx' => List.mem_cons_of_mem _ (hin x' hx')⟩
        | inr b =>
          have h2 : (p₂.spec fcfg).Tr s₁.projSnd (.deliver b)
              ({ s₁ with
                state := ((p₁.par p₂).step s₁.state (.inr b)).1
                inbox := rest
                outbox := s₁.outbox ++ ((p₁.par p₂).step s₁.state (.inr b)).2 } : Process.World _ _ _).projSnd := by
            have hR : ∀ xs : List O₂, xs.filterMap (Sum.getRight? (α := O₁) ∘ Sum.inr) = xs := by
              intro xs; induction xs <;> simp [*]
            have hup' : (!s₁.up) = false := by simpa using hup
            simp only [Process.spec, Process.stepWorld, Process.World.projSnd, hup', Bool.false_eq_true,
              ↓reduceIte, Process.par, List.filterMap_append, List.filterMap_map, hR]
            cases hmr : fcfg.mayReorder
            · simp only [hmr, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
              cases hi : s₁.inbox with
              | nil => simp [hi] at hrest
              | cons hd tl =>
                simp only [hi] at hrest
                split at hrest
                · next heq =>
                  simp only [beq_iff_eq] at heq; subst heq
                  simp only [Option.some.injEq] at hrest; subst hrest
                  simp
                · simp at hrest
            · simp only [hmr, ↓reduceIte] at hrest ⊢
              split at hrest
              · next hmem =>
                simp only [Option.some.injEq] at hrest; subst hrest
                have hmem' : b ∈ s₁.inbox.filterMap Sum.getRight? := List.mem_filterMap.mpr ⟨.inr b, hmem, rfl⟩
                simp [hmem', filterMap_getRight_erase]
              · simp at hrest
          exact ⟨.deliver b :: evs₂, .step h2 hmtr₂,
            fun y hy => List.mem_cons_of_mem _ (hout y (by rcases List.mem_cons.mp hy with h | h; cases h; exact h)),
            fun x' hx' => List.mem_cons_of_mem _ (hin x' (by rcases List.mem_cons.mp hx' with h | h; cases h; exact h))⟩
    | crash =>
      have h2 : (p₂.spec fcfg).Tr s₁.projSnd .crash s₂.projSnd := by
        simp only [Process.spec, Process.stepWorld] at htr ⊢
        split at htr
        · next hcond =>
          simp only [Option.some.injEq] at htr; subst htr
          simp only [Process.World.projSnd, hcond, ↓reduceIte]
          cases fcfg.loseInboxOnCrash <;> cases fcfg.loseOutboxOnCrash <;> simp
        · simp at htr
      exact ⟨.crash :: evs₂, .step h2 hmtr₂,
        fun y hy => List.mem_cons_of_mem _ (hout y (by rcases List.mem_cons.mp hy with h | h; cases h; exact h)),
        fun x' hx' => List.mem_cons_of_mem _ (hin x' (by rcases List.mem_cons.mp hx' with h | h; cases h; exact h))⟩
    | restart =>
      have h2 : (p₂.spec fcfg).Tr s₁.projSnd .restart s₂.projSnd := by
        simp only [Process.spec, Process.stepWorld] at htr ⊢
        split at htr
        · next hdown =>
          simp only [Option.some.injEq] at htr; subst htr
          have hup : s₁.up = false := by simpa using hdown
          simp only [Process.World.projSnd, Process.par, hup, Bool.not_false, ↓reduceIte,
            List.filterMap_append, List.filterMap_map]
          have hL : ∀ xs : List O₁, xs.filterMap (Sum.getRight? (β := O₂) ∘ Sum.inl) = [] := by
            intro xs; induction xs <;> simp [*]
          have hR : ∀ xs : List O₂, xs.filterMap (Sum.getRight? (α := O₁) ∘ Sum.inr) = xs := by
            intro xs; induction xs <;> simp [*]
          simp [hL, hR]
        · simp at htr
      exact ⟨.restart :: evs₂, .step h2 hmtr₂,
        fun y hy => List.mem_cons_of_mem _ (hout y (by rcases List.mem_cons.mp hy with h | h; cases h; exact h)),
        fun x' hx' => List.mem_cons_of_mem _ (hin x' (by rcases List.mem_cons.mp hx' with h | h; cases h; exact h))⟩

/-- **Multi-worker lease mutual exclusion.** Two workers composed via `Process.par` sharing one
jobs table through `DbM.Store.outside` (with any port forwarding both workers' store replies
intact), beside an application that only adds jobs with `lease = 0`, below `2 ^ 63` total lease
increments, never both attempt the same job under the same lease — even with crashes, restarts,
and reordered messages. -/
theorem two_workers_mutex {S' Q A R₁ R₂ : Type} [Tables S']
    [DecidableEq S'] [DecidableEq Q] [DecidableEq A] [DecidableEq R₁] [DecidableEq R₂]
    (cfg₁ : Config R₁) (cfg₂ : Config R₂) (jobsCfg : Jobs.Config)
    {q : Queue W} (ref : TableRef S' Int64 JobRow)
    (hkey : ∀ r : JobRow, ref.codec.key.keyOf r = r.id)
    (hclash_same : ∀ m id raw r' v, m.get id = some raw → r'.id = raw.id → r'.key = raw.key →
      ref.clashes (m.update id (fun _ => r')).2 v = ref.clashes m v)
    (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms)
    (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) = ref.codec.of.toRow { r with due_ms := d })
    (hdueValid : 3 < ref.table.columns.length)
    (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status)
    (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) = ref.codec.of.toRow { r with status := s })
    (hstValid : 4 < ref.table.columns.length)
    {app : Q → TxnM S' A} (happ : Queue.AppLeaseSafe ref app)
    (dbcfg : DbM.Store.Config)
    (port : DbM.Store.Port (In W R₁ ⊕ In W R₂) (Out W ⊕ Out W) String (Q ⊕ Req) (A ⊕ Ans W))
    (hrepL : ∀ r : Db.Reply (Ans W),
      ∃ r', port.replied (Sum.inl (In.store r)) = some r' ∧
        r'.outcome = (resultToOutcome r.result).map .inr)
    (hrepR : ∀ r : Db.Reply (Ans W),
      ∃ r', port.replied (Sum.inr (In.store r)) = some r' ∧
        r'.outcome = (resultToOutcome r.result).map .inr)
    {start : S'} (hwell : Queue.IdWell ref start) (hnc : Queue.KeyNoClashM ref start) {M₀ : Nat}
    (hlease : Queue.LeaseBoundM ref M₀ start)
    {ctxs : Db.Call (Q ⊕ Req) → List DbM.Store.CallCtx}
    (fcfg : Process.FaultConfig)
    {evs : List (Process.Event (In W R₁ ⊕ In W R₂) (Out W ⊕ Out W))}
    (hfit : M₀ + Queue.totalBumps (W := W) port (Process.Event.trace evs) < 2 ^ 63)
    {w : Process.World (State × State) (In W R₁ ⊕ In W R₂) (Out W ⊕ Out W)}
    (hrun : (((process (W := W) cfg₁).par (process (W := W) cfg₂)).spec fcfg).MTr
      (Process.World.init ((process (W := W) cfg₁).par (process (W := W) cfg₂))) evs w)
    {s : DbM.Store.State S' String (Q ⊕ Req) (A ⊕ Ans W)}
    (hdb : (DbM.Store.outside dbcfg
      (besideM app (q.handlerM ref jobsCfg hdueGet hdueSet hdueValid hstGet hstSet hstValid))
      start port ctxs).after (Process.Event.trace evs) = some s)
    {run₁ run₂ : Jobs.Run} {lease : Int64} {dl₁ dl₂ : Nat} {w₁ w₂ : W}
    (h₁ : Process.Event.output (Sum.inl (Out.run run₁ lease dl₁ w₁)) ∈ evs)
    (h₂ : Process.Event.output (Sum.inr (Out.run run₂ lease dl₂ w₂)) ∈ evs) :
    run₁.job ≠ run₂.job := by
  intro heq
  have hexec : besideM app (q.handlerM ref jobsCfg hdueGet hdueSet hdueValid hstGet hstSet hstValid) =
      fun
        | .inl x => .inl <$> app x
        | .inr r => .inr <$> q.handlerM ref jobsCfg hdueGet hdueSet hdueValid hstGet hstSet hstValid r := by
    funext x; cases x <;> rfl
  have hnodup := q.claims_nodup ref hkey hclash_same hdueGet hdueSet hdueValid hstGet hstSet hstValid
    happ jobsCfg dbcfg port hwell hnc hlease hfit _ hexec hdb
  obtain ⟨evs₁, hm₁, ho₁, hi₁⟩ := par_mem_output_fst hrun
  obtain ⟨evs₂, hm₂, ho₂, hi₂⟩ := par_mem_output_snd hrun
  obtain ⟨r₁, j₁, hin₁, hres₁, hid₁, hle₁⟩ := attempts_of_claimed cfg₁ fcfg hm₁ run₁ lease dl₁ w₁ (ho₁ _ h₁)
  obtain ⟨r₂, j₂, hin₂, hres₂, hid₂, hle₂⟩ := attempts_of_claimed cfg₂ fcfg hm₂ run₂ lease dl₂ w₂ (ho₂ _ h₂)
  have htr₁ : Sum.inr (Sum.inl (In.store r₁)) ∈ Process.Event.trace evs :=
    List.mem_filterMap.mpr ⟨.input (.inl (.store r₁)), hi₁ _ hin₁, rfl⟩
  have htr₂ : Sum.inr (Sum.inr (In.store r₂)) ∈ Process.Event.trace evs :=
    List.mem_filterMap.mpr ⟨.input (.inr (.store r₂)), hi₂ _ hin₂, rfl⟩
  obtain ⟨⟨id₁', res₁'⟩, hpr₁, hrr₁⟩ := hrepL r₁
  obtain ⟨⟨id₂', res₂'⟩, hpr₂, hrr₂⟩ := hrepR r₂
  simp only at hrr₁ hrr₂
  let f : (Out W ⊕ Out W) ⊕ (In W R₁ ⊕ In W R₂) → Option (Int64 × Int64) := fun
    | .inr x => match port.replied x with
      | some ⟨_, .ok (.inr (.claimed (some j)))⟩ => some (j.id, j.lease)
      | _ => none
    | .inl _ => none
  have hf₁ : f (Sum.inr (Sum.inl (In.store r₁))) = some (run₁.job, lease) := by
    simp [f, hpr₁, hrr₁, hres₁, resultToOutcome, Db.Outcome.map, hid₁, hle₁]
  have hf₂ : f (Sum.inr (Sum.inr (In.store r₂))) = some (run₁.job, lease) := by
    simp [f, hpr₂, hrr₂, hres₂, resultToOutcome, Db.Outcome.map, hid₂, hle₂, heq]
  have hne : (Sum.inr (Sum.inl (In.store r₁)) : (Out W ⊕ Out W) ⊕ (In W R₁ ⊕ In W R₂)) ≠
      Sum.inr (Sum.inr (In.store r₂)) := by simp
  have hnodup' : ((Process.Event.trace evs).filterMap f).Nodup := by
    have hfeq : (Process.Event.trace evs).filterMap f = Queue.claimedReplies port (Process.Event.trace evs) := by
      unfold Queue.claimedReplies
      congr 1
      funext item
      cases item with
      | inr x =>
        cases h : port.replied x with
        | none => simp [f, h]
        | some r =>
          rcases r with ⟨rid, rres⟩
          cases rres with
          | aborted _ | failed _ | unknown _ => simp [f, h]
          | ok a =>
            rcases a with _ | ans
            · simp [f, h]
            · cases ans with
              | due _ | finished _ => simp [f, h]
              | claimed opt => cases opt <;> simp [f, h]
      | inl _ => rfl
    rwa [hfeq]
  exact not_nodup_filterMap_of_distinct (f := f) hne hf₁ hf₂ htr₁ htr₂ hnodup'

end TwoWorkers

end Lanes.Db.Worker
