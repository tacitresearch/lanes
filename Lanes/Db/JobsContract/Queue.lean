/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.JobsSound
public import Lanes.Db.SequencedSound
public import Lanes.Db.WorkerModel
public import Lanes.Db.WorkerSound

/-! # The jobs contract: definitions, steady fairness over `Process.withOutside`, and queue helpers -/

@[expose] public section

namespace Lanes.Db.Jobs.Contract

open Lanes.Model

variable {W : Type}

/-- Job `k` was given up: it is failed with its attempts spent. -/
def givenUpIn (q : Queue W) (jobs : Jobs.Config) (k : Int64) (db : Db) : Bool :=
  (q.jobs db).any fun j => j.id == k && j.status == .failed && jobs.spent j

/-- The jobs pending ahead of job `k` in the order a listing reads them (`Queue.due`): due
earlier, or as early with a smaller id. -/
def ahead (q : Queue W) (k : Int64) (db : Db) : List (Job W) :=
  (q.jobs db).filter fun j => j.status == .pending && (q.jobs db).any fun i => i.id == k &&
    (decide (j.due_ms < i.due_ms) || (j.due_ms == i.due_ms && decide (j.id < k)))

/-- Every row of the jobs table decodes as a `Job`. -/
def AllDecodable (q : Queue W) (db : Db) : Prop :=
  ∀ r ∈ db.rows q.name, (q.ofRow r).isSome

/-- Every job in `db` has a schedule period (if positive) that does not overflow past `horizon`. -/
def PeriodsFit (q : Queue W) (horizon : Int64) (db : Db) : Prop :=
  ∀ j ∈ q.jobs db, 0 < j.every_ms → horizon.toInt + j.every_ms.toInt < 2 ^ 63

/-- The initial database is well-formed for the jobs contract: functional, unique keys, decodable
rows, all existing jobs pending, and no schedule period overflowing past `horizon`. -/
def StartReady (q : Queue W) (horizon : Int64) (start : Db) : Prop :=
  q.Functional start ∧ q.KeyUnique start ∧ AllDecodable q start ∧
    (∀ j ∈ q.jobs start, j.status = .pending) ∧ PeriodsFit q horizon start

/-! ## Worker-world specification, fairness, and contract assumptions -/

variable {Q A R D S E : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R]

/-- Combined transition system of the worker (beside the application process) and its outside world. -/
abbrev WorldSpec (cfg : Worker.Config R) (q : Queue W) (app : Handler Q A)
    (clients : Outside (Worker.AppIn Q A W R) (Worker.AppOut Q W) D) (dbcfg : Db.Config)
    (start : Db) (svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E) (event : Q → Option E)
    (ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx app.ids)) (fcfg : Process.FaultConfig) :=
  (Worker.withApp (W := W) cfg Q A).withOutside
    (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) fcfg

/-- An infinite run of the worker beside its outside world. -/
abbrev Run (cfg : Worker.Config R) (q : Queue W) (app : Handler Q A)
    (clients : Outside (Worker.AppIn Q A W R) (Worker.AppOut Q W) D) (dbcfg : Db.Config)
    (start : Db) (svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E) (event : Q → Option E)
    (ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx app.ids)) (fcfg : Process.FaultConfig) :=
  Lanes.Model.Run (WorldSpec cfg q app clients dbcfg start svc event ctxs fcfg)

/-- Weak fairness obligations for `Process.withOutside`: delivering enabled inbox messages,
flushing non-empty outboxes, and restarting a crashed process. -/
inductive Obligation (In : Type) where
  | deliver (x : In)
  | emit
  | restart

/-- An obligation is due precisely when its corresponding transition is enabled in `Process.stepWorld`. -/
def due (fcfg : Process.FaultConfig) {S' In Out D' : Type}
    (s : Process.World S' In Out × D') : Obligation In → Prop
  | .deliver x => s.1.up = true ∧ (if fcfg.mayReorder then x ∈ s.1.inbox else s.1.inbox.head? = some x)
  | .emit => !s.1.outbox.isEmpty
  | .restart => s.1.up = false

/-- Which transition labels discharge each fairness obligation. -/
def takes {In Out : Type} : Process.Event In Out → Obligation In → Prop
  | .deliver y, .deliver x => y = x
  | .output _, .emit => True
  | .restart, .restart => True
  | _, _ => False

/-- Weak fairness on a run of the worker beside its world (`Lanes.Model.FairRun`). -/
abbrev Fair {cfg : Worker.Config R} {q : Queue W} {app : Handler Q A}
    {clients : Outside (Worker.AppIn Q A W R) (Worker.AppOut Q W) D} {dbcfg : Db.Config}
    {start : Db} {svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E} {event : Q → Option E}
    {ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx app.ids)} {fcfg : Process.FaultConfig}
    (r : Run cfg q app clients dbcfg start svc event ctxs fcfg) : Prop :=
  Lanes.Model.FairRun (WorldSpec cfg q app clients dbcfg start svc event ctxs fcfg) (due fcfg) takes r

/-- The worker's store call wrapped in the combined DB call namespace (even call id). -/
abbrev dbCall (c : Db.Call Req) : Db.Call (Q ⊕ Req) :=
  { id := 2 * c.id, request := .inr c.request }

/-- The worker's store reply wrapped in the combined DB reply namespace (even call id). -/
abbrev dbReply (rep : Db.Reply (Ans W)) : Db.Reply (A ⊕ Ans W) :=
  { id := 2 * rep.id, result := rep.result.map .inr }

section Assumptions

variable {cfg : Worker.Config R} {q : Queue W} {app : Handler Q A}
  {clients : Outside (Worker.AppIn Q A W R) (Worker.AppOut Q W) D} {dbcfg : Db.Config}
  {start : Db} {svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E} {event : Q → Option E}
  {ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx app.ids)} {fcfg : Process.FaultConfig}

/-- The worker's own state at position `m`. -/
abbrev ws (r : Run cfg q app clients dbcfg start svc event ctxs fcfg) (m : Nat) : Worker.State :=
  (r.state m).1.state.1

/-- The store state at position `m`. -/
abbrev storeAt (r : Run cfg q app clients dbcfg start svc event ctxs fcfg) (m : Nat) :
    Db.State (Q ⊕ Req) (A ⊕ Ans W) :=
  (r.state m).2.1.2

/-- The RPC adapter state at position `m`. -/
abbrev rpcAt (r : Run cfg q app clients dbcfg start svc event ctxs fcfg) (m : Nat) : Rpc.State S :=
  (r.state m).2.2

/-- At position `m` an attempt at a run of job `k` is handed to the adapter. -/
def Attempted (r : Run cfg q app clients dbcfg start svc event ctxs fcfg) (k : Int64) (m : Nat) : Prop :=
  ∃ run lease deadline_ms w,
    r.label m = some (.output (.inl (.run run lease deadline_ms w))) ∧ run.job = k

/-- From position `n₀` on the process does not crash and the worker stays below `2 ^ 64` calls. -/
def Steady (r : Run cfg q app clients dbcfg start svc event ctxs fcfg) (n₀ : Nat) : Prop :=
  (∀ m, n₀ ≤ m → r.label m ≠ some .crash) ∧
  (∀ m, (ws r m).nextCall < 2 ^ 64)

/-- No tick passes `horizon`, and one before position `n₀` leaves room before it for a lease and
a wait; from `n₀` on ticks never go back, carry one fresh non-zero process salt, and a tick at or
after every time up to `horizon` comes. -/
def Clock (r : Run cfg q app clients dbcfg start svc event ctxs fcfg) (n₀ : Nat) (horizon : Int64) : Prop :=
  (∀ m t salt, r.label m = some (.input (.inl (.tick t salt))) →
    t ≤ horizon ∧ (m < n₀ → t.toInt + cfg.jobs.lease_ms + cfg.claim_ms ≤ horizon.toInt)) ∧
  (∀ m m' t t' salt salt', n₀ ≤ m → m < m' →
    r.label m = some (.input (.inl (.tick t salt))) →
    r.label m' = some (.input (.inl (.tick t' salt'))) → t ≤ t') ∧
  (∀ n t, n₀ ≤ n → t ≤ horizon →
    ∃ m t' salt, n ≤ m ∧ t ≤ t' ∧ r.label m = some (.input (.inl (.tick t' salt)))) ∧
  (∃ salt₀, 0 < salt₀ ∧
    (∀ m t salt, n₀ ≤ m → r.label m = some (.input (.inl (.tick t salt))) → salt = salt₀) ∧
    (∀ m t salt, m < n₀ → r.label m = some (.input (.inl (.tick t salt))) → salt ≠ salt₀))

/-- Every limit the worker needs is positive, and every time it computes up to `horizon` fits an
`Int64`. -/
def Fits (cfg : Worker.Config R) (horizon : Int64) : Prop :=
  0 ≤ horizon.toInt ∧
  0 < cfg.jobs.batch_max ∧ 0 < cfg.claim_ms ∧ 0 < cfg.jobs.lease_ms ∧
  0 < cfg.jobs.backoff_ms ∧ 0 < cfg.jobs.backoff_max_ms ∧
  horizon.toInt + cfg.jobs.lease_ms + cfg.claim_ms + cfg.jobs.backoff_max_ms + cfg.attempt_ms < 2 ^ 63

/-- From position `n₀` on, each store call the worker's step puts out is answered, committed,
under its id, before a tick reaches the worker's time at the step plus `wait_ms`. -/
def StoreCommits (r : Run cfg q app clients dbcfg start svc event ctxs fcfg)
    (n₀ : Nat) (wait_ms : Nat) : Prop :=
  ∀ n c, n₀ ≤ n →
    Sum.inl (Worker.Out.store c) ∈ (r.state (n + 1)).1.outbox →
    Sum.inl (Worker.Out.store c) ∉ (r.state n).1.outbox →
    ∃ m a, n < m ∧ r.label m = some (.input (.inl (.store ⟨c.id, .committed a⟩))) ∧
      ∀ i t salt, n < i → i < m → r.label i = some (.input (.inl (.tick t salt))) →
        t < (ws r (n + 1)).now_ms + Int64.ofNat wait_ms

/-- From position `n₀` on, each attempt handed to the adapter is answered, as the adapter answers
`unknown` at the attempt's deadline. -/
def Answered (r : Run cfg q app clients dbcfg start svc event ctxs fcfg) (n₀ : Nat) : Prop :=
  ∀ m run lease deadline_ms w, n₀ ≤ m →
    r.label m = some (.output (.inl (.run run lease deadline_ms w))) →
    ∃ m' reply, m < m' ∧ r.label m' = some (.input (.inl (.ran run.job lease reply)))

/-- From position `n₀` on, every job pending ahead of job `k` in a database the store may hold
(including after in-flight or lost calls take effect) already had its id in some database the store
may have held at `n₀`. -/
def Settled (cfg : Worker.Config R) (q : Queue W) (app : Handler Q A)
    (ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx app.ids))
    (k : Int64) (store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)) (n₀ : Nat) : Prop :=
  ∀ m, n₀ ≤ m → ∀ w ∈ (store m).worlds,
    ∀ w' ∈ w.expand (Worker.handler cfg q app) ctxs w.fuel,
      ∀ j ∈ ahead q k w'.db,
        ∃ v ∈ (store n₀).worlds, ∃ v' ∈ v.expand (Worker.handler cfg q app) ctxs v.fuel,
          ∃ i ∈ q.jobs v'.db, i.id = j.id

/-- Job `k` is in the table of every database the store may hold. -/
def Committed (q : Queue W) (k : Int64) (s : Db.State (Q ⊕ Req) (A ⊕ Ans W)) : Prop :=
  ∀ w ∈ s.worlds, ∃ j ∈ q.jobs w.db, j.id = k

/-- Job `k` is due by `horizon` in every database the store may hold. -/
def DueBy (q : Queue W) (horizon : Int64) (k : Int64) (s : Db.State (Q ⊕ Req) (A ⊕ Ans W)) : Prop :=
  ∀ w ∈ s.worlds, ∀ j ∈ q.jobs w.db, j.id = k → j.due_ms ≤ horizon

/-! ## Steady fairness helpers -/

section SteadyFair

private theorem le_induction {m : Nat} {P : ∀ n, m ≤ n → Prop} (base : P m (Nat.le_refl m))
    (succ : ∀ n hmn, P n hmn → P (n + 1) (Nat.le_succ_of_le hmn)) : ∀ n hmn, P n hmn := by
  intro n hmn
  induction hmn with
  | refl => exact base
  | step hmn ih => exact succ _ hmn ih

/-- Index of the first element of `l` equal to `x`, or `l.length` if absent. -/
def indexOf {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => if y = x then 0 else indexOf x ys + 1

theorem indexOf_lt_of_mem {α : Type} [DecidableEq α] {x : α} :
    ∀ {l : List α}, x ∈ l → indexOf x l < l.length
  | [], h => nomatch h
  | y :: ys, h => by
    unfold indexOf
    by_cases hy : y = x
    · simp [hy]
    · simp only [hy, ↓reduceIte, List.length_cons]
      have hx : x ∈ ys := (List.mem_cons.mp h).resolve_left (fun heq => hy heq.symm)
      have := indexOf_lt_of_mem hx
      omega

theorem indexOf_append_left {α : Type} [DecidableEq α] {x : α} :
    ∀ {l₁ : List α} (l₂ : List α), x ∈ l₁ → indexOf x (l₁ ++ l₂) = indexOf x l₁
  | [], _, h => nomatch h
  | y :: ys, l₂, h => by
    simp only [List.cons_append, indexOf]
    by_cases hy : y = x
    · simp [hy]
    · simp only [hy, ↓reduceIte]
      have hx : x ∈ ys := (List.mem_cons.mp h).resolve_left (fun heq => hy heq.symm)
      rw [indexOf_append_left l₂ hx]

theorem head_eq_of_indexOf_zero {α : Type} [DecidableEq α] {x : α} :
    ∀ {l : List α}, x ∈ l → indexOf x l = 0 → l.head? = some x
  | [], h, _ => nomatch h
  | y :: ys, _, h0 => by
    unfold indexOf at h0
    by_cases hy : y = x
    · subst hy; rfl
    · simp [hy] at h0

theorem up_of_steady {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {n₀ m : Nat} (hsteady : Steady r n₀) (hm : n₀ ≤ m) (hup : (r.state m).1.up = true) :
    (r.state (m + 1)).1.up = true := by
  cases hev : r.label m with
  | none => rw [r.step_none hev]; exact hup
  | some ev =>
    have hstep := (r.step_some hev).1
    cases ev with
    | input x =>
      simp only [Process.stepWorld] at hstep
      split at hstep
      · simp only [Option.some.injEq] at hstep; rw [← hstep]; exact hup
      · cases hstep
    | deliver x =>
      simp only [Process.stepWorld] at hstep
      split at hstep
      · cases hstep
      · obtain ⟨rest, -, hst⟩ := Option.map_eq_some_iff.mp hstep
        rw [← hst]; exact hup
    | output y =>
      simp only [Process.stepWorld] at hstep
      cases ho : (r.state m).1.outbox with
      | nil => simp [ho] at hstep
      | cons hd tl =>
        simp only [ho] at hstep
        split at hstep
        · simp only [Option.some.injEq] at hstep; rw [← hstep]; exact hup
        · cases hstep
    | crash => exact absurd hev (hsteady.1 m hm)
    | restart =>
      simp only [Process.stepWorld] at hstep
      split at hstep
      · simp only [Option.some.injEq] at hstep; rw [← hstep]
      · cases hstep

theorem up_stays_steady {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {n₀ m₁ m₂ : Nat} (hsteady : Steady r n₀) (hm₁ : n₀ ≤ m₁) (hm : m₁ ≤ m₂)
    (hup : (r.state m₁).1.up = true) : (r.state m₂).1.up = true := by
  induction m₂, hm using le_induction with
  | base => exact hup
  | succ m hm ih => exact up_of_steady hsteady (by omega) ih

/-- In a fair steady run, from some `m_up ≥ n₀` onward the process is permanently up (and never
crashes or restarts). -/
theorem steady_up_after {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {n₀ : Nat} (hfair : Fair r) (hsteady : Steady r n₀) :
    ∃ m_up, n₀ ≤ m_up ∧ ∀ m, m_up ≤ m →
      (r.state m).1.up = true ∧ r.label m ≠ some .crash ∧ r.label m ≠ some .restart := by
  have hex : ∃ m_up, n₀ ≤ m_up ∧ (r.state m_up).1.up = true := by
    refine Classical.byContradiction fun hnever => ?_
    have hdown (m : Nat) (hm : n₀ ≤ m) : (r.state m).1.up = false := by
      cases hu : (r.state m).1.up
      · rfl
      · exact absurd ⟨m, hm, hu⟩ hnever
    obtain ⟨m, hm, l, hlbl, htakes⟩ := hfair .restart n₀ hdown
    cases l with
    | restart =>
      have hstep := (r.step_some hlbl).1
      simp only [Process.stepWorld] at hstep
      split at hstep
      · simp only [Option.some.injEq] at hstep
        have hup1 : (r.state (m + 1)).1.up = true := by rw [← hstep]
        exact absurd ⟨m + 1, by omega, hup1⟩ hnever
      · cases hstep
    | input _ | deliver _ | output _ | crash => cases htakes
  obtain ⟨m_up, hm_up, hup⟩ := hex
  refine ⟨m_up, hm_up, fun m hm => ?_⟩
  have hup_m := up_stays_steady hsteady hm_up hm hup
  refine ⟨hup_m, hsteady.1 m (by omega), fun hres => ?_⟩
  have hstep := (r.step_some hres).1
  simp [Process.stepWorld, hup_m] at hstep

/-- In a fair steady run, an output in `outbox` at `n ≥ n₀` is eventually emitted. -/
theorem output_taken_steady {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {n₀ n : Nat} {out : Worker.AppOut Q W}
    (hfair : Fair r) (hsteady : Steady r n₀) (hn : n₀ ≤ n)
    (hout : out ∈ (r.state n).1.outbox) :
    ∃ m, n ≤ m ∧ r.label m = some (.output out) := by
  induction hk : indexOf out (r.state n).1.outbox using Nat.strongRecOn generalizing n with
  | _ k ih =>
  refine Classical.byContradiction fun hnever => ?_
  have hnot (m : Nat) (hm : n ≤ m) : r.label m ≠ some (.output out) := fun h => hnever ⟨m, hm, h⟩
  have hkeep (m : Nat) (hm : n ≤ m) :
      out ∈ (r.state m).1.outbox ∧ indexOf out (r.state m).1.outbox ≤ k := by
    induction m, hm using le_induction with
    | base => exact ⟨hout, Nat.le_of_eq hk⟩
    | succ m hm ih' =>
      cases hev : r.label m with
      | none => rw [r.step_none hev]; exact ih'
      | some ev =>
        have hstep := (r.step_some hev).1
        cases ev with
        | input x =>
          simp only [Process.stepWorld] at hstep
          split at hstep
          · simp only [Option.some.injEq] at hstep; rw [← hstep]; exact ih'
          · cases hstep
        | deliver x =>
          simp only [Process.stepWorld] at hstep
          split at hstep
          · cases hstep
          · obtain ⟨rest, -, hst⟩ := Option.map_eq_some_iff.mp hstep
            rw [← hst]
            exact ⟨List.mem_append_left _ ih'.1, by rw [indexOf_append_left _ ih'.1]; exact ih'.2⟩
        | output y =>
          simp only [Process.stepWorld] at hstep
          cases ho : (r.state m).1.outbox with
          | nil => simp [ho] at hstep
          | cons hd tl =>
            simp only [ho] at hstep
            split at hstep
            · next heq =>
              simp only [beq_iff_eq] at heq; subst heq
              simp only [Option.some.injEq] at hstep; rw [← hstep]
              have hne : hd ≠ out := fun h => hnot m hm (by rw [hev, h])
              have hmem : out ∈ tl := by
                have := ih'.1; rw [ho] at this
                exact (List.mem_cons.mp this).resolve_left (fun h => hne h.symm)
              have hidx : indexOf out (r.state m).1.outbox = indexOf out tl + 1 := by
                rw [ho]; simp [indexOf, hne]
              exact ⟨hmem, by dsimp only; omega⟩
            · cases hstep
        | crash => exact absurd hev (hsteady.1 m (by omega))
        | restart =>
          simp only [Process.stepWorld] at hstep
          split at hstep
          · simp only [Option.some.injEq] at hstep; rw [← hstep]
            exact ⟨List.mem_append_left _ ih'.1, by rw [indexOf_append_left _ ih'.1]; exact ih'.2⟩
          · cases hstep
  obtain ⟨m, hm, l, hlbl, htakes⟩ := hfair .emit n fun m hm => by
    have hmem := (hkeep m hm).1
    cases ho : (r.state m).1.outbox with
    | nil => rw [ho] at hmem; cases hmem
    | cons _ _ => simp [due, ho]
  cases l with
  | output y =>
    have hstep := (r.step_some hlbl).1
    simp only [Process.stepWorld] at hstep
    cases ho : (r.state m).1.outbox with
    | nil => simp [ho] at hstep
    | cons hd tl =>
      simp only [ho] at hstep
      split at hstep
      · next heq =>
        simp only [beq_iff_eq] at heq; subst heq
        simp only [Option.some.injEq] at hstep
        by_cases hyeq : hd = out
        · subst hyeq; exact hnever ⟨m, hm, hlbl⟩
        · have hmem_tl : out ∈ tl := by
            have := (hkeep m hm).1; rw [ho] at this
            exact (List.mem_cons.mp this).resolve_left (fun h => hyeq h.symm)
          have hidx_lt : indexOf out (r.state (m + 1)).1.outbox < k := by
            have hle := (hkeep m hm).2
            rw [← hstep]
            have hidx_m : indexOf out (r.state m).1.outbox = indexOf out tl + 1 := by
              rw [ho]; simp [indexOf, hyeq]
            dsimp only; omega
          obtain ⟨m', hm', hev'⟩ := ih _ hidx_lt (by omega) (by rw [← hstep]; exact hmem_tl) rfl
          exact hnever ⟨m', by omega, hev'⟩
      · cases hstep
  | input _ | deliver _ | crash | restart => cases htakes

private theorem mem_inbox_of_steady {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {n₀ m : Nat} {x : Worker.AppIn Q A W R}
    (hsteady : Steady r n₀) (hm : n₀ ≤ m) (hx : x ∈ (r.state m).1.inbox)
    (hnot : r.label m ≠ some (.deliver x)) : x ∈ (r.state (m + 1)).1.inbox := by
  cases hev : r.label m with
  | none => rw [r.step_none hev]; exact hx
  | some ev =>
    have hstep := (r.step_some hev).1
    cases ev with
    | input y =>
      simp only [Process.stepWorld] at hstep
      split at hstep
      · simp only [Option.some.injEq] at hstep; rw [← hstep]; exact List.mem_append_left _ hx
      · cases hstep
    | deliver y =>
      have hne : y ≠ x := fun h => hnot (by rw [hev, h])
      simp only [Process.stepWorld] at hstep
      split at hstep
      · cases hstep
      · obtain ⟨rest, hrest, hst⟩ := Option.map_eq_some_iff.mp hstep
        rw [← hst]
        cases hmr : fcfg.mayReorder
        · simp only [hmr, Bool.false_eq_true, ↓reduceIte] at hrest
          cases hi : (r.state m).1.inbox with
          | nil => simp [hi] at hrest
          | cons hd tl =>
            simp only [hi] at hrest
            split at hrest
            · next heq =>
              simp only [beq_iff_eq] at heq; subst heq
              simp only [Option.some.injEq] at hrest; subst hrest
              rw [hi] at hx
              exact (List.mem_cons.mp hx).resolve_left (fun h => hne h.symm)
            · cases hrest
        · simp only [hmr, ↓reduceIte] at hrest
          split at hrest
          · simp only [Option.some.injEq] at hrest; subst hrest
            dsimp only
            exact (@List.mem_erase_of_ne _ instBEqOfDecidableEq _ _ _ _ (fun h => hne h.symm)).mpr hx
          · cases hrest
    | output y =>
      simp only [Process.stepWorld] at hstep
      cases ho : (r.state m).1.outbox with
      | nil => simp [ho] at hstep
      | cons hd tl =>
        simp only [ho] at hstep
        split at hstep
        · simp only [Option.some.injEq] at hstep; rw [← hstep]; exact hx
        · cases hstep
    | crash => exact absurd hev (hsteady.1 m hm)
    | restart =>
      simp only [Process.stepWorld] at hstep
      split at hstep
      · simp only [Option.some.injEq] at hstep; rw [← hstep]; exact hx
      · cases hstep

/-- In a fair steady run, a message in `inbox` while the process stays up is eventually delivered. -/
theorem delivered_steady {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {n₀ n : Nat} {x : Worker.AppIn Q A W R}
    (hfair : Fair r) (hsteady : Steady r n₀) (hn : n₀ ≤ n)
    (hup : ∀ m, n ≤ m → (r.state m).1.up = true) (hx : x ∈ (r.state n).1.inbox) :
    ∃ m, n ≤ m ∧ r.label m = some (.deliver x) := by
  cases hmr : fcfg.mayReorder with
  | true =>
    refine Classical.byContradiction fun hnever => ?_
    have hkeep (m : Nat) (hm : n ≤ m) : x ∈ (r.state m).1.inbox := by
      induction m, hm using le_induction with
      | base => exact hx
      | succ m hm ih =>
        exact mem_inbox_of_steady hsteady (by omega) ih fun h => hnever ⟨m, hm, h⟩
    obtain ⟨m, hm, l, hlbl, htakes⟩ := hfair (.deliver x) n fun m hm => by
      simp [due, hmr, hup m hm, hkeep m hm]
    cases l with
    | deliver y =>
      simp only [takes] at htakes; subst htakes
      exact hnever ⟨m, hm, hlbl⟩
    | input _ | output _ | crash | restart => cases htakes
  | false =>
    induction hk : indexOf x (r.state n).1.inbox using Nat.strongRecOn generalizing n with
    | _ k ih =>
    refine Classical.byContradiction fun hnever => ?_
    have hnot (m : Nat) (hm : n ≤ m) : r.label m ≠ some (.deliver x) := fun h => hnever ⟨m, hm, h⟩
    have hkeep (m : Nat) (hm : n ≤ m) :
        x ∈ (r.state m).1.inbox ∧ indexOf x (r.state m).1.inbox ≤ k := by
      induction m, hm using le_induction with
      | base => exact ⟨hx, Nat.le_of_eq hk⟩
      | succ m hm ih' =>
        cases hev : r.label m with
        | none => rw [r.step_none hev]; exact ih'
        | some ev =>
          have hstep := (r.step_some hev).1
          cases ev with
          | input y =>
            simp only [Process.stepWorld] at hstep
            split at hstep
            · simp only [Option.some.injEq] at hstep; rw [← hstep]
              exact ⟨List.mem_append_left _ ih'.1, by rw [indexOf_append_left _ ih'.1]; exact ih'.2⟩
            · cases hstep
          | deliver y =>
            have hne : y ≠ x := fun h => hnot m hm (by rw [hev, h])
            simp only [Process.stepWorld, hmr, Bool.false_eq_true, ↓reduceIte] at hstep
            split at hstep
            · cases hstep
            · obtain ⟨rest, hrest, hst⟩ := Option.map_eq_some_iff.mp hstep
              cases hi : (r.state m).1.inbox with
              | nil => simp [hi] at hrest
              | cons hd tl =>
                simp only [hi] at hrest
                split at hrest
                · next heq =>
                  simp only [beq_iff_eq] at heq; subst heq
                  simp only [Option.some.injEq] at hrest; subst hrest
                  rw [← hst]
                  have hmem : x ∈ tl := by
                    have := ih'.1; rw [hi] at this
                    exact (List.mem_cons.mp this).resolve_left (fun h => hne h.symm)
                  have hidx : indexOf x (r.state m).1.inbox = indexOf x tl + 1 := by
                    rw [hi]; simp [indexOf, hne]
                  exact ⟨hmem, by dsimp only; omega⟩
                · cases hrest
          | output y =>
            simp only [Process.stepWorld] at hstep
            cases ho : (r.state m).1.outbox with
            | nil => simp [ho] at hstep
            | cons hd tl =>
              simp only [ho] at hstep
              split at hstep
              · simp only [Option.some.injEq] at hstep; rw [← hstep]; exact ih'
              · cases hstep
          | crash => exact absurd hev (hsteady.1 m (by omega))
          | restart =>
            simp only [Process.stepWorld] at hstep
            split at hstep
            · simp only [Option.some.injEq] at hstep; rw [← hstep]; exact ih'
            · cases hstep
    cases hi0 : (r.state n).1.inbox with
    | nil => rw [hi0] at hx; cases hx
    | cons hd tl =>
      have hhead (m : Nat) (hm : n ≤ m) : (r.state m).1.inbox.head? = some hd := by
        induction m, hm using le_induction with
        | base => simp [hi0]
        | succ m hm ih_h =>
          cases hev : r.label m with
          | none => rw [r.step_none hev]; exact ih_h
          | some ev =>
            have hstep := (r.step_some hev).1
            cases ev with
            | input y =>
              simp only [Process.stepWorld] at hstep
              split at hstep
              · simp only [Option.some.injEq] at hstep; rw [← hstep]
                cases hmi : (r.state m).1.inbox with
                | nil => simp [hmi] at ih_h
                | cons a as => simp [hmi] at ih_h ⊢; exact ih_h
              · cases hstep
            | deliver y =>
              simp only [Process.stepWorld, hmr, Bool.false_eq_true, ↓reduceIte] at hstep
              split at hstep
              · cases hstep
              · obtain ⟨rest, hrest, hst⟩ := Option.map_eq_some_iff.mp hstep
                cases hmi : (r.state m).1.inbox with
                | nil => simp [hmi] at hrest
                | cons a as =>
                  simp only [hmi] at hrest
                  split at hrest
                  · next heq =>
                    simp only [beq_iff_eq] at heq; subst heq
                    simp only [Option.some.injEq] at hrest; subst hrest
                    by_cases hax : a = x
                    · subst hax; exact absurd hev (hnot m hm)
                    · have hmem_as : x ∈ as := by
                        have := (hkeep m hm).1; rw [hmi] at this
                        exact (List.mem_cons.mp this).resolve_left (fun h => hax h.symm)
                      have hidx_lt : indexOf x (r.state (m + 1)).1.inbox < k := by
                        have hle := (hkeep m hm).2
                        rw [← hst]
                        have hidx_m : indexOf x (r.state m).1.inbox = indexOf x as + 1 := by
                          rw [hmi]; simp [indexOf, hax]
                        dsimp only; omega
                      obtain ⟨m', hm', hev'⟩ :=
                        ih _ hidx_lt (by omega) (fun j hj => hup j (by omega))
                          (by rw [← hst]; exact hmem_as) rfl
                      exact absurd ⟨m', by omega, hev'⟩ hnever
                  · cases hrest
            | output y =>
              simp only [Process.stepWorld] at hstep
              cases ho : (r.state m).1.outbox with
              | nil => simp [ho] at hstep
              | cons a as =>
                simp only [ho] at hstep
                split at hstep
                · simp only [Option.some.injEq] at hstep; rw [← hstep]; exact ih_h
                · cases hstep
            | crash => exact absurd hev (hsteady.1 m (by omega))
            | restart =>
              simp only [Process.stepWorld] at hstep
              split at hstep
              · simp only [Option.some.injEq] at hstep; rw [← hstep]; exact ih_h
              · cases hstep
      obtain ⟨m, hm, l, hlbl, htakes⟩ := hfair (.deliver hd) n fun m hm => by
        simp [due, hmr, hup m hm, hhead m hm]
      cases l with
      | deliver y =>
        simp only [takes] at htakes; subst htakes
        by_cases hdx : y = x
        · subst hdx; exact hnever ⟨m, hm, hlbl⟩
        · have hstep := (r.step_some hlbl).1
          simp only [Process.stepWorld, hmr, Bool.false_eq_true, ↓reduceIte] at hstep
          split at hstep
          · cases hstep
          · obtain ⟨rest, hrest, hst⟩ := Option.map_eq_some_iff.mp hstep
            cases hmi : (r.state m).1.inbox with
            | nil => simp [hmi] at hrest
            | cons a as =>
              simp only [hmi] at hrest
              split at hrest
              · next heq =>
                simp only [beq_iff_eq] at heq; subst heq
                simp only [Option.some.injEq] at hrest; subst hrest
                have hmem_as : x ∈ as := by
                  have := (hkeep m hm).1; rw [hmi] at this
                  exact (List.mem_cons.mp this).resolve_left (fun h => hdx h.symm)
                have hidx_lt : indexOf x (r.state (m + 1)).1.inbox < k := by
                  have hle := (hkeep m hm).2
                  rw [← hst]
                  have hidx_m : indexOf x (r.state m).1.inbox = indexOf x as + 1 := by
                    rw [hmi]; simp [indexOf, hdx]
                  dsimp only; omega
                obtain ⟨m', hm', hev'⟩ :=
                  ih _ hidx_lt (by omega) (fun j hj => hup j (by omega))
                    (by rw [← hst]; exact hmem_as) rfl
                exact hnever ⟨m', by omega, hev'⟩
              · cases hrest
      | input _ | output _ | crash | restart => cases htakes

/-- In a fair steady run, any message in `inbox` at `n ≥ n₀` is eventually delivered (restarting
the process first if it is down). -/
theorem handled_steady {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {n₀ n : Nat} {x : Worker.AppIn Q A W R}
    (hfair : Fair r) (hsteady : Steady r n₀) (hn : n₀ ≤ n) (hx : x ∈ (r.state n).1.inbox) :
    ∃ m, n ≤ m ∧ r.label m = some (.deliver x) := by
  refine Classical.byContradiction fun hnever => ?_
  have hkeep (m : Nat) (hm : n ≤ m) : x ∈ (r.state m).1.inbox := by
    induction m, hm using le_induction with
    | base => exact hx
    | succ m hm ih => exact mem_inbox_of_steady hsteady (by omega) ih fun h => hnever ⟨m, hm, h⟩
  obtain ⟨m_up, hm_up, hup⟩ := steady_up_after hfair hsteady
  let k := max n m_up
  obtain ⟨m, hm, hev⟩ := delivered_steady hfair hsteady (by omega)
    (fun j hj => (hup j (by omega)).1) (hkeep k (Nat.le_max_left _ _))
  exact hnever ⟨m, by omega, hev⟩

/-- All messages present in a finite list in `inbox` at `n ≥ n₀` are eventually delivered. -/
theorem drain_inbox {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {n₀ n : Nat} (hfair : Fair r) (hsteady : Steady r n₀) (hn : n₀ ≤ n) :
    ∀ xs : List (Worker.AppIn Q A W R),
      (∀ x ∈ xs, x ∈ (r.state n).1.inbox) →
      ∃ M, n ≤ M ∧ ∀ x ∈ xs, ∃ m, n ≤ m ∧ m < M ∧ r.label m = some (.deliver x)
  | [], _ => ⟨n, Nat.le_refl n, fun _ h => nomatch h⟩
  | x :: xs, hxs => by
    obtain ⟨m₁, hm₁, hev₁⟩ := handled_steady hfair hsteady hn (hxs x List.mem_cons_self)
    obtain ⟨M₂, hM₂, hrest⟩ := drain_inbox hfair hsteady hn xs
      (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    refine ⟨max (m₁ + 1) M₂, by omega, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨m₁, hm₁, by omega, hev₁⟩
    · obtain ⟨m, hm, hmM, hev⟩ := hrest y hy
      exact ⟨m, hm, by omega, hev⟩

/-- An input arriving at `n ≥ n₀` enters `inbox` and is subsequently delivered. -/
theorem input_delivered {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {n₀ n : Nat} {x : Worker.AppIn Q A W R}
    (hfair : Fair r) (hsteady : Steady r n₀) (hn : n₀ ≤ n) (hx : r.label n = some (.input x)) :
    ∃ m, n < m ∧ r.label m = some (.deliver x) := by
  have hmem : x ∈ (r.state (n + 1)).1.inbox := by
    have hstep := (r.step_some hx).1
    simp only [Process.stepWorld] at hstep
    split at hstep
    · simp only [Option.some.injEq] at hstep; rw [← hstep]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    · cases hstep
  obtain ⟨m, hm, hdel⟩ := handled_steady hfair hsteady (by omega) hmem
  exact ⟨m, by omega, hdel⟩

end SteadyFair

end Assumptions

/-! ## Queue ordering and well-formedness invariants -/

section QueueHelpers

variable {q : Queue W}

private theorem int64_eq_of_toInt {a b : Int64} (h : a.toInt = b.toInt) : a = b :=
  Int64.le_antisymm (Int64.le_iff_toInt_le.mpr (Int.le_of_eq h))
    (Int64.le_iff_toInt_le.mpr (Int.le_of_eq h.symm))

omit [DecidableEq W] in
/-- `q.due` matches a decoded row iff the job is pending and due by `now`. -/
theorem due_matches_iff {now : Int64} {limit : Nat} {x : Row} {j : Job W} (hx : q.ofRow x = some j) :
    ({ q.due now limit with table := q.table } : Scan).matches x = true ↔
      j.status = .pending ∧ j.due_ms ≤ now := by
  constructor
  · intro hm
    unfold Queue.ofRow at hx
    split at hx
    · next id key work dueV status attempts lease every note created runs =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hx
      obtain ⟨w, -, st, hst, rfl⟩ := hx
      simp only [Scan.matches, Scan.conds, Scan.columns, Queue.due, byDue, Cond.holds, Value.compare,
        Status.code, List.all_eq_true, List.mem_append, List.mem_map] at hm
      have hst0 : status = 0 := int64_eq_of_toInt (by
        have h1 := hm (4, Cond.eq (.int 0)) (by simp [List.zip])
        simpa [Cond.holds] using h1)
      have hdue : dueV ≤ now := by
        have h2 := hm (3, Cond.le (.int now)) (by simp)
        have hnot : ¬(now.toInt < dueV.toInt) := by
          simpa [Cond.holds, Value.compare, Int.compare_eq_gt] using h2
        exact Int64.le_iff_toInt_le.mpr (by omega)
      subst hst0
      have : st = .pending := by simpa [Status.ofCode] using hst.symm
      exact ⟨this, hdue⟩
    · cases hx
  · rintro ⟨hp, hd⟩
    exact Queue.due_matches hx hp (Int64.le_iff_toInt_le.mp hd)

omit [DecidableEq W] in
/-- Comparing two pending jobs by `q.due`'s sort order compares `(due_ms, id)` lexicographically. -/
theorem due_before_iff {now : Int64} {limit : Nat} {x y : Row} {jx jy : Job W}
    (hx : q.ofRow x = some jx) (hy : q.ofRow y = some jy)
    (hpx : jx.status = .pending) (hpy : jy.status = .pending) :
    ({ q.due now limit with table := q.table } : Scan).before x y = true ↔
      jx.due_ms < jy.due_ms ∨ (jx.due_ms = jy.due_ms ∧ jx.id ≤ jy.id) := by
  let sc : Scan := { q.due now limit with table := q.table }
  have hrow : ∀ {r : Row} {j : Job W}, q.ofRow r = some j → j.status = .pending →
      sc.sortKey r = [.int 0, .int j.due_ms, .int j.id, .int j.id] := by
    intro r j hr hp
    unfold Queue.ofRow at hr
    split at hr
    · next id key work dueV status attempts lease every note created runs =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hr
      obtain ⟨_, -, st, hst, rfl⟩ := hr
      simp only at hp
      subst hp
      have : status = 0 := by
        unfold Status.ofCode at hst
        split at hst
        · assumption
        · split at hst <;> (try split at hst) <;> (try split at hst) <;> simp at hst
      subst this
      simp [sc, Scan.sortKey, Scan.columns, Queue.due, byDue, Queue.table, Table.keyOf]
    · cases hr
  change sc.before x y = true ↔ _
  have hord : sc.order = .asc := rfl
  simp only [Scan.before, hord, hrow hx hpx, hrow hy hpy, compareRows, Value.compare,
    Ordering.then, bne_iff_ne, ne_eq]
  have h0 : compare (0 : Int64).toInt (0 : Int64).toInt = .eq := rfl
  rw [h0]
  cases hc1 : compare jx.due_ms.toInt jy.due_ms.toInt with
  | lt =>
    have hlt : jx.due_ms < jy.due_ms := Int64.lt_iff_toInt_lt.mpr (Int.compare_eq_lt.mp hc1)
    simp [hlt]
  | gt =>
    have hgt : jy.due_ms.toInt < jx.due_ms.toInt := Int.compare_eq_gt.mp hc1
    have h1 : ¬(jx.due_ms < jy.due_ms) := by rw [Int64.lt_iff_toInt_lt]; omega
    have h2 : jx.due_ms ≠ jy.due_ms := fun h => by rw [h] at hgt; omega
    simp [h1, h2]
  | eq =>
    have heq : jx.due_ms = jy.due_ms := int64_eq_of_toInt (Int.compare_eq_eq.mp hc1)
    simp only [heq, Int64.lt_irrefl, false_or, true_and]
    cases hc2 : compare jx.id.toInt jy.id.toInt with
    | lt =>
      have hle : jx.id ≤ jy.id := Int64.le_iff_toInt_le.mpr (Int.le_of_lt (Int.compare_eq_lt.mp hc2))
      simp [hle]
    | eq =>
      have hid : jx.id = jy.id := int64_eq_of_toInt (Int.compare_eq_eq.mp hc2)
      simp [hid]
    | gt =>
      have hgt : jy.id.toInt < jx.id.toInt := Int.compare_eq_gt.mp hc2
      have hnotle : ¬(jx.id ≤ jy.id) := by rw [Int64.le_iff_toInt_le]; omega
      simp [hnotle]

omit [DecidableEq W] in
/-- **The head of a non-empty `listDue` is the earliest pending job due by `now`.** -/
theorem listDue_head {now : Int64} {limit : Nat} {db : Db} {ids : List Int64} {db' : Db}
    (hlim : 0 < limit) (hdec : AllDecodable q db)
    (hrun : (q.listDue now limit).txn.run db = .ok (ids, db'))
    (hex : ∃ j ∈ q.jobs db, j.status = .pending ∧ j.due_ms ≤ now) :
    ∃ j₀ ∈ q.jobs db, ids.head? = some j₀.id ∧ j₀.status = .pending ∧ j₀.due_ms ≤ now ∧
      ∀ j ∈ q.jobs db, j.status = .pending → j.due_ms ≤ now →
        j₀.due_ms < j.due_ms ∨ (j₀.due_ms = j.due_ms ∧ j₀.id ≤ j.id) := by
  rw [Queue.listDue_txn] at hrun
  obtain ⟨rows, hrows, rfl⟩ := Queue.run_map _ _ hrun
  have ha := Txn.run_single hrows
  obtain ⟨-, hr⟩ := Op.apply_ok _ ha
  let sc : Scan := { q.due now (min limit Scan.limit_max) with table := q.table }
  have hr' : rows = (sc.run (db.rows q.name)).map fun r => [r.getD 0 .null] := hr
  have hsc_lim : 0 < sc.limit := by
    simp only [sc, Queue.due, Scan.limit_max]
    omega
  let filt := (db.rows q.name).filter sc.matches
  let sorted := filt.mergeSort sc.before
  have hperm : sorted.Perm filt := List.mergeSort_perm filt sc.before
  have hpw : sorted.Pairwise (fun a b => sc.before a b = true) :=
    List.pairwise_mergeSort (Sequenced.scan_before_trans sc) (Sequenced.scan_before_total sc) filt
  obtain ⟨j_ex, hj_ex, hp_ex, hd_ex⟩ := hex
  obtain ⟨x_ex, hx_ex, hxj_ex⟩ := Queue.mem_jobs.mp hj_ex
  have hmem_filt : x_ex ∈ filt :=
    List.mem_filter.mpr ⟨hx_ex, (due_matches_iff hxj_ex).mpr ⟨hp_ex, hd_ex⟩⟩
  have hmem_sorted : x_ex ∈ sorted := hperm.mem_iff.mpr hmem_filt
  cases hsorted : sorted with
  | nil => rw [hsorted] at hmem_sorted; cases hmem_sorted
  | cons x₀ xs =>
    have hx₀_filt : x₀ ∈ filt := hperm.mem_iff.mp (hsorted ▸ List.mem_cons_self)
    obtain ⟨hx₀_db, hx₀_m⟩ := List.mem_filter.mp hx₀_filt
    obtain ⟨j₀, hj₀_of⟩ := Option.isSome_iff_exists.mp (hdec x₀ hx₀_db)
    obtain ⟨hp₀, hd₀⟩ := (due_matches_iff hj₀_of).mp hx₀_m
    have hhead_scan : (sc.run (db.rows q.name)).head? = some x₀ := by
      unfold Scan.run
      change (sorted.take sc.limit).head? = some x₀
      rw [hsorted]
      cases hl : sc.limit with
      | zero => omega
      | succ k => rfl
    have hhead_rows : rows.head? = some [x₀.getD 0 .null] := by
      rw [hr', List.head?_map, hhead_scan]
      rfl
    have hhead_ids : (rows.filterMap Queue.rowId).head? = some j₀.id := by
      cases rows with
      | nil => simp at hhead_rows
      | cons r rs =>
        simp only [List.head?_cons, Option.some.injEq] at hhead_rows
        subst hhead_rows
        have hid0 : Queue.rowId [x₀.getD 0 .null] = some j₀.id := by
          have h := Queue.rowId_ofRow hj₀_of
          cases x₀ with
          | nil => cases h
          | cons v vs => cases v <;> simp [Queue.rowId] at h ⊢; exact h
        simp only [List.filterMap_cons, hid0, List.head?_cons]
    refine ⟨j₀, Queue.mem_jobs.mpr ⟨x₀, hx₀_db, hj₀_of⟩, hhead_ids, hp₀, hd₀, fun j hj hp hd => ?_⟩
    obtain ⟨x, hx_db, hxj⟩ := Queue.mem_jobs.mp hj
    have hx_sorted : x ∈ x₀ :: xs := hsorted ▸ hperm.mem_iff.mpr
      (List.mem_filter.mpr ⟨hx_db, (due_matches_iff hxj).mpr ⟨hp, hd⟩⟩)
    rcases List.mem_cons.mp hx_sorted with rfl | hx_xs
    · obtain rfl := Option.some.inj (hj₀_of.symm.trans hxj)
      exact .inr ⟨rfl, Int64.le_refl _⟩
    · rw [hsorted] at hpw
      have hbef := (List.pairwise_cons.mp hpw).1 x hx_xs
      exact (due_before_iff hj₀_of hxj hp₀ hp).mp hbef

omit [DecidableEq W] in
theorem adds_row_mem {enq : Job W → Prop} {op : Op} (hop : q.Adds enq op)
    {db : Db} {r : op.Ret} {db' : Db} (ha : op.apply db = .ok (r, db')) :
    (∀ x ∈ db'.rows q.name, x ∈ db.rows q.name ∨ ∃ j, enq j ∧ x = q.toRow j) ∧
    (∀ x ∈ db.rows q.name, x ∈ db'.rows q.name) := by
  rcases Queue.adds_rows hop ha with hsame | ⟨j, hj, rfl⟩
  · exact ⟨fun x hx => .inl (hsame ▸ hx), fun x hx => hsame ▸ hx⟩
  · have hrows := Queue.rows_other ha rfl
    simp only [Op.writes, ↓reduceIte] at hrows
    change db'.rows q.name = ((Op.insert q.table (q.toRow j)).onRows (db.rows q.name)).2 at hrows
    rcases Op.insert_rows q.table (q.toRow j) (db.rows q.name) with heq | ⟨hperm, -⟩
    · rw [hrows, heq]
      exact ⟨fun x hx => .inl hx, fun x hx => hx⟩
    · rw [hrows]
      refine ⟨fun x hx => ?_, fun x hx => hperm.mem_iff.mpr (List.mem_cons_of_mem _ hx)⟩
      rcases List.mem_cons.mp (hperm.mem_iff.mp hx) with rfl | hx'
      · exact .inr ⟨j, hj, rfl⟩
      · exact .inl hx'

omit [DecidableEq W] in
/-- Every row of `q.name` stays decodable under any transaction that only adds jobs. -/
theorem allDecodable_of_adds {enq : Job W → Prop} {α : Type} {t : Txn α}
    (ht : t.All (q.Adds enq)) {db : Db} {a : α} {db' : Db}
    (hdec : AllDecodable q db) (hrun : t.run db = .ok (a, db')) : AllDecodable q db' :=
  ht.keeps (I := AllDecodable q) (fun _ hop _ _ _ hI ha r hr => by
    rcases (adds_row_mem hop ha).1 r hr with h | ⟨j, -, rfl⟩
    · exact hI r h
    · simp [q.ofRow_toRow]) db a db' hdec hrun

omit [DecidableEq W] in
private theorem update_row_mem {j : Job W} {db : Db} {b : Bool} {db' : Db}
    (h : (q.rows.update j).run db = .ok (b, db')) {x : Row} (hx : x ∈ db'.rows q.name) :
    x ∈ db.rows q.name ∨ x = q.toRow j := by
  have ha := Txn.run_single h
  have hrows := Queue.rows_other ha rfl
  simp only [Op.writes, ↓reduceIte] at hrows
  rw [hrows] at hx
  change x ∈ ((Op.update q.table (q.toRow j)).onRows (db.rows q.name)).2 at hx
  simp only [Op.onRows] at hx
  split at hx
  · exact .inl hx
  · obtain ⟨r, hr, hrx⟩ := List.mem_map.mp hx
    split at hrx
    · exact .inr hrx.symm
    · exact .inl (hrx ▸ hr)

omit [DecidableEq W] in
/-- Every row of `q.name` stays decodable under `q.rows.update`. -/
private theorem allDecodable_update {j : Job W} {db : Db} {b : Bool} {db' : Db}
    (hdec : AllDecodable q db) (h : (q.rows.update j).run db = .ok (b, db')) :
    AllDecodable q db' := by
  intro r hr
  rcases update_row_mem h hr with hmem | rfl
  · exact hdec r hmem
  · simp [q.ofRow_toRow]

omit [DecidableEq W] in
theorem allDecodable_handler (cfg : Jobs.Config) (req : Req) {db : Db} {a : Ans W} {db' : Db}
    (hdec : AllDecodable q db) (hrun : (q.handler cfg req).run db = .ok (a, db')) :
    AllDecodable q db' := by
  cases req with
  | due now limit =>
    simp only [Queue.handler, Query.txn_map] at hrun
    obtain ⟨_, h, -⟩ := Queue.run_map _ _ hrun
    have hdb := (Query.txn_reads (q.listDue now limit)).run h
    exact hdb ▸ hdec
  | claim id now =>
    simp only [Queue.handler] at hrun
    obtain ⟨_, h, -⟩ := Queue.run_map _ _ hrun
    simp only [Queue.claim, Txn.bind_eq] at h
    obtain ⟨r, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv h
    obtain rfl := (TableOf.get_reads _ _).run h₁
    cases r with
    | none => simp at h₂; exact h₂.2 ▸ hdec
    | some j =>
      simp only at h₂
      split at h₂
      · obtain ⟨_, db₂, h₃, h₄⟩ := Txn.run_bind_ok_inv h₂
        simp at h₄
        exact h₄.2 ▸ allDecodable_update hdec h₃
      · simp at h₂; exact h₂.2 ▸ hdec
  | finish now os =>
    simp only [Queue.handler] at hrun
    obtain ⟨_, h, -⟩ := Queue.run_map _ _ hrun
    have hall : ∀ os db res db', AllDecodable q db →
        (q.finishAll cfg now os).run db = .ok (res, db') → AllDecodable q db' := by
      intro os
      induction os with
      | nil => intro db res db' hI hf; simp [Queue.finishAll] at hf; exact hf.2 ▸ hI
      | cons o os ih =>
        intro db res db' hI hf
        simp only [Queue.finishAll, Txn.bind_eq] at hf
        obtain ⟨_, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv hf
        have hdec₁ : AllDecodable q db₁ := by
          simp only [Queue.finish, Txn.bind_eq] at h₁
          obtain ⟨r, db₀, h₀, h'⟩ := Txn.run_bind_ok_inv h₁
          obtain rfl := (TableOf.get_reads _ _).run h₀
          cases r with
          | none => simp at h'; exact h'.2 ▸ hI
          | some j =>
            simp only at h'
            split at h'
            · exact allDecodable_update hI h'
            · simp at h'; exact h'.2 ▸ hI
        obtain ⟨_, db₂, h₃, h₄⟩ := Txn.run_bind_ok_inv h₂
        simp at h₄
        exact h₄.2 ▸ ih db₁ _ db₂ hdec₁ h₃
    exact hall os db _ db' hdec h

omit [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R] in
/-- `AllDecodable` is preserved by `Worker.handler`. -/
theorem allDecodable_preserves {enq : Job W → Prop} {app : Handler Q A}
    (hadds : ∀ c x, (app.txnAt c x).All (q.Adds enq)) (cfg : Worker.Config R) :
    Preserves (Worker.handler cfg q app) (AllDecodable q) := by
  intro c x db a db' hI hrun
  cases x with
  | inl qx =>
    obtain ⟨_, h, -⟩ := Queue.run_map _ _ hrun
    exact allDecodable_of_adds (hadds c qx) hI h
  | inr rx =>
    obtain ⟨_, h, -⟩ := Queue.run_map _ _ hrun
    exact allDecodable_handler cfg.jobs rx hI h

omit [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R] in
/-- `PeriodsFit` is preserved by `Worker.handler` when `app` only adds jobs whose periods fit. -/
theorem periodsFit_preserves {horizon : Int64} {app : Handler Q A}
    (hadds : ∀ c x, (app.txnAt c x).All (q.Adds fun j =>
      j.status = .pending ∧ (0 < j.every_ms → horizon.toInt + j.every_ms.toInt < 2 ^ 63)))
    (cfg : Worker.Config R) :
    Preserves (Worker.handler cfg q app) (PeriodsFit q horizon) := by
  have hst : Queue.Stable (W := W)
      (fun j => 0 < j.every_ms → horizon.toInt + j.every_ms.toInt < 2 ^ 63) :=
    fun _ _ ⟨_, _, _, he, _⟩ h hpos => by rw [he]; exact h (he ▸ hpos)
  intro c x db a db' hI hrun
  cases x with
  | inl qx =>
    obtain ⟨_, h, -⟩ := Queue.run_map _ _ hrun
    exact Queue.fixed_of_adds (fun _ h => h.2) (hadds c qx) db _ db' hI h
  | inr rx =>
    obtain ⟨_, h, -⟩ := Queue.run_map _ _ hrun
    exact Queue.handler_fixed hst cfg.jobs rx db _ db' hI h

omit [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R] in
/-- `KeyUnique` is preserved by `Worker.handler`. -/
theorem keyUnique_preserves {enq : Job W → Prop} {app : Handler Q A}
    (hadds : ∀ c x, (app.txnAt c x).All (q.Adds enq)) (cfg : Worker.Config R) :
    Preserves (Worker.handler cfg q app) q.KeyUnique := by
  intro c x db a db' hU hrun
  have hall : ((Worker.handler cfg q app).txnAt c x).All q.OnTable := by
    cases x with
    | inl qx => exact Txn.All.map _ (Queue.onTable_of_adds (hadds c qx))
    | inr rx => exact Txn.All.map _ (Queue.handler_all q (P := q.OnTable) (fun _ h _ => h) cfg.jobs rx)
  exact Txn.All.unique q.table (i := byKey) (by simp [Queue.table]) rfl hall db a db' hU hrun

omit [DecidableEq W] in
theorem update_other_mem {j : Job W} {db : Db} {b : Bool} {db' : Db}
    (h : (q.rows.update j).run db = .ok (b, db')) {j' : Job W} (hj' : j' ∈ q.jobs db)
    (hne : j'.id ≠ j.id) : j' ∈ q.jobs db' := by
  have ha := Txn.run_single h
  have hrows := Queue.rows_other ha rfl
  simp only [Op.writes, ↓reduceIte] at hrows
  obtain ⟨x, hx, hxj⟩ := Queue.mem_jobs.mp hj'
  refine Queue.mem_jobs.mpr ⟨x, ?_, hxj⟩
  rw [hrows]
  change x ∈ ((Op.update q.table (q.toRow j)).onRows (db.rows q.name)).2
  simp only [Op.onRows]
  split
  · exact hx
  · refine List.mem_map.mpr ⟨x, hx, ?_⟩
    have hnot : q.table.hasKey (q.table.keyOf (q.toRow j)) x = false := by
      have hkey : q.table.keyOf (q.toRow j) = [.int j.id] := rfl
      rw [hkey]
      cases hk : q.table.hasKey [.int j.id] x with
      | false => rfl
      | true => exact absurd ((Queue.hasKey_iff hxj).mp hk) hne
    simp [hnot]

omit [DecidableEq W] in
private theorem update_mem_other_inv {j : Job W} {db : Db} {b : Bool} {db' : Db}
    (h : (q.rows.update j).run db = .ok (b, db')) {j' : Job W} (hj' : j' ∈ q.jobs db')
    (hne : j'.id ≠ j.id) : j' ∈ q.jobs db := by
  obtain ⟨x, hx, hxj⟩ := Queue.mem_jobs.mp hj'
  rcases update_row_mem h hx with hmem | rfl
  · exact Queue.mem_jobs.mpr ⟨x, hmem, hxj⟩
  · have := Option.some.inj ((q.ofRow_toRow j).symm.trans hxj)
    subst this
    exact absurd rfl hne

omit [DecidableEq W] in
private theorem update_mem_same_inv {j : Job W} {db : Db} {b : Bool} {db' : Db}
    (h : (q.rows.update j).run db = .ok (b, db')) {j' : Job W} (hj' : j' ∈ q.jobs db')
    (_heq : j'.id = j.id) : j' = j ∨ j' ∈ q.jobs db := by
  obtain ⟨x, hx, hxj⟩ := Queue.mem_jobs.mp hj'
  rcases update_row_mem h hx with hmem | rfl
  · exact .inr (Queue.mem_jobs.mpr ⟨x, hmem, hxj⟩)
  · exact .inl (Option.some.inj ((q.ofRow_toRow j).symm.trans hxj)).symm

omit [DecidableEq W] in
theorem update_exact_same {j j₀ : Job W} {db : Db} {b : Bool} {db' : Db}
    (hU : q.KeyUnique db)
    (hj₀ : j₀ ∈ q.jobs db) (hid : j.id = j₀.id) (hkey : j.key = j₀.key)
    (h : (q.rows.update j).run db = .ok (b, db')) :
    j ∈ q.jobs db' ∧ ∀ j' ∈ q.jobs db', j'.id = j.id → j' = j := by
  have hb : b = true := Queue.update_writes hU hj₀ hid hkey h
  have huniq : ∀ j' ∈ q.jobs db', j'.id = j.id → j' = j := Queue.update_wrote (hb ▸ h)
  have hmem : j ∈ q.jobs db' := by
    have ha := Txn.run_single (hb ▸ h)
    obtain ⟨-, hr⟩ := Op.apply_ok _ ha
    have hrows := Queue.rows_other ha rfl
    simp only [Op.writes, ↓reduceIte] at hrows
    change true = ((Op.update q.table (q.toRow j)).onRows (db.rows q.name)).1 at hr
    change db'.rows q.name = ((Op.update q.table (q.toRow j)).onRows (db.rows q.name)).2 at hrows
    obtain ⟨x₀, hx₀, hx₀j⟩ := Queue.mem_jobs.mp hj₀
    have hhk : q.table.hasKey (q.table.keyOf (q.toRow j)) x₀ = true :=
      (Queue.hasKey_iff hx₀j).mpr hid.symm
    refine Queue.mem_jobs.mpr ⟨q.toRow j, ?_, q.ofRow_toRow j⟩
    rw [hrows]
    simp only [Op.onRows] at hr ⊢
    split at hr
    · cases hr
    · next hnot =>
      simp only [hnot]
      exact List.mem_map.mpr ⟨x₀, hx₀, by simp [hhk]⟩
  exact ⟨hmem, huniq⟩

omit [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R] in
/-- Once job `k` is given up (`givenUpIn`), it stays given up under every transaction of
`Worker.handler`. -/
theorem givenUp_preserves {enq : Job W → Prop} {app : Handler Q A}
    (hadds : ∀ c x, (app.txnAt c x).All (q.Adds enq)) (cfg : Worker.Config R) (k : Int64) :
    Preserves (Worker.handler cfg q app) (fun db => q.Functional db ∧ givenUpIn q cfg.jobs k db = true) := by
  intro c x db a db' ⟨hF, hgu⟩ hrun
  have hF' : q.Functional db' :=
    (Queue.keeps_beside (fun c x => Queue.keeps_of_adds (hadds c x)) cfg.jobs c x db a db' hF hrun).1
  refine ⟨hF', ?_⟩
  simp only [givenUpIn, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hgu ⊢
  obtain ⟨j, hj, ⟨hid, hst⟩, hsp⟩ := hgu
  cases x with
  | inl qx =>
    obtain ⟨_, h, -⟩ := Queue.run_map _ _ hrun
    have hkept : j ∈ q.jobs db' :=
      (hadds c qx).keeps (I := fun d => j ∈ q.jobs d) (fun _ hop _ _ _ hI ha => by
        obtain ⟨r, hr, hrj⟩ := Queue.mem_jobs.mp hI
        exact Queue.mem_jobs.mpr ⟨r, (adds_row_mem hop ha).2 r hr, hrj⟩) db _ db' hj h
    exact ⟨j, hkept, ⟨hid, hst⟩, hsp⟩
  | inr rx =>
    obtain ⟨_, h, -⟩ := Queue.run_map _ _ hrun
    cases rx with
    | due now limit =>
      simp only [Queue.handler, Query.txn_map] at h
      obtain ⟨_, hd, -⟩ := Queue.run_map _ _ h
      have hdb := (Query.txn_reads (q.listDue now limit)).run hd
      exact ⟨j, hdb ▸ hj, ⟨hid, hst⟩, hsp⟩
    | claim id now =>
      simp only [Queue.handler] at h
      obtain ⟨_, hc, -⟩ := Queue.run_map _ _ h
      by_cases hk : id = k
      · subst hk
        have hstale : ∀ j' ∈ q.jobs db, j'.id = id → j'.status ≠ .pending ∨ now < j'.due_ms := by
          intro j' hj' hid'
          obtain rfl := hF j' hj' j hj (hid'.trans hid.symm)
          exact .inl (by simp [hst])
        obtain ⟨rfl, -⟩ := Queue.claim_stale cfg.jobs hstale hc
        exact ⟨j, hj, ⟨hid, hst⟩, hsp⟩
      · simp only [Queue.claim, Txn.bind_eq] at hc
        obtain ⟨r, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv hc
        obtain ⟨rfl, hget⟩ := Queue.get_mem h₁
        cases r with
        | none => simp at h₂; exact ⟨j, h₂.2 ▸ hj, ⟨hid, hst⟩, hsp⟩
        | some j₀ =>
          obtain ⟨-, hj₀id⟩ := hget j₀ rfl
          simp only at h₂
          split at h₂
          · obtain ⟨_, db₂, h₃, h₄⟩ := Txn.run_bind_ok_inv h₂
            simp at h₄
            have hne : j.id ≠ (cfg.jobs.claimed now j₀).id := by
              have : (cfg.jobs.claimed now j₀).id = j₀.id := (Queue.claimed_same cfg.jobs now j₀).1
              rw [this, hj₀id, hid]; exact Ne.symm hk
            exact ⟨j, h₄.2 ▸ update_other_mem h₃ hj hne, ⟨hid, hst⟩, hsp⟩
          · simp at h₂; exact ⟨j, h₂.2 ▸ hj, ⟨hid, hst⟩, hsp⟩
    | finish now os =>
      simp only [Queue.handler] at h
      obtain ⟨_, hfa, -⟩ := Queue.run_map _ _ h
      have hfin : ∀ os db res db', q.Functional db → j ∈ q.jobs db →
          (q.finishAll cfg.jobs now os).run db = .ok (res, db') → j ∈ q.jobs db' := by
        intro os
        induction os with
        | nil => intro db res db' _ hj' hf; simp [Queue.finishAll] at hf; exact hf.2 ▸ hj'
        | cons o os ih =>
          intro db res db' hFd hj' hf
          simp only [Queue.finishAll, Txn.bind_eq] at hf
          obtain ⟨_, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv hf
          have hF₁ := (Queue.finish_keeps cfg.jobs o.id o.lease now o.verdict db _ db₁ hFd h₁).1
          have hj₁ : j ∈ q.jobs db₁ := by
            simp only [Queue.finish, Txn.bind_eq] at h₁
            obtain ⟨r, db₀, h₀, h'⟩ := Txn.run_bind_ok_inv h₁
            obtain ⟨rfl, hget⟩ := Queue.get_mem h₀
            cases r with
            | none => simp at h'; exact h'.2 ▸ hj'
            | some j₀ =>
              obtain ⟨hj₀, hj₀id⟩ := hget j₀ rfl
              simp only at h'
              split at h'
              · next hcond =>
                have hne : j.id ≠ (cfg.jobs.finished now j₀ o.verdict).id := by
                  have hsame_id : (cfg.jobs.finished now j₀ o.verdict).id = j₀.id :=
                    (Queue.finished_same cfg.jobs now j₀ o.verdict).1
                  intro heq
                  obtain rfl := hFd j hj' j₀ hj₀ (heq.trans hsame_id)
                  rw [hst] at hcond
                  cases hcond.1
                exact update_other_mem h' hj' hne
              · simp at h'; exact h'.2 ▸ hj'
          obtain ⟨_, db₂, h₃, h₄⟩ := Txn.run_bind_ok_inv h₂
          simp at h₄
          exact h₄.2 ▸ ih db₁ _ db₂ hF₁ hj₁ h₃
      exact ⟨j, hfin os db _ db' hF hj hfa, ⟨hid, hst⟩, hsp⟩

/-- Job `k` is either pending or failed with its attempts spent. -/
def StatusForK (q : Queue W) (cfg : Jobs.Config) (k : Int64) (db : Db) : Prop :=
  ∀ j ∈ q.jobs db, j.id = k → j.status = .pending ∨ (j.status = .failed ∧ cfg.spent j = true)

omit [DecidableEq W] in
theorem statusForK_of_adds {enq : Job W → Prop} (henq : ∀ j, enq j → j.status = .pending)
    {α : Type} {t : Txn α} (ht : t.All (q.Adds enq)) (cfg : Jobs.Config) (k : Int64)
    {db : Db} {a : α} {db' : Db} (hS : StatusForK q cfg k db) (hrun : t.run db = .ok (a, db')) :
    StatusForK q cfg k db' :=
  ht.keeps (I := StatusForK q cfg k) (fun _ hop _ _ _ hI ha j hj hid => by
    obtain ⟨r, hr, hrj⟩ := Queue.mem_jobs.mp hj
    rcases (adds_row_mem hop ha).1 r hr with h | ⟨j', hj', rfl⟩
    · exact hI j (Queue.mem_jobs.mpr ⟨r, h, hrj⟩) hid
    · obtain rfl := Option.some.inj ((q.ofRow_toRow j').symm.trans hrj)
      exact .inl (henq j' hj')) db a db' hS hrun

omit [DecidableEq W] in
theorem statusForK_claim (cfg : Jobs.Config) (k id now : Int64) {db : Db} {out : Option (Job W)}
    {db' : Db} (hS : StatusForK q cfg k db) (hrun : (q.claim cfg id now).run db = .ok (out, db')) :
    StatusForK q cfg k db' := by
  simp only [Queue.claim, Txn.bind_eq] at hrun
  obtain ⟨r, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv hrun
  obtain ⟨rfl, hget⟩ := Queue.get_mem h₁
  cases r with
  | none => simp at h₂; exact h₂.2 ▸ hS
  | some j₀ =>
    obtain ⟨hj₀, hj₀id⟩ := hget j₀ rfl
    simp only at h₂
    split at h₂
    · next hcond =>
      obtain ⟨_, db₂, h₃, h₄⟩ := Txn.run_bind_ok_inv h₂
      simp at h₄
      intro j hj hid
      rw [← h₄.2] at hj
      by_cases hne : j.id = (cfg.claimed now j₀).id
      · rcases update_mem_same_inv h₃ hj hne with rfl | hmem
        · unfold Config.claimed
          split
          · next hsp => exact .inr ⟨rfl, hsp⟩
          · exact .inl (by simp [hcond.1])
        · exact hS j hmem hid
      · exact hS j (update_mem_other_inv h₃ hj hne) hid
    · simp at h₂; exact h₂.2 ▸ hS

omit [DecidableEq W] in
theorem statusForK_finishAll (cfg : Jobs.Config) (k now : Int64) :
    ∀ {os : List Outcome} {db : Db} {res : List Bool} {db' : Db},
      (∀ o ∈ os, o.id ≠ k) → StatusForK q cfg k db →
      (q.finishAll cfg now os).run db = .ok (res, db') → StatusForK q cfg k db'
  | [], _, _, _, _, hS, hrun => by simp [Queue.finishAll] at hrun; exact hrun.2 ▸ hS
  | o :: os, db, _, db', hno, hS, hrun => by
    simp only [Queue.finishAll, Txn.bind_eq] at hrun
    obtain ⟨_, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv hrun
    have hne_ok : o.id ≠ k := hno o List.mem_cons_self
    have hS₁ : StatusForK q cfg k db₁ := by
      simp only [Queue.finish, Txn.bind_eq] at h₁
      obtain ⟨r, db₀, h₀, h'⟩ := Txn.run_bind_ok_inv h₁
      obtain ⟨rfl, hget⟩ := Queue.get_mem h₀
      cases r with
      | none => simp at h'; exact h'.2 ▸ hS
      | some j₀ =>
        obtain ⟨-, hj₀id⟩ := hget j₀ rfl
        simp only at h'
        split at h'
        · intro j hj hid
          have hne : j.id ≠ (cfg.finished now j₀ o.verdict).id := by
            have : (cfg.finished now j₀ o.verdict).id = j₀.id :=
              (Queue.finished_same cfg now j₀ o.verdict).1
            rw [this, hj₀id, hid]; exact Ne.symm hne_ok
          exact hS j (update_mem_other_inv h' hj hne) hid
        · simp at h'; exact h'.2 ▸ hS
    obtain ⟨_, db₂, h₃, h₄⟩ := Txn.run_bind_ok_inv h₂
    simp at h₄
    exact h₄.2 ▸ statusForK_finishAll cfg k now (fun x hx => hno x (List.mem_cons_of_mem _ hx)) hS₁ h₃

/-- Whether `db` has a job with id `id`. -/
def hasIdIn (q : Queue W) (id : Int64) (db : Db) : Bool :=
  (q.jobs db).any fun j => j.id == id

/-- Whether `db` has a pending job with id `id` due by `horizon`. -/
def isDueIn (q : Queue W) (horizon : Int64) (id : Int64) (db : Db) : Bool :=
  (q.jobs db).any fun j => j.id == id && j.status == .pending && decide (j.due_ms ≤ horizon)

/-- Weight of one id in `S₀`: `2` if absent, `1` if pending and due by `horizon`, `0` otherwise. -/
def jobWeight (q : Queue W) (horizon : Int64) (db : Db) (id : Int64) : Nat :=
  if !hasIdIn q id db then 2 else if isDueIn q horizon id db then 1 else 0

/-- Total weight over the fixed finite list of settled ids `S₀`. -/
def dbWeight (q : Queue W) (horizon : Int64) (S₀ : List Int64) (db : Db) : Nat :=
  (S₀.map (jobWeight q horizon db)).sum

private theorem int64_lt_add_ofNat {h : Int64} {d : Nat}
    (h0 : 0 ≤ h.toInt) (hd : 0 < d) (hfit : h.toInt + d < 2 ^ 63) :
    h < h + Int64.ofNat d := by
  have hd_int : (Int64.ofNat d).toInt = d := by
    rw [Int64.toInt_ofNat']
    exact Int.bmod_eq_of_le (by simp [Int64.size]) (by simp [Int64.size]; omega)
  rw [Int64.lt_iff_toInt_lt, Int64.toInt_add, hd_int]
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  omega

private theorem int64_lt_add {h d : Int64}
    (h0 : 0 ≤ h.toInt) (hd : 0 < d) (hfit : h.toInt + d.toInt < 2 ^ 63) :
    h < h + d := by
  have hd0 : 0 < d.toInt := by
    have := Int64.lt_iff_toInt_lt.mp hd
    simpa using this
  rw [Int64.lt_iff_toInt_lt, Int64.toInt_add]
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  omega

omit [DecidableEq W] in
theorem jobWeight_of_adds {enq : Job W → Prop} {α : Type} {t : Txn α}
    (ht : t.All (q.Adds enq)) (horizon : Int64) {db : Db} {a : α} {db' : Db}
    (hF : q.Functional db) (hrun : t.run db = .ok (a, db')) (id : Int64) :
    jobWeight q horizon db' id ≤ jobWeight q horizon db id := by
  have hF' : q.Functional db' := (Queue.keeps_of_adds ht db a db' hF hrun).1
  cases hhas : hasIdIn q id db with
  | false =>
    unfold jobWeight
    simp only [hhas, Bool.not_false, ↓reduceIte]
    split
    · omega
    · split <;> omega
  | true =>
    simp only [hasIdIn, List.any_eq_true, beq_iff_eq] at hhas
    obtain ⟨j, hj, hid⟩ := hhas
    have hj' : j ∈ q.jobs db' :=
      ht.keeps (I := fun d => j ∈ q.jobs d) (fun _ hop _ _ _ hI ha => by
        obtain ⟨r, hr, hrj⟩ := Queue.mem_jobs.mp hI
        exact Queue.mem_jobs.mpr ⟨r, (adds_row_mem hop ha).2 r hr, hrj⟩) db a db' hj hrun
    have hhas' : hasIdIn q id db' = true :=
      List.any_eq_true.mpr ⟨j, hj', by simp [hid]⟩
    have hdue_eq : isDueIn q horizon id db' = isDueIn q horizon id db := by
      apply Bool.eq_iff_iff.mpr
      simp only [isDueIn, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      constructor
      · rintro ⟨j₁, hj₁, ⟨hid₁, hst⟩, hd⟩
        have heq := hF' j₁ hj₁ j hj' (hid₁.trans hid.symm)
        subst heq
        exact ⟨j₁, hj, ⟨hid₁, hst⟩, hd⟩
      · rintro ⟨j₁, hj₁, ⟨hid₁, hst⟩, hd⟩
        have heq := hF j₁ hj₁ j hj (hid₁.trans hid.symm)
        subst heq
        exact ⟨j₁, hj', ⟨hid₁, hst⟩, hd⟩
    unfold jobWeight
    have hhas1 : hasIdIn q id db = true := List.any_eq_true.mpr ⟨j, hj, by simp [hid]⟩
    simp [hhas1, hhas', hdue_eq]

omit [DecidableEq W] [DecidableEq R] in
theorem jobWeight_claim_horizon {horizon : Int64} (hfits : Fits cfg horizon)
    {id₀ : Int64} {db : Db} {out : Option (Job W)} {db' : Db}
    (hF : q.Functional db) (hU : q.KeyUnique db)
    (hrun : (q.claim cfg.jobs id₀ horizon).run db = .ok (out, db')) (id : Int64) :
    jobWeight q horizon db' id ≤ jobWeight q horizon db id ∧
      (id = id₀ → isDueIn q horizon id₀ db = true → jobWeight q horizon db' id₀ = 0) := by
  simp only [Queue.claim, Txn.bind_eq] at hrun
  obtain ⟨r, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv hrun
  obtain ⟨rfl, hget⟩ := Queue.get_mem h₁
  cases r with
  | none =>
    simp at h₂
    obtain ⟨-, rfl⟩ := h₂
    refine ⟨Nat.le_refl _, fun hid hdue => ?_⟩
    subst hid
    simp only [isDueIn, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hdue
    obtain ⟨j, hj, ⟨hjid, -⟩, -⟩ := hdue
    obtain ⟨j', hsome⟩ := Queue.get_some h₁ ⟨j, hj, hjid⟩
    cases hsome
  | some j₀ =>
    obtain ⟨hj₀, hj₀id⟩ := hget j₀ rfl
    simp only at h₂
    split at h₂
    · next hcond =>
      obtain ⟨_, db₂, h₃, h₄⟩ := Txn.run_bind_ok_inv h₂
      simp at h₄
      rw [← h₄.2]
      have hsame := Queue.claimed_same cfg.jobs horizon j₀
      have ⟨hmem', huniq'⟩ := update_exact_same hU hj₀ hsame.1 hsame.2.1 h₃
      by_cases hid : id = id₀
      · subst hid
        have hhas' : hasIdIn q id db₂ = true :=
          List.any_eq_true.mpr ⟨cfg.jobs.claimed horizon j₀, hmem', by simp [hsame.1, hj₀id]⟩
        have hdue' : isDueIn q horizon id db₂ = false := by
          cases hd : isDueIn q horizon id db₂ with
          | false => rfl
          | true =>
            simp only [isDueIn, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
            obtain ⟨j', hj', ⟨hj'id, hst'⟩, hd'⟩ := hd
            have hjeq := huniq' j' hj' (by rw [hj'id, hsame.1, hj₀id])
            subst hjeq
            unfold Config.claimed at hst' hd'
            split at hst'
            · simp at hst'
            · next hnot =>
              simp [hnot] at hd'
              have hfit : horizon.toInt + cfg.jobs.lease_ms < 2 ^ 63 := by
                have := hfits.2.2.2.2.2.2; omega
              have hlt : horizon < horizon + Int64.ofNat cfg.jobs.lease_ms :=
                int64_lt_add_ofNat hfits.1 hfits.2.2.2.1 hfit
              rw [Int64.le_iff_toInt_le] at hd'
              rw [Int64.lt_iff_toInt_lt] at hlt
              omega
        have hw0 : jobWeight q horizon db₂ id = 0 := by simp [jobWeight, hhas', hdue']
        exact ⟨by rw [hw0]; exact Nat.zero_le _, fun _ _ => hw0⟩
      · have hne : id ≠ (cfg.jobs.claimed horizon j₀).id := by rw [hsame.1, hj₀id]; exact hid
        have hiff : ∀ j', j'.id = id → (j' ∈ q.jobs db₂ ↔ j' ∈ q.jobs db₁) := fun j' hj' =>
          ⟨fun hm => update_mem_other_inv h₃ hm (hj'.symm ▸ hne),
           fun hm => update_other_mem h₃ hm (hj'.symm ▸ hne)⟩
        have hhas_eq : hasIdIn q id db₂ = hasIdIn q id db₁ := by
          apply Bool.eq_iff_iff.mpr
          simp only [hasIdIn, List.any_eq_true, beq_iff_eq]
          exact ⟨fun ⟨j', hj', hi⟩ => ⟨j', (hiff j' hi).mp hj', hi⟩,
                 fun ⟨j', hj', hi⟩ => ⟨j', (hiff j' hi).mpr hj', hi⟩⟩
        have hdue_eq : isDueIn q horizon id db₂ = isDueIn q horizon id db₁ := by
          apply Bool.eq_iff_iff.mpr
          simp only [isDueIn, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
          exact ⟨fun ⟨j', hj', ⟨hi, h1⟩, h2⟩ => ⟨j', (hiff j' hi).mp hj', ⟨hi, h1⟩, h2⟩,
                 fun ⟨j', hj', ⟨hi, h1⟩, h2⟩ => ⟨j', (hiff j' hi).mpr hj', ⟨hi, h1⟩, h2⟩⟩
        exact ⟨by simp [jobWeight, hhas_eq, hdue_eq], fun h => absurd h hid⟩
    · next hnot =>
      simp at h₂
      obtain ⟨-, rfl⟩ := h₂
      refine ⟨Nat.le_refl _, fun hid hdue => ?_⟩
      subst hid
      simp only [isDueIn, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hdue
      obtain ⟨j, hj, ⟨hjid, hst⟩, hd⟩ := hdue
      obtain rfl := hF j hj j₀ hj₀ (hjid.trans hj₀id.symm)
      exact absurd ⟨hst, hd⟩ hnot

omit [DecidableEq W] [DecidableEq R] in
theorem jobWeight_finish_horizon {horizon : Int64} (hfits : Fits cfg horizon)
    {id₀ lease : Int64} {v : Verdict} {db : Db} {b : Bool} {db' : Db}
    (hU : q.KeyUnique db) (hP : PeriodsFit q horizon db)
    (hrun : (q.finish cfg.jobs id₀ lease horizon v).run db = .ok (b, db')) (id : Int64) :
    jobWeight q horizon db' id ≤ jobWeight q horizon db id := by
  simp only [Queue.finish, Txn.bind_eq] at hrun
  obtain ⟨r, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv hrun
  obtain ⟨rfl, hget⟩ := Queue.get_mem h₁
  cases r with
  | none => simp at h₂; rw [← h₂.2]; exact Nat.le_refl _
  | some j₀ =>
    obtain ⟨hj₀, hj₀id⟩ := hget j₀ rfl
    simp only at h₂
    split at h₂
    · have hsame := Queue.finished_same cfg.jobs horizon j₀ v
      have ⟨hmem', huniq'⟩ := update_exact_same hU hj₀ hsame.1 hsame.2.1 h₂
      by_cases hid : id = id₀
      · subst hid
        have hhas' : hasIdIn q id db' = true :=
          List.any_eq_true.mpr ⟨cfg.jobs.finished horizon j₀ v, hmem', by simp [hsame.1, hj₀id]⟩
        have hdue' : isDueIn q horizon id db' = false := by
          cases hd : isDueIn q horizon id db' with
          | false => rfl
          | true =>
            simp only [isDueIn, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
            obtain ⟨j', hj', ⟨hj'id, hst'⟩, hd'⟩ := hd
            have hjeq := huniq' j' hj' (by rw [hj'id, hsame.1, hj₀id])
            subst hjeq
            cases v with
            | ok =>
              simp only [Config.finished] at hst' hd'
              split at hst'
              · next hev =>
                split at hst'
                · next hlt_max =>
                  simp [hev, hlt_max] at hd'
                  have hlt := int64_lt_add hfits.1 hev (hP j₀ hj₀ hev)
                  rw [Int64.le_iff_toInt_le] at hd'
                  rw [Int64.lt_iff_toInt_lt] at hlt
                  omega
                · simp at hst'
              · simp at hst'
            | fatal _ => simp [Config.finished] at hst'
            | retry _ =>
              simp only [Config.finished] at hst' hd'
              split at hst'
              · simp at hst'
              · next hnot =>
                simp [hnot] at hd'
                have hpow : 1 ≤ 2 ^ (min (j₀.attempts.toInt.toNat - 1) 30) := Nat.one_le_two_pow
                have hbo_pos : 0 < min cfg.jobs.backoff_max_ms
                    (cfg.jobs.backoff_ms * 2 ^ (min (j₀.attempts.toInt.toNat - 1) 30)) := by
                  have hbm := hfits.2.2.2.2.1
                  have hbx := hfits.2.2.2.2.2.1
                  have hmul : 0 < cfg.jobs.backoff_ms * 2 ^ (min (j₀.attempts.toInt.toNat - 1) 30) :=
                    Nat.mul_pos hbm (by omega)
                  omega
                have hbo_le : min cfg.jobs.backoff_max_ms
                    (cfg.jobs.backoff_ms * 2 ^ (min (j₀.attempts.toInt.toNat - 1) 30)) ≤ cfg.jobs.backoff_max_ms :=
                  Nat.min_le_left _ _
                have hfit : horizon.toInt + min cfg.jobs.backoff_max_ms
                    (cfg.jobs.backoff_ms * 2 ^ (min (j₀.attempts.toInt.toNat - 1) 30)) < 2 ^ 63 := by
                  have := hfits.2.2.2.2.2.2; omega
                have hlt : horizon < horizon + cfg.jobs.backoff j₀.attempts :=
                  int64_lt_add_ofNat hfits.1 hbo_pos hfit
                rw [Int64.le_iff_toInt_le] at hd'
                rw [Int64.lt_iff_toInt_lt] at hlt
                omega
        have hw0 : jobWeight q horizon db' id = 0 := by simp [jobWeight, hhas', hdue']
        rw [hw0]; exact Nat.zero_le _
      · have hne : id ≠ (cfg.jobs.finished horizon j₀ v).id := by rw [hsame.1, hj₀id]; exact hid
        have hiff : ∀ j', j'.id = id → (j' ∈ q.jobs db' ↔ j' ∈ q.jobs db₁) := fun j' hj' =>
          ⟨fun hm => update_mem_other_inv h₂ hm (hj'.symm ▸ hne),
           fun hm => update_other_mem h₂ hm (hj'.symm ▸ hne)⟩
        have hhas_eq : hasIdIn q id db' = hasIdIn q id db₁ := by
          apply Bool.eq_iff_iff.mpr
          simp only [hasIdIn, List.any_eq_true, beq_iff_eq]
          exact ⟨fun ⟨j', hj', hi⟩ => ⟨j', (hiff j' hi).mp hj', hi⟩,
                 fun ⟨j', hj', hi⟩ => ⟨j', (hiff j' hi).mpr hj', hi⟩⟩
        have hdue_eq : isDueIn q horizon id db' = isDueIn q horizon id db₁ := by
          apply Bool.eq_iff_iff.mpr
          simp only [isDueIn, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
          exact ⟨fun ⟨j', hj', ⟨hi, h1⟩, h2⟩ => ⟨j', (hiff j' hi).mp hj', ⟨hi, h1⟩, h2⟩,
                 fun ⟨j', hj', ⟨hi, h1⟩, h2⟩ => ⟨j', (hiff j' hi).mpr hj', ⟨hi, h1⟩, h2⟩⟩
        simp [jobWeight, hhas_eq, hdue_eq]
    · simp at h₂; rw [← h₂.2]; exact Nat.le_refl _

omit [DecidableEq W] [DecidableEq R] in
theorem jobWeight_finishAll_horizon {horizon : Int64} (hfits : Fits cfg horizon) :
    ∀ {os : List Outcome} {db : Db} {res : List Bool} {db' : Db},
      q.KeyUnique db → PeriodsFit q horizon db →
      (q.finishAll cfg.jobs horizon os).run db = .ok (res, db') →
      ∀ id, jobWeight q horizon db' id ≤ jobWeight q horizon db id
  | [], _, _, _, _, _, hrun, _ => by simp [Queue.finishAll] at hrun; rw [← hrun.2]; exact Nat.le_refl _
  | o :: os, db, _, db', hU, hP, hrun, id => by
    simp only [Queue.finishAll, Txn.bind_eq] at hrun
    obtain ⟨_, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv hrun
    have hU₁ : q.KeyUnique db₁ := by
      have hon : (q.finish cfg.jobs o.id o.lease horizon o.verdict).All q.OnTable :=
        Queue.finish_all q (P := q.OnTable) (fun _ h _ => h) cfg.jobs o.id o.lease horizon o.verdict
      exact Txn.All.unique q.table (i := byKey) (by simp [Queue.table]) rfl hon db _ db₁ hU h₁
    have hst : Queue.Stable (W := W)
        (fun j => 0 < j.every_ms → horizon.toInt + j.every_ms.toInt < 2 ^ 63) :=
      fun _ _ ⟨_, _, _, he, _⟩ h hpos => by rw [he]; exact h (he ▸ hpos)
    have hP₁ : PeriodsFit q horizon db₁ := Queue.finish_fixed hst cfg.jobs hP h₁
    have hle₁ := jobWeight_finish_horizon hfits hU hP h₁ id
    obtain ⟨_, db₂, h₃, h₄⟩ := Txn.run_bind_ok_inv h₂
    simp at h₄
    rw [← h₄.2]
    exact Nat.le_trans (jobWeight_finishAll_horizon hfits hU₁ hP₁ h₃ id) hle₁

private theorem list_sum_map_le {α : Type} (f g : α → Nat) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl 0
  | x :: xs, h =>
    Nat.add_le_add (h x List.mem_cons_self)
      (list_sum_map_le f g xs fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem list_sum_map_lt {α : Type} (f g : α → Nat) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ g x) → (∃ x ∈ l, f x < g x) →
      (l.map f).sum < (l.map g).sum
  | [], _, ⟨_, h, _⟩ => nomatch h
  | x :: xs, hle, ⟨y, hy, hlt⟩ => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hy with rfl | hy
    · have hrest := list_sum_map_le f g xs fun z hz => hle z (List.mem_cons_of_mem _ hz)
      omega
    · have hx := hle x List.mem_cons_self
      have hrest := list_sum_map_lt f g xs (fun z hz => hle z (List.mem_cons_of_mem _ hz)) ⟨y, hy, hlt⟩
      omega

omit [DecidableEq W] in
theorem dbWeight_le_of_le {horizon : Int64} {S₀ : List Int64} {db db' : Db}
    (h : ∀ id ∈ S₀, jobWeight q horizon db' id ≤ jobWeight q horizon db id) :
    dbWeight q horizon S₀ db' ≤ dbWeight q horizon S₀ db :=
  list_sum_map_le _ _ S₀ h

omit [DecidableEq W] in
theorem dbWeight_lt_of_lt {horizon : Int64} {S₀ : List Int64} {db db' : Db}
    (hle : ∀ id ∈ S₀, jobWeight q horizon db' id ≤ jobWeight q horizon db id)
    {id₀ : Int64} (hmem : id₀ ∈ S₀) (hlt : jobWeight q horizon db' id₀ < jobWeight q horizon db id₀) :
    dbWeight q horizon S₀ db' < dbWeight q horizon S₀ db :=
  list_sum_map_lt _ _ S₀ hle ⟨id₀, hmem, hlt⟩

end QueueHelpers

end Lanes.Db.Jobs.Contract
