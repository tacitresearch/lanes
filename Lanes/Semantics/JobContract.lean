/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.JobsSound
public import Lanes.Db.SequencedSound
public import Lanes.Db.Worker
public import Lanes.Db.WorkerSound
public import Lanes.Semantics.Liveness

/-! # The contract of jobs: a job committed is attempted at least once -/

@[expose] public section

namespace Lanes.Db.Jobs.Contract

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

section Runs

variable {σ : Signature} {sys : System σ} {env : EnvModel σ}

/-- The events a run takes before position `n`. -/
def taken (r : sys.Run env) (n : Nat) : List (Event σ) := (List.range n).filterMap r.event

/-- What the outside `o` remembers at position `n` of a run, if it allowed every input before. -/
def seen {D : Type} (o : Outside σ D) (r : sys.Run env) (n : Nat) : Option D := o.after (taken r n)

end Runs

variable {Q A R : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R]

abbrev Run (cfg : Worker.Config R) (env : EnvModel (Worker.sig Q A W R)) :=
  (Worker.system (Q := Q) (A := A) (W := W) cfg).Run env

variable {cfg : Worker.Config R} {env : EnvModel (Worker.sig Q A W R)}

/-- At position `m` an attempt at a run of job `k` is handed to the adapter. Ids are never
reused, so an attempt at any position is of the job. -/
def Attempted (r : Run cfg env) (k : Int64) (m : Nat) : Prop :=
  ∃ run lease deadline_ms w, r.event m = some (.output (.run run lease deadline_ms w)) ∧ run.job = k

/-- From position `n₀` on the worker does not crash, the process does not restart, no message is
dropped or duplicated, and the worker stays below `2 ^ 64` calls. -/
def Steady (r : Run cfg env) (n₀ : Nat) : Prop :=
  (∀ m, n₀ ≤ m → r.event m ≠ some (.crash ()) ∧ r.event m ≠ some .restart ∧
    (∀ e, r.event m ≠ some (.drop e)) ∧ (∀ e, r.event m ≠ some (.duplicate e))) ∧
  (∀ m, ((r.state m).state ()).nextCall < 2 ^ 64)

/-- No tick passes `horizon`, and one before position `n₀` leaves room before it for a lease and
a wait; from `n₀` on ticks never go back, carry one fresh non-zero process salt, and a tick at or
after every time up to `horizon` comes. -/
def Clock (r : Run cfg env) (n₀ : Nat) (horizon : Int64) : Prop :=
  (∀ m t salt, r.event m = some (.input (.tick t salt)) →
    t ≤ horizon ∧ (m < n₀ → t.toInt + cfg.jobs.lease_ms + cfg.claim_ms ≤ horizon.toInt)) ∧
  (∀ m m' t t' salt salt', n₀ ≤ m → m < m' → r.event m = some (.input (.tick t salt)) →
    r.event m' = some (.input (.tick t' salt')) → t ≤ t') ∧
  (∀ n t, n₀ ≤ n → t ≤ horizon → ∃ m t' salt, n ≤ m ∧ t ≤ t' ∧ r.event m = some (.input (.tick t' salt))) ∧
  (∃ salt₀, 0 < salt₀ ∧
    (∀ m t salt, n₀ ≤ m → r.event m = some (.input (.tick t salt)) → salt = salt₀) ∧
    (∀ m t salt, m < n₀ → r.event m = some (.input (.tick t salt)) → salt ≠ salt₀))

/-- Every limit the worker needs is positive, and every time it computes up to `horizon` fits an
`Int64`. -/
def Fits (cfg : Worker.Config R) (horizon : Int64) : Prop :=
  0 ≤ horizon.toInt ∧
  0 < cfg.jobs.batch_max ∧ 0 < cfg.claim_ms ∧ 0 < cfg.jobs.lease_ms ∧
  0 < cfg.jobs.backoff_ms ∧ 0 < cfg.jobs.backoff_max_ms ∧
  horizon.toInt + cfg.jobs.lease_ms + cfg.claim_ms + cfg.jobs.backoff_max_ms + cfg.attempt_ms < 2 ^ 63

/-- From position `n₀` on, each call of the worker that the worker's step puts out is answered,
committed, under its id, before a tick reaches the worker's time at the step plus `wait_ms`. -/
def StoreCommits (r : Run cfg env) (n₀ : Nat) (wait_ms : Nat) : Prop :=
  ∀ n c, n₀ ≤ n → c.request.isRight → .store c ∈ (r.state (n + 1)).outbox → .store c ∉ (r.state n).outbox →
    ∃ m a, n < m ∧ r.event m = some (.input (.store ⟨c.id, .committed a⟩)) ∧
      ∀ i t salt, n < i → i < m → r.event i = some (.input (.tick t salt)) →
        t < ((r.state (n + 1)).state ()).now_ms + Int64.ofNat wait_ms

/-- From position `n₀` on, each attempt handed to the adapter is answered, as the adapter answers
`unknown` at the attempt's deadline. -/
def Answered (r : Run cfg env) (n₀ : Nat) : Prop :=
  ∀ m run lease deadline_ms w, n₀ ≤ m → r.event m = some (.output (.run run lease deadline_ms w)) →
    ∃ m' reply, m < m' ∧ r.event m' = some (.input (.ran run.job lease reply))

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

private theorem worker_no_stop :
    ∀ ctx (s : Worker.State) (msg : Worker.In Q A W R),
      ((Worker.actor (Q := Q) (A := A) (W := W) cfg).stepAt ctx s msg).2.any Effect.isStop = false := by
  intro ctx s msg
  have heff : ∀ e ∈ (Worker.step (Q := Q) (A := A) (W := W) cfg s msg).2, Effect.isStop e = false := by
    intro e he
    cases msg with
    | tick now salt =>
      simp only [Worker.step, Worker.tick, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨_, rfl⟩ := Worker.flush_effects _ e he; rfl
      · obtain ⟨_, rfl⟩ := Worker.list_effects _ e he; rfl
    | store r =>
      rcases Worker.stored_effects s r e he with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    | ran id lease reply =>
      simp only [Worker.step, Worker.ran] at he
      split at he
      · obtain ⟨_, rfl⟩ := Worker.flushReady_effects _ e he; rfl
      · obtain ⟨_, rfl⟩ := Worker.flushReady_effects _ e he; rfl
    | submit q =>
      simp only [Worker.step, Worker.call, List.mem_singleton] at he
      subst he; rfl
  simp only [List.any_eq_false]
  exact fun e he => by simp [heff e he]

private theorem worker_recover_no_stop :
    ∀ t (s : Worker.State),
      ((Worker.actor (Q := Q) (A := A) (W := W) cfg).recoverAt t s).2.any Effect.isStop = false :=
  fun _ _ => rfl

private theorem mem_outbox_of_steady {r : Run cfg env} {n₀ m : Nat} {out : Worker.Out Q W}
    (hsteady : Steady r n₀) (hm : n₀ ≤ m) (hout : out ∈ (r.state m).outbox)
    (hnot : r.event m ≠ some (.output out)) : out ∈ (r.state (m + 1)).outbox := by
  cases hev : r.event m with
  | none => exact System.Run.step_none hev ▸ hout
  | some ev =>
    have hstep := System.Run.step_some hev
    have hsettle (c : SysState (Worker.system (Q := Q) (A := A) (W := W) cfg))
        (res : Worker.State × List (Worker.Eff Q A W R)) (hc : out ∈ c.outbox) :
        out ∈ (c.settle env () res).outbox := by
      refine SysState.settle_induction (P := fun c' : SysState (Worker.system (Q := Q) (A := A) (W := W) cfg) =>
        out ∈ c'.outbox) hc ?_ fun _ h => h
      intro c' eff _ hc'
      cases eff with
      | emit out' => exact List.mem_append_left _ hc'
      | _ => exact hc'
    have hne : ev ≠ .output out := fun h => hnot (h ▸ hev)
    cases ev with
    | input x => rw [SysState.step_input.mp hstep]; exact hout
    | deliver e => obtain ⟨_, _, hc'⟩ := SysState.step_deliver.mp hstep; rw [hc']; exact hsettle _ _ hout
    | duplicate e => exact absurd hev ((hsteady.1 m hm).2.2.2 e)
    | drop e => exact absurd hev ((hsteady.1 m hm).2.2.1 e)
    | timeout i msg => obtain ⟨_, _, hc'⟩ := SysState.step_timeout.mp hstep; rw [hc']; exact hsettle _ _ hout
    | output out' =>
      obtain ⟨_, hc'⟩ := SysState.step_output.mp hstep
      rw [hc']
      exact (List.mem_erase_of_ne (fun h => hne (by rw [h]))).mpr hout
    | crash i => cases i; exact absurd hev (hsteady.1 m hm).1
    | start i => cases i; obtain ⟨_, _, hc'⟩ := SysState.step_start.mp hstep; rw [hc']; exact hsettle _ _ hout
    | restart => exact absurd hev (hsteady.1 m hm).2.1
    | tick _ => rw [SysState.step_tick.mp hstep]; exact hout

/-- In a fair steady run, an emitted output at `n ≥ n₀` is eventually handed over. -/
theorem output_taken_steady {r : Run cfg env} {n₀ n : Nat} {out : Worker.Out Q W}
    (hfair : r.Fair) (hsteady : Steady r n₀) (hn : n₀ ≤ n) (hout : out ∈ (r.state n).outbox) :
    ∃ m, n ≤ m ∧ r.event m = some (.output out) := by
  refine Classical.byContradiction fun hnever => ?_
  refine hnever (hfair.taken (ob := .output out) (fun m hm => ?_) fun _ _ ⟨_, _, h⟩ => h)
  induction m, hm using le_induction with
  | base => exact hout
  | succ m hm ih =>
    exact mem_outbox_of_steady hsteady (by omega) ih fun hev => hnever ⟨m, hm, hev⟩

private theorem up_of_steady {r : Run cfg env} {n₀ m : Nat}
    (hsteady : Steady r n₀) (hm : n₀ ≤ m) (hup : (r.state m).up () = true) :
    (r.state (m + 1)).up () = true := by
  cases hev : r.event m with
  | none => exact System.Run.step_none hev ▸ hup
  | some ev =>
    have hstep := System.Run.step_some hev
    cases ev with
    | input _ => rw [SysState.step_input.mp hstep]; exact hup
    | deliver e =>
      obtain ⟨_, _, hc'⟩ := SysState.step_deliver.mp hstep
      rw [hc']
      cases e.dst
      rw [SysState.handle, SysState.settle_up_of_running (worker_no_stop (cfg := cfg) _ _ _)]
      exact hup
    | duplicate e => exact absurd hev ((hsteady.1 m hm).2.2.2 e)
    | drop e => exact absurd hev ((hsteady.1 m hm).2.2.1 e)
    | timeout i msg =>
      cases i
      obtain ⟨_, _, hc'⟩ := SysState.step_timeout.mp hstep
      rw [hc', SysState.handle, SysState.settle_up_of_running (worker_no_stop (cfg := cfg) _ _ _)]
      exact hup
    | output _ => obtain ⟨_, hc'⟩ := SysState.step_output.mp hstep; rw [hc']; exact hup
    | crash i => cases i; exact absurd hev (hsteady.1 m hm).1
    | start i =>
      cases i
      obtain ⟨hdown, _, _⟩ := SysState.step_start.mp hstep
      simp [hup] at hdown
    | restart => exact absurd hev (hsteady.1 m hm).2.1
    | tick _ => rw [SysState.step_tick.mp hstep]; exact hup

private theorem step_ahead_steady {r : Run cfg env} {n₀ m : Nat}
    {e : Envelope (Worker.sig Q A W R)}
    (hsteady : Steady r n₀) (hm : n₀ ≤ m) (he : e ∈ (r.state m).net)
    (hup : (r.state (m + 1)).up e.dst = true)
    (hnot : r.event m ≠ some (.deliver e)) :
    e ∈ (r.state (m + 1)).net ∧
      (beforeFirst e (r.state (m + 1)).net).Sublist (beforeFirst e (r.state m).net) := by
  cases hev : r.event m with
  | none =>
    rw [System.Run.step_none hev]
    exact ⟨he, List.Sublist.refl _⟩
  | some ev =>
    have hstep := System.Run.step_some hev
    have hne : ev ≠ .deliver e := fun h => hnot (h ▸ hev)
    cases ev with
    | input x =>
      rw [SysState.step_input.mp hstep]
      exact ⟨List.mem_append_left _ he, by rw [beforeFirst_append he]; exact List.Sublist.refl _⟩
    | deliver x =>
      obtain ⟨hmem, hsub⟩ := SysState.deliver_ahead hstep (fun h => hne (h ▸ rfl)) he hup
      exact ⟨hmem, hsub.trans (List.erase_sublist ..)⟩
    | duplicate x => exact absurd hev ((hsteady.1 m hm).2.2.2 x)
    | drop x => exact absurd hev ((hsteady.1 m hm).2.2.1 x)
    | timeout i msg =>
      obtain ⟨_, _, hc'⟩ := SysState.step_timeout.mp hstep
      rw [hc'] at hup ⊢
      exact SysState.settle_ahead (c := { r.state m with timers := _ }) he hup
    | output _ =>
      obtain ⟨_, hc'⟩ := SysState.step_output.mp hstep
      rw [hc']
      exact ⟨he, List.Sublist.refl _⟩
    | crash i => cases i; exact absurd hev (hsteady.1 m hm).1
    | start i =>
      obtain ⟨_, _, hc'⟩ := SysState.step_start.mp hstep
      rw [hc'] at hup ⊢
      exact SysState.settle_ahead (c := { r.state m with up := _ }) he hup
    | restart => exact absurd hev (hsteady.1 m hm).2.1
    | tick _ =>
      rw [SysState.step_tick.mp hstep]
      exact ⟨he, List.Sublist.refl _⟩

private theorem mem_net_of_steady {r : Run cfg env} {n₀ m : Nat}
    {e : Envelope (Worker.sig Q A W R)}
    (hsteady : Steady r n₀) (hm : n₀ ≤ m) (he : e ∈ (r.state m).net)
    (hnot : r.event m ≠ some (.deliver e)) : e ∈ (r.state (m + 1)).net := by
  cases hev : r.event m with
  | none => exact System.Run.step_none hev ▸ he
  | some ev =>
    have hstep := System.Run.step_some hev
    have hne : ev ≠ .deliver e := fun h => hnot (h ▸ hev)
    cases ev with
    | input _ => rw [SysState.step_input.mp hstep]; exact List.mem_append_left _ he
    | deliver x =>
      obtain ⟨_, _, hc'⟩ := SysState.step_deliver.mp hstep
      rw [hc']
      cases x.dst
      exact SysState.mem_net_settle ((List.mem_erase_of_ne fun h => hne (by rw [h])).mpr he)
        fun _ => worker_no_stop (cfg := cfg) _ _ _
    | duplicate x => exact absurd hev ((hsteady.1 m hm).2.2.2 x)
    | drop x => exact absurd hev ((hsteady.1 m hm).2.2.1 x)
    | timeout i msg =>
      cases i
      obtain ⟨_, _, hc'⟩ := SysState.step_timeout.mp hstep
      rw [hc']
      exact SysState.mem_net_settle (c := { r.state m with timers := _ }) he
        fun _ => worker_no_stop (cfg := cfg) _ _ _
    | output _ => obtain ⟨_, hc'⟩ := SysState.step_output.mp hstep; rw [hc']; exact he
    | crash i => cases i; exact absurd hev (hsteady.1 m hm).1
    | start i =>
      cases i
      obtain ⟨_, _, hc'⟩ := SysState.step_start.mp hstep
      rw [hc']
      exact SysState.mem_net_settle (c := { r.state m with up := _ }) he
        fun _ => worker_recover_no_stop (cfg := cfg) _ _
    | restart => exact absurd hev (hsteady.1 m hm).2.1
    | tick _ => rw [SysState.step_tick.mp hstep]; exact he

/-- In a fair steady run, an envelope in flight at `n ≥ n₀` is eventually delivered. -/
theorem delivered_steady {r : Run cfg env} {n₀ n : Nat}
    {e : Envelope (Worker.sig Q A W R)}
    (hfair : r.Fair) (hsteady : Steady r n₀) (hn : n₀ ≤ n)
    (hup : ∀ m, n ≤ m → (r.state m).up e.dst = true) (he : e ∈ (r.state n).net) :
    ∃ m, n ≤ m ∧ r.event m = some (.deliver e) := by
  induction hk : (beforeFirst e (r.state n).net).length using Nat.strongRecOn generalizing n with
  | _ k ih =>
  refine Classical.byContradiction fun hnever => ?_
  have hnot (m : Nat) (hm : n ≤ m) : r.event m ≠ some (.deliver e) := fun h => hnever ⟨m, hm, h⟩
  have hkeep (m : Nat) (hm : n ≤ m) : e ∈ (r.state m).net ∧
      (beforeFirst e (r.state m).net).Sublist (beforeFirst e (r.state n).net) := by
    induction m, hm using le_induction with
    | base => exact ⟨he, List.Sublist.refl _⟩
    | succ m hm ih =>
      obtain ⟨hmem, hsub⟩ := step_ahead_steady hsteady (by omega) ih.1 (hup (m + 1) (by omega))
        (hnot m hm)
      exact ⟨hmem, hsub.trans ih.2⟩
  have hsame (m : Nat) (hm : n ≤ m) :
      beforeFirst e (r.state m).net = beforeFirst e (r.state n).net := by
    refine (hkeep m hm).2.eq_of_length ?_
    refine Classical.byContradiction fun hlen => ?_
    have hlt := Nat.lt_of_le_of_ne (hkeep m hm).2.length_le hlen
    obtain ⟨m', hm', h⟩ :=
      ih _ (hk ▸ hlt) (by omega) (fun m'' hm'' => hup m'' (by omega)) (hkeep m hm).1 rfl
    exact hnever ⟨m', by omega, h⟩
  have hnext (m : Nat) (hm : n ≤ m) :
      (r.state m).nextOnLink env e = (r.state n).nextOnLink env e := by
    simp only [SysState.nextOnLink, hsame m hm]
  obtain ⟨hwhere, hdst, -⟩ := SysState.nextOnLink_spec (env := env) he
  obtain ⟨m, hm, hev⟩ := hfair.taken (ob := .deliver ((r.state n).nextOnLink env e))
    (fun m hm => by
      obtain ⟨-, hdst', hdel⟩ := SysState.nextOnLink_spec (env := env) (hkeep m hm).1
      rw [hnext m hm] at hdst' hdel
      exact ⟨hdst' ▸ hup m hm, hdel⟩)
    (fun _ _ ⟨_, _, h⟩ => h)
  rcases hwhere with heq | hahead
  · exact hnot m hm (heq ▸ hev)
  · have hx : (r.state n).nextOnLink env e ≠ e := fun h => not_mem_beforeFirst _ (h ▸ hahead)
    obtain ⟨-, hsub⟩ := SysState.deliver_ahead (System.Run.step_some hev) hx (hkeep m hm).1
      (hup (m + 1) (by omega))
    rw [hsame m hm, hsame (m + 1) (by omega)] at hsub
    have := hsub.length_le
    rw [List.length_erase_of_mem hahead] at this
    have hpos := List.length_pos_of_mem hahead
    omega

/-- In a fair steady run, any envelope in flight at `n ≥ n₀` is eventually delivered (starting the
worker first if it is down). -/
theorem handled_steady {r : Run cfg env} {n₀ n : Nat}
    {e : Envelope (Worker.sig Q A W R)}
    (hfair : r.Fair) (hsteady : Steady r n₀) (hn : n₀ ≤ n) (he : e ∈ (r.state n).net) :
    ∃ m, n ≤ m ∧ r.event m = some (.deliver e) := by
  refine Classical.byContradiction fun hnever => ?_
  have hnot (m : Nat) (hm : n ≤ m) : r.event m ≠ some (.deliver e) := fun h => hnever ⟨m, hm, h⟩
  have hkeep (m : Nat) (hm : n ≤ m) : e ∈ (r.state m).net := by
    induction m, hm using le_induction with
    | base => exact he
    | succ m hm ih => exact mem_net_of_steady hsteady (by omega) ih (hnot m hm)
  have hstays (k : Nat) (hk : n ≤ k) (hupk : (r.state k).up () = true) (m : Nat) (hm : k ≤ m) :
      (r.state m).up () = true := by
    induction m, hm using le_induction with
    | base => exact hupk
    | succ m hm ih => exact up_of_steady hsteady (by omega) ih
  by_cases hup : ∃ k, n ≤ k ∧ (r.state k).up () = true
  · obtain ⟨k, hk, hupk⟩ := hup
    cases hdst : e.dst
    obtain ⟨m, hm, h⟩ := delivered_steady hfair hsteady (by omega)
      (fun m hm => hdst ▸ hstays k hk hupk m hm) (hkeep k hk)
    exact hnever ⟨m, by omega, h⟩
  · have hdown (m : Nat) (hm : n ≤ m) : (r.state m).up () = false := by
      simpa using fun h => hup ⟨m, hm, h⟩
    cases hdst : e.dst
    obtain ⟨m, hm, hev⟩ := hfair.taken (ob := .start ())
      (fun m hm => ⟨hdown m hm, List.any_eq_true.mpr ⟨e, hkeep m hm, by simp [hdst]⟩⟩)
      (fun _ _ ⟨_, _, h⟩ => h)
    obtain ⟨-, -, hc'⟩ := SysState.step_start.mp (System.Run.step_some hev)
    have hup' : (r.state (m + 1)).up () = true := by
      rw [hc', SysState.startActor,
        SysState.settle_up_of_running (worker_recover_no_stop (cfg := cfg) _ _)]
      simp
    simp [hdown (m + 1) (by omega)] at hup'

/-- All envelopes present in a finite list at `n ≥ n₀` are eventually delivered (by some `M ≥ n`). -/
theorem drain_envelopes {r : Run cfg env} {n₀ n : Nat}
    (hfair : r.Fair) (hsteady : Steady r n₀) (hn : n₀ ≤ n) :
    ∀ es : List (Envelope (Worker.sig Q A W R)),
      (∀ e ∈ es, e ∈ (r.state n).net) →
      ∃ M, n ≤ M ∧ ∀ e ∈ es, ∃ m, n ≤ m ∧ m < M ∧ r.event m = some (.deliver e)
  | [], _ => ⟨n, Nat.le_refl n, fun _ h => nomatch h⟩
  | e :: es, hes => by
    obtain ⟨m₁, hm₁, hev₁⟩ := handled_steady hfair hsteady hn (hes e List.mem_cons_self)
    obtain ⟨M₂, hM₂, hrest⟩ := drain_envelopes hfair hsteady hn es
      (fun x hx => hes x (List.mem_cons_of_mem _ hx))
    refine ⟨max (m₁ + 1) M₂, by omega, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨m₁, hm₁, by omega, hev₁⟩
    · obtain ⟨m, hm, hmM, hev⟩ := hrest x hx
      exact ⟨m, hm, by omega, hev⟩

/-- An input delivered at `m ≥ n₀` creates an envelope that is subsequently delivered to the worker. -/
theorem input_delivered {r : Run cfg env} {n₀ n : Nat} {x : Worker.In Q A W R}
    (hfair : r.Fair) (hsteady : Steady r n₀) (hn : n₀ ≤ n) (hx : r.event n = some (.input x)) :
    ∃ m, n < m ∧ r.event m = some (.deliver ⟨none, (), x⟩) := by
  have hmem : (⟨none, (), x⟩ : Envelope (Worker.sig Q A W R)) ∈ (r.state (n + 1)).net := by
    have hstep := SysState.step_input.mp (System.Run.step_some hx)
    rw [hstep]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  obtain ⟨m, hm, hdel⟩ := handled_steady hfair hsteady (by omega) hmem
  exact ⟨m, by omega, hdel⟩

end SteadyFair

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
    · next id key work dueV status attempts lease every note runs =>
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
    · next id key work dueV status attempts lease every note runs =>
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
private theorem adds_row_mem {enq : Job W → Prop} {op : Op} (hop : q.Adds enq op)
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
private theorem update_other_mem {j : Job W} {db : Db} {b : Bool} {db' : Db}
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
private theorem update_exact_same {j j₀ : Job W} {db : Db} {b : Bool} {db' : Db}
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
                simp [hev] at hd'
                have hlt := int64_lt_add hfits.1 hev (hP j₀ hj₀ hev)
                rw [Int64.le_iff_toInt_le] at hd'
                rw [Int64.lt_iff_toInt_lt] at hlt
                omega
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

/-! ## World, RPC, call-id, and committed-call invariants -/

section WorldInvs

variable {D S E : Type} {clients : Outside (Worker.sig Q A W R) D} {dbcfg : Db.Config}
  {q : Queue W} {app : Handler Q A} {start : Db}
  {svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E} {event : Q → Option E}
  {ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx app.ids)}

/-- An application whose transactions only add pending jobs whose schedule periods fit `horizon`. -/
def AddsReady (q : Queue W) (horizon : Int64) (app : Handler Q A) : Prop :=
  ∀ c x, (app.txnAt c x).All (q.Adds fun j =>
    j.status = .pending ∧ (0 < j.every_ms → horizon.toInt + j.every_ms.toInt < 2 ^ 63))

omit [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R] in
theorem addsReady_pending {horizon : Int64} (h : AddsReady q horizon app) :
    ∀ c x, (app.txnAt c x).All (q.Adds fun j => j.status = .pending) :=
  fun c x => (h c x).mono fun _ ha => by
    rcases ha with ha | ha | ⟨j, hj, rfl⟩
    · exact .inl ha
    · exact .inr (.inl ha)
    · exact .inr (.inr ⟨j, hj.1, rfl⟩)

omit [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R] in
theorem addsReady_periods {horizon : Int64} (h : AddsReady q horizon app) :
    ∀ c x, (app.txnAt c x).All (q.Adds fun j => 0 < j.every_ms → horizon.toInt + j.every_ms.toInt < 2 ^ 63) :=
  fun c x => (h c x).mono fun _ ha => by
    rcases ha with ha | ha | ⟨j, hj, rfl⟩
    · exact .inl ha
    · exact .inr (.inl ha)
    · exact .inr (.inr ⟨j, hj.2, rfl⟩)

private theorem taken_succ {σ : Signature} {sys : System σ} {env : EnvModel σ}
    (r : sys.Run env) (n : Nat) :
    taken r (n + 1) = match r.event n with
      | none => taken r n
      | some ev => taken r n ++ [ev] := by
  simp only [taken, List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  cases r.event n <;> simp

private theorem seen_step {σ : Signature} {sys : System σ} {env : EnvModel σ} {D' : Type}
    {o : Outside σ D'} {r : sys.Run env} {n : Nat} {d d' : D'}
    (h1 : seen o r n = some d) (h2 : seen o r (n + 1) = some d') :
    match r.event n with
    | none => d' = d
    | some ev => o.see d ev = some d' := by
  simp only [seen, taken_succ] at h2
  cases hev : r.event n with
  | none =>
    simp only [hev] at h2
    exact Option.some.inj (h2.symm.trans h1)
  | some ev =>
    simp only [hev, Outside.after_concat] at h2
    simp only [seen] at h1
    rw [h1] at h2
    simpa using h2

/-- What every transaction keeps, beside the worker, holds of every database the store may hold
at every position of a run. -/
theorem holds_seen {I : Db → Prop} (hI : Preserves (Worker.handler cfg q app) I) (hstart : I start)
    {r : Run cfg env} {n : Nat}
    {d : (D × Db.State (Q ⊕ Req) (A ⊕ Ans W)) × Rpc.State S}
    (hseen : seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n = some d) :
    Db.Holds (Worker.handler cfg q app) ctxs I d.1.2 :=
  Outside.after_invariant _ (fun _ => True) (fun d => Db.Holds (Worker.handler cfg q app) ctxs I d.1.2)
    (fun w hw w' hw' => by
      simp only [Worker.world, Outside.both, Db.outside, List.mem_singleton] at hw
      subst hw
      exact World.expand_inv hI _ _ hstart w' hw')
    (fun _ _ _ hd hallow => Worker.holds_allow hI hallow hd)
    (fun _ out hd _ => Worker.holds_observe hI out hd) (fun _ _ => trivial) hseen

private theorem seen_store_after {r : Run cfg env} {n : Nat}
    {d : (D × Db.State (Q ⊕ Req) (A ⊕ Ans W)) × Rpc.State S}
    (hseen : seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n = some d) :
    ∃ evs, (Db.outside dbcfg (Worker.handler cfg q app) start (Worker.storePort (R := R)) ctxs).after evs = some d.1.2 :=
  ⟨_, (Outside.after_both _ _ _ (Outside.after_both _ _ _ hseen).1).2⟩

private theorem store_worlds_ne_nil {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)}
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n)) (n : Nat) :
    (store n).worlds ≠ [] := by
  obtain ⟨d, hseen, hd⟩ := Option.map_eq_some_iff.mp (hstore n)
  rw [← hd]
  obtain ⟨evs, hevs⟩ := seen_store_after hseen
  exact Db.worlds_ne_nil dbcfg (Worker.storePort (R := R)) hevs

private theorem db_invs {horizon : Int64} (hready : StartReady q horizon start)
    (hadds : AddsReady q horizon app) {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)}
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n)) (n : Nat) :
    ∀ w ∈ (store n).worlds, ∀ w' ∈ w.expand (Worker.handler cfg q app) ctxs w.fuel,
      q.Functional w'.db ∧ q.KeyUnique w'.db ∧ AllDecodable q w'.db ∧ PeriodsFit q horizon w'.db := by
  obtain ⟨d, hseen, hd⟩ := Option.map_eq_some_iff.mp (hstore n)
  rw [← hd]
  have hF := holds_seen (I := q.Functional) (fun c x db a db' hI hrun =>
    (Queue.keeps_beside (fun c x => Queue.keeps_of_adds (hadds c x)) cfg.jobs c x db a db' hI hrun).1)
    hready.1 hseen
  have hU := holds_seen (keyUnique_preserves hadds cfg) hready.2.1 hseen
  have hD := holds_seen (allDecodable_preserves hadds cfg) hready.2.2.1 hseen
  have hP := holds_seen (periodsFit_preserves hadds cfg) hready.2.2.2.2 hseen
  exact fun w hw w' hw' => ⟨hF w hw w' hw', hU w hw w' hw', hD w hw w' hw', hP w hw w' hw'⟩

private theorem world_step_store {r : Run cfg env} {m : Nat}
    {d d' : (D × Db.State (Q ⊕ Req) (A ⊕ Ans W)) × Rpc.State S}
    (h1 : seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r m = some d)
    (h2 : seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r (m + 1) = some d') :
    match r.event m with
    | none => d'.1.2 = d.1.2 ∧ d'.2 = d.2
    | some (.input (.store rep)) =>
      d.1.2.allow (Worker.handler cfg q app) ctxs rep = some d'.1.2 ∧ d'.2 = d.2
    | some (.input (.ran id lease _)) =>
      d'.1.2 = d.1.2 ∧ Worker.attemptNumber id lease ∈ d.2.pending ∧
        d'.2.pending = d.2.pending.erase (Worker.attemptNumber id lease)
    | some (.input (.tick _ _)) => d'.1.2 = d.1.2 ∧ d'.2 = d.2
    | some (.input (.submit _)) => d'.1.2 = d.1.2 ∧ d'.2.pending = d.2.pending
    | some (.output (.store c)) => d'.1.2 = d.1.2.observe dbcfg c ∧ d'.2 = d.2
    | some (.output (.run run lease _ _)) =>
      d'.1.2 = d.1.2 ∧ d'.2.pending = Worker.attemptNumber run.job lease :: d.2.pending
    | some (.deliver _) | some (.crash _) | some (.start _) | some .restart | some (.drop _)
    | some (.duplicate _) | some (.timeout _ _) | some (.tick _) => d'.1.2 = d.1.2 ∧ d'.2 = d.2 := by
  have hs := seen_step h1 h2
  cases hev : r.event m with
  | none =>
    simp only [hev] at hs
    subst hs; exact ⟨rfl, rfl⟩
  | some ev =>
    simp only [hev] at hs
    cases ev with
    | input x =>
      cases x with
      | store rep =>
        simp only [Outside.see, Worker.world, Outside.both, Worker.isStored, Worker.isClient,
          Db.outside, Worker.storePort, ↓reduceIte, Bool.false_eq_true, Option.map_eq_some_iff,
          Option.bind_some] at hs
        obtain ⟨_, ⟨s'', hs'', rfl⟩, rfl⟩ := hs
        exact ⟨hs'', rfl⟩
      | ran id lease reply =>
        simp only [Outside.see, Worker.world, Outside.both, Worker.isStored, Bool.false_eq_true,
          ↓reduceIte, Option.map_eq_some_iff, Rpc.outside, Worker.runPort] at hs
        obtain ⟨rs', hrs', rfl⟩ := hs
        split at hrs'
        · next hmem =>
          cases reply with
          | unknown =>
            simp only [Option.some.injEq] at hrs'
            subst hrs'
            exact ⟨rfl, hmem, rfl⟩
          | answer a =>
            obtain ⟨sv', -, rfl⟩ := Option.map_eq_some_iff.mp hrs'
            exact ⟨rfl, hmem, rfl⟩
        · cases hrs'
      | tick t salt =>
        simp only [Outside.see, Worker.world, Outside.both, Worker.isStored, Worker.isClient,
          ↓reduceIte, Option.map_eq_some_iff] at hs
        obtain ⟨_, ⟨_, -, rfl⟩, rfl⟩ := hs
        exact ⟨rfl, rfl⟩
      | submit qx =>
        simp only [Outside.see, Worker.world, Outside.both, Worker.isStored, Worker.isClient] at hs
        cases heq : event qx with
        | none =>
          simp only [heq, Option.isNone_none, ↓reduceIte, Option.map_eq_some_iff] at hs
          obtain ⟨_, ⟨_, -, rfl⟩, rfl⟩ := hs
          exact ⟨rfl, rfl⟩
        | some e =>
          simp only [heq, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
            Option.map_eq_some_iff, Rpc.outside, Worker.runPort] at hs
          obtain ⟨rs', hrs', rfl⟩ := hs
          obtain ⟨_, -, rfl⟩ := hrs'
          exact ⟨rfl, rfl⟩
    | output out =>
      cases out with
      | store c =>
        simp only [Outside.see, Worker.world, Outside.both, Db.outside, Worker.storePort,
          Rpc.outside, Worker.runPort, Option.some.injEq] at hs
        subst hs; exact ⟨rfl, rfl⟩
      | run run lease dl w =>
        simp only [Outside.see, Worker.world, Outside.both, Db.outside, Worker.storePort,
          Rpc.outside, Worker.runPort, Option.some.injEq] at hs
        subst hs; exact ⟨rfl, rfl⟩
    | deliver _ | crash _ | start _ | restart | drop _ | duplicate _ | timeout _ _ | tick _ =>
      simp only [Outside.see, Option.some.injEq] at hs
      subst hs; exact ⟨rfl, rfl⟩

private theorem worker_performAll_emits (c : SysState (Worker.system (Q := Q) (A := A) (W := W) cfg))
    {effs : List (Effect (Worker.sig Q A W R) ())}
    (heffs : ∀ e ∈ effs, ∃ o, e = .emit o) :
    c.performAll () effs = { c with outbox := c.outbox ++ Effect.emits effs } := by
  induction effs generalizing c with
  | nil => simp [SysState.performAll, Effect.emits]
  | cons e es ih =>
    obtain ⟨o, rfl⟩ := heffs e (List.mem_cons_self ..)
    rw [SysState.performAll_cons, ih _ (fun x hx => heffs x (List.mem_cons_of_mem _ hx))]
    simp [SysState.perform, Effect.emits, List.append_assoc]

private theorem worker_handle_eq (c : SysState (Worker.system (Q := Q) (A := A) (W := W) cfg))
    (msg : Worker.In Q A W R) (sender : Sender (Worker.sig Q A W R).Id) :
    c.handle env () msg sender =
      { c with
        state := update c.state () (Worker.step cfg (c.state ()) msg).1
        outbox := c.outbox ++ Effect.emits (Worker.step cfg (c.state ()) msg).2 } := by
  have heffs : ∀ e ∈ (Worker.step (Q := Q) (A := A) (W := W) cfg (c.state ()) msg).2, ∃ o, e = .emit o := by
    intro e he
    cases msg with
    | tick _ _ =>
      simp only [Worker.step, Worker.tick, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨o, rfl⟩ := Worker.flush_effects _ e he; exact ⟨.store o, rfl⟩
      · obtain ⟨o, rfl⟩ := Worker.list_effects _ e he; exact ⟨.store o, rfl⟩
    | store rep =>
      rcases Worker.stored_effects _ rep e he with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    | ran _ _ _ =>
      simp only [Worker.step, Worker.ran] at he
      split at he
      · obtain ⟨o, rfl⟩ := Worker.flushReady_effects _ e he; exact ⟨.store o, rfl⟩
      · obtain ⟨o, rfl⟩ := Worker.flushReady_effects _ e he; exact ⟨.store o, rfl⟩
    | submit _ =>
      simp only [Worker.step, Worker.call, List.mem_singleton] at he
      subst he; exact ⟨_, rfl⟩
  have hnostop : ((Worker.step (Q := Q) (A := A) (W := W) cfg (c.state ()) msg).2).any Effect.isStop = false := by
    simp only [List.any_eq_false]
    intro e he
    obtain ⟨o, rfl⟩ := heffs e he
    simp [Effect.isStop]
  simp only [SysState.handle, SysState.settle, Worker.system, Worker.actor, hnostop,
    Bool.false_eq_true, ↓reduceIte]
  exact worker_performAll_emits _ heffs

/-- The worker has no timers in any reachable state. -/
private theorem worker_timers_nil {r : Run cfg env} (m : Nat) :
    (r.state m).timers () = [] := by
  induction m with
  | zero =>
    rw [r.init]
    simp [SysState.init, SysState.startActor, SysState.settle, SysState.performAll,
      SysState.blank, Worker.system, Worker.actor]
  | succ m ih =>
    cases hev : r.event m with
    | none => rw [System.Run.step_none hev]; exact ih
    | some ev =>
      have hst := System.Run.step_some hev
      cases ev with
      | input x => rw [SysState.step_input.mp hst]; exact ih
      | output out => rw [(SysState.step_output.mp hst).2]; exact ih
      | drop e => rw [(SysState.step_drop.mp hst).2.2]; exact ih
      | tick _ => rw [SysState.step_tick.mp hst]; exact ih
      | restart =>
        rw [(SysState.step_restart.mp hst).2]
        simp [SysState.init, SysState.startActor, SysState.settle, SysState.performAll,
          SysState.blank, Worker.system, Worker.actor]
      | timeout i msg =>
        obtain ⟨-, hm, -⟩ := SysState.step_timeout.mp hst
        cases i; rw [ih] at hm; cases hm
      | crash i =>
        cases i
        obtain ⟨-, -, hc'⟩ := SysState.step_crash.mp hst
        rw [hc']
        simp [SysState.down, update]
      | start i =>
        cases i
        obtain ⟨-, -, hc'⟩ := SysState.step_start.mp hst
        rw [hc']
        simp [SysState.startActor, SysState.settle, SysState.performAll,
          Worker.system, Worker.actor, ih]
      | deliver e =>
        obtain ⟨-, -, hc'⟩ := SysState.step_deliver.mp hst
        rcases e with ⟨src, dst, msg⟩
        cases dst
        rw [hc', worker_handle_eq]
        exact ih
      | duplicate e =>
        obtain ⟨-, -, -, hc'⟩ := SysState.step_duplicate.mp hst
        rcases e with ⟨src, dst, msg⟩
        cases dst
        rw [hc', worker_handle_eq]
        exact ih

/-- What `Worker.step` puts in `net` and `outbox` on `.deliver`. -/
private theorem worker_deliver_state {r : Run cfg env} {m : Nat} {e : Envelope (Worker.sig Q A W R)}
    (hev : r.event m = some (.deliver e)) :
    e ∈ (r.state m).net ∧
    ((r.state (m + 1)).state ()) = (Worker.step cfg ((r.state m).state ()) e.msg).1 ∧
    (r.state (m + 1)).net = (r.state m).net.erase e ∧
    (r.state (m + 1)).outbox = (r.state m).outbox ++
      Effect.emits (Worker.step cfg ((r.state m).state ()) e.msg).2 := by
  have hst := System.Run.step_some hev
  obtain ⟨-, hdel, hc'⟩ := SysState.step_deliver.mp hst
  have hmem := SysState.mem_of_deliverable hdel
  rcases e with ⟨src, dst, msg⟩
  cases dst
  rw [hc', worker_handle_eq]
  exact ⟨hmem, by simp [update], rfl, rfl⟩

/-- What `Worker.step` puts in `net` and `outbox` on `.duplicate`. -/
private theorem worker_duplicate_state {r : Run cfg env} {m : Nat} {e : Envelope (Worker.sig Q A W R)}
    (hev : r.event m = some (.duplicate e)) :
    e ∈ (r.state m).net ∧
    ((r.state (m + 1)).state ()) = (Worker.step cfg ((r.state m).state ()) e.msg).1 ∧
    (r.state (m + 1)).net = (r.state m).net ∧
    (r.state (m + 1)).outbox = (r.state m).outbox ++
      Effect.emits (Worker.step cfg ((r.state m).state ()) e.msg).2 := by
  have hst := System.Run.step_some hev
  obtain ⟨-, -, hdel, hc'⟩ := SysState.step_duplicate.mp hst
  have hmem := SysState.mem_of_deliverable hdel
  rcases e with ⟨src, dst, msg⟩
  cases dst
  rw [hc', worker_handle_eq]
  exact ⟨hmem, by simp [update], rfl, rfl⟩

/-- What `r.state (m + 1)` looks like on `.crash ()`. -/
private theorem worker_crash_state {r : Run cfg env} {m : Nat}
    (hev : r.event m = some (.crash ())) :
    ((r.state (m + 1)).state ()) = ((r.state m).state ()) ∧
    (∀ e ∈ (r.state (m + 1)).net, e ∈ (r.state m).net) ∧
    (r.state (m + 1)).outbox = (r.state m).outbox := by
  have hst := System.Run.step_some hev
  obtain ⟨-, -, hc'⟩ := SysState.step_crash.mp hst
  rw [hc']
  refine ⟨rfl, fun e he => ?_, rfl⟩
  exact (List.mem_filter.mp he).1

/-- What `r.state (m + 1)` looks like on `.start ()`. -/
private theorem worker_start_state {r : Run cfg env} {m : Nat}
    (hev : r.event m = some (.start ())) :
    ((r.state (m + 1)).state ()) =
      { now_ms := ((r.state m).state ()).now_ms, nextCall := ((r.state m).state ()).nextCall, salt := ((r.state m).state ()).salt } ∧
    (r.state (m + 1)).net = (r.state m).net ∧
    (r.state (m + 1)).outbox = (r.state m).outbox := by
  have hst := System.Run.step_some hev
  obtain ⟨-, -, hc'⟩ := SysState.step_start.mp hst
  rw [hc']
  simp [SysState.startActor, SysState.settle, SysState.performAll,
    Worker.system, Worker.actor, update]

/-- What `r.state (m + 1)` looks like on `.restart`. -/
private theorem worker_restart_state {r : Run cfg env} {m : Nat}
    (hev : r.event m = some .restart) :
    ((r.state (m + 1)).state ()) = {} ∧
    (r.state (m + 1)).net = [] ∧
    (r.state (m + 1)).outbox = [] := by
  have hst := System.Run.step_some hev
  rw [(SysState.step_restart.mp hst).2]
  simp [SysState.init, SysState.startActor, SysState.settle, SysState.performAll,
    SysState.blank, Worker.system, Worker.actor]

/-! ### No `.ran` for `k` without an attempt -/

/-- No outcome for `k` anywhere in the worker, network, outbox, or store. -/
private def NoOutcomeForK (cfg : Worker.Config R) (q : Queue W) (app : Handler Q A)
    (ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx app.ids)) (k : Int64)
    (c : SysState (Worker.system (Q := Q) (A := A) (W := W) cfg))
    (d : (D × Db.State (Q ⊕ Req) (A ⊕ Ans W)) × Rpc.State S) : Prop :=
  (∀ call ∈ d.2.pending, (Worker.attemptOf call).1 ≠ k) ∧
  (∀ e ∈ c.net, ∀ lease reply, e.msg ≠ .ran k lease reply) ∧
  (∀ o ∈ (c.state ()).answers, o.id ≠ k) ∧
  (∀ o ∈ (c.state ()).sent, o.id ≠ k) ∧
  (∀ sc, Worker.Out.store sc ∈ c.outbox →
    ∀ now os, sc.request = .inr (.finish now os) → ∀ o ∈ os, o.id ≠ k) ∧
  (∀ w ∈ d.1.2.worlds, ∀ w' ∈ w.expand (Worker.handler cfg q app) ctxs w.fuel,
    StatusForK q cfg.jobs k w'.db ∧
    (∀ sc ∈ w'.pending ++ w'.lost, ∀ now os, sc.request = .inr (.finish now os) → ∀ o ∈ os, o.id ≠ k))

private theorem flush_no_k {s : Worker.State} {k : Int64}
    (ha : ∀ o ∈ s.answers, o.id ≠ k) (hs : ∀ o ∈ s.sent, o.id ≠ k) :
    (∀ o ∈ (Worker.flush (Q := Q) (A := A) (W := W) cfg s).1.answers, o.id ≠ k) ∧
    (∀ o ∈ (Worker.flush (Q := Q) (A := A) (W := W) cfg s).1.sent, o.id ≠ k) ∧
    (∀ sc, Effect.emit (Worker.Out.store sc) ∈ (Worker.flush (Q := Q) (A := A) (W := W) cfg s).2 →
      ∀ now os, sc.request = .inr (.finish now os) → ∀ o ∈ os, o.id ≠ k) := by
  unfold Worker.flush
  split
  · exact ⟨ha, hs, by simp⟩
  · refine ⟨fun o ho => ha o (List.mem_of_mem_drop ho),
      fun o ho => ha o (List.mem_of_mem_take ho), fun sc hsc now os hreq o ho => ?_⟩
    simp only [Worker.call, List.mem_singleton, Effect.emit.injEq, Worker.Out.store.injEq] at hsc
    subst hsc
    simp only [Sum.inr.injEq, Req.finish.injEq] at hreq
    exact ha o (List.mem_of_mem_take (hreq.2 ▸ ho))

private theorem flushReady_no_k {s : Worker.State} {k : Int64}
    (ha : ∀ o ∈ s.answers, o.id ≠ k) (hs : ∀ o ∈ s.sent, o.id ≠ k) :
    (∀ o ∈ (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s).1.answers, o.id ≠ k) ∧
    (∀ o ∈ (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s).1.sent, o.id ≠ k) ∧
    (∀ sc, Effect.emit (Worker.Out.store sc) ∈ (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s).2 →
      ∀ now os, sc.request = .inr (.finish now os) → ∀ o ∈ os, o.id ≠ k) := by
  unfold Worker.flushReady
  split
  · exact flush_no_k ha hs
  · exact ⟨ha, hs, by simp⟩

private theorem claimNext_no_k {s : Worker.State} {k : Int64}
    (ha : ∀ o ∈ s.answers, o.id ≠ k) (hs : ∀ o ∈ s.sent, o.id ≠ k) :
    (∀ o ∈ (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s).1.answers, o.id ≠ k) ∧
    (∀ o ∈ (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s).1.sent, o.id ≠ k) ∧
    (∀ sc, Effect.emit (Worker.Out.store sc) ∈ (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s).2 →
      ∀ now os, sc.request = .inr (.finish now os) → ∀ o ∈ os, o.id ≠ k) := by
  unfold Worker.claimNext
  split
  · split
    · exact ⟨ha, hs, by simp⟩
    · refine ⟨ha, hs, fun sc hsc now os hreq => ?_⟩
      simp [Worker.call] at hsc; subst hsc; cases hreq
  · exact ⟨ha, hs, by simp⟩

omit [DecidableEq A] [DecidableEq W] [DecidableEq R] in
private theorem mem_world_effects_full {w w' : Db.World (Q ⊕ Req) (A ⊕ Ans W)}
    (he : w' ∈ w.effects (Worker.handler cfg q app) ctxs) :
    (∃ c ∈ w.pending, ∃ ctx ∈ ctxs c, ∃ a db,
      ((Worker.handler cfg q app).txnAt ctx c.request).run w.db = .ok (a, db) ∧
      w' = { w with db, pending := w.pending.erase c, done := w.done ++ [(c.id, a)] }) ∨
    (∃ c ∈ w.lost, ∃ ctx ∈ ctxs c, ∃ a db,
      ((Worker.handler cfg q app).txnAt ctx c.request).run w.db = .ok (a, db) ∧
      w' = { w with db, lost := w.lost.erase c }) := by
  simp only [World.effects, List.mem_append, List.mem_flatMap] at he
  rcases he with ⟨x, hx, he⟩ | ⟨x, hx, he⟩
  · obtain ⟨ctx, hctx, hrun⟩ := List.mem_filterMap.mp he
    obtain ⟨⟨a, db⟩, hopt, rfl⟩ := Option.map_eq_some_iff.mp hrun
    cases hr : ((Worker.handler cfg q app).txnAt ctx x.request).run w.db with
    | error _ => simp [hr, Except.toOption] at hopt
    | ok p =>
      simp only [hr, Except.toOption, Option.some.injEq] at hopt
      exact .inl ⟨x, hx, ctx, hctx, a, db, by rw [← hopt]; exact hr, rfl⟩
  · obtain ⟨ctx, hctx, hrun⟩ := List.mem_filterMap.mp he
    obtain ⟨⟨a, db⟩, hopt, rfl⟩ := Option.map_eq_some_iff.mp hrun
    cases hr : ((Worker.handler cfg q app).txnAt ctx x.request).run w.db with
    | error _ => simp [hr, Except.toOption] at hopt
    | ok p =>
      simp only [hr, Except.toOption, Option.some.injEq] at hopt
      exact .inr ⟨x, hx, ctx, hctx, a, db, by rw [← hopt]; exact hr, rfl⟩

omit [DecidableEq R] in
private theorem mem_allow_worlds {s s' : Db.State (Q ⊕ Req) (A ⊕ Ans W)} {rep : Db.Reply (A ⊕ Ans W)}
    (ha : s.allow (Worker.handler cfg q app) ctxs rep = some s') {w : Db.World (Q ⊕ Req) (A ⊕ Ans W)}
    (hw : w ∈ s'.worlds) :
    ∃ v ∈ s.worlds, ∃ u ∈ v.expand (Worker.handler cfg q app) ctxs v.fuel, w ∈ u.answer rep := by
  simp only [Db.State.allow] at ha
  split at ha
  · cases ha
  · simp only [Option.some.injEq] at ha
    subst ha
    have hw := List.mem_eraseDups.mp hw
    simp only [List.mem_flatMap] at hw
    exact hw

private theorem list_no_k {s : Worker.State} {k : Int64}
    (ha : ∀ o ∈ s.answers, o.id ≠ k) (hs : ∀ o ∈ s.sent, o.id ≠ k) :
    (∀ o ∈ (Worker.list (Q := Q) (A := A) (W := W) cfg s).1.answers, o.id ≠ k) ∧
    (∀ o ∈ (Worker.list (Q := Q) (A := A) (W := W) cfg s).1.sent, o.id ≠ k) ∧
    (∀ sc, Effect.emit (Worker.Out.store sc) ∈ (Worker.list (Q := Q) (A := A) (W := W) cfg s).2 →
      ∀ now os, sc.request = .inr (.finish now os) → ∀ o ∈ os, o.id ≠ k) := by
  unfold Worker.list
  split
  · exact ⟨ha, hs, by simp⟩
  · refine ⟨ha, hs, fun sc hsc now' os hreq => ?_⟩
    dsimp only [Worker.call] at hsc
    simp only [List.mem_singleton, Effect.emit.injEq, Worker.Out.store.injEq] at hsc
    subst hsc; cases hreq

private theorem step_no_k {s : Worker.State} {msg : Worker.In Q A W R} {k : Int64}
    (hmsg : ∀ lease reply, msg ≠ .ran k lease reply)
    (ha : ∀ o ∈ s.answers, o.id ≠ k) (hs : ∀ o ∈ s.sent, o.id ≠ k) :
    (∀ o ∈ (Worker.step cfg s msg).1.answers, o.id ≠ k) ∧
    (∀ o ∈ (Worker.step cfg s msg).1.sent, o.id ≠ k) ∧
    (∀ sc, Effect.emit (Worker.Out.store sc) ∈ (Worker.step cfg s msg).2 →
      ∀ now os, sc.request = .inr (.finish now os) → ∀ o ∈ os, o.id ≠ k) := by
  cases msg with
  | tick now salt =>
    simp only [Worker.step, Worker.tick]
    have h0 : (∀ o ∈ (if Worker.waiting cfg s.finish now then
        { Worker.expire cfg s now with now_ms := now, salt := some salt }
      else Worker.unsent { Worker.expire cfg s now with now_ms := now, salt := some salt }).answers, o.id ≠ k) ∧
      (∀ o ∈ (if Worker.waiting cfg s.finish now then
        { Worker.expire cfg s now with now_ms := now, salt := some salt }
      else Worker.unsent { Worker.expire cfg s now with now_ms := now, salt := some salt }).sent, o.id ≠ k) := by
      split
      · exact ⟨ha, hs⟩
      · refine ⟨fun o ho => ?_, by simp [Worker.unsent]⟩
        rcases List.mem_append.mp ho with ho | ho
        · exact hs o ho
        · exact ha o ho
    obtain ⟨ha1, hs1, hf1⟩ := flush_no_k (Q := Q) (A := A) (W := W) (cfg := cfg) h0.1 h0.2
    obtain ⟨ha2, hs2, hl2⟩ := list_no_k (Q := Q) (A := A) (W := W) (cfg := cfg) ha1 hs1
    refine ⟨ha2, hs2, fun sc hsc now' os hreq => ?_⟩
    rcases List.mem_append.mp hsc with h | h
    · exact hf1 sc h now' os hreq
    · exact hl2 sc h now' os hreq
  | store rep =>
    simp only [Worker.step, Worker.stored]
    have hcl : (∀ o ∈ (Worker.claimed (Q := Q) cfg s rep).1.answers, o.id ≠ k) ∧
        (∀ o ∈ (Worker.claimed (Q := Q) cfg s rep).1.sent, o.id ≠ k) ∧
        (∀ (sc : Db.Call (Q ⊕ Req)), Effect.emit (Worker.Out.store sc) ∈ (Worker.claimed (Q := Q) cfg s rep).2 →
          ∀ now os, sc.request = .inr (.finish now os) → ∀ o ∈ os, o.id ≠ k) := by
      unfold Worker.claimed
      split
      · next c _ =>
        have hst : (∀ o ∈ (Worker.started (Q := Q) cfg { s with claims := s.claims.erase c } c.2 rep.result).1.answers, o.id ≠ k) ∧
            (∀ o ∈ (Worker.started (Q := Q) cfg { s with claims := s.claims.erase c } c.2 rep.result).1.sent, o.id ≠ k) ∧
            (∀ (sc : Db.Call (Q ⊕ Req)), Effect.emit (Worker.Out.store sc) ∈ (Worker.started (Q := Q) cfg { s with claims := s.claims.erase c } c.2 rep.result).2 →
              ∀ now os, sc.request = .inr (.finish now os) → ∀ o ∈ os, o.id ≠ k) := by
          unfold Worker.started
          split
          · exact ⟨ha, hs, by simp [Worker.attempt]⟩
          · exact ⟨ha, hs, by simp⟩
        obtain ⟨ha1, hs1, hc1⟩ := claimNext_no_k (Q := Q) (A := A) (W := W) (cfg := cfg) hst.1 hst.2.1
        refine ⟨ha1, hs1, fun sc hsc now os hreq => ?_⟩
        rcases List.mem_append.mp hsc with h | h
        · exact hst.2.2 sc h now os hreq
        · exact hc1 sc h now os hreq
      · exact ⟨ha, hs, by simp⟩
    have hen : (∀ o ∈ (Worker.enlisted (Q := Q) cfg (Worker.claimed (Q := Q) cfg s rep).1 rep).1.answers, o.id ≠ k) ∧
        (∀ o ∈ (Worker.enlisted (Q := Q) cfg (Worker.claimed (Q := Q) cfg s rep).1 rep).1.sent, o.id ≠ k) ∧
        (∀ (sc : Db.Call (Q ⊕ Req)), Effect.emit (Worker.Out.store sc) ∈ (Worker.enlisted (Q := Q) cfg (Worker.claimed (Q := Q) cfg s rep).1 rep).2 →
          ∀ now os, sc.request = .inr (.finish now os) → ∀ o ∈ os, o.id ≠ k) := by
      unfold Worker.enlisted
      split
      · cases rep.result with
        | committed a =>
          cases a with
          | inl _ => exact claimNext_no_k hcl.1 hcl.2.1
          | inr a =>
            cases a with
            | due _ => exact claimNext_no_k hcl.1 hcl.2.1
            | claimed _ | finished _ => exact claimNext_no_k hcl.1 hcl.2.1
        | failed _ | unknown => exact claimNext_no_k hcl.1 hcl.2.1
      · exact ⟨hcl.1, hcl.2.1, by simp⟩
    have hfn : (∀ o ∈ (Worker.finished (Q := Q) cfg (Worker.enlisted (Q := Q) cfg (Worker.claimed (Q := Q) cfg s rep).1 rep).1 rep).1.answers, o.id ≠ k) ∧
        (∀ o ∈ (Worker.finished (Q := Q) cfg (Worker.enlisted (Q := Q) cfg (Worker.claimed (Q := Q) cfg s rep).1 rep).1 rep).1.sent, o.id ≠ k) ∧
        (∀ (sc : Db.Call (Q ⊕ Req)), Effect.emit (Worker.Out.store sc) ∈ (Worker.finished (Q := Q) cfg (Worker.enlisted (Q := Q) cfg (Worker.claimed (Q := Q) cfg s rep).1 rep).1 rep).2 →
          ∀ now os, sc.request = .inr (.finish now os) → ∀ o ∈ os, o.id ≠ k) := by
      unfold Worker.finished
      split
      · split
        · refine ⟨fun o ho => ?_, by simp [Worker.unsent], by simp⟩
          rcases List.mem_append.mp ho with ho | ho
          · exact hen.2.1 o ho
          · exact hen.1 o ho
        · exact flushReady_no_k hen.1 (by simp)
      · exact flushReady_no_k hen.1 hen.2.1
    refine ⟨hfn.1, hfn.2.1, fun sc hsc now os hreq => ?_⟩
    rcases List.mem_append.mp hsc with h | h
    · rcases List.mem_append.mp h with h | h
      · exact hcl.2.2 sc h now os hreq
      · exact hen.2.2 sc h now os hreq
    · exact hfn.2.2 sc h now os hreq
  | ran id lease reply =>
    have hne : id ≠ k := fun h => hmsg lease reply (h ▸ rfl)
    simp only [Worker.step, Worker.ran]
    split
    · exact flushReady_no_k ha hs
    · refine flushReady_no_k (fun o ho => ?_) hs
      rcases List.mem_append.mp ho with ho | ho
      · exact ha o ho
      · simp only [List.mem_singleton] at ho
        rw [ho]; exact hne
  | submit qx =>
    refine ⟨ha, hs, fun sc hsc now os hreq => ?_⟩
    simp [Worker.step, Worker.call] at hsc; subst hsc; cases hreq

omit [DecidableEq A] [DecidableEq W] [DecidableEq R] in
private theorem world_no_k_effects {horizon : Int64} (hadds : AddsReady q horizon app) (k : Int64)
    {w w' : Db.World (Q ⊕ Req) (A ⊕ Ans W)}
    (hS : StatusForK q cfg.jobs k w.db)
    (hfin : ∀ sc ∈ w.pending ++ w.lost, ∀ now os, sc.request = .inr (.finish now os) → ∀ o ∈ os, o.id ≠ k)
    (heff : w' ∈ w.effects (Worker.handler cfg q app) ctxs) :
    StatusForK q cfg.jobs k w'.db ∧
    (∀ sc ∈ w'.pending ++ w'.lost, ∀ now os, sc.request = .inr (.finish now os) → ∀ o ∈ os, o.id ≠ k) := by
  have hkeep_sc : ∀ {c : Db.Call (Q ⊕ Req)} {x : Handler.Ctx app.ids} {a : A ⊕ Ans W},
      c ∈ w.pending ++ w.lost →
      ((Worker.handler cfg q app).txnAt x c.request).run w.db = .ok (a, w'.db) →
      StatusForK q cfg.jobs k w'.db := by
    intro c x a hc hrun
    cases hreq : c.request with
    | inl qx =>
      rw [hreq] at hrun
      obtain ⟨_, h, -⟩ := Queue.run_map _ _ hrun
      exact statusForK_of_adds (fun _ hp => hp) (addsReady_pending hadds x qx) cfg.jobs k hS h
    | inr rx =>
      rw [hreq] at hrun
      obtain ⟨_, h, -⟩ := Queue.run_map _ _ hrun
      cases rx with
      | due now limit =>
        simp only [Queue.handler] at h
        rw [Query.txn_map] at h
        obtain ⟨_, hq, -⟩ := Queue.run_map _ _ h
        exact (Query.txn_reads _).run hq ▸ hS
      | claim id now =>
        simp only [Queue.handler] at h
        obtain ⟨_, hq, -⟩ := Queue.run_map _ _ h
        exact statusForK_claim cfg.jobs k id now hS hq
      | finish now os =>
        simp only [Queue.handler] at h
        obtain ⟨_, hq, -⟩ := Queue.run_map _ _ h
        exact statusForK_finishAll cfg.jobs k now (hfin c hc now os hreq) hS hq
  rcases mem_world_effects_full heff with ⟨c, hc, x, _, a, db, hrun, rfl⟩ | ⟨c, hc, x, _, a, db, hrun, rfl⟩
  · refine ⟨hkeep_sc (List.mem_append_left _ hc) hrun, fun sc hsc => ?_⟩
    rcases List.mem_append.mp hsc with h | h
    · exact hfin sc (List.mem_append_left _ (List.mem_of_mem_erase h))
    · exact hfin sc (List.mem_append_right _ h)
  · refine ⟨hkeep_sc (List.mem_append_right _ hc) hrun, fun sc hsc => ?_⟩
    rcases List.mem_append.mp hsc with h | h
    · exact hfin sc (List.mem_append_left _ h)
    · exact hfin sc (List.mem_append_right _ (List.mem_of_mem_erase h))

omit [DecidableEq A] [DecidableEq W] [DecidableEq R] in
private theorem world_no_k_expand {horizon : Int64} (hadds : AddsReady q horizon app) (k : Int64) :
    ∀ (fuel : Nat) (w : Db.World (Q ⊕ Req) (A ⊕ Ans W)),
      StatusForK q cfg.jobs k w.db →
      (∀ sc ∈ w.pending ++ w.lost, ∀ now os, sc.request = .inr (.finish now os) → ∀ o ∈ os, o.id ≠ k) →
      ∀ w' ∈ w.expand (Worker.handler cfg q app) ctxs fuel,
        StatusForK q cfg.jobs k w'.db ∧
        (∀ sc ∈ w'.pending ++ w'.lost, ∀ now os, sc.request = .inr (.finish now os) → ∀ o ∈ os, o.id ≠ k)
  | 0, w, hS, hfin, w', hw' => by
    simp only [World.expand, List.mem_singleton] at hw'; subst hw'; exact ⟨hS, hfin⟩
  | fuel + 1, w, hS, hfin, w', hw' => by
    simp only [World.expand, List.mem_cons, List.mem_flatMap] at hw'
    rcases hw' with rfl | ⟨v, hv, hw'⟩
    · exact ⟨hS, hfin⟩
    · obtain ⟨hSv, hfinv⟩ := world_no_k_effects hadds k hS hfin hv
      exact world_no_k_expand hadds k fuel v hSv hfinv w' hw'

private theorem world_answer_pending_lost {w w' : Db.World (Q ⊕ Req) (A ⊕ Ans W)}
    {rep : Db.Reply (A ⊕ Ans W)} (hw : w' ∈ w.answer rep) :
    ∀ sc ∈ w'.pending ++ w'.lost, sc ∈ w.pending ++ w.lost := by
  rcases rep with ⟨rid, rres⟩
  cases rres with
  | committed a =>
    simp only [World.answer] at hw
    split at hw
    · simp only [List.mem_singleton] at hw; subst hw; exact fun _ h => h
    · cases hw
  | failed e =>
    simp only [World.answer] at hw
    split at hw
    · simp only [List.mem_singleton] at hw; subst hw; exact fun _ h => h
    · split at hw
      · simp only [List.mem_singleton] at hw; subst hw
        intro sc hsc
        rcases List.mem_append.mp hsc with h | h
        · exact List.mem_append_left _ (List.mem_of_mem_erase h)
        · exact List.mem_append_right _ h
      · cases hw
  | unknown =>
    simp only [World.answer] at hw
    split at hw
    · next c hfind =>
      simp only [List.mem_singleton] at hw; subst hw
      have hcmem : c ∈ w.pending := List.mem_of_find?_eq_some hfind
      intro sc hsc
      rcases List.mem_append.mp hsc with h | h
      · exact List.mem_append_left _ (List.mem_of_mem_erase h)
      · rcases List.mem_append.mp h with h | h
        · exact List.mem_append_right _ h
        · simp only [List.mem_singleton] at h; subst h; exact List.mem_append_left _ hcmem
    · simp only [List.mem_singleton] at hw; subst hw; exact fun _ h => h
    · split at hw
      · simp only [List.mem_singleton] at hw; subst hw; exact fun _ h => h
      · cases hw

/-- If job `k` is never attempted in `r`, no `.ran` or `Outcome` for `k` ever exists, and
`StatusForK` holds in every world at every step. -/
private theorem no_ran_of_no_attempt {horizon : Int64} (hready : StartReady q horizon start)
    (hadds : AddsReady q horizon app) {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)}
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {k : Int64} (hno : ∀ m, ¬Attempted r k m) :
    ∀ n d, seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n = some d →
      NoOutcomeForK cfg q app ctxs k (r.state n) d := by
  intro n
  induction n with
  | zero =>
    intro d hseen
    simp only [seen, taken, List.range_zero, List.filterMap_nil, Outside.after_nil, Option.some.injEq] at hseen
    subst hseen
    rw [r.init]
    refine ⟨by simp [Worker.world, Outside.both, Rpc.outside],
      by simp [SysState.init, SysState.startActor, SysState.settle, SysState.performAll, SysState.blank, Worker.system, Worker.actor],
      by simp [SysState.init, SysState.startActor, SysState.settle, SysState.performAll, SysState.blank, Worker.system, Worker.actor],
      by simp [SysState.init, SysState.startActor, SysState.settle, SysState.performAll, SysState.blank, Worker.system, Worker.actor],
      by simp [SysState.init, SysState.startActor, SysState.settle, SysState.performAll, SysState.blank, Worker.system, Worker.actor], ?_⟩
    intro w hw w' hw'
    simp only [Worker.world, Outside.both, Db.outside, List.mem_singleton] at hw
    subst hw
    exact world_no_k_expand hadds k _ _ (fun j hj _ => .inl (hready.2.2.2.1 j hj)) (by simp) w' hw'
  | succ m ih =>
    intro d' hseen'
    obtain ⟨d, hseen, -⟩ := Option.map_eq_some_iff.mp (hstore m)
    have hprev := ih d hseen
    have hwstep := world_step_store hseen hseen'
    obtain ⟨hrpc, hnet, hans, hsent, hout, hwld⟩ := hprev
    cases hev : r.event m with
    | none =>
      rw [hev] at hwstep
      rw [System.Run.step_none hev]
      refine ⟨fun c hc => hrpc c (hwstep.2 ▸ hc), hnet, hans, hsent, hout, fun w hw => hwld w (hwstep.1 ▸ hw)⟩
    | some ev =>
      rw [hev] at hwstep
      have hst := System.Run.step_some hev
      cases ev with
      | input x =>
        rw [SysState.step_input.mp hst]
        cases x with
        | store rep =>
          refine ⟨fun c hc => hrpc c (hwstep.2 ▸ hc), fun e he lease reply => ?_, hans, hsent, hout, ?_⟩
          · rcases List.mem_append.mp he with he | he
            · exact hnet e he lease reply
            · simp only [List.mem_singleton] at he; subst he; simp
          · intro w hw w' hw'
            obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hwstep.1 hw
            have ⟨hSu, hfinu⟩ := hwld v hv u hu
            have hSw : StatusForK q cfg.jobs k w.db := (World.answer_db u rep w hwu).symm ▸ hSu
            have hfinw : ∀ sc ∈ w.pending ++ w.lost, ∀ now os, sc.request = .inr (.finish now os) → ∀ o ∈ os, o.id ≠ k :=
              fun sc hsc => hfinu sc (world_answer_pending_lost hwu sc hsc)
            exact world_no_k_expand hadds k _ w hSw hfinw w' hw'
        | ran id lease reply =>
          have hne : id ≠ k := by
            intro h; subst h
            have h1 := hrpc (Worker.attemptNumber id lease) hwstep.2.1
            rw [Worker.attemptOf_attemptNumber] at h1
            exact h1 rfl
          refine ⟨fun c hc => hrpc c (List.mem_of_mem_erase (hwstep.2.2 ▸ hc)),
            fun e he l' r' => ?_, hans, hsent, hout, fun w hw => hwld w (hwstep.1 ▸ hw)⟩
          rcases List.mem_append.mp he with he | he
          · exact hnet e he l' r'
          · simp only [List.mem_singleton] at he; subst he
            intro hm; exact hne (Worker.In.ran.inj hm).1
        | tick t salt =>
          refine ⟨fun c hc => hrpc c (hwstep.2 ▸ hc), fun e he l' r' => ?_, hans, hsent, hout,
            fun w hw => hwld w (hwstep.1 ▸ hw)⟩
          rcases List.mem_append.mp he with he | he
          · exact hnet e he l' r'
          · simp only [List.mem_singleton] at he; subst he; simp
        | submit qx =>
          refine ⟨fun c hc => hrpc c (hwstep.2 ▸ hc), fun e he l' r' => ?_, hans, hsent, hout,
            fun w hw => hwld w (hwstep.1 ▸ hw)⟩
          rcases List.mem_append.mp he with he | he
          · exact hnet e he l' r'
          · simp only [List.mem_singleton] at he; subst he; simp
      | output out =>
        obtain ⟨hmem, hc'⟩ := SysState.step_output.mp hst
        cases out with
        | store sc =>
          refine ⟨fun c hc => hrpc c (hwstep.2 ▸ hc), by rw [hc']; exact hnet, by rw [hc']; exact hans,
            by rw [hc']; exact hsent, fun c hc => by rw [hc'] at hc; exact hout c (List.mem_of_mem_erase hc), ?_⟩
          intro w hw w' hw'
          rw [hwstep.1] at hw
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
          obtain ⟨hSv, hfinv⟩ := hwld v hv v (Db.expand_self v _)
          have hdb : (v.send dbcfg sc).db = v.db := by unfold World.send; split <;> rfl
          have hfin' : ∀ sc' ∈ (v.send dbcfg sc).pending ++ (v.send dbcfg sc).lost,
              ∀ now os, sc'.request = .inr (.finish now os) → ∀ o ∈ os, o.id ≠ k := by
            intro sc' hsc'
            unfold World.send at hsc'
            split at hsc'
            · rcases List.mem_append.mp hsc' with h | h
              · rcases List.mem_append.mp h with h | h
                · exact hfinv sc' (List.mem_append_left _ h)
                · simp only [List.mem_singleton] at h; rw [h]; exact hout sc hmem
              · exact hfinv sc' (List.mem_append_right _ h)
            · exact hfinv sc' hsc'
          exact world_no_k_expand hadds k _ _ (hdb ▸ hSv) hfin' w' hw'
        | run run lease dl w =>
          have hne : run.job ≠ k := fun h => hno m ⟨run, lease, dl, w, hev, h⟩
          refine ⟨fun c hc => ?_, by rw [hc']; exact hnet, by rw [hc']; exact hans,
            by rw [hc']; exact hsent, fun c hc => by rw [hc'] at hc; exact hout c (List.mem_of_mem_erase hc),
            fun w hw => hwld w (hwstep.1 ▸ hw)⟩
          rw [hwstep.2] at hc
          rcases List.mem_cons.mp hc with rfl | hc
          · rw [Worker.attemptOf_attemptNumber]; exact hne
          · exact hrpc c hc
      | deliver e =>
        obtain ⟨hemem, hs', hnet', hout'⟩ := worker_deliver_state hev
        obtain ⟨ha', hs'', hsc'⟩ := step_no_k (cfg := cfg) (hnet e hemem) hans hsent
        refine ⟨fun c hc => hrpc c (hwstep.2 ▸ hc),
          fun e' he' => hnet e' (List.mem_of_mem_erase (hnet' ▸ he')),
          by rw [hs']; exact ha', by rw [hs']; exact hs'', fun sc hsc => ?_,
          fun w hw => hwld w (hwstep.1 ▸ hw)⟩
        rw [hout'] at hsc
        rcases List.mem_append.mp hsc with h | h
        · exact hout sc h
        · exact hsc' sc (Effect.mem_emits.mp h)
      | crash i =>
        cases i
        obtain ⟨hs', hnet', hout'⟩ := worker_crash_state hev
        refine ⟨fun c hc => hrpc c (hwstep.2 ▸ hc), fun e he => hnet e (hnet' e he), hs' ▸ hans, hs' ▸ hsent,
          hout' ▸ hout, fun w hw => hwld w (hwstep.1 ▸ hw)⟩
      | start i =>
        cases i
        obtain ⟨hs', hnet', hout'⟩ := worker_start_state hev
        refine ⟨fun c hc => hrpc c (hwstep.2 ▸ hc), hnet' ▸ hnet, by simp [hs'], by simp [hs'],
          hout' ▸ hout, fun w hw => hwld w (hwstep.1 ▸ hw)⟩
      | restart =>
        obtain ⟨hs', hnet', hout'⟩ := worker_restart_state hev
        refine ⟨fun c hc => hrpc c (hwstep.2 ▸ hc), by simp [hnet'], by simp [hs'], by simp [hs'],
          by simp [hout'], fun w hw => hwld w (hwstep.1 ▸ hw)⟩
      | drop e =>
        obtain ⟨-, -, hc'⟩ := SysState.step_drop.mp hst
        rw [hc']
        refine ⟨fun c hc => hrpc c (hwstep.2 ▸ hc), fun e' he' => hnet e' (List.mem_of_mem_erase he'),
          hans, hsent, hout, fun w hw => hwld w (hwstep.1 ▸ hw)⟩
      | duplicate e =>
        obtain ⟨hemem, hs', hnet', hout'⟩ := worker_duplicate_state hev
        obtain ⟨ha', hs'', hsc'⟩ := step_no_k (cfg := cfg) (hnet e hemem) hans hsent
        refine ⟨fun c hc => hrpc c (hwstep.2 ▸ hc), hnet' ▸ hnet,
          by rw [hs']; exact ha', by rw [hs']; exact hs'', fun sc hsc => ?_,
          fun w hw => hwld w (hwstep.1 ▸ hw)⟩
        rw [hout'] at hsc
        rcases List.mem_append.mp hsc with h | h
        · exact hout sc h
        · exact hsc' sc (Effect.mem_emits.mp h)
      | timeout i msg =>
        obtain ⟨-, hm, -⟩ := SysState.step_timeout.mp hst
        cases i; rw [worker_timers_nil m] at hm; cases hm
      | tick _ =>
        rw [SysState.step_tick.mp hst]
        exact ⟨fun c hc => hrpc c (hwstep.2 ▸ hc), hnet, hans, hsent, hout,
          fun w hw => hwld w (hwstep.1 ▸ hw)⟩

/-! ### Committed-call postcondition tracing -/

/-- Call id `cid` does not appear anywhere in world `w`. -/
def Gone (cid : Nat) (w : Db.World (Q ⊕ Req) (A ⊕ Ans W)) : Prop :=
  (∀ x ∈ w.pending, x.id ≠ cid) ∧ (∀ x ∈ w.lost, x.id ≠ cid) ∧
  (∀ p ∈ w.done, p.1 ≠ cid) ∧ cid ∉ w.refused

/-- Invariant during the life of a uniquely-numbered call `c`: either `c` is still uniquely pending,
or `c` has already executed and left its answer `(c.id, a)` uniquely in `done` with `P a w`, or `c`
was lost/refused (and can never satisfy `.committed`). -/
private def CallTrack (c : Db.Call (Q ⊕ Req)) (P : (A ⊕ Ans W) → Db.World (Q ⊕ Req) (A ⊕ Ans W) → Prop)
    (w : Db.World (Q ⊕ Req) (A ⊕ Ans W)) : Prop :=
  (w.pending.countP (·.id == c.id) = 1 ∧ c ∈ w.pending ∧
    (∀ x ∈ w.lost, x.id ≠ c.id) ∧ (∀ p ∈ w.done, p.1 ≠ c.id) ∧ c.id ∉ w.refused) ∨
  ((∀ x ∈ w.pending, x.id ≠ c.id) ∧ (∀ x ∈ w.lost, x.id ≠ c.id) ∧ c.id ∉ w.refused ∧
    ∃ a, w.done.filter (·.1 == c.id) = [(c.id, a)] ∧ P a w) ∨
  ((∀ x ∈ w.pending, x.id ≠ c.id) ∧ (∀ p ∈ w.done, p.1 ≠ c.id))

omit [DecidableEq A] [DecidableEq W] [DecidableEq R] in
private theorem gone_effects {cid : Nat} {w w' : Db.World (Q ⊕ Req) (A ⊕ Ans W)}
    (hg : Gone cid w) (he : w' ∈ w.effects (Worker.handler cfg q app) ctxs) : Gone cid w' := by
  obtain ⟨hp, hl, hd, hr⟩ := hg
  rcases mem_world_effects_full he with ⟨x, hx, _, _, _, _, _, rfl⟩ | ⟨x, hx, _, _, _, _, _, rfl⟩
  · refine ⟨fun y hy => hp y (List.mem_of_mem_erase hy), hl, fun p hpd => ?_, hr⟩
    rcases List.mem_append.mp hpd with h | h
    · exact hd p h
    · simp only [List.mem_singleton] at h; subst h; exact hp x hx
  · exact ⟨hp, fun y hy => hl y (List.mem_of_mem_erase hy), hd, hr⟩

omit [DecidableEq A] [DecidableEq W] [DecidableEq R] in
private theorem gone_expand {cid : Nat} :
    ∀ (fuel : Nat) (w : Db.World (Q ⊕ Req) (A ⊕ Ans W)),
      Gone cid w → ∀ w' ∈ w.expand (Worker.handler cfg q app) ctxs fuel, Gone cid w'
  | 0, w, hg, w', hw' => by simp only [World.expand, List.mem_singleton] at hw'; exact hw' ▸ hg
  | fuel + 1, w, hg, w', hw' => by
    simp only [World.expand, List.mem_cons, List.mem_flatMap] at hw'
    rcases hw' with rfl | ⟨v, hv, hw'⟩
    · exact hg
    · exact gone_expand fuel v (gone_effects hg hv) w' hw'

private theorem gone_answer {cid : Nat} {w w' : Db.World (Q ⊕ Req) (A ⊕ Ans W)}
    {rep : Db.Reply (A ⊕ Ans W)} (hg : Gone cid w) (hw : w' ∈ w.answer rep) : Gone cid w' := by
  obtain ⟨hp, hl, hd, hr⟩ := hg
  have hpl := world_answer_pending_lost hw
  have hdn : ∀ p ∈ w'.done, p ∈ w.done := World.answer_done hw
  have href : ∀ x ∈ w'.refused, x ∈ w.refused := by
    rcases rep with ⟨rid, rres⟩
    cases rres with
    | committed a =>
      simp only [World.answer] at hw; split at hw
      · simp only [List.mem_singleton] at hw; subst hw; exact fun _ h => h
      · cases hw
    | failed e =>
      simp only [World.answer] at hw; split at hw
      · simp only [List.mem_singleton] at hw; subst hw; exact fun _ h => List.mem_of_mem_erase h
      · split at hw
        · simp only [List.mem_singleton] at hw; subst hw; exact fun _ h => h
        · cases hw
    | unknown =>
      simp only [World.answer] at hw; split at hw
      · simp only [List.mem_singleton] at hw; subst hw; exact fun _ h => h
      · simp only [List.mem_singleton] at hw; subst hw; exact fun _ h => h
      · split at hw
        · simp only [List.mem_singleton] at hw; subst hw; exact fun _ h => List.mem_of_mem_erase h
        · cases hw
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun p hpd => hd p (hdn p hpd), fun h => hr (href cid h)⟩
  · rcases List.mem_append.mp (hpl x (List.mem_append_left _ hx)) with h | h
    · exact hp x h
    · exact hl x h
  · rcases List.mem_append.mp (hpl x (List.mem_append_right _ hx)) with h | h
    · exact hp x h
    · exact hl x h

omit [DecidableEq Q] [DecidableEq A] [DecidableEq W] in
private theorem gone_send {cid : Nat} {w : Db.World (Q ⊕ Req) (A ⊕ Ans W)}
    {c' : Db.Call (Q ⊕ Req)} (hne : c'.id ≠ cid) (hg : Gone cid w) : Gone cid (w.send dbcfg c') := by
  obtain ⟨hp, hl, hd, hr⟩ := hg
  unfold World.send
  split
  · refine ⟨fun x hx => ?_, hl, hd, hr⟩
    rcases List.mem_append.mp hx with h | h
    · exact hp x h
    · simp only [List.mem_singleton] at h; subst h; exact hne
  · refine ⟨hp, hl, hd, fun h => ?_⟩
    rcases List.mem_append.mp h with h | h
    · exact hr h
    · simp only [List.mem_singleton] at h; exact hne h.symm

private theorem countP_eq_one_erase {α : Type} [DecidableEq α] {p : α → Bool} {l : List α} {x : α}
    (h1 : l.countP p = 1) (hx : x ∈ l) (hpx : p x = true) :
    ∀ y ∈ l.erase x, p y = false := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    simp only [List.countP_cons] at h1
    by_cases hax : a = x
    · subst hax
      simp only [List.erase_cons_head, hpx, ↓reduceIte] at h1 ⊢
      have h0 : rest.countP p = 0 := by omega
      intro y hy
      exact Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 y hy)
    · rw [List.erase_cons_tail (by simpa using hax)]
      have hmem : x ∈ rest := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
      have hpos : 0 < rest.countP p := List.countP_pos_iff.mpr ⟨x, hmem, hpx⟩
      cases hpa : p a with
      | true => simp only [hpa, ↓reduceIte] at h1; omega
      | false =>
        simp only [hpa, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hpa
        · exact ih h1 hmem y hy

private theorem countP_eq_one_erase_other {α : Type} [DecidableEq α] {p : α → Bool} {l : List α} {x : α}
    (h1 : l.countP p = 1) (hx : x ∈ l) (hpx : p x = false) :
    (l.erase x).countP p = 1 := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    simp only [List.countP_cons] at h1
    by_cases hax : a = x
    · subst hax
      simp only [List.erase_cons_head, hpx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1 ⊢
      exact h1
    · rw [List.erase_cons_tail (by simpa using hax)]
      simp only [List.countP_cons]
      have hmem : x ∈ rest := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
      cases hpa : p a with
      | true =>
        simp only [hpa, ↓reduceIte] at h1 ⊢
        have h0 : rest.countP p = 0 := by omega
        have hsub : ∀ y ∈ rest.erase x, ¬(p y = true) :=
          fun y hy => List.countP_eq_zero.mp h0 y (List.mem_of_mem_erase hy)
        rw [List.countP_eq_zero.mpr hsub]
      | false =>
        simp only [hpa, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1 ⊢
        exact ih h1 hmem

private theorem filter_erase_other {α : Type} [DecidableEq α] {p : α → Bool} {l : List α} {x : α}
    (hpx : p x = false) : (l.erase x).filter p = l.filter p := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    by_cases hax : a = x
    · subst hax; simp [List.erase_cons_head, hpx]
    · rw [List.erase_cons_tail (by simpa using hax), List.filter_cons, List.filter_cons, ih]

private theorem filter_erase_singleton {α : Type} [DecidableEq α] {p : α → Bool} {l : List α} {x : α}
    (hf : l.filter p = [x]) : ∀ y ∈ l.erase x, p y = false := by
  have h1 : l.countP p = 1 := by rw [List.countP_eq_length_filter, hf]; rfl
  have hxmem : x ∈ l.filter p := by rw [hf]; exact List.mem_cons_self
  obtain ⟨hxl, hpx⟩ := List.mem_filter.mp hxmem
  exact countP_eq_one_erase h1 hxl hpx

omit [DecidableEq A] [DecidableEq W] [DecidableEq R] in
private theorem callTrack_effects {c : Db.Call (Q ⊕ Req)}
    {P : (A ⊕ Ans W) → Db.World (Q ⊕ Req) (A ⊕ Ans W) → Prop}
    (hrunP : ∀ (w : Db.World (Q ⊕ Req) (A ⊕ Ans W)) x a db',
      ((Worker.handler cfg q app).txnAt x c.request).run w.db = .ok (a, db') →
      c ∈ w.pending →
      P a { w with db := db', pending := w.pending.erase c, done := w.done ++ [(c.id, a)] })
    (heffP : ∀ a w w', P a w → w' ∈ w.effects (Worker.handler cfg q app) ctxs → P a w')
    {w w' : Db.World (Q ⊕ Req) (A ⊕ Ans W)}
    (ht : CallTrack c P w) (he : w' ∈ w.effects (Worker.handler cfg q app) ctxs) :
    CallTrack c P w' := by
  rcases ht with ⟨h1, hc, hl, hd, hr⟩ | ⟨hp, hl, hr, a, hfa, hPa⟩ | ⟨hp, hd⟩
  · rcases mem_world_effects_full he with ⟨x, hx, ctx, _, a, db, hrun', rfl⟩ | ⟨x, hx, _, _, _, _, _, rfl⟩
    · by_cases hxc : x.id = c.id
      · have hxeq : x = c := by
          by_cases heq : x = c
          · exact heq
          · exfalso
            have hfalse := countP_eq_one_erase h1 hc (by simp) x
              ((List.mem_erase_of_ne heq).mpr hx)
            simp [hxc] at hfalse
        subst hxeq
        refine .inr (.inl ⟨fun y hy => ?_, hl, hr, a, ?_, hrunP w ctx a db hrun' hc⟩)
        · have hfalse := countP_eq_one_erase h1 hc (by simp) y hy
          simpa using hfalse
        · rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun p hpd => by simpa using hd p hpd)]
          simp
      · refine .inl ⟨countP_eq_one_erase_other h1 hx (by simpa using hxc),
          (List.mem_erase_of_ne (fun h => hxc (congrArg Db.Call.id h).symm)).mpr hc, hl, ?_, hr⟩
        intro p hpd
        rcases List.mem_append.mp hpd with h | h
        · exact hd p h
        · simp only [List.mem_singleton] at h; subst h; exact hxc
    · exact .inl ⟨h1, hc, fun y hy => hl y (List.mem_of_mem_erase hy), hd, hr⟩
  · have hPa' := heffP a w w' hPa he
    rcases mem_world_effects_full he with ⟨x, hx, _, _, _, _, _, rfl⟩ | ⟨x, hx, _, _, _, _, _, rfl⟩
    · refine .inr (.inl ⟨fun y hy => hp y (List.mem_of_mem_erase hy), hl, hr, a, ?_, hPa'⟩)
      rw [List.filter_append, hfa]
      simp [hp x hx]
    · exact .inr (.inl ⟨hp, fun y hy => hl y (List.mem_of_mem_erase hy), hr, a, hfa, hPa'⟩)
  · rcases mem_world_effects_full he with ⟨x, hx, _, _, _, _, _, rfl⟩ | ⟨x, hx, _, _, _, _, _, rfl⟩
    · refine .inr (.inr ⟨fun y hy => hp y (List.mem_of_mem_erase hy), fun p hpd => ?_⟩)
      rcases List.mem_append.mp hpd with h | h
      · exact hd p h
      · simp only [List.mem_singleton] at h; subst h; exact hp x hx
    · exact .inr (.inr ⟨hp, hd⟩)

omit [DecidableEq A] [DecidableEq W] [DecidableEq R] in
private theorem callTrack_expand {c : Db.Call (Q ⊕ Req)}
    {P : (A ⊕ Ans W) → Db.World (Q ⊕ Req) (A ⊕ Ans W) → Prop}
    (hrunP : ∀ (w : Db.World (Q ⊕ Req) (A ⊕ Ans W)) x a db',
      ((Worker.handler cfg q app).txnAt x c.request).run w.db = .ok (a, db') →
      c ∈ w.pending →
      P a { w with db := db', pending := w.pending.erase c, done := w.done ++ [(c.id, a)] })
    (heffP : ∀ a w w', P a w → w' ∈ w.effects (Worker.handler cfg q app) ctxs → P a w') :
    ∀ (fuel : Nat) (w : Db.World (Q ⊕ Req) (A ⊕ Ans W)),
      CallTrack c P w → ∀ w' ∈ w.expand (Worker.handler cfg q app) ctxs fuel, CallTrack c P w'
  | 0, w, ht, w', hw' => by simp only [World.expand, List.mem_singleton] at hw'; exact hw' ▸ ht
  | fuel + 1, w, ht, w', hw' => by
    simp only [World.expand, List.mem_cons, List.mem_flatMap] at hw'
    rcases hw' with rfl | ⟨v, hv, hw'⟩
    · exact ht
    · exact callTrack_expand hrunP heffP fuel v (callTrack_effects hrunP heffP ht hv) w' hw'

private theorem callTrack_answer_other {c : Db.Call (Q ⊕ Req)}
    {P : (A ⊕ Ans W) → Db.World (Q ⊕ Req) (A ⊕ Ans W) → Prop}
    (hansP : ∀ a w rep w', P a w → w' ∈ w.answer rep → P a w')
    {w w' : Db.World (Q ⊕ Req) (A ⊕ Ans W)} {rep : Db.Reply (A ⊕ Ans W)}
    (ht : CallTrack c P w) (hw : w' ∈ w.answer rep) :
    (rep.id = c.id → ∀ a, rep.result = .committed a → P a w' ∧ Gone c.id w') ∧
    (rep.id ≠ c.id → CallTrack c P w') := by
  constructor
  · intro hid a hres
    have hrep : rep = ⟨c.id, .committed a⟩ := by cases rep; simp_all
    subst hrep
    obtain ⟨hmem, -⟩ := World.answer_committed hw
    rcases ht with ⟨-, -, -, hd, -⟩ | ⟨hp, hl, hr, a', hfa, hPa⟩ | ⟨-, hd⟩
    · exact absurd rfl (hd _ hmem)
    · have hfa_mem : (c.id, a) ∈ w.done.filter (·.1 == c.id) :=
        List.mem_filter.mpr ⟨hmem, by simp⟩
      rw [hfa, List.mem_singleton, Prod.mk.injEq] at hfa_mem
      obtain ⟨-, rfl⟩ := hfa_mem
      have hPa' := hansP a w _ w' hPa hw
      simp only [World.answer] at hw
      split at hw
      · simp only [List.mem_singleton] at hw; subst hw
        refine ⟨hPa', hp, hl, fun p hpd => ?_, hr⟩
        have hfalse := filter_erase_singleton hfa p hpd
        simpa using hfalse
      · cases hw
    · exact absurd rfl (hd _ hmem)
  · intro hne
    rcases rep with ⟨rid, rres⟩
    simp only at hne
    rcases ht with ⟨h1, hc, hl, hd, hr⟩ | ⟨hp, hl, hr, a, hfa, hPa⟩ | ⟨hp, hd⟩
    · have hdn := World.answer_done hw
      simp only [World.answer] at hw
      cases rres with
      | committed a =>
        simp only at hw; split at hw
        · simp only [List.mem_singleton] at hw; subst hw
          exact .inl ⟨h1, hc, hl, fun p hpd => hd p (hdn p hpd), hr⟩
        · cases hw
      | failed e =>
        simp only at hw; split at hw
        · simp only [List.mem_singleton] at hw; subst hw
          exact .inl ⟨h1, hc, hl, hd, fun h => hr (List.mem_of_mem_erase h)⟩
        · split at hw
          · next x hfind =>
            simp only [List.mem_singleton] at hw; subst hw
            have hxmem := List.mem_of_find?_eq_some hfind
            have hxid : x.id = rid := by simpa using List.find?_some hfind
            have hxne : x.id ≠ c.id := hxid ▸ hne
            exact .inl ⟨countP_eq_one_erase_other h1 hxmem (by simpa using hxne),
              (List.mem_erase_of_ne (fun h => hxne (congrArg Db.Call.id h).symm)).mpr hc, hl, hd, hr⟩
          · cases hw
      | unknown =>
        simp only at hw; split at hw
        · next x hfind =>
          simp only [List.mem_singleton] at hw; subst hw
          have hxmem := List.mem_of_find?_eq_some hfind
          have hxid : x.id = rid := by simpa using List.find?_some hfind
          have hxne : x.id ≠ c.id := hxid ▸ hne
          refine .inl ⟨countP_eq_one_erase_other h1 hxmem (by simpa using hxne),
            (List.mem_erase_of_ne (fun h => hxne (congrArg Db.Call.id h).symm)).mpr hc, fun y hy => ?_, hd, hr⟩
          rcases List.mem_append.mp hy with h | h
          · exact hl y h
          · simp only [List.mem_singleton] at h; subst h; exact hxne
        · simp only [List.mem_singleton] at hw; subst hw
          exact .inl ⟨h1, hc, hl, fun p hpd => hd p (hdn p hpd), hr⟩
        · split at hw
          · simp only [List.mem_singleton] at hw; subst hw
            exact .inl ⟨h1, hc, hl, hd, fun h => hr (List.mem_of_mem_erase h)⟩
          · cases hw
    · have hPa' := hansP a w ⟨rid, rres⟩ w' hPa hw
      have hpl := world_answer_pending_lost hw
      have hp' : ∀ x ∈ w'.pending, x.id ≠ c.id := fun x hx => by
        rcases List.mem_append.mp (hpl x (List.mem_append_left _ hx)) with h | h
        · exact hp x h
        · exact hl x h
      have hl' : ∀ x ∈ w'.lost, x.id ≠ c.id := fun x hx => by
        rcases List.mem_append.mp (hpl x (List.mem_append_right _ hx)) with h | h
        · exact hp x h
        · exact hl x h
      simp only [World.answer] at hw
      cases rres with
      | committed a' =>
        simp only at hw; split at hw
        · simp only [List.mem_singleton] at hw; subst hw
          exact .inr (.inl ⟨hp', hl', hr, a, by rw [filter_erase_other (by simpa using hne), hfa], hPa'⟩)
        · cases hw
      | failed e =>
        simp only at hw; split at hw
        · simp only [List.mem_singleton] at hw; subst hw
          exact .inr (.inl ⟨hp', hl', fun h => hr (List.mem_of_mem_erase h), a, hfa, hPa'⟩)
        · split at hw
          · simp only [List.mem_singleton] at hw; subst hw
            exact .inr (.inl ⟨hp', hl', hr, a, hfa, hPa'⟩)
          · cases hw
      | unknown =>
        simp only at hw; split at hw
        · simp only [List.mem_singleton] at hw; subst hw
          exact .inr (.inl ⟨hp', hl', hr, a, hfa, hPa'⟩)
        · next d _ hfind =>
          simp only [List.mem_singleton] at hw; subst hw
          have hdid : d.1 = rid := by simpa using List.find?_some hfind
          exact .inr (.inl ⟨hp', hl', hr, a,
            by rw [filter_erase_other (by simpa [hdid] using hne), hfa], hPa'⟩)
        · split at hw
          · simp only [List.mem_singleton] at hw; subst hw
            exact .inr (.inl ⟨hp', hl', fun h => hr (List.mem_of_mem_erase h), a, hfa, hPa'⟩)
          · cases hw
    · have hdn := World.answer_done hw
      have hp' : ∀ x ∈ w'.pending, x.id ≠ c.id := by
        simp only [World.answer] at hw
        cases rres with
        | committed _ =>
          simp only at hw; split at hw
          · simp only [List.mem_singleton] at hw; subst hw; exact hp
          · cases hw
        | failed _ =>
          simp only at hw; split at hw
          · simp only [List.mem_singleton] at hw; subst hw; exact hp
          · split at hw
            · simp only [List.mem_singleton] at hw; subst hw
              exact fun x hx => hp x (List.mem_of_mem_erase hx)
            · cases hw
        | unknown =>
          simp only at hw; split at hw
          · simp only [List.mem_singleton] at hw; subst hw
            exact fun x hx => hp x (List.mem_of_mem_erase hx)
          · simp only [List.mem_singleton] at hw; subst hw; exact hp
          · split at hw
            · simp only [List.mem_singleton] at hw; subst hw; exact hp
            · cases hw
      exact .inr (.inr ⟨hp', fun p hpd => hd p (hdn p hpd)⟩)

omit [DecidableEq Q] [DecidableEq A] [DecidableEq W] in
private theorem callTrack_send_other {c c' : Db.Call (Q ⊕ Req)}
    {P : (A ⊕ Ans W) → Db.World (Q ⊕ Req) (A ⊕ Ans W) → Prop}
    (hsendP : ∀ a w, P a w → P a (w.send dbcfg c'))
    (hne : c'.id ≠ c.id) {w : Db.World (Q ⊕ Req) (A ⊕ Ans W)} (ht : CallTrack c P w) :
    CallTrack c P (w.send dbcfg c') := by
  rcases ht with ⟨h1, hc, hl, hd, hr⟩ | ⟨hp, hl, hr, a, hfa, hPa⟩ | ⟨hp, hd⟩
  · unfold World.send
    split
    · refine .inl ⟨by simp [List.countP_append, h1, hne], List.mem_append_left _ hc, hl, hd, hr⟩
    · refine .inl ⟨h1, hc, hl, hd, fun h => ?_⟩
      rcases List.mem_append.mp h with h | h
      · exact hr h
      · simp only [List.mem_singleton] at h; exact hne h.symm
  · have hPa' := hsendP a w hPa
    by_cases hlt : w.pending.length + w.lost.length < dbcfg.calls_max
    · simp only [World.send, hlt, ↓reduceIte] at hPa' ⊢
      refine .inr (.inl ⟨fun x hx => ?_, hl, hr, a, hfa, hPa'⟩)
      rcases List.mem_append.mp hx with h | h
      · exact hp x h
      · simp only [List.mem_singleton] at h; subst h; exact hne
    · simp only [World.send, hlt, ↓reduceIte] at hPa' ⊢
      refine .inr (.inl ⟨hp, hl, fun h => ?_, a, hfa, hPa'⟩)
      rcases List.mem_append.mp h with h | h
      · exact hr h
      · simp only [List.mem_singleton] at h; exact hne h.symm
  · unfold World.send
    split
    · refine .inr (.inr ⟨fun x hx => ?_, hd⟩)
      rcases List.mem_append.mp hx with h | h
      · exact hp x h
      · simp only [List.mem_singleton] at h; subst h; exact hne
    · exact .inr (.inr ⟨hp, hd⟩)

/-- **Parametric committed-call trace.** If a uniquely-numbered call `c` is observed at `m_out`
when `Gone c.id` holds in every world, never sent again, and answered `.committed a` at `m_ans`,
then any world postcondition `P a` established when `c` executes and preserved by subsequent store
steps holds in every world at `m_ans + 1`, and `Gone c.id` holds at every step after `m_ans`. -/
private theorem committed_call_post {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)}
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {c : Db.Call (Q ⊕ Req)} {m_out m_ans : Nat} {a : A ⊕ Ans W}
    (hlt : m_out < m_ans)
    (hout : r.event m_out = some (.output (.store c)))
    (hgone : ∀ w ∈ (store m_out).worlds, Gone c.id w)
    (huniq : ∀ m c', m_out < m → r.event m = some (.output (.store c')) → c'.id ≠ c.id)
    (hans : r.event m_ans = some (.input (.store ⟨c.id, .committed a⟩)))
    {P : (A ⊕ Ans W) → Db.World (Q ⊕ Req) (A ⊕ Ans W) → Prop}
    (hrunP : ∀ (w : Db.World (Q ⊕ Req) (A ⊕ Ans W)) x a' db',
      ((Worker.handler cfg q app).txnAt x c.request).run w.db = .ok (a', db') →
      c ∈ w.pending →
      P a' { w with db := db', pending := w.pending.erase c, done := w.done ++ [(c.id, a')] })
    (heffP : ∀ a' w w', P a' w → w' ∈ w.effects (Worker.handler cfg q app) ctxs → P a' w')
    (hansP : ∀ a' w rep w', P a' w → w' ∈ w.answer rep → P a' w')
    (hsendP : ∀ a' c' w, P a' w → P a' (w.send dbcfg c')) :
    (∀ w ∈ (store (m_ans + 1)).worlds, P a w) ∧
    (∀ m, m_ans < m → ∀ w ∈ (store m).worlds, ∀ w' ∈ w.expand (Worker.handler cfg q app) ctxs w.fuel,
      Gone c.id w') := by
  have htrack : ∀ m, m_out < m → m ≤ m_ans →
      ∀ w ∈ (store m).worlds, CallTrack c P w := by
    intro m hm hle
    induction m, hm using le_induction with
    | base =>
      obtain ⟨d, h1, hd⟩ := Option.map_eq_some_iff.mp (hstore m_out)
      obtain ⟨d', h2, hd'⟩ := Option.map_eq_some_iff.mp (hstore (m_out + 1))
      have hw := world_step_store h1 h2
      rw [hout] at hw
      intro w hwm
      rw [← hd', hw.1, hd] at hwm
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hwm
      obtain ⟨hp, hl, hdn, hr⟩ := hgone v hv
      unfold World.send
      split
      · exact .inl ⟨by rw [List.countP_append, List.countP_eq_zero.mpr (fun x hx => by simpa using hp x hx)]; simp,
          List.mem_append_right _ List.mem_cons_self, hl, hdn, hr⟩
      · exact .inr (.inr ⟨hp, hdn⟩)
    | succ m hm ih =>
      have hprev := ih (Nat.le_of_succ_le hle)
      obtain ⟨d, h1, hd⟩ := Option.map_eq_some_iff.mp (hstore m)
      obtain ⟨d', h2, hd'⟩ := Option.map_eq_some_iff.mp (hstore (m + 1))
      have hw := world_step_store h1 h2
      intro w hwm
      cases hev : r.event m with
      | none => rw [hev] at hw; exact hprev w (by rw [← hd, ← hw.1, hd']; exact hwm)
      | some ev =>
        rw [hev] at hw
        cases ev with
        | input x =>
          cases x with
          | store rep =>
            obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hw.1 (hd' ▸ hwm)
            have htu := callTrack_expand hrunP heffP _ v (hprev v (hd ▸ hv)) u hu
            by_cases hrid : rep.id = c.id
            · rcases rep with ⟨rid, rres⟩
              simp only at hrid; subst hrid
              cases rres with
              | committed a' =>
                have ⟨_, hgw⟩ := (callTrack_answer_other hansP htu hwu).1 rfl a' rfl
                exact .inr (.inr ⟨hgw.1, hgw.2.2.1⟩)
              | failed _ =>
                simp only [World.answer] at hwu
                rcases htu with ⟨h1c, hc, hl, hdn, hr⟩ | ⟨hp, hl, hr, _, _, _⟩ | ⟨hp, hdn⟩
                · split at hwu
                  · exact absurd (List.contains_iff_mem.mp ‹_›) hr
                  · split at hwu
                    · next x hfind =>
                      simp only [List.mem_singleton] at hwu; subst hwu
                      have hxmem := List.mem_of_find?_eq_some hfind
                      have hxid : x.id = c.id := by simpa using List.find?_some hfind
                      have hxeq : x = c := by
                        by_cases heq : x = c
                        · exact heq
                        · exfalso
                          have := countP_eq_one_erase h1c hc (by simp) x ((List.mem_erase_of_ne heq).mpr hxmem)
                          simp [hxid] at this
                      subst hxeq
                      exact .inr (.inr ⟨fun y hy => by simpa using countP_eq_one_erase h1c hc (by simp) y hy, hdn⟩)
                    · cases hwu
                · split at hwu
                  · exact absurd (List.contains_iff_mem.mp ‹_›) hr
                  · split at hwu
                    · next x hfind =>
                      have hxid : x.id = c.id := by simpa using List.find?_some hfind
                      exact absurd hxid (hp x (List.mem_of_find?_eq_some hfind))
                    · cases hwu
                · split at hwu
                  · simp only [List.mem_singleton] at hwu; subst hwu
                    exact .inr (.inr ⟨hp, hdn⟩)
                  · split at hwu
                    · next x hfind =>
                      have hxid : x.id = c.id := by simpa using List.find?_some hfind
                      exact absurd hxid (hp x (List.mem_of_find?_eq_some hfind))
                    · cases hwu
              | unknown =>
                simp only [World.answer] at hwu
                rcases htu with ⟨h1c, hc, hl, hdn, hr⟩ | ⟨hp, hl, hr, a', hfa, _⟩ | ⟨hp, hdn⟩
                · split at hwu
                  · next x hfind =>
                    simp only [List.mem_singleton] at hwu; subst hwu
                    have hxmem := List.mem_of_find?_eq_some hfind
                    have hxid : x.id = c.id := by simpa using List.find?_some hfind
                    have hxeq : x = c := by
                      by_cases heq : x = c
                      · exact heq
                      · exfalso
                        have := countP_eq_one_erase h1c hc (by simp) x ((List.mem_erase_of_ne heq).mpr hxmem)
                        simp [hxid] at this
                    subst hxeq
                    exact .inr (.inr ⟨fun y hy => by simpa using countP_eq_one_erase h1c hc (by simp) y hy, hdn⟩)
                  · next p _ hfind =>
                    have hpid : p.1 = c.id := by simpa using List.find?_some hfind
                    exact absurd hpid (hdn p (List.mem_of_find?_eq_some hfind))
                  · split at hwu
                    · exact absurd (List.contains_iff_mem.mp ‹_›) hr
                    · cases hwu
                · split at hwu
                  · next x hfind =>
                    have hxid : x.id = c.id := by simpa using List.find?_some hfind
                    exact absurd hxid (hp x (List.mem_of_find?_eq_some hfind))
                  · next p _ hfind =>
                    simp only [List.mem_singleton] at hwu; subst hwu
                    have hpmem := List.mem_of_find?_eq_some hfind
                    have hpid : p.1 = c.id := by simpa using List.find?_some hfind
                    have hpmem' : p ∈ u.done.filter (·.1 == c.id) :=
                      List.mem_filter.mpr ⟨hpmem, by simpa using hpid⟩
                    rw [hfa, List.mem_singleton] at hpmem'
                    subst hpmem'
                    exact .inr (.inr ⟨hp, fun q hq => by simpa using filter_erase_singleton hfa q hq⟩)
                  · split at hwu
                    · exact absurd (List.contains_iff_mem.mp ‹_›) hr
                    · cases hwu
                · split at hwu
                  · next x hfind =>
                    have hxid : x.id = c.id := by simpa using List.find?_some hfind
                    exact absurd hxid (hp x (List.mem_of_find?_eq_some hfind))
                  · next p _ hfind =>
                    have hpid : p.1 = c.id := by simpa using List.find?_some hfind
                    exact absurd hpid (hdn p (List.mem_of_find?_eq_some hfind))
                  · split at hwu
                    · simp only [List.mem_singleton] at hwu; subst hwu
                      exact .inr (.inr ⟨hp, hdn⟩)
                    · cases hwu
            · exact (callTrack_answer_other hansP htu hwu).2 hrid
          | ran _ _ _ | tick _ _ | submit _ =>
            exact hprev w (by rw [← hd, ← hw.1, hd']; exact hwm)
        | output out =>
          cases out with
          | store c' =>
            rw [← hd', hw.1, hd] at hwm
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hwm
            exact callTrack_send_other (hsendP · c') (huniq m c' hm hev) (hprev v hv)
          | run _ _ _ _ => exact hprev w (by rw [← hd, ← hw.1, hd']; exact hwm)
        | deliver _ | crash _ | start _ | restart | drop _ | duplicate _ | timeout _ _ | tick _ =>
          exact hprev w (by rw [← hd, ← hw.1, hd']; exact hwm)
  have hstep_ans : ∀ w ∈ (store (m_ans + 1)).worlds, P a w ∧ Gone c.id w := by
    obtain ⟨d, h1, hd⟩ := Option.map_eq_some_iff.mp (hstore m_ans)
    obtain ⟨d', h2, hd'⟩ := Option.map_eq_some_iff.mp (hstore (m_ans + 1))
    have hw := world_step_store h1 h2
    rw [hans] at hw
    intro w hwm
    obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hw.1 (hd' ▸ hwm)
    have htu := callTrack_expand hrunP heffP _ v (htrack m_ans hlt (Nat.le_refl _) v (hd ▸ hv)) u hu
    exact (callTrack_answer_other hansP htu hwu).1 rfl a rfl
  refine ⟨fun w hw => (hstep_ans w hw).1, fun m hm => ?_⟩
  induction m, hm using le_induction with
  | base =>
    intro w hw w' hw'
    exact gone_expand _ w (hstep_ans w hw).2 w' hw'
  | succ m hm ih =>
    obtain ⟨d, h1, hd⟩ := Option.map_eq_some_iff.mp (hstore m)
    obtain ⟨d', h2, hd'⟩ := Option.map_eq_some_iff.mp (hstore (m + 1))
    have hw := world_step_store h1 h2
    intro w hwm w' hw'
    cases hev : r.event m with
    | none => rw [hev] at hw; exact ih w (by rw [← hd, ← hw.1, hd']; exact hwm) w' hw'
    | some ev =>
      rw [hev] at hw
      cases ev with
      | input x =>
        cases x with
        | store rep =>
          obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hw.1 (hd' ▸ hwm)
          exact gone_expand _ w (gone_answer (ih v (hd ▸ hv) u hu) hwu) w' hw'
        | ran _ _ _ | tick _ _ | submit _ =>
          exact ih w (by rw [← hd, ← hw.1, hd']; exact hwm) w' hw'
      | output out =>
        cases out with
        | store c' =>
          rw [← hd', hw.1, hd] at hwm
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hwm
          exact gone_expand _ _ (gone_send (huniq m c' (Nat.lt_trans hlt hm) hev) (ih v hv v (Db.expand_self v _))) w' hw'
        | run _ _ _ _ => exact ih w (by rw [← hd, ← hw.1, hd']; exact hwm) w' hw'
      | deliver _ | crash _ | start _ | restart | drop _ | duplicate _ | timeout _ _ | tick _ =>
        exact ih w (by rw [← hd, ← hw.1, hd']; exact hwm) w' hw'

end WorldInvs

/-! ## Call freshness and store replies after `n₀` -/

section CallFreshness

variable {Q A W R : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R]
variable {cfg : Worker.Config R} {env : EnvModel (Worker.sig Q A W R)}
variable {D S E : Type} {clients : Outside (Worker.sig Q A W R) D} {dbcfg : Db.Config}
  {q : Queue W} {app : Handler Q A} {start : Db}
  {svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E} {event : Q → Option E}
  {ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx app.ids)}

private theorem callNumber_ne_of_salt_ne {a b n m : Nat}
    (hne : a ≠ b) (hn : n < 2 ^ 64) (hm : m < 2 ^ 64) :
    Worker.callNumber a n ≠ Worker.callNumber b m :=
  fun h => hne (Worker.callNumber_inj hn hm h).1

private theorem callNumber_ne_of_lt {a n m : Nat}
    (hlt : n < m) (hm : m < 2 ^ 64) :
    Worker.callNumber a n ≠ Worker.callNumber a m :=
  fun h => Nat.ne_of_lt hlt (Worker.callNumber_inj (Nat.lt_trans hlt hm) hm h).2

private theorem step_salt_eq {s : Worker.State} {msg : Worker.In Q A W R} :
    (Worker.step cfg s msg).1.salt =
      match msg with
      | .tick _ salt => some salt
      | .store _ | .ran _ _ _ | .submit _ => s.salt := by
  cases msg with
  | tick now salt =>
    simp only [Worker.step, Worker.tick]
    have h1 : ∀ s0 : Worker.State, (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.salt = s0.salt := by
      intro s0; unfold Worker.flush; split <;> simp [Worker.call]
    have h2 : ∀ s0 : Worker.State, (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.salt = s0.salt := by
      intro s0; unfold Worker.list; split <;> simp [Worker.call]
    rw [h2, h1]
    split <;> rfl
  | store rep =>
    simp only [Worker.step, Worker.stored]
    have hcn : ∀ s0 : Worker.State, (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.salt = s0.salt := by
      intro s0; unfold Worker.claimNext; split
      · split <;> simp [Worker.call]
      · rfl
    have hst : ∀ s0 t r, (Worker.started (Q := Q) (A := A) (W := W) cfg s0 t r).1.salt = s0.salt := by
      intro s0 t r; unfold Worker.started; split <;> rfl
    have hcl : (Worker.claimed (Q := Q) cfg s rep).1.salt = s.salt := by
      unfold Worker.claimed; split
      · rw [hcn, hst]
      · rfl
    have hen : ∀ s0 : Worker.State, (Worker.enlisted (Q := Q) cfg s0 rep).1.salt = s0.salt := by
      intro s0; unfold Worker.enlisted; split
      · rw [hcn]; cases rep.result with
        | committed a => cases a with | inl _ => rfl | inr a => cases a <;> rfl
        | failed _ | unknown => rfl
      · rfl
    have hfr : ∀ s0 : Worker.State, (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.salt = s0.salt := by
      intro s0; unfold Worker.flushReady; split
      · unfold Worker.flush; split <;> simp [Worker.call]
      · rfl
    have hfn : ∀ s0 : Worker.State, (Worker.finished (Q := Q) cfg s0 rep).1.salt = s0.salt := by
      intro s0; unfold Worker.finished; split
      · split
        · rfl
        · rw [hfr]
      · rw [hfr]
    rw [hfn, hen, hcl]
  | ran _ _ _ =>
    simp only [Worker.step, Worker.ran]
    have hfr : ∀ s0 : Worker.State, (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.salt = s0.salt := by
      intro s0; unfold Worker.flushReady; split
      · unfold Worker.flush; split <;> simp [Worker.call]
      · rfl
    split <;> rw [hfr]
  | submit _ => simp [Worker.step, Worker.call]

private theorem mem_of_contains_done {α : Type} {inst : BEq α} [LawfulBEq α]
    {l : List α} {p : α} (h : @List.contains α inst l p = true) : p ∈ l :=
  @List.elem_iff α inst _ p l |>.mp h

private theorem mem_of_mem_emits {effs : List (Effect (Worker.sig Q A W R) ())} {o : Worker.Out Q W}
    (h : o ∈ Effect.emits effs) : Effect.emit o ∈ effs := by
  simp only [Effect.emits, List.mem_filterMap] at h
  obtain ⟨e, he, hmap⟩ := h
  cases e with
  | emit o' => simp only [Option.some.injEq] at hmap; subst hmap; exact he
  | send _ _ | after _ _ | cancel _ | stop => simp at hmap

private theorem mem_emits_of_mem {effs : List (Effect (Worker.sig Q A W R) ())} {o : Worker.Out Q W}
    (h : Effect.emit o ∈ effs) : o ∈ Effect.emits effs :=
  List.mem_filterMap.mpr ⟨.emit o, h, rfl⟩

omit [DecidableEq R] in
private theorem gone_answer_none {w : Db.World (Q ⊕ Req) (A ⊕ Ans W)} {rep : Db.Reply (A ⊕ Ans W)}
    (hg : Gone rep.id w) : w.answer rep = [] := by
  rcases hg with ⟨hp, -, hd, hr⟩
  rcases rep with ⟨rid, rres⟩
  have hfp : w.pending.find? (fun x => x.id == rid) = none := by
    cases h : w.pending.find? (fun x => x.id == rid) with
    | none => rfl
    | some x =>
      have hxid : x.id = rid := by simpa using List.find?_some h
      exact absurd hxid (hp x (List.mem_of_find?_eq_some h))
  have hfd : w.done.find? (fun x => x.1 == rid) = none := by
    cases h : w.done.find? (fun x => x.1 == rid) with
    | none => rfl
    | some p =>
      have hpid : p.1 = rid := by simpa using List.find?_some h
      exact absurd hpid (hd p (List.mem_of_find?_eq_some h))
  have href : w.refused.contains rid = false := by
    cases h : w.refused.contains rid with
    | false => rfl
    | true => exact absurd (List.elem_iff.mp h) hr
  simp only [World.answer]
  cases rres with
  | committed a =>
    simp only
    split
    · next hcon => exact absurd rfl (hd (rid, a) (mem_of_contains_done hcon))
    · rfl
  | failed _ => simp only [href, Bool.false_eq_true, ↓reduceIte, hfp]
  | unknown => simp only [hfp, hfd, href, Bool.false_eq_true, ↓reduceIte]

omit [DecidableEq R] in
private theorem allow_not_gone {s s' : Db.State (Q ⊕ Req) (A ⊕ Ans W)} {rep : Db.Reply (A ⊕ Ans W)}
    (ha : s.allow (Worker.handler cfg q app) ctxs rep = some s')
    (hg : ∀ w ∈ s.worlds, Gone rep.id w) : False := by
  have hne : s'.worlds ≠ [] := by
    simp only [Db.State.allow] at ha
    split at ha
    · cases ha
    · next hne =>
      simp only [Option.some.injEq] at ha
      subst ha
      simpa [List.isEmpty_iff] using hne
  cases hw : s'.worlds with
  | nil => exact hne hw
  | cons w _ =>
    obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds ha (hw ▸ List.mem_cons_self ..)
    have hgu := gone_expand _ v (hg v hv) u hu
    rw [gone_answer_none hgu] at hwu
    cases hwu

private theorem pre_n0_no_salt0 {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)}
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {n₀ salt₀ : Nat} (hsteady : Steady r n₀) (hsalt_pos : 0 < salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.event m = some (.input (.tick t salt)) → salt ≠ salt₀) :
    ∀ m, m ≤ n₀ →
      ((r.state m).state ()).salt ≠ some salt₀ ∧
      (∀ e ∈ (r.state m).net, ∀ t salt, e.msg = .tick t salt → salt ≠ salt₀) ∧
      (∀ c, Worker.Out.store c ∈ (r.state m).outbox → ∀ nc < 2 ^ 64, c.id ≠ Worker.callNumber salt₀ nc) ∧
      (∀ w ∈ (store m).worlds, ∀ nc < 2 ^ 64, Gone (Worker.callNumber salt₀ nc) w) ∧
      (∀ e ∈ (r.state m).net, ∀ rep, e.msg = .store rep → ∀ nc < 2 ^ 64, rep.id ≠ Worker.callNumber salt₀ nc) := by
  intro m hm
  induction m with
  | zero =>
    obtain ⟨d, hseen, hd⟩ := Option.map_eq_some_iff.mp (hstore 0)
    have h0 : d.1.2 = { worlds := [{ db := start, pending := [], lost := [], done := [], refused := [] }] } := by
      simp [seen, taken, Outside.after, Worker.world, Outside.both, Db.outside] at hseen
      subst hseen; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [r.init]; simp [SysState.init, SysState.startActor, SysState.settle, SysState.performAll,
        SysState.blank, Worker.system, Worker.actor]
    · rw [r.init]; simp [SysState.init, SysState.startActor, SysState.settle, SysState.performAll,
        SysState.blank, Worker.system, Worker.actor]
    · rw [r.init]; simp [SysState.init, SysState.startActor, SysState.settle, SysState.performAll,
        SysState.blank, Worker.system, Worker.actor]
    · intro w hw nc _
      rw [← hd, h0] at hw
      simp only [List.mem_singleton] at hw; subst hw
      exact ⟨by simp, by simp, by simp, by simp⟩
    · rw [r.init]; simp [SysState.init, SysState.startActor, SysState.settle, SysState.performAll,
        SysState.blank, Worker.system, Worker.actor]
  | succ m ih =>
    obtain ⟨hsalt, hntick, hout, hgone, hnstore⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨d, h1, hd⟩ := Option.map_eq_some_iff.mp (hstore m)
    obtain ⟨d', h2, hd'⟩ := Option.map_eq_some_iff.mp (hstore (m + 1))
    have hws := world_step_store h1 h2
    have hst_eq_gone : d'.1.2 = d.1.2 →
        ∀ w ∈ (store (m + 1)).worlds, ∀ nc < 2 ^ 64, Gone (Worker.callNumber salt₀ nc) w := by
      intro heq w hw nc hnc
      exact hgone w (by rw [← hd, ← heq, hd']; exact hw) nc hnc
    cases hev : r.event m with
    | none =>
      rw [hev] at hws
      rw [System.Run.step_none hev]
      exact ⟨hsalt, hntick, hout, hst_eq_gone hws.1, hnstore⟩
    | some ev =>
      rw [hev] at hws
      have hst := System.Run.step_some hev
      cases ev with
      | input x =>
        have hstep := SysState.step_input.mp hst
        cases x with
        | store rep =>
          refine ⟨by rw [hstep]; exact hsalt, ?_, by rw [hstep]; exact hout, ?_, ?_⟩
          · intro e he t salt hmsg
            rw [hstep] at he
            simp only [List.mem_append, List.mem_singleton] at he
            rcases he with he | rfl
            · exact hntick e he t salt hmsg
            · cases hmsg
          · intro w hw nc hnc
            obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hws.1 (hd' ▸ hw)
            exact gone_answer (gone_expand _ v (hgone v (hd ▸ hv) nc hnc) u hu) hwu
          · intro e he rep' hmsg nc hnc
            rw [hstep] at he
            simp only [List.mem_append, List.mem_singleton] at he
            rcases he with he | rfl
            · exact hnstore e he rep' hmsg nc hnc
            · simp only [Worker.In.store.injEq] at hmsg; subst hmsg
              intro heq
              exact allow_not_gone hws.1 (fun w hw => heq ▸ hgone w (hd ▸ hw) nc hnc)
        | tick t salt =>
          have hne := hsalt_pre m t salt (Nat.lt_of_succ_le hm) hev
          refine ⟨by rw [hstep]; exact hsalt, ?_, by rw [hstep]; exact hout, hst_eq_gone hws.1, ?_⟩
          · intro e he t' salt' hmsg
            rw [hstep] at he
            simp only [List.mem_append, List.mem_singleton] at he
            rcases he with he | rfl
            · exact hntick e he t' salt' hmsg
            · simp only [Worker.In.tick.injEq] at hmsg
              exact hmsg.2 ▸ hne
          · intro e he rep hmsg nc hnc
            rw [hstep] at he
            simp only [List.mem_append, List.mem_singleton] at he
            rcases he with he | rfl
            · exact hnstore e he rep hmsg nc hnc
            · cases hmsg
        | ran _ _ _ | submit _ =>
          refine ⟨by rw [hstep]; exact hsalt, ?_, by rw [hstep]; exact hout, hst_eq_gone hws.1, ?_⟩
          · intro e he t' salt' hmsg
            rw [hstep] at he
            simp only [List.mem_append, List.mem_singleton] at he
            rcases he with he | rfl
            · exact hntick e he t' salt' hmsg
            · cases hmsg
          · intro e he rep hmsg nc hnc
            rw [hstep] at he
            simp only [List.mem_append, List.mem_singleton] at he
            rcases he with he | rfl
            · exact hnstore e he rep hmsg nc hnc
            · cases hmsg
      | output out =>
        obtain ⟨hmem, hc'⟩ := SysState.step_output.mp hst
        cases out with
        | store c =>
          refine ⟨by rw [hc']; exact hsalt, by rw [hc']; exact hntick,
            fun c' hc'm nc hnc => hout c' (List.mem_of_mem_erase (hc' ▸ hc'm)) nc hnc, ?_,
            by rw [hc']; exact hnstore⟩
          intro w hw nc hnc
          rw [← hd', hws.1, hd] at hw
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
          exact gone_send (hout c hmem nc hnc) (hgone v hv nc hnc)
        | run _ _ _ _ =>
          exact ⟨by rw [hc']; exact hsalt, by rw [hc']; exact hntick,
            fun c' hc'm nc hnc => hout c' (List.mem_of_mem_erase (hc' ▸ hc'm)) nc hnc,
            hst_eq_gone hws.1, by rw [hc']; exact hnstore⟩
      | drop e =>
        obtain ⟨-, -, hc'⟩ := SysState.step_drop.mp hst
        exact ⟨by rw [hc']; exact hsalt,
          fun e' he' => hntick e' (List.mem_of_mem_erase (hc' ▸ he')),
          by rw [hc']; exact hout, hst_eq_gone hws.1,
          fun e' he' => hnstore e' (List.mem_of_mem_erase (hc' ▸ he'))⟩
      | tick _ =>
        have hc' := SysState.step_tick.mp hst
        exact ⟨by rw [hc']; exact hsalt, by rw [hc']; exact hntick, by rw [hc']; exact hout,
          hst_eq_gone hws.1, by rw [hc']; exact hnstore⟩
      | timeout i _ =>
        cases i
        obtain ⟨-, hmem, -⟩ := SysState.step_timeout.mp hst
        rw [worker_timers_nil m] at hmem; cases hmem
      | crash i =>
        cases i
        obtain ⟨hstate, hnet, hout'⟩ := worker_crash_state hev
        exact ⟨by rw [hstate]; exact hsalt, fun e he => hntick e (hnet e he),
          by rw [hout']; exact hout, hst_eq_gone hws.1, fun e he => hnstore e (hnet e he)⟩
      | start i =>
        cases i
        obtain ⟨hstate, hnet, hout'⟩ := worker_start_state hev
        exact ⟨by rw [hstate]; exact hsalt, by rw [hnet]; exact hntick,
          by rw [hout']; exact hout, hst_eq_gone hws.1, by rw [hnet]; exact hnstore⟩
      | restart =>
        obtain ⟨hstate, hnet, hout'⟩ := worker_restart_state hev
        exact ⟨by rw [hstate]; simp, by rw [hnet]; simp, by rw [hout']; simp,
          hst_eq_gone hws.1, by rw [hnet]; simp⟩
      | deliver e =>
        obtain ⟨hmem, hstate, hnet, hout'⟩ := worker_deliver_state hev
        have hsalt' : ((r.state (m + 1)).state ()).salt ≠ some salt₀ := by
          rw [hstate, step_salt_eq]
          cases hmsg : e.msg with
          | tick t salt => exact fun h => hntick e hmem t salt hmsg (Option.some.inj h)
          | store _ | ran _ _ _ | submit _ => exact hsalt
        have hgetD : ((r.state (m + 1)).state ()).salt.getD 0 ≠ salt₀ := by
          cases h : ((r.state (m + 1)).state ()).salt with
          | none => exact Nat.ne_of_lt hsalt_pos
          | some s' => exact fun heq => hsalt' (heq ▸ h)
        refine ⟨hsalt', fun e' he' => hntick e' (List.mem_of_mem_erase (hnet ▸ he')), ?_,
          hst_eq_gone hws.1, fun e' he' => hnstore e' (List.mem_of_mem_erase (hnet ▸ he'))⟩
        intro c hc nc hnc
        rw [hout', List.mem_append] at hc
        rcases hc with hc | hc
        · exact hout c hc nc hnc
        · have heff := mem_of_mem_emits hc
          obtain ⟨-, hnum, -⟩ := (Worker.step_calls_numbered (cfg := cfg) ((r.state m).state ()) e.msg).1
          obtain ⟨k, -, hkhi, hcid⟩ := hnum c heff
          rw [← hstate] at hcid hkhi
          rw [hcid]
          exact callNumber_ne_of_salt_ne hgetD (Nat.lt_trans hkhi (hsteady.2 (m + 1))) hnc
      | duplicate e =>
        obtain ⟨hmem, hstate, hnet, hout'⟩ := worker_duplicate_state hev
        have hsalt' : ((r.state (m + 1)).state ()).salt ≠ some salt₀ := by
          rw [hstate, step_salt_eq]
          cases hmsg : e.msg with
          | tick t salt => exact fun h => hntick e hmem t salt hmsg (Option.some.inj h)
          | store _ | ran _ _ _ | submit _ => exact hsalt
        have hgetD : ((r.state (m + 1)).state ()).salt.getD 0 ≠ salt₀ := by
          cases h : ((r.state (m + 1)).state ()).salt with
          | none => exact Nat.ne_of_lt hsalt_pos
          | some s' => exact fun heq => hsalt' (heq ▸ h)
        refine ⟨hsalt', by rw [hnet]; exact hntick, ?_, hst_eq_gone hws.1, by rw [hnet]; exact hnstore⟩
        intro c hc nc hnc
        rw [hout', List.mem_append] at hc
        rcases hc with hc | hc
        · exact hout c hc nc hnc
        · have heff := mem_of_mem_emits hc
          obtain ⟨-, hnum, -⟩ := (Worker.step_calls_numbered (cfg := cfg) ((r.state m).state ()) e.msg).1
          obtain ⟨k, -, hkhi, hcid⟩ := hnum c heff
          rw [← hstate] at hcid hkhi
          rw [hcid]
          exact callNumber_ne_of_salt_ne hgetD (Nat.lt_trans hkhi (hsteady.2 (m + 1))) hnc

private theorem nextCall_step_le {r : Run cfg env} {n₀ m : Nat} (hsteady : Steady r n₀) (hm : n₀ ≤ m) :
    ((r.state m).state ()).nextCall ≤ ((r.state (m + 1)).state ()).nextCall := by
  have hnc := hsteady.1 m hm
  cases hev : r.event m with
  | none => rw [System.Run.step_none hev]; exact Nat.le_refl _
  | some ev =>
    have hst := System.Run.step_some hev
    cases ev with
    | input _ => rw [SysState.step_input.mp hst]; exact Nat.le_refl _
    | output _ => rw [(SysState.step_output.mp hst).2]; exact Nat.le_refl _
    | tick _ => rw [SysState.step_tick.mp hst]; exact Nat.le_refl _
    | crash i => cases i; exact absurd hev hnc.1
    | restart => exact absurd hev hnc.2.1
    | drop e => exact absurd hev (hnc.2.2.1 e)
    | duplicate e => exact absurd hev (hnc.2.2.2 e)
    | timeout i _ =>
      cases i; obtain ⟨-, hmem, -⟩ := SysState.step_timeout.mp hst
      rw [worker_timers_nil m] at hmem; cases hmem
    | start i =>
      cases i; obtain ⟨hstate, -, -⟩ := worker_start_state hev
      rw [hstate]; exact Nat.le_refl _
    | deliver e =>
      obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hev
      rw [hstate]
      exact (Worker.step_calls_numbered (cfg := cfg) ((r.state m).state ()) e.msg).1.1

private theorem nextCall_mono {r : Run cfg env} {n₀ m m' : Nat} (hsteady : Steady r n₀)
    (hm : n₀ ≤ m) (hle : m ≤ m') :
    ((r.state m).state ()).nextCall ≤ ((r.state m').state ()).nextCall := by
  induction m', hle using le_induction with
  | base => exact Nat.le_refl _
  | succ k hk ih => exact Nat.le_trans ih (nextCall_step_le hsteady (Nat.le_trans hm hk))

private theorem post_n0_fresh_inv {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)}
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {n₀ salt₀ : Nat} (hsteady : Steady r n₀) (hsalt_pos : 0 < salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.event m = some (.input (.tick t salt)) → salt ≠ salt₀) :
    ∀ m, n₀ ≤ m →
      (∀ c, Worker.Out.store c ∈ (r.state m).outbox →
        ∀ nc, ((r.state m).state ()).nextCall ≤ nc → nc < 2 ^ 64 → c.id ≠ Worker.callNumber salt₀ nc) ∧
      (∀ w ∈ (store m).worlds,
        ∀ nc, ((r.state m).state ()).nextCall ≤ nc → nc < 2 ^ 64 → Gone (Worker.callNumber salt₀ nc) w) ∧
      (∀ e ∈ (r.state m).net, ∀ rep, e.msg = .store rep →
        ∀ nc, ((r.state m).state ()).nextCall ≤ nc → nc < 2 ^ 64 → rep.id ≠ Worker.callNumber salt₀ nc) := by
  intro m hm
  induction m, hm using le_induction with
  | base =>
    obtain ⟨-, -, hout, hgone, hnstore⟩ := pre_n0_no_salt0 hstore hsteady hsalt_pos hsalt_pre n₀ (Nat.le_refl _)
    exact ⟨fun c hc nc _ hnc => hout c hc nc hnc,
      fun w hw nc _ hnc => hgone w hw nc hnc,
      fun e he rep hmsg nc _ hnc => hnstore e he rep hmsg nc hnc⟩
  | succ m hm ih =>
    obtain ⟨hout, hgone, hnstore⟩ := ih
    have hle := nextCall_step_le hsteady hm
    have hnc := hsteady.1 m hm
    obtain ⟨d, h1, hd⟩ := Option.map_eq_some_iff.mp (hstore m)
    obtain ⟨d', h2, hd'⟩ := Option.map_eq_some_iff.mp (hstore (m + 1))
    have hws := world_step_store h1 h2
    have hst_eq_gone : d'.1.2 = d.1.2 →
        ∀ w ∈ (store (m + 1)).worlds,
          ∀ nc, ((r.state (m + 1)).state ()).nextCall ≤ nc → nc < 2 ^ 64 → Gone (Worker.callNumber salt₀ nc) w :=
      fun heq w hw nc hlo hhi =>
        hgone w (by rw [← hd, ← heq, hd']; exact hw) nc (Nat.le_trans hle hlo) hhi
    cases hev : r.event m with
    | none =>
      rw [hev] at hws
      have hst_gone := hst_eq_gone hws.1
      rw [System.Run.step_none hev] at hst_gone ⊢
      exact ⟨hout, hst_gone, hnstore⟩
    | some ev =>
      rw [hev] at hws
      have hst := System.Run.step_some hev
      cases ev with
      | input x =>
        have hstep := SysState.step_input.mp hst
        have hnc_eq : ((r.state (m + 1)).state ()).nextCall = ((r.state m).state ()).nextCall := by rw [hstep]
        cases x with
        | store rep =>
          refine ⟨by rw [hstep]; exact hout, ?_, ?_⟩
          · intro w hw nc hlo hhi
            obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hws.1 (hd' ▸ hw)
            exact gone_answer (gone_expand _ v (hgone v (hd ▸ hv) nc (hnc_eq ▸ hlo) hhi) u hu) hwu
          · intro e he rep' hmsg nc hlo hhi
            rw [hstep] at he
            simp only [List.mem_append, List.mem_singleton] at he
            rcases he with he | rfl
            · exact hnstore e he rep' hmsg nc (hnc_eq ▸ hlo) hhi
            · simp only [Worker.In.store.injEq] at hmsg; subst hmsg
              intro heq
              exact allow_not_gone hws.1 (fun w hw => heq ▸ hgone w (hd ▸ hw) nc (hnc_eq ▸ hlo) hhi)
        | tick _ _ | ran _ _ _ | submit _ =>
          refine ⟨by rw [hstep]; exact hout, hst_eq_gone hws.1, ?_⟩
          intro e he rep hmsg nc hlo hhi
          rw [hstep] at he
          simp only [List.mem_append, List.mem_singleton] at he
          rcases he with he | rfl
          · exact hnstore e he rep hmsg nc (hnc_eq ▸ hlo) hhi
          · cases hmsg
      | output out =>
        obtain ⟨hmem, hc'⟩ := SysState.step_output.mp hst
        have hnc_eq : ((r.state (m + 1)).state ()).nextCall = ((r.state m).state ()).nextCall := by rw [hc']
        cases out with
        | store c =>
          refine ⟨fun c' hc'm nc hlo hhi => hout c' (List.mem_of_mem_erase (hc' ▸ hc'm)) nc (hnc_eq ▸ hlo) hhi,
            ?_, fun e he rep hmsg nc hlo hhi => by rw [hc'] at he; exact hnstore e he rep hmsg nc (hnc_eq ▸ hlo) hhi⟩
          intro w hw nc hlo hhi
          rw [← hd', hws.1, hd] at hw
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
          exact gone_send (hout c hmem nc (hnc_eq ▸ hlo) hhi) (hgone v hv nc (hnc_eq ▸ hlo) hhi)
        | run _ _ _ _ =>
          exact ⟨fun c' hc'm nc hlo hhi => hout c' (List.mem_of_mem_erase (hc' ▸ hc'm)) nc (hnc_eq ▸ hlo) hhi,
            hst_eq_gone hws.1,
            fun e he rep hmsg nc hlo hhi => by rw [hc'] at he; exact hnstore e he rep hmsg nc (hnc_eq ▸ hlo) hhi⟩
      | tick _ =>
        have hc' := SysState.step_tick.mp hst
        exact ⟨by rw [hc']; exact hout, hst_eq_gone hws.1, by rw [hc']; exact hnstore⟩
      | crash i => cases i; exact absurd hev hnc.1
      | restart => exact absurd hev hnc.2.1
      | drop e => exact absurd hev (hnc.2.2.1 e)
      | duplicate e => exact absurd hev (hnc.2.2.2 e)
      | timeout i _ =>
        cases i; obtain ⟨-, hmem, -⟩ := SysState.step_timeout.mp hst
        rw [worker_timers_nil m] at hmem; cases hmem
      | start i =>
        cases i
        obtain ⟨hstate, hnet, hout'⟩ := worker_start_state hev
        have hnc_eq : ((r.state (m + 1)).state ()).nextCall = ((r.state m).state ()).nextCall := by rw [hstate]
        exact ⟨fun c hc nc hlo hhi => hout c (hout' ▸ hc) nc (hnc_eq ▸ hlo) hhi,
          hst_eq_gone hws.1,
          fun e he rep hmsg nc hlo hhi => hnstore e (hnet ▸ he) rep hmsg nc (hnc_eq ▸ hlo) hhi⟩
      | deliver e =>
        obtain ⟨-, hstate, hnet, hout'⟩ := worker_deliver_state hev
        refine ⟨?_, hst_eq_gone hws.1,
          fun e' he' rep hmsg nc hlo hhi =>
            hnstore e' (List.mem_of_mem_erase (hnet ▸ he')) rep hmsg nc (Nat.le_trans hle hlo) hhi⟩
        intro c hc nc hlo hhi
        rw [hout', List.mem_append] at hc
        rcases hc with hc | hc
        · exact hout c hc nc (Nat.le_trans hle hlo) hhi
        · have heff := mem_of_mem_emits hc
          obtain ⟨-, hnum, -⟩ := (Worker.step_calls_numbered (cfg := cfg) ((r.state m).state ()) e.msg).1
          obtain ⟨k, -, hkhi, hcid⟩ := hnum c heff
          rw [← hstate] at hcid hkhi
          rw [hcid]
          by_cases hs : ((r.state (m + 1)).state ()).salt.getD 0 = salt₀
          · rw [hs]
            exact callNumber_ne_of_lt (Nat.lt_of_lt_of_le hkhi hlo) hhi
          · exact callNumber_ne_of_salt_ne hs (Nat.lt_trans hkhi (hsteady.2 (m + 1))) hhi

private def outboxIdCount (id : Nat) (out : List (Worker.Out Q W)) : Nat :=
  out.countP fun
    | .store c => c.id == id
    | .run _ _ _ _ => false

private theorem countP_emits_store_le_one {effs : List (Effect (Worker.sig Q A W R) ())}
    (hnodup : (effs.filterMap fun | .emit (.store c) => some c.id | _ => none).Nodup) (id : Nat) :
    outboxIdCount id (Effect.emits effs) ≤ 1 := by
  induction effs with
  | nil => simp [outboxIdCount, Effect.emits]
  | cons e es ih =>
    cases e with
    | emit out =>
      cases out with
      | store c =>
        simp only [List.filterMap_cons, List.nodup_cons] at hnodup
        simp only [outboxIdCount, Effect.emits, List.filterMap_cons, List.countP_cons]
        by_cases heq : c.id = id
        · subst heq
          have h0 : outboxIdCount c.id (Effect.emits es) = 0 := by
            simp only [outboxIdCount, List.countP_eq_zero]
            intro o ho
            have hmem := mem_of_mem_emits ho
            cases o with
            | store c' =>
              simp only [beq_iff_eq]
              intro hcid
              exact hnodup.1 (List.mem_filterMap.mpr ⟨.emit (.store c'), hmem, by simp [hcid]⟩)
            | run _ _ _ _ => simp
          simp only [outboxIdCount, Effect.emits] at h0
          simp [h0]
        · have hne : (c.id == id) = false := beq_false_of_ne heq
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact ih hnodup.2
      | run _ _ _ _ =>
        simp only [List.filterMap_cons] at hnodup
        simpa [outboxIdCount, Effect.emits] using ih hnodup
    | send _ _ | after _ _ | cancel _ | stop =>
      simp only [List.filterMap_cons] at hnodup
      simpa [outboxIdCount, Effect.emits] using ih hnodup

omit [DecidableEq Q] [DecidableEq W] in
private theorem outboxIdCount_eq_zero_of_ne {id : Nat} {out : List (Worker.Out Q W)}
    (h : ∀ c, Worker.Out.store c ∈ out → c.id ≠ id) : outboxIdCount id out = 0 := by
  simp only [outboxIdCount, List.countP_eq_zero]
  intro o ho
  cases o with
  | store c => simpa using h c ho
  | run _ _ _ _ => simp

private theorem outboxIdCount_erase_self {id : Nat} {c : Db.Call (Q ⊕ Req)}
    {out : List (Worker.Out Q W)} (h1 : outboxIdCount id out = 1)
    (hmem : Worker.Out.store c ∈ out) (hid : c.id = id) :
    outboxIdCount id (out.erase (.store c)) = 0 := by
  have h := countP_eq_one_erase h1 hmem (by simp [hid])
  simp only [outboxIdCount, List.countP_eq_zero]
  exact fun y hy => by simp [h y hy]

private theorem outboxIdCount_erase_other {id : Nat} {o : Worker.Out Q W}
    {out : List (Worker.Out Q W)} (hmem : o ∈ out)
    (hne : ∀ c, o = .store c → c.id ≠ id) :
    outboxIdCount id (out.erase o) = outboxIdCount id out := by
  induction out with
  | nil => cases hmem
  | cons x xs ih =>
    by_cases hxo : x = o
    · subst hxo
      simp only [List.erase_cons_head, outboxIdCount, List.countP_cons]
      cases x with
      | store c =>
        have hf : (c.id == id) = false := beq_false_of_ne (hne c rfl)
        simp [hf]
      | run _ _ _ _ => simp
    · have hne' : (x == o) = false := beq_false_of_ne hxo
      simp only [List.erase_cons, hne', Bool.false_eq_true, ↓reduceIte, outboxIdCount, List.countP_cons]
      have hrec := ih ((List.mem_cons.mp hmem).resolve_left (Ne.symm hxo))
      simp only [outboxIdCount] at hrec
      rw [hrec]

private theorem fresh_call_out_track {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)} (hfair : r.Fair)
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {n₀ salt₀ : Nat} (hsteady : Steady r n₀) (hsalt_pos : 0 < salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.event m = some (.input (.tick t salt)) → salt ≠ salt₀)
    {m : Nat} {e : Envelope (Worker.sig Q A W R)} {c : Db.Call (Q ⊕ Req)}
    (hm : n₀ ≤ m) (hev : r.event m = some (.deliver e))
    (hsalt : ((r.state (m + 1)).state ()).salt = some salt₀)
    (hc : Effect.emit (Worker.Out.store c) ∈ (Worker.step cfg ((r.state m).state ()) e.msg).2) :
    Worker.Out.store c ∉ (r.state m).outbox ∧
    Worker.Out.store c ∈ (r.state (m + 1)).outbox ∧
    ∃ m_out, m < m_out ∧ r.event m_out = some (.output (.store c)) ∧
      (∀ j, m < j → j ≤ m_out → ∀ w ∈ (store j).worlds, Gone c.id w) ∧
      (∀ j c', m_out < j → r.event j = some (.output (.store c')) → c'.id ≠ c.id) := by
  obtain ⟨-, hstate, -, hout'⟩ := worker_deliver_state hev
  obtain ⟨hnc_le, hnum, hnodup⟩ := (Worker.step_calls_numbered (cfg := cfg) ((r.state m).state ()) e.msg).1
  obtain ⟨k, hklo, hkhi, hcid⟩ := hnum c hc
  rw [← hstate, hsalt] at hcid
  rw [← hstate] at hkhi
  simp only [Option.getD_some] at hcid
  have hklt : k < 2 ^ 64 := Nat.lt_trans hkhi (hsteady.2 (m + 1))
  obtain ⟨hout_m, hgone_m, -⟩ := post_n0_fresh_inv hstore hsteady hsalt_pos hsalt_pre m hm
  have hnot_in : Worker.Out.store c ∉ (r.state m).outbox :=
    fun hmem => hout_m c hmem k hklo hklt hcid
  have hin : Worker.Out.store c ∈ (r.state (m + 1)).outbox := by
    rw [hout', List.mem_append]
    exact .inr (mem_emits_of_mem hc)
  have hcnt0 : outboxIdCount c.id (r.state m).outbox = 0 :=
    outboxIdCount_eq_zero_of_ne (fun c' hc' => fun heq => hout_m c' hc' k hklo hklt (heq.trans hcid))
  have hcnt1 : outboxIdCount c.id (r.state (m + 1)).outbox = 1 := by
    rw [hout']
    have hsplit : outboxIdCount c.id ((r.state m).outbox ++ Effect.emits (Worker.step cfg ((r.state m).state ()) e.msg).2) =
        outboxIdCount c.id (r.state m).outbox +
          outboxIdCount c.id (Effect.emits (Worker.step cfg ((r.state m).state ()) e.msg).2) :=
      List.countP_append
    rw [hsplit, hcnt0, Nat.zero_add]
    have hle1 := countP_emits_store_le_one hnodup c.id
    have hge1 : 0 < outboxIdCount c.id (Effect.emits (Worker.step cfg ((r.state m).state ()) e.msg).2) := by
      simp only [outboxIdCount, List.countP_pos_iff]
      exact ⟨.store c, mem_emits_of_mem hc, by simp⟩
    omega
  have hgone_m1 : ∀ w ∈ (store (m + 1)).worlds, Gone c.id w := by
    obtain ⟨d, h1, hd⟩ := Option.map_eq_some_iff.mp (hstore m)
    obtain ⟨d', h2, hd'⟩ := Option.map_eq_some_iff.mp (hstore (m + 1))
    have hws := world_step_store h1 h2
    rw [hev] at hws
    intro w hw
    rw [hcid]
    exact hgone_m w (by rw [← hd, ← hws.1, hd']; exact hw) k hklo hklt
  have hno_emit_after : ∀ j, m + 1 ≤ j → ∀ e' c', r.event j = some (.deliver e') →
      Effect.emit (Worker.Out.store c') ∈ (Worker.step cfg ((r.state j).state ()) e'.msg).2 →
      c'.id ≠ c.id := by
    intro j hj e' c' hevj hc'
    obtain ⟨-, hstj, -, -⟩ := worker_deliver_state hevj
    obtain ⟨-, hnumj, -⟩ := (Worker.step_calls_numbered (cfg := cfg) ((r.state j).state ()) e'.msg).1
    obtain ⟨k', hk'lo, hk'hi, hc'id⟩ := hnumj c' hc'
    rw [← hstj] at hc'id hk'hi
    rw [hc'id, hcid]
    by_cases hs : ((r.state (j + 1)).state ()).salt.getD 0 = salt₀
    · rw [hs]
      have hmono := nextCall_mono hsteady (Nat.le_trans hm (Nat.le_succ _)) hj
      exact Ne.symm (callNumber_ne_of_lt (Nat.lt_of_lt_of_le hkhi (Nat.le_trans hmono hk'lo))
        (Nat.lt_trans hk'hi (hsteady.2 (j + 1))))
    · exact callNumber_ne_of_salt_ne hs (Nat.lt_trans hk'hi (hsteady.2 (j + 1))) hklt
  have hinv : ∀ j, m + 1 ≤ j →
      (outboxIdCount c.id (r.state j).outbox = 1 ∧ Worker.Out.store c ∈ (r.state j).outbox ∧
        ∀ w ∈ (store j).worlds, Gone c.id w) ∨
      outboxIdCount c.id (r.state j).outbox = 0 := by
    intro j hj
    induction j, hj using le_induction with
    | base => exact .inl ⟨hcnt1, hin, hgone_m1⟩
    | succ j hj ih =>
      have hjm : n₀ ≤ j := Nat.le_trans hm (Nat.le_trans (Nat.le_succ _) hj)
      have hnc := hsteady.1 j hjm
      obtain ⟨d, h1, hd⟩ := Option.map_eq_some_iff.mp (hstore j)
      obtain ⟨d', h2, hd'⟩ := Option.map_eq_some_iff.mp (hstore (j + 1))
      have hws := world_step_store h1 h2
      cases hevj : r.event j with
      | none => rw [System.Run.step_none hevj]; rw [hevj] at hws; simpa [← hd', hws.1, hd] using ih
      | some ev =>
        rw [hevj] at hws
        have hst := System.Run.step_some hevj
        cases ev with
        | input x =>
          have hstep := SysState.step_input.mp hst
          rcases ih with ⟨h1c, hmemc, hgc⟩ | h0c
          · refine .inl ⟨by rw [hstep]; exact h1c, by rw [hstep]; exact hmemc, ?_⟩
            cases x with
            | store rep =>
              intro w hw
              obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hws.1 (hd' ▸ hw)
              exact gone_answer (gone_expand _ v (hgc v (hd ▸ hv)) u hu) hwu
            | tick _ _ | ran _ _ _ | submit _ =>
              intro w hw; exact hgc w (by rw [← hd, ← hws.1, hd']; exact hw)
          · exact .inr (by rw [hstep]; exact h0c)
        | output out =>
          obtain ⟨hmem, hc'⟩ := SysState.step_output.mp hst
          rcases ih with ⟨h1c, hmemc, hgc⟩ | h0c
          · cases out with
            | store c' =>
              by_cases hid : c'.id = c.id
              · exact .inr (by rw [hc']; exact outboxIdCount_erase_self h1c hmem hid)
              · refine .inl ⟨?_, ?_, ?_⟩
                · rw [hc', outboxIdCount_erase_other hmem (fun x hx => (Worker.Out.store.inj hx) ▸ hid)]; exact h1c
                · rw [hc']
                  exact (List.mem_erase_of_ne (fun h => hid (congrArg Db.Call.id (Worker.Out.store.inj h)).symm)).mpr hmemc
                · intro w hw
                  rw [← hd', hws.1, hd] at hw
                  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
                  exact gone_send hid (hgc v hv)
            | run _ _ _ _ =>
              refine .inl ⟨?_, ?_, fun w hw => hgc w (by rw [← hd, ← hws.1, hd']; exact hw)⟩
              · rw [hc', outboxIdCount_erase_other hmem (fun _ h => by cases h)]; exact h1c
              · rw [hc']; exact (List.mem_erase_of_ne (by intro h; cases h)).mpr hmemc
          · refine .inr ?_
            rw [hc']; simp only
            have h0le : outboxIdCount c.id ((r.state j).outbox.erase out) ≤ outboxIdCount c.id (r.state j).outbox :=
              List.Sublist.countP_le List.erase_sublist
            omega
        | tick _ =>
          have hc' := SysState.step_tick.mp hst
          rcases ih with ⟨h1c, hmemc, hgc⟩ | h0c
          · exact .inl ⟨by rw [hc']; exact h1c, by rw [hc']; exact hmemc,
              fun w hw => hgc w (by rw [← hd, ← hws.1, hd']; exact hw)⟩
          · exact .inr (by rw [hc']; exact h0c)
        | crash i => cases i; exact absurd hevj hnc.1
        | restart => exact absurd hevj hnc.2.1
        | drop e' => exact absurd hevj (hnc.2.2.1 e')
        | duplicate e' => exact absurd hevj (hnc.2.2.2 e')
        | timeout i _ =>
          cases i; obtain ⟨-, hmem, -⟩ := SysState.step_timeout.mp hst
          rw [worker_timers_nil j] at hmem; cases hmem
        | start i =>
          cases i; obtain ⟨-, -, houtj⟩ := worker_start_state hevj
          rcases ih with ⟨h1c, hmemc, hgc⟩ | h0c
          · exact .inl ⟨by rw [houtj]; exact h1c, by rw [houtj]; exact hmemc,
              fun w hw => hgc w (by rw [← hd, ← hws.1, hd']; exact hw)⟩
          · exact .inr (by rw [houtj]; exact h0c)
        | deliver e' =>
          obtain ⟨-, -, -, houtj⟩ := worker_deliver_state hevj
          have hadd0 : outboxIdCount c.id (Effect.emits (Worker.step cfg ((r.state j).state ()) e'.msg).2) = 0 :=
            outboxIdCount_eq_zero_of_ne (fun c' hc' =>
              hno_emit_after j hj e' c' hevj (mem_of_mem_emits hc'))
          have hcnt_eq : outboxIdCount c.id (r.state (j + 1)).outbox = outboxIdCount c.id (r.state j).outbox := by
            rw [houtj]
            have hsp : outboxIdCount c.id ((r.state j).outbox ++ Effect.emits (Worker.step cfg ((r.state j).state ()) e'.msg).2) =
                outboxIdCount c.id (r.state j).outbox +
                  outboxIdCount c.id (Effect.emits (Worker.step cfg ((r.state j).state ()) e'.msg).2) :=
              List.countP_append
            rw [hsp, hadd0, Nat.add_zero]
          rcases ih with ⟨h1c, hmemc, hgc⟩ | h0c
          · exact .inl ⟨hcnt_eq ▸ h1c, by rw [houtj]; exact List.mem_append_left _ hmemc,
              fun w hw => hgc w (by rw [← hd, ← hws.1, hd']; exact hw)⟩
          · exact .inr (hcnt_eq ▸ h0c)
  have hzero_stay : ∀ j₀, m + 1 ≤ j₀ → outboxIdCount c.id (r.state j₀).outbox = 0 →
      ∀ j, j₀ ≤ j → outboxIdCount c.id (r.state j).outbox = 0 := by
    intro j₀ hj₀ h0 j hj
    induction j, hj using le_induction with
    | base => exact h0
    | succ j hj ih =>
      have hjm : n₀ ≤ j := Nat.le_trans hm (Nat.le_trans (Nat.le_succ _) (Nat.le_trans hj₀ hj))
      have hnc := hsteady.1 j hjm
      cases hevj : r.event j with
      | none => rw [System.Run.step_none hevj]; exact ih
      | some ev =>
        have hst := System.Run.step_some hevj
        cases ev with
        | input _ => rw [SysState.step_input.mp hst]; exact ih
        | output out =>
          obtain ⟨-, hc'⟩ := SysState.step_output.mp hst
          rw [hc']; simp only
          have hle : outboxIdCount c.id ((r.state j).outbox.erase out) ≤ outboxIdCount c.id (r.state j).outbox :=
            List.Sublist.countP_le List.erase_sublist
          omega
        | tick _ => rw [SysState.step_tick.mp hst]; exact ih
        | crash i => cases i; exact absurd hevj hnc.1
        | restart => exact absurd hevj hnc.2.1
        | drop e' => exact absurd hevj (hnc.2.2.1 e')
        | duplicate e' => exact absurd hevj (hnc.2.2.2 e')
        | timeout i _ =>
          cases i; obtain ⟨-, hmem, -⟩ := SysState.step_timeout.mp hst
          rw [worker_timers_nil j] at hmem; cases hmem
        | start i => cases i; rw [(worker_start_state hevj).2.2]; exact ih
        | deliver e' =>
          obtain ⟨-, -, -, houtj⟩ := worker_deliver_state hevj
          have hadd0 : outboxIdCount c.id (Effect.emits (Worker.step cfg ((r.state j).state ()) e'.msg).2) = 0 :=
            outboxIdCount_eq_zero_of_ne (fun c' hc' =>
              hno_emit_after j (Nat.le_trans hj₀ hj) e' c' hevj (mem_of_mem_emits hc'))
          rw [houtj]
          have hsp : outboxIdCount c.id ((r.state j).outbox ++ Effect.emits (Worker.step cfg ((r.state j).state ()) e'.msg).2) =
              outboxIdCount c.id (r.state j).outbox +
                outboxIdCount c.id (Effect.emits (Worker.step cfg ((r.state j).state ()) e'.msg).2) :=
            List.countP_append
          rw [hsp, ih, hadd0]
  obtain ⟨m_out, hm_out, hev_out⟩ := output_taken_steady hfair hsteady (Nat.le_trans hm (Nat.le_succ _)) hin
  have hcnt_at_out : outboxIdCount c.id (r.state m_out).outbox = 1 := by
    have hmem_out := (SysState.step_output.mp (System.Run.step_some hev_out)).1
    rcases hinv m_out hm_out with ⟨h1c, -, -⟩ | h0c
    · exact h1c
    · exfalso
      have hpos : 0 < outboxIdCount c.id (r.state m_out).outbox := by
        simp only [outboxIdCount, List.countP_pos_iff]
        exact ⟨.store c, hmem_out, by simp⟩
      omega
  have hcnt_after_out : outboxIdCount c.id (r.state (m_out + 1)).outbox = 0 := by
    obtain ⟨hmem_out, hc'⟩ := SysState.step_output.mp (System.Run.step_some hev_out)
    rw [hc']
    exact outboxIdCount_erase_self hcnt_at_out hmem_out rfl
  refine ⟨hnot_in, hin, m_out, hm_out, hev_out, ?_, ?_⟩
  · intro j hmj hjm_out w hw
    rcases hinv j hmj with ⟨-, -, hgc⟩ | h0c
    · exact hgc w hw
    · exfalso
      have h0 := hzero_stay j hmj h0c m_out hjm_out
      omega
  · intro j c' hlt hevj
    have hmem_j := (SysState.step_output.mp (System.Run.step_some hevj)).1
    have h0 := hzero_stay (m_out + 1) (Nat.le_trans hm_out (Nat.le_succ _)) hcnt_after_out j hlt
    intro hid
    have hpos : 0 < outboxIdCount c.id (r.state j).outbox := by
      simp only [outboxIdCount, List.countP_pos_iff]
      exact ⟨.store c', hmem_j, by simp [hid]⟩
    omega

omit [DecidableEq A] [DecidableEq W] [DecidableEq R] in
private theorem case3_expand {id : Nat} (n : Nat) (v0 : Db.World (Q ⊕ Req) (A ⊕ Ans W))
    (hv0 : (∀ x ∈ v0.pending, x.id ≠ id) ∧ (∀ p ∈ v0.done, p.1 ≠ id))
    {u0 : Db.World (Q ⊕ Req) (A ⊕ Ans W)} (hu0 : u0 ∈ v0.expand (Worker.handler cfg q app) ctxs n) :
    (∀ x ∈ u0.pending, x.id ≠ id) ∧ (∀ p ∈ u0.done, p.1 ≠ id) := by
  induction n generalizing v0 with
  | zero =>
    simp only [World.expand, List.mem_singleton] at hu0; subst hu0; exact hv0
  | succ n ihn =>
    simp only [World.expand, List.mem_cons, List.mem_flatMap] at hu0
    rcases hu0 with rfl | ⟨v1, hv1, hu1⟩
    · exact hv0
    · refine ihn v1 ?_ hu1
      rcases mem_world_effects_full hv1 with ⟨x, hx, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
      · exact ⟨fun y hy => hv0.1 y (List.mem_of_mem_erase hy), fun p hp => by
          rcases List.mem_append.mp hp with h | h
          · exact hv0.2 p h
          · simp only [List.mem_singleton] at h; subst h; exact hv0.1 x hx⟩
      · exact hv0

omit [DecidableEq R] in
private theorem callTrack_answer_same_case3 {c : Db.Call (Q ⊕ Req)}
    {u w : Db.World (Q ⊕ Req) (A ⊕ Ans W)} {rres : Db.Result (A ⊕ Ans W)}
    (htu : CallTrack c (fun _ _ => True) u) (hwu : w ∈ u.answer ⟨c.id, rres⟩) :
    (∀ x ∈ w.pending, x.id ≠ c.id) ∧ (∀ p ∈ w.done, p.1 ≠ c.id) := by
  rcases htu with ⟨h1c, _, _, hdn, hr⟩ | ⟨hp, _, hr, a', hfa, _⟩ | ⟨hp, hdn⟩
  · simp only [World.answer] at hwu
    cases rres with
    | committed a'' =>
      simp only at hwu; split at hwu
      · next hcon => exact absurd rfl (hdn (c.id, a'') (mem_of_contains_done hcon))
      · cases hwu
    | failed _ =>
      simp only at hwu; split at hwu
      · next hcon => exact absurd (List.elem_iff.mp hcon) hr
      · split at hwu
        · next x hfind =>
          simp only [List.mem_singleton] at hwu; subst hwu
          have hxmem := List.mem_of_find?_eq_some hfind
          have hxid : x.id = c.id := by simpa using List.find?_some hfind
          exact ⟨fun y hy => by
            have h0 := countP_eq_one_erase h1c hxmem (by simpa using hxid) y hy
            simpa using h0, hdn⟩
        · cases hwu
    | unknown =>
      simp only at hwu; split at hwu
      · next x hfind =>
        simp only [List.mem_singleton] at hwu; subst hwu
        have hxmem := List.mem_of_find?_eq_some hfind
        have hxid : x.id = c.id := by simpa using List.find?_some hfind
        exact ⟨fun y hy => by
          have h0 := countP_eq_one_erase h1c hxmem (by simpa using hxid) y hy
          simpa using h0, hdn⟩
      · next p _ hfind =>
        have hpid : p.1 = c.id := by simpa using List.find?_some hfind
        exact absurd hpid (hdn p (List.mem_of_find?_eq_some hfind))
      · split at hwu
        · next hcon => exact absurd (List.elem_iff.mp hcon) hr
        · cases hwu
  · simp only [World.answer] at hwu
    cases rres with
    | committed a'' =>
      simp only at hwu; split at hwu
      · next hcon =>
        have hmem := mem_of_contains_done hcon
        have hfa_mem : (c.id, a'') ∈ u.done.filter (fun p => p.1 == c.id) :=
          List.mem_filter.mpr ⟨hmem, by simp⟩
        rw [hfa, List.mem_singleton, Prod.mk.injEq] at hfa_mem
        obtain ⟨-, rfl⟩ := hfa_mem
        simp only [List.mem_singleton] at hwu; subst hwu
        exact ⟨hp, fun p hp' => by simpa using filter_erase_singleton hfa p hp'⟩
      · cases hwu
    | failed _ =>
      simp only at hwu; split at hwu
      · next hcon => exact absurd (List.elem_iff.mp hcon) hr
      · split at hwu
        · next x hfind =>
          have hxid : x.id = c.id := by simpa using List.find?_some hfind
          exact absurd hxid (hp x (List.mem_of_find?_eq_some hfind))
        · cases hwu
    | unknown =>
      simp only at hwu; split at hwu
      · next x hfind =>
        have hxid : x.id = c.id := by simpa using List.find?_some hfind
        exact absurd hxid (hp x (List.mem_of_find?_eq_some hfind))
      · next d _ hfind =>
        have hdmem := List.mem_of_find?_eq_some hfind
        have hdid : d.1 = c.id := by simpa using List.find?_some hfind
        have hfa_mem : d ∈ u.done.filter (fun p => p.1 == c.id) :=
          List.mem_filter.mpr ⟨hdmem, by simp [hdid]⟩
        rw [hfa, List.mem_singleton] at hfa_mem
        subst hfa_mem
        simp only [List.mem_singleton] at hwu; subst hwu
        exact ⟨hp, fun p hp' => by simpa using filter_erase_singleton hfa p hp'⟩
      · split at hwu
        · next hcon => exact absurd (List.elem_iff.mp hcon) hr
        · cases hwu
  · simp only [World.answer] at hwu
    cases rres with
    | committed a'' =>
      simp only at hwu; split at hwu
      · next hcon => exact absurd rfl (hdn (c.id, a'') (mem_of_contains_done hcon))
      · cases hwu
    | failed _ =>
      simp only at hwu; split at hwu
      · simp only [List.mem_singleton] at hwu; subst hwu; exact ⟨hp, hdn⟩
      · split at hwu
        · next x hfind =>
          have hxid : x.id = c.id := by simpa using List.find?_some hfind
          exact absurd hxid (hp x (List.mem_of_find?_eq_some hfind))
        · cases hwu
    | unknown =>
      simp only at hwu; split at hwu
      · next x hfind =>
        have hxid : x.id = c.id := by simpa using List.find?_some hfind
        exact absurd hxid (hp x (List.mem_of_find?_eq_some hfind))
      · next p _ hfind =>
        have hpid : p.1 = c.id := by simpa using List.find?_some hfind
        exact absurd hpid (hdn p (List.mem_of_find?_eq_some hfind))
      · split at hwu
        · simp only [List.mem_singleton] at hwu; subst hwu; exact ⟨hp, hdn⟩
        · cases hwu

private theorem no_reply_before_committed {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)}
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {c : Db.Call (Q ⊕ Req)} {m_out m_ans : Nat} {a : A ⊕ Ans W}
    (hout : r.event m_out = some (.output (.store c)))
    (hgone_out : ∀ w ∈ (store m_out).worlds, Gone c.id w)
    (hgone_le : ∀ j, j ≤ m_out → ∀ w ∈ (store j).worlds, Gone c.id w)
    (huniq : ∀ m' c', m_out < m' → r.event m' = some (.output (.store c')) → c'.id ≠ c.id)
    (hans : r.event m_ans = some (.input (.store ⟨c.id, .committed a⟩))) :
    m_out < m_ans ∧
    (∀ j rep, j < m_ans → r.event j = some (.input (.store rep)) → rep.id ≠ c.id) ∧
    (∀ j, m_out < j → j ≤ m_ans → ∀ w ∈ (store j).worlds, ∀ x ∈ w.lost, x.id ≠ c.id) := by
  have hlt : m_out < m_ans := by
    by_cases h : m_out < m_ans
    · exact h
    · exfalso
      have hle : m_ans ≤ m_out := Nat.le_of_not_lt h
      obtain ⟨d, h1, hd⟩ := Option.map_eq_some_iff.mp (hstore m_ans)
      obtain ⟨d', h2, -⟩ := Option.map_eq_some_iff.mp (hstore (m_ans + 1))
      have hws := world_step_store h1 h2
      rw [hans] at hws
      exact allow_not_gone hws.1 (fun w hw => hgone_le m_ans hle w (hd ▸ hw))
  have hcase3_stay : ∀ j₀, m_out < j₀ →
      (∀ w ∈ (store j₀).worlds, (∀ x ∈ w.pending, x.id ≠ c.id) ∧ (∀ p ∈ w.done, p.1 ≠ c.id)) →
      ∀ j, j₀ ≤ j →
      ∀ w ∈ (store j).worlds, (∀ x ∈ w.pending, x.id ≠ c.id) ∧ (∀ p ∈ w.done, p.1 ≠ c.id) := by
    intro j₀ hj₀ h3 j hj
    induction j, hj using le_induction with
    | base => exact h3
    | succ j hj ih =>
      obtain ⟨d, h1, hd⟩ := Option.map_eq_some_iff.mp (hstore j)
      obtain ⟨d', h2, hd'⟩ := Option.map_eq_some_iff.mp (hstore (j + 1))
      have hws := world_step_store h1 h2
      intro w hw
      cases hevj : r.event j with
      | none => rw [hevj] at hws; exact ih w (by rw [← hd, ← hws.1, hd']; exact hw)
      | some ev =>
        rw [hevj] at hws
        cases ev with
        | input x =>
          cases x with
          | store rep =>
            obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hws.1 (hd' ▸ hw)
            have htu := case3_expand (cfg := cfg) (q := q) (app := app) (ctxs := ctxs) v.fuel v (ih v (hd ▸ hv)) hu
            have hdn := World.answer_done hwu
            refine ⟨?_, fun p hp => htu.2 p (hdn p hp)⟩
            rcases rep with ⟨rid, rres⟩
            simp only [World.answer] at hwu
            cases rres with
            | committed _ =>
              simp only at hwu; split at hwu
              · simp only [List.mem_singleton] at hwu; subst hwu; exact htu.1
              · cases hwu
            | failed _ =>
              simp only at hwu; split at hwu
              · simp only [List.mem_singleton] at hwu; subst hwu; exact htu.1
              · split at hwu
                · simp only [List.mem_singleton] at hwu; subst hwu
                  exact fun x hx => htu.1 x (List.mem_of_mem_erase hx)
                · cases hwu
            | unknown =>
              simp only at hwu; split at hwu
              · simp only [List.mem_singleton] at hwu; subst hwu
                exact fun x hx => htu.1 x (List.mem_of_mem_erase hx)
              · simp only [List.mem_singleton] at hwu; subst hwu; exact htu.1
              · split at hwu
                · simp only [List.mem_singleton] at hwu; subst hwu; exact htu.1
                · cases hwu
          | ran _ _ _ | tick _ _ | submit _ =>
            exact ih w (by rw [← hd, ← hws.1, hd']; exact hw)
        | output out =>
          cases out with
          | store c' =>
            rw [← hd', hws.1, hd] at hw
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
            have hne := huniq j c' (Nat.lt_of_lt_of_le hj₀ hj) hevj
            unfold World.send
            split
            · exact ⟨fun x hx => by
                rcases List.mem_append.mp hx with h | h
                · exact (ih v hv).1 x h
                · simp only [List.mem_singleton] at h; subst h; exact hne, (ih v hv).2⟩
            · exact ih v hv
          | run _ _ _ _ => exact ih w (by rw [← hd, ← hws.1, hd']; exact hw)
        | deliver _ | crash _ | start _ | restart | drop _ | duplicate _ | timeout _ _ | tick _ =>
          exact ih w (by rw [← hd, ← hws.1, hd']; exact hw)
  have hno_rep : ∀ j rep, j < m_ans → r.event j = some (.input (.store rep)) → rep.id ≠ c.id := by
    intro j rep hjm hevj hrid
    by_cases hle : j ≤ m_out
    · obtain ⟨d, h1, hd⟩ := Option.map_eq_some_iff.mp (hstore j)
      obtain ⟨d', h2, -⟩ := Option.map_eq_some_iff.mp (hstore (j + 1))
      have hws := world_step_store h1 h2
      rw [hevj] at hws
      exact allow_not_gone hws.1 (fun w hw => hrid ▸ hgone_le j hle w (hd ▸ hw))
    · have hgt : m_out < j := Nat.lt_of_not_ge hle
      have hct : ∀ i, m_out < i → i ≤ j → ∀ w ∈ (store i).worlds, CallTrack c (fun _ _ => True) w := by
        intro i hi hij
        induction i, hi using le_induction with
        | base =>
          obtain ⟨d, h1, hd⟩ := Option.map_eq_some_iff.mp (hstore m_out)
          obtain ⟨d', h2, hd'⟩ := Option.map_eq_some_iff.mp (hstore (m_out + 1))
          have hws := world_step_store h1 h2
          rw [hout] at hws
          intro w hw
          rw [← hd', hws.1, hd] at hw
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
          have hgv := hgone_out v hv
          unfold World.send
          split
          · exact .inl ⟨by
              have h0 : v.pending.countP (fun x => x.id == c.id) = 0 := by
                simp only [List.countP_eq_zero]; intro x hx; simpa using hgv.1 x hx
              simp [List.countP_append, h0], List.mem_append_right _ (List.mem_singleton_self _),
              hgv.2.1, hgv.2.2.1, hgv.2.2.2⟩
          · exact .inr (.inr ⟨hgv.1, hgv.2.2.1⟩)
        | succ i hi ihi =>
          have hprev := ihi (Nat.le_of_succ_le hij)
          obtain ⟨d, h1, hd⟩ := Option.map_eq_some_iff.mp (hstore i)
          obtain ⟨d', h2, hd'⟩ := Option.map_eq_some_iff.mp (hstore (i + 1))
          have hws := world_step_store h1 h2
          intro w hw
          cases hevi : r.event i with
          | none => rw [hevi] at hws; exact hprev w (by rw [← hd, ← hws.1, hd']; exact hw)
          | some ev =>
            rw [hevi] at hws
            cases ev with
            | input x =>
              cases x with
              | store rep' =>
                obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hws.1 (hd' ▸ hw)
                have htu := callTrack_expand (P := fun _ _ => True) (fun _ _ _ _ _ _ => trivial)
                  (fun _ _ _ _ _ => trivial) _ v (hprev v (hd ▸ hv)) u hu
                by_cases hrid' : rep'.id = c.id
                · rcases rep' with ⟨rid', rres'⟩
                  simp only at hrid'; subst hrid'
                  exact .inr (.inr (callTrack_answer_same_case3 htu hwu))
                · exact (callTrack_answer_other (fun _ _ _ _ _ _ => trivial) htu hwu).2 hrid'
              | ran _ _ _ | tick _ _ | submit _ =>
                exact hprev w (by rw [← hd, ← hws.1, hd']; exact hw)
            | output out =>
              cases out with
              | store c' =>
                rw [← hd', hws.1, hd] at hw
                obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
                exact callTrack_send_other (fun _ _ _ => trivial) (huniq i c' hi hevi) (hprev v hv)
              | run _ _ _ _ => exact hprev w (by rw [← hd, ← hws.1, hd']; exact hw)
            | deliver _ | crash _ | start _ | restart | drop _ | duplicate _ | timeout _ _ | tick _ =>
              exact hprev w (by rw [← hd, ← hws.1, hd']; exact hw)
      have h3_j1 : ∀ w ∈ (store (j + 1)).worlds, (∀ x ∈ w.pending, x.id ≠ c.id) ∧ (∀ p ∈ w.done, p.1 ≠ c.id) := by
        obtain ⟨d, h1, hd⟩ := Option.map_eq_some_iff.mp (hstore j)
        obtain ⟨d', h2, hd'⟩ := Option.map_eq_some_iff.mp (hstore (j + 1))
        have hws := world_step_store h1 h2
        rw [hevj] at hws
        intro w hw
        obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hws.1 (hd' ▸ hw)
        have htu := callTrack_expand (P := fun _ _ => True) (fun _ _ _ _ _ _ => trivial)
          (fun _ _ _ _ _ => trivial) _ v (hct j hgt (Nat.le_refl _) v (hd ▸ hv)) u hu
        rcases rep with ⟨rid, rres⟩
        simp only at hrid; subst hrid
        exact callTrack_answer_same_case3 htu hwu
      have h3_ans := hcase3_stay (j + 1) (Nat.lt_trans hgt (Nat.lt_succ_self _)) h3_j1 m_ans hjm
      obtain ⟨d, h1, hd⟩ := Option.map_eq_some_iff.mp (hstore m_ans)
      obtain ⟨d', h2, hd'⟩ := Option.map_eq_some_iff.mp (hstore (m_ans + 1))
      have hws := world_step_store h1 h2
      rw [hans] at hws
      have hne := store_worlds_ne_nil hstore (m_ans + 1)
      cases hw : (store (m_ans + 1)).worlds with
      | nil => exact hne hw
      | cons w _ =>
        obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hws.1 (hd' ▸ hw ▸ List.mem_cons_self ..)
        have h3u := case3_expand (cfg := cfg) (q := q) (app := app) (ctxs := ctxs) v.fuel v (h3_ans v (hd ▸ hv)) hu
        simp only [World.answer] at hwu
        split at hwu
        · next hcon => exact absurd rfl (h3u.2 (c.id, a) (mem_of_contains_done hcon))
        · cases hwu
  refine ⟨hlt, hno_rep, ?_⟩
  intro j hj hjm
  induction j, hj using le_induction with
  | base =>
    obtain ⟨d, h1, hd⟩ := Option.map_eq_some_iff.mp (hstore m_out)
    obtain ⟨d', h2, hd'⟩ := Option.map_eq_some_iff.mp (hstore (m_out + 1))
    have hws := world_step_store h1 h2
    rw [hout] at hws
    intro w hw x hx
    rw [← hd', hws.1, hd] at hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    have hgv := hgone_out v hv
    unfold World.send at hx
    split at hx
    · exact hgv.2.1 x hx
    · exact hgv.2.1 x hx
  | succ j hj ih =>
    have hprev := ih (Nat.le_of_succ_le hjm)
    obtain ⟨d, h1, hd⟩ := Option.map_eq_some_iff.mp (hstore j)
    obtain ⟨d', h2, hd'⟩ := Option.map_eq_some_iff.mp (hstore (j + 1))
    have hws := world_step_store h1 h2
    intro w hw x hx
    cases hevj : r.event j with
    | none => rw [hevj] at hws; exact hprev w (by rw [← hd, ← hws.1, hd']; exact hw) x hx
    | some ev =>
      rw [hevj] at hws
      cases ev with
      | input y =>
        cases y with
        | store rep =>
          have hne := hno_rep j rep hjm hevj
          obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hws.1 (hd' ▸ hw)
          have hl_u : ∀ z ∈ u.lost, z.id ≠ c.id := by
            have hstep : ∀ (n : Nat) (v0 : Db.World (Q ⊕ Req) (A ⊕ Ans W)),
                (∀ z ∈ v0.lost, z.id ≠ c.id) →
                ∀ u0 ∈ v0.expand (Worker.handler cfg q app) ctxs n, ∀ z ∈ u0.lost, z.id ≠ c.id := by
              intro n; induction n with
              | zero => intro v0 hv0 u0 hu0; simp only [World.expand, List.mem_singleton] at hu0; subst hu0; exact hv0
              | succ n ihn =>
                intro v0 hv0 u0 hu0
                simp only [World.expand, List.mem_cons, List.mem_flatMap] at hu0
                rcases hu0 with rfl | ⟨v1, hv1, hu1⟩
                · exact hv0
                · refine ihn v1 ?_ u0 hu1
                  rcases mem_world_effects_full hv1 with ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
                  · exact hv0
                  · exact fun z hz => hv0 z (List.mem_of_mem_erase hz)
            exact hstep v.fuel v (hprev v (hd ▸ hv)) u hu
          rcases rep with ⟨rid, rres⟩
          simp only at hne
          simp only [World.answer] at hwu
          cases rres with
          | committed _ =>
            simp only at hwu; split at hwu
            · simp only [List.mem_singleton] at hwu; subst hwu; exact hl_u x hx
            · cases hwu
          | failed _ =>
            simp only at hwu; split at hwu
            · simp only [List.mem_singleton] at hwu; subst hwu; exact hl_u x hx
            · split at hwu
              · simp only [List.mem_singleton] at hwu; subst hwu; exact hl_u x hx
              · cases hwu
          | unknown =>
            simp only at hwu; split at hwu
            · next z hfind =>
              simp only [List.mem_singleton] at hwu; subst hwu
              rcases List.mem_append.mp hx with h | h
              · exact hl_u x h
              · simp only [List.mem_singleton] at h; subst h
                have hzid : x.id = rid := by simpa using List.find?_some hfind
                exact hzid ▸ hne
            · simp only [List.mem_singleton] at hwu; subst hwu; exact hl_u x hx
            · split at hwu
              · simp only [List.mem_singleton] at hwu; subst hwu; exact hl_u x hx
              · cases hwu
        | ran _ _ _ | tick _ _ | submit _ =>
          exact hprev w (by rw [← hd, ← hws.1, hd']; exact hw) x hx
      | output out =>
        cases out with
        | store c' =>
          rw [← hd', hws.1, hd] at hw
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
          unfold World.send at hx
          split at hx
          · exact hprev v hv x hx
          · exact hprev v hv x hx
        | run _ _ _ _ => exact hprev w (by rw [← hd, ← hws.1, hd']; exact hw) x hx
      | deliver _ | crash _ | start _ | restart | drop _ | duplicate _ | timeout _ _ | tick _ =>
        exact hprev w (by rw [← hd, ← hws.1, hd']; exact hw) x hx

/-- Every worker store call emitted at `m ≥ n₀` with `salt = some salt₀` is observed uniquely at
`m_out > m` with `Gone c.id`, never observed again, never answered before `m_ans > m_out`, never
enters `lost`, and is answered `.committed a` at `m_ans`. -/
private theorem fresh_call_post_n0 {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)} (hfair : r.Fair)
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {n₀ salt₀ wait_ms : Nat} (hsteady : Steady r n₀) (hsalt_pos : 0 < salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.event m = some (.input (.tick t salt)) → salt ≠ salt₀)
    (hcommits : StoreCommits r n₀ wait_ms)
    {m : Nat} {e : Envelope (Worker.sig Q A W R)} {c : Db.Call (Q ⊕ Req)}
    (hm : n₀ ≤ m) (hev : r.event m = some (.deliver e))
    (hsalt : ((r.state (m + 1)).state ()).salt = some salt₀)
    (hc : Effect.emit (Worker.Out.store c) ∈ (Worker.step cfg ((r.state m).state ()) e.msg).2)
    (hright : c.request.isRight) :
    ∃ m_out m_ans a, m < m_out ∧ m_out < m_ans ∧
      r.event m_out = some (.output (.store c)) ∧
      r.event m_ans = some (.input (.store ⟨c.id, .committed a⟩)) ∧
      (∀ w ∈ (store m_out).worlds, Gone c.id w) ∧
      (∀ j c', m_out < j → r.event j = some (.output (.store c')) → c'.id ≠ c.id) ∧
      (∀ j rep, j < m_ans → r.event j = some (.input (.store rep)) → rep.id ≠ c.id) ∧
      (∀ j, m_out < j → j ≤ m_ans → ∀ w ∈ (store j).worlds, ∀ x ∈ w.lost, x.id ≠ c.id) ∧
      (∀ i t salt, m < i → i < m_ans → r.event i = some (.input (.tick t salt)) →
        t < ((r.state (m + 1)).state ()).now_ms + Int64.ofNat wait_ms) := by
  obtain ⟨hnot_in, hin, m_out, hm_out, hev_out, hgone_mid, huniq⟩ :=
    fresh_call_out_track hfair hstore hsteady hsalt_pos hsalt_pre hm hev hsalt hc
  obtain ⟨m_ans, a, hm_ans, hev_ans, htick_bound⟩ := hcommits m c hm hright hin hnot_in
  -- Also prove Gone c.id for all j ≤ m_out!
  obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hev
  obtain ⟨-, hnum, -⟩ := (Worker.step_calls_numbered (cfg := cfg) ((r.state m).state ()) e.msg).1
  obtain ⟨k, hklo, hkhi, hcid⟩ := hnum c hc
  rw [← hstate, hsalt] at hcid
  rw [← hstate] at hkhi
  simp only [Option.getD_some] at hcid
  have hklt : k < 2 ^ 64 := Nat.lt_trans hkhi (hsteady.2 (m + 1))
  have hgone_le : ∀ j, j ≤ m_out → ∀ w ∈ (store j).worlds, Gone c.id w := by
    intro j hj w hw
    by_cases hjm : m < j
    · exact hgone_mid j hjm hj w hw
    · have hjle : j ≤ m := Nat.le_of_not_lt hjm
      by_cases hjn0 : j ≤ n₀
      · rw [hcid]
        exact (pre_n0_no_salt0 hstore hsteady hsalt_pos hsalt_pre j hjn0).2.2.2.1 w hw k hklt
      · have hn0j : n₀ ≤ j := Nat.le_of_not_ge hjn0
        have hmono := nextCall_mono hsteady hn0j hjle
        rw [hcid]
        exact (post_n0_fresh_inv hstore hsteady hsalt_pos hsalt_pre j hn0j).2.1 w hw k (Nat.le_trans hmono hklo) hklt
  obtain ⟨hlt, hno_rep, hno_lost⟩ :=
    no_reply_before_committed hstore hev_out (hgone_mid m_out hm_out (Nat.le_refl _)) hgone_le huniq hev_ans
  exact ⟨m_out, m_ans, a, hm_out, hlt, hev_out, hev_ans, hgone_mid m_out hm_out (Nat.le_refl _),
    huniq, hno_rep, hno_lost, htick_bound⟩

end CallFreshness

/-! ## High claims and `KReady` persistence -/

section KReadyInv

variable {Q A W R : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R]
variable {cfg : Worker.Config R} {env : EnvModel (Worker.sig Q A W R)}
variable {D S E : Type} {clients : Outside (Worker.sig Q A W R) D} {dbcfg : Db.Config}
  {q : Queue W} {app : Handler Q A} {start : Db}
  {svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E} {event : Q → Option E}
  {ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx app.ids)}

private theorem step_now_eq {s : Worker.State} {msg : Worker.In Q A W R} :
    (Worker.step cfg s msg).1.now_ms =
      match msg with
      | .tick now _ => now
      | .store _ | .ran _ _ _ | .submit _ => s.now_ms := by
  cases msg with
  | tick now salt =>
    simp only [Worker.step, Worker.tick]
    have h1 : ∀ s0 : Worker.State, (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.now_ms = s0.now_ms := by
      intro s0; unfold Worker.flush; split <;> simp [Worker.call]
    have h2 : ∀ s0 : Worker.State, (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.now_ms = s0.now_ms := by
      intro s0; unfold Worker.list; split <;> simp [Worker.call]
    rw [h2, h1]; split <;> rfl
  | store rep =>
    simp only [Worker.step, Worker.stored]
    have hcn : ∀ s0 : Worker.State, (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.now_ms = s0.now_ms := by
      intro s0; unfold Worker.claimNext; split
      · split <;> simp [Worker.call]
      · rfl
    have hst : ∀ s0 t r, (Worker.started (Q := Q) (A := A) (W := W) cfg s0 t r).1.now_ms = s0.now_ms := by
      intro s0 t r; unfold Worker.started; split <;> rfl
    have hcl : (Worker.claimed (Q := Q) cfg s rep).1.now_ms = s.now_ms := by
      unfold Worker.claimed; split
      · rw [hcn, hst]
      · rfl
    have hen : ∀ s0 : Worker.State, (Worker.enlisted (Q := Q) cfg s0 rep).1.now_ms = s0.now_ms := by
      intro s0; unfold Worker.enlisted; split
      · rw [hcn]; cases rep.result with
        | committed a => cases a with | inl _ => rfl | inr a => cases a <;> rfl
        | failed _ | unknown => rfl
      · rfl
    have hfr : ∀ s0 : Worker.State, (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.now_ms = s0.now_ms := by
      intro s0; unfold Worker.flushReady; split
      · unfold Worker.flush; split <;> simp [Worker.call]
      · rfl
    have hfn : ∀ s0 : Worker.State, (Worker.finished (Q := Q) cfg s0 rep).1.now_ms = s0.now_ms := by
      intro s0; unfold Worker.finished; split
      · split
        · rfl
        · rw [hfr]
      · rw [hfr]
    rw [hfn, hen, hcl]
  | ran _ _ _ =>
    simp only [Worker.step, Worker.ran]
    have hfr : ∀ s0 : Worker.State, (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.now_ms = s0.now_ms := by
      intro s0; unfold Worker.flushReady; split
      · unfold Worker.flush; split <;> simp [Worker.call]
      · rfl
    split <;> rw [hfr]
  | submit _ => simp [Worker.step, Worker.call]

private theorem stored_preserves_idle {s : Worker.State} {rep : Db.Reply (A ⊕ Ans W)}
    (h : s.listed = [] ∧ s.listing = none ∧ s.claims = []) :
    (Worker.stored (Q := Q) cfg s rep).1.listed = [] ∧
    (Worker.stored (Q := Q) cfg s rep).1.listing = none ∧
    (Worker.stored (Q := Q) cfg s rep).1.claims = [] := by
  obtain ⟨hl, hli, hcl⟩ := h
  have h1 : (Worker.claimed (Q := Q) cfg s rep).1 = s := by
    simp [Worker.claimed, hcl]
  have h2 : (Worker.enlisted (Q := Q) cfg s rep).1 = s := by
    simp [Worker.enlisted, hli]
  have hfr : ∀ s0 : Worker.State,
      (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.listed = s0.listed ∧
      (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing ∧
      (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
    intro s0; unfold Worker.flushReady; split
    · unfold Worker.flush; split <;> simp [Worker.call]
    · exact ⟨rfl, rfl, rfl⟩
  simp only [Worker.stored, h1, h2]
  unfold Worker.finished
  split
  · split
    · exact ⟨hl, hli, hcl⟩
    · simpa [hl, hli, hcl] using hfr { s with finish := none, sent := [] }
  · simpa [hl, hli, hcl] using hfr s

private theorem ran_preserves_idle {s : Worker.State} {id lease : Int64} {reply : Rpc.Reply R}
    (h : s.listed = [] ∧ s.listing = none ∧ s.claims = []) :
    (Worker.ran (Q := Q) (A := A) (W := W) cfg s id lease reply).1.listed = [] ∧
    (Worker.ran (Q := Q) (A := A) (W := W) cfg s id lease reply).1.listing = none ∧
    (Worker.ran (Q := Q) (A := A) (W := W) cfg s id lease reply).1.claims = [] := by
  have hfr : ∀ s0 : Worker.State,
      (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.listed = s0.listed ∧
      (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing ∧
      (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
    intro s0; unfold Worker.flushReady; split
    · unfold Worker.flush; split <;> simp [Worker.call]
    · exact ⟨rfl, rfl, rfl⟩
  simp only [Worker.ran]
  split
  · simpa [h.1, h.2.1, h.2.2] using hfr { s with running := s.running.filter _ }
  · simpa [h.1, h.2.1, h.2.2] using hfr { s with running := s.running.filter _, answers := s.answers ++ _ }

private theorem state_time_inv {r : Run cfg env} {n₀ salt₀ : Nat} {horizon : Int64}
    (hclock : Clock r n₀ horizon)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.event m = some (.input (.tick t salt)) → salt = salt₀) :
    ∀ m,
      (∀ e ∈ (r.state m).net, ∀ t salt, e.msg = .tick t salt →
        t ≤ horizon ∧ (salt ≠ salt₀ → t.toInt + cfg.jobs.lease_ms + cfg.claim_ms ≤ horizon.toInt)) ∧
      ((((r.state m).state ()).listed = [] ∧ ((r.state m).state ()).listing = none ∧
          ((r.state m).state ()).claims = []) ∨
        (((r.state m).state ()).now_ms ≤ horizon ∧
          (((r.state m).state ()).salt ≠ some salt₀ →
            ((r.state m).state ()).now_ms.toInt + cfg.jobs.lease_ms + cfg.claim_ms ≤ horizon.toInt))) := by
  intro m
  induction m with
  | zero =>
    rw [r.init]
    refine ⟨by simp [SysState.init, SysState.startActor, SysState.settle, SysState.performAll,
      SysState.blank, Worker.system, Worker.actor], .inl ?_⟩
    simp [SysState.init, SysState.startActor, SysState.settle, SysState.performAll,
      SysState.blank, Worker.system, Worker.actor]
  | succ m ih =>
    obtain ⟨hnet_t, hst_t⟩ := ih
    cases hev : r.event m with
    | none => rw [System.Run.step_none hev]; exact ⟨hnet_t, hst_t⟩
    | some ev =>
      have hst := System.Run.step_some hev
      cases ev with
      | input x =>
        have hc' := SysState.step_input.mp hst
        refine ⟨?_, by rw [hc']; exact hst_t⟩
        intro e he t salt hmsg
        rw [hc'] at he
        simp only [List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact hnet_t e he t salt hmsg
        · cases x with
          | tick t' salt' =>
            simp only [Worker.In.tick.injEq] at hmsg
            obtain ⟨rfl, rfl⟩ := hmsg
            have hc1 := hclock.1 m t' salt' hev
            refine ⟨hc1.1, fun hne => ?_⟩
            by_cases hm : m < n₀
            · exact hc1.2 hm
            · exact absurd (hsalt_post m t' salt' (Nat.le_of_not_lt hm) hev) hne
          | store _ | ran _ _ _ | submit _ => cases hmsg
      | output _ =>
        have hc' := (SysState.step_output.mp hst).2
        exact ⟨by rw [hc']; exact hnet_t, by rw [hc']; exact hst_t⟩
      | drop _ =>
        have hc' := (SysState.step_drop.mp hst).2.2
        exact ⟨fun e he => hnet_t e (List.mem_of_mem_erase (hc' ▸ he)), by rw [hc']; exact hst_t⟩
      | tick _ =>
        have hc' := SysState.step_tick.mp hst
        exact ⟨by rw [hc']; exact hnet_t, by rw [hc']; exact hst_t⟩
      | timeout i _ =>
        cases i; obtain ⟨-, hmem, -⟩ := SysState.step_timeout.mp hst
        rw [worker_timers_nil m] at hmem; cases hmem
      | crash i =>
        cases i
        obtain ⟨hstate, hnet, -⟩ := worker_crash_state hev
        exact ⟨fun e he => hnet_t e (hnet e he), by rw [hstate]; exact hst_t⟩
      | start i =>
        cases i
        obtain ⟨hstate, hnet, -⟩ := worker_start_state hev
        exact ⟨by rw [hnet]; exact hnet_t, .inl (by rw [hstate]; simp)⟩
      | restart =>
        obtain ⟨hstate, hnet, -⟩ := worker_restart_state hev
        exact ⟨by rw [hnet]; simp, .inl (by rw [hstate]; simp)⟩
      | deliver e =>
        obtain ⟨hmem, hstate, hnet, -⟩ := worker_deliver_state hev
        refine ⟨fun e' he' => hnet_t e' (List.mem_of_mem_erase (hnet ▸ he')), ?_⟩
        rw [hstate]
        cases hmsg : e.msg with
        | tick t salt =>
          have ht := hnet_t e hmem t salt hmsg
          right
          rw [step_now_eq, step_salt_eq]
          exact ⟨ht.1, fun hne => ht.2 (fun h => hne (congrArg some h))⟩
        | store rep =>
          rcases hst_t with hidle | htime
          · exact .inl (stored_preserves_idle hidle)
          · right; rw [step_now_eq, step_salt_eq]; exact htime
        | ran id lease reply =>
          rcases hst_t with hidle | htime
          · exact .inl (ran_preserves_idle hidle)
          · right; rw [step_now_eq, step_salt_eq]; exact htime
        | submit qx =>
          rcases hst_t with hidle | htime
          · left; simpa [Worker.step, Worker.call] using hidle
          · right; rw [step_now_eq, step_salt_eq]; exact htime
      | duplicate e =>
        obtain ⟨hmem, hstate, hnet, -⟩ := worker_duplicate_state hev
        refine ⟨by rw [hnet]; exact hnet_t, ?_⟩
        rw [hstate]
        cases hmsg : e.msg with
        | tick t salt =>
          have ht := hnet_t e hmem t salt hmsg
          right
          rw [step_now_eq, step_salt_eq]
          exact ⟨ht.1, fun hne => ht.2 (fun h => hne (congrArg some h))⟩
        | store rep =>
          rcases hst_t with hidle | htime
          · exact .inl (stored_preserves_idle hidle)
          · right; rw [step_now_eq, step_salt_eq]; exact htime
        | ran id lease reply =>
          rcases hst_t with hidle | htime
          · exact .inl (ran_preserves_idle hidle)
          · right; rw [step_now_eq, step_salt_eq]; exact htime
        | submit qx =>
          rcases hst_t with hidle | htime
          · left; simpa [Worker.step, Worker.call] using hidle
          · right; rw [step_now_eq, step_salt_eq]; exact htime

private theorem claimNext_emits_claim {s : Worker.State} {c : Db.Call (Q ⊕ Req)} {id now_ms : Int64}
    (hc : Effect.emit (Worker.Out.store c) ∈ (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s).2)
    (hreq : c.request = .inr (.claim id now_ms)) :
    now_ms = s.now_ms ∧ (c.id, s.now_ms) ∈ (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s).1.claims := by
  unfold Worker.claimNext at hc ⊢
  split at hc
  · split at hc
    · cases hc
    · next hfree =>
      simp only [Worker.call, List.mem_singleton, Effect.emit.injEq, Worker.Out.store.injEq] at hc
      subst hc
      simp only [Sum.inr.injEq, Req.claim.injEq] at hreq
      refine ⟨hreq.2.symm, ?_⟩
      simp [hfree, Worker.call]
  · cases hc

private theorem step_claim_emits {s : Worker.State} {msg : Worker.In Q A W R}
    {c : Db.Call (Q ⊕ Req)} {id now_ms : Int64}
    (hc : Effect.emit (Worker.Out.store c) ∈ (Worker.step cfg s msg).2)
    (hreq : c.request = .inr (.claim id now_ms)) :
    now_ms = s.now_ms ∧
    ¬(s.listed = [] ∧ s.listing = none ∧ s.claims = []) ∧
    (c.id, s.now_ms) ∈ (Worker.step cfg s msg).1.claims ∧
    (Worker.step cfg s msg).1.salt = s.salt := by
  have hfl_claims : ∀ s0 : Worker.State,
      (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
    intro s0; unfold Worker.flush; split <;> simp [Worker.call]
  have hfr_claims : ∀ s0 : Worker.State,
      (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
    intro s0; unfold Worker.flushReady; split
    · exact hfl_claims s0
    · rfl
  have hfl_no_claim : ∀ s0 : Worker.State,
      Effect.emit (Worker.Out.store c) ∈ (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).2 → False := by
    intro s0 h
    unfold Worker.flush at h; split at h
    · cases h
    · simp only [Worker.call, List.mem_singleton, Effect.emit.injEq, Worker.Out.store.injEq] at h
      subst h; cases hreq
  have hli_no_claim : ∀ s0 : Worker.State,
      Effect.emit (Worker.Out.store c) ∈ (Worker.list (Q := Q) (A := A) (W := W) cfg s0).2 → False := by
    intro s0 h
    unfold Worker.list at h; split at h
    · cases h
    · simp only [Worker.call, List.mem_singleton, Effect.emit.injEq, Worker.Out.store.injEq] at h
      subst h; cases hreq
  have hfr_no_claim : ∀ s0 : Worker.State,
      Effect.emit (Worker.Out.store c) ∈ (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).2 → False := by
    intro s0 h; unfold Worker.flushReady at h; split at h
    · exact hfl_no_claim s0 h
    · cases h
  cases msg with
  | tick now salt =>
    exfalso
    simp only [Worker.step, Worker.tick, List.mem_append] at hc
    rcases hc with h | h
    · exact hfl_no_claim _ h
    · exact hli_no_claim _ h
  | ran _ _ _ =>
    exfalso
    simp only [Worker.step, Worker.ran] at hc
    split at hc
    · exact hfr_no_claim _ hc
    · exact hfr_no_claim _ hc
  | submit _ =>
    exfalso
    simp only [Worker.step, Worker.call, List.mem_singleton, Effect.emit.injEq, Worker.Out.store.injEq] at hc
    subst hc; cases hreq
  | store rep =>
    have hs_eq : (Worker.step (Q := Q) (A := A) (W := W) cfg s (.store rep)).1.salt = s.salt := by rw [step_salt_eq]
    have hfn_claims : ∀ s0 : Worker.State,
        (Worker.finished (Q := Q) cfg s0 rep).1.claims = s0.claims := by
      intro s0; unfold Worker.finished; split
      · split
        · rfl
        · exact hfr_claims _
      · exact hfr_claims _
    have hfn_no_claim : ∀ s0 : Worker.State,
        Effect.emit (Worker.Out.store c) ∈ (Worker.finished (Q := Q) cfg s0 rep).2 → False := by
      intro s0 h; unfold Worker.finished at h; split at h
      · split at h
        · cases h
        · exact hfr_no_claim _ h
      · exact hfr_no_claim _ h
    have hcn_claims_mono : ∀ s0 : Worker.State, ∀ cl ∈ s0.claims,
        cl ∈ (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.claims := by
      intro s0 cl hcl
      unfold Worker.claimNext; split
      · split
        · exact hcl
        · exact List.mem_append_left _ hcl
      · exact hcl
    have hen_claims_mono : ∀ s0 : Worker.State, ∀ cl ∈ s0.claims,
        cl ∈ (Worker.enlisted (Q := Q) cfg s0 rep).1.claims := by
      intro s0 cl hcl
      unfold Worker.enlisted; split
      · apply hcn_claims_mono
        cases rep.result with
        | committed a => cases a with | inl _ => exact hcl | inr a => cases a <;> exact hcl
        | failed _ | unknown => exact hcl
      · exact hcl
    simp only [Worker.step, Worker.stored, List.mem_append] at hc
    rcases hc with (hcl | hen) | hfn
    · unfold Worker.claimed at hcl
      split at hcl
      · next cl hfind =>
        have hcl_ne : s.claims ≠ [] := by
          intro he; rw [he] at hfind; cases hfind
        simp only [List.mem_append] at hcl
        rcases hcl with hst | hcn
        · exfalso; unfold Worker.started at hst; split at hst
          · simp [Worker.attempt] at hst
          · cases hst
        · obtain ⟨hnow, hmem⟩ := claimNext_emits_claim hcn hreq
          have hst_now : (Worker.started (Q := Q) (A := A) (W := W) cfg { s with claims := s.claims.erase cl } cl.2 rep.result).1.now_ms = s.now_ms := by
            unfold Worker.started; split <;> rfl
          rw [hst_now] at hnow hmem
          refine ⟨hnow, fun hidle => hcl_ne hidle.2.2, ?_, hs_eq⟩
          simp only [Worker.step, Worker.stored]
          rw [hfn_claims]
          apply hen_claims_mono
          unfold Worker.claimed
          rw [hfind]
          exact hmem
      · cases hcl
    · have hcn_now (s0 : Worker.State) : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.now_ms = s0.now_ms := by
        unfold Worker.claimNext; split
        · split <;> rfl
        · rfl
      have hcn_listing (s0 : Worker.State) : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing := by
        unfold Worker.claimNext; split
        · split <;> rfl
        · rfl
      have hst_now (s0 : Worker.State) (t0 : Int64) : (Worker.started (Q := Q) (A := A) (W := W) cfg s0 t0 rep.result).1.now_ms = s0.now_ms := by
        unfold Worker.started; split <;> rfl
      have hst_listing (s0 : Worker.State) (t0 : Int64) : (Worker.started (Q := Q) (A := A) (W := W) cfg s0 t0 rep.result).1.listing = s0.listing := by
        unfold Worker.started; split <;> rfl
      have hcl_now : (Worker.claimed (Q := Q) cfg s rep).1.now_ms = s.now_ms := by
        unfold Worker.claimed; split
        · dsimp only; rw [hcn_now, hst_now]
        · rfl
      have hcl_listing : (Worker.claimed (Q := Q) cfg s rep).1.listing = s.listing := by
        unfold Worker.claimed; split
        · dsimp only; rw [hcn_listing, hst_listing]
        · rfl
      unfold Worker.enlisted at hen
      split at hen
      · next hli =>
        have hli_ne : s.listing ≠ none := by
          rw [hcl_listing] at hli
          intro he; rw [he] at hli; cases hli
        have hstep_en : ∀ s_mid : Worker.State, s_mid.now_ms = s.now_ms →
            Effect.emit (Worker.Out.store c) ∈ (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s_mid).2 →
            (Worker.enlisted (Q := Q) (A := A) (W := W) cfg (Worker.claimed (Q := Q) cfg s rep).1 rep).1 = (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s_mid).1 →
            now_ms = s.now_ms ∧ ¬(s.listed = [] ∧ s.listing = none ∧ s.claims = []) ∧
              (c.id, s.now_ms) ∈ (Worker.step (Q := Q) cfg s (Worker.In.store rep)).1.claims ∧
              (Worker.step (Q := Q) cfg s (Worker.In.store rep)).1.salt = s.salt := by
          intro s_mid hnow_mid hcn_mid heq_mid
          obtain ⟨hnow, hmem⟩ := claimNext_emits_claim hcn_mid hreq
          rw [hnow_mid] at hnow hmem
          refine ⟨hnow, fun hidle => hli_ne hidle.2.1, ?_, hs_eq⟩
          simp only [Worker.step, Worker.stored]
          rw [hfn_claims, heq_mid]
          exact hmem
        refine hstep_en _ ?_ hen (by unfold Worker.enlisted; simp only [hli, ↓reduceIte])
        cases rep.result with
        | committed a => cases a with | inl _ => exact hcl_now | inr a => cases a <;> exact hcl_now
        | failed _ | unknown => exact hcl_now
      · cases hen
    · exact absurd hfn (hfn_no_claim _)

private def HighClaim (cfg : Worker.Config R) (horizon k : Int64) (c : Db.Call (Q ⊕ Req)) : Prop :=
  ∃ now_ms, c.request = .inr (.claim k now_ms) ∧ horizon < now_ms + Int64.ofNat cfg.jobs.lease_ms

private def IsHighClaimId (r : Run cfg env) (horizon k : Int64) (id : Nat) : Prop :=
  ∃ m_c e c, r.event m_c = some (.deliver e) ∧
    Effect.emit (Worker.Out.store c) ∈ (Worker.step cfg ((r.state m_c).state ()) e.msg).2 ∧
    HighClaim cfg horizon k c ∧ c.id = id

omit [DecidableEq R] in
private theorem add_lease_le_horizon {horizon now_ms : Int64} (hfits : Fits cfg horizon)
    (hle : now_ms.toInt + cfg.jobs.lease_ms + cfg.claim_ms ≤ horizon.toInt) :
    now_ms + Int64.ofNat cfg.jobs.lease_ms ≤ horizon := by
  have h1 : now_ms.toInt + cfg.jobs.lease_ms < 2 ^ 63 := by
    have := hfits.2.2.2.2.2.2; have := hfits.2.2.1; omega
  have h2 : -(2 ^ 63 : Int) ≤ now_ms.toInt + cfg.jobs.lease_ms := by
    have := Int64.le_toInt now_ms; omega
  have h3 : (now_ms + Int64.ofNat cfg.jobs.lease_ms).toInt = now_ms.toInt + cfg.jobs.lease_ms := by
    have hof : (Int64.ofNat cfg.jobs.lease_ms).toInt = (cfg.jobs.lease_ms : Int) := by
      have hlt : cfg.jobs.lease_ms < 2 ^ 63 := by have := hfits.1; have := hfits.2.2.2.2.2.2; omega
      rw [Int64.toInt_ofNat_of_lt hlt]
    rw [Int64.toInt_add, hof]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [Int64.le_iff_toInt_le, h3]
  have := hfits.2.2.1; omega

private theorem highClaim_salt_post_n0 {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)}
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {n₀ salt₀ : Nat} {horizon k : Int64} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.event m = some (.input (.tick t salt)) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.event m = some (.input (.tick t salt)) → salt ≠ salt₀)
    {m : Nat} {msg : Worker.In Q A W R} {c : Db.Call (Q ⊕ Req)}
    (hc : Effect.emit (Worker.Out.store c) ∈ (Worker.step cfg ((r.state m).state ()) msg).2)
    (hhigh : HighClaim cfg horizon k c) :
    n₀ ≤ m ∧ ((r.state m).state ()).salt = some salt₀ ∧
    (Worker.step cfg ((r.state m).state ()) msg).1.salt = some salt₀ := by
  obtain ⟨now_ms, hreq, hgt⟩ := hhigh
  obtain ⟨hnow, hnot_idle, -, hs_eq⟩ := step_claim_emits hc hreq
  have hti := (state_time_inv hclock hsalt_post m).2
  rcases hti with hidle | ⟨-, hpre⟩
  · exact absurd hidle hnot_idle
  · have hsalt : ((r.state m).state ()).salt = some salt₀ := by
      by_cases hs : ((r.state m).state ()).salt = some salt₀
      · exact hs
      · exfalso
        have hle := add_lease_le_horizon hfits (hnow ▸ hpre hs)
        exact Int64.not_le.mpr hgt hle
    have hge : n₀ ≤ m := by
      by_cases hm : m ≤ n₀
      · exact absurd hsalt (pre_n0_no_salt0 hstore hsteady hsalt_pos hsalt_pre m hm).1
      · exact Nat.le_of_not_ge hm
    exact ⟨hge, hsalt, hs_eq ▸ hsalt⟩

private theorem highClaim_emitted_only_deliver {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)} (hfair : r.Fair)
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {n₀ salt₀ wait_ms : Nat} {horizon k : Int64} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.event m = some (.input (.tick t salt)) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.event m = some (.input (.tick t salt)) → salt ≠ salt₀)
    (hcommits : StoreCommits r n₀ wait_ms) :
    ∀ m,
      (∀ c, Worker.Out.store c ∈ (r.state m).outbox → HighClaim cfg horizon k c →
        IsHighClaimId r horizon k c.id) ∧
      (∀ w ∈ (store m).worlds, ∀ c ∈ w.pending, HighClaim cfg horizon k c →
        IsHighClaimId r horizon k c.id) ∧
      (∀ w ∈ (store m).worlds, ∀ c ∈ w.lost, ¬HighClaim cfg horizon k c) := by
  have hno_lost_of_id : ∀ id, IsHighClaimId r horizon k id →
      ∀ m, ∀ w ∈ (store m).worlds, ∀ x ∈ w.lost, x.id ≠ id := by
    intro id ⟨m_c, e, c, hevc, hce, hhigh, hid⟩
    subst hid
    obtain ⟨hge, -, hsalt'⟩ := highClaim_salt_post_n0 hstore hfits hsteady hclock hsalt_pos hsalt_post hsalt_pre hce hhigh
    obtain ⟨_, hreq, _⟩ := hhigh
    have hright : c.request.isRight := by rw [hreq]; rfl
    have hsalt_m1 : ((r.state (m_c + 1)).state ()).salt = some salt₀ := by
      rw [(worker_deliver_state hevc).2.1]; exact hsalt'
    obtain ⟨m_out, m_ans, a, hm_out, hlt, hev_out, hev_ans, hgone_out, huniq, -, hno_lost, -⟩ :=
      fresh_call_post_n0 hfair hstore hsteady hsalt_pos hsalt_pre hcommits hge hevc hsalt_m1 hce hright
    have hpost_gone := (committed_call_post hstore hlt hev_out hgone_out huniq hev_ans
      (P := fun _ _ => True) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)).2
    obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hevc
    obtain ⟨-, hnum, -⟩ := (Worker.step_calls_numbered (cfg := cfg) ((r.state m_c).state ()) e.msg).1
    obtain ⟨kc, hklo, hkhi, hcid⟩ := hnum c hce
    rw [← hstate, hsalt_m1] at hcid
    rw [← hstate] at hkhi
    simp only [Option.getD_some] at hcid
    have hklt : kc < 2 ^ 64 := Nat.lt_trans hkhi (hsteady.2 (m_c + 1))
    intro m w hw x hx
    by_cases h1 : m ≤ m_out
    · by_cases h2 : m_c < m
      · obtain ⟨-, -, m_out', hm_out', hev_out', hgone_mid, huniq'⟩ :=
          fresh_call_out_track hfair hstore hsteady hsalt_pos hsalt_pre hge hevc hsalt_m1 hce
        have hm_eq : m_out' = m_out := by
          by_cases hlt1 : m_out' < m_out
          · exact absurd rfl (huniq' m_out c hlt1 hev_out)
          · by_cases hlt2 : m_out < m_out'
            · exact absurd rfl (huniq m_out' c hlt2 hev_out')
            · omega
        exact (hgone_mid m h2 (hm_eq ▸ h1) w hw).2.1 x hx
      · have hle : m ≤ m_c := Nat.le_of_not_lt h2
        by_cases h3 : m ≤ n₀
        · exact (hcid ▸ (pre_n0_no_salt0 hstore hsteady hsalt_pos hsalt_pre m h3).2.2.2.1 w hw kc hklt).2.1 x hx
        · have hn0m : n₀ ≤ m := Nat.le_of_not_ge h3
          have hmono := nextCall_mono hsteady hn0m hle
          exact (hcid ▸ (post_n0_fresh_inv hstore hsteady hsalt_pos hsalt_pre m hn0m).2.1 w hw kc
            (Nat.le_trans hmono hklo) hklt).2.1 x hx
    · have hgt1 : m_out < m := Nat.lt_of_not_ge h1
      by_cases h2 : m ≤ m_ans
      · exact hno_lost m hgt1 h2 w hw x hx
      · exact (hpost_gone m (Nat.lt_of_not_ge h2) w hw w (Db.expand_self w _)).2.1 x hx
  intro m
  induction m with
  | zero =>
    obtain ⟨d, hseen, hd⟩ := Option.map_eq_some_iff.mp (hstore 0)
    have h0 : d.1.2 = { worlds := [{ db := start, pending := [], lost := [], done := [], refused := [] }] } := by
      simp [seen, taken, Outside.after, Worker.world, Outside.both, Db.outside] at hseen
      subst hseen; rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [r.init]; simp [SysState.init, SysState.startActor, SysState.settle, SysState.performAll,
        SysState.blank, Worker.system, Worker.actor]
    · intro w hw c hc; rw [← hd, h0] at hw; simp only [List.mem_singleton] at hw; subst hw; cases hc
    · intro w hw c hc; rw [← hd, h0] at hw; simp only [List.mem_singleton] at hw; subst hw; cases hc
  | succ m ih =>
    obtain ⟨hout, hpend, hlost⟩ := ih
    obtain ⟨d, h1, hd⟩ := Option.map_eq_some_iff.mp (hstore m)
    obtain ⟨d', h2, hd'⟩ := Option.map_eq_some_iff.mp (hstore (m + 1))
    have hws := world_step_store h1 h2
    have hst_eq : d'.1.2 = d.1.2 →
        (∀ w ∈ (store (m + 1)).worlds, ∀ c ∈ w.pending, HighClaim cfg horizon k c → IsHighClaimId r horizon k c.id) ∧
        (∀ w ∈ (store (m + 1)).worlds, ∀ c ∈ w.lost, ¬HighClaim cfg horizon k c) :=
      fun heq => ⟨fun w hw => hpend w (by rw [← hd, ← heq, hd']; exact hw),
        fun w hw => hlost w (by rw [← hd, ← heq, hd']; exact hw)⟩
    cases hev : r.event m with
    | none =>
      rw [hev] at hws; rw [System.Run.step_none hev]
      exact ⟨hout, (hst_eq hws.1).1, (hst_eq hws.1).2⟩
    | some ev =>
      rw [hev] at hws
      have hst := System.Run.step_some hev
      cases ev with
      | input x =>
        have hc' := SysState.step_input.mp hst
        cases x with
        | store rep =>
          refine ⟨by rw [hc']; exact hout, ?_, ?_⟩
          · intro w hw c hcp hhigh
            obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hws.1 (hd' ▸ hw)
            have hp_u : ∀ x ∈ u.pending, x ∈ v.pending := by
              have hstep : ∀ (n : Nat) (v0 : Db.World (Q ⊕ Req) (A ⊕ Ans W)) (u0 : Db.World (Q ⊕ Req) (A ⊕ Ans W)),
                  u0 ∈ v0.expand (Worker.handler cfg q app) ctxs n → ∀ x ∈ u0.pending, x ∈ v0.pending := by
                intro n; induction n with
                | zero => intro v0 u0 hu0; simp only [World.expand, List.mem_singleton] at hu0; subst hu0; exact fun _ h => h
                | succ n ihn =>
                  intro v0 u0 hu0 x hx
                  simp only [World.expand, List.mem_cons, List.mem_flatMap] at hu0
                  rcases hu0 with rfl | ⟨v1, hv1, hu1⟩
                  · exact hx
                  · have hx1 := ihn v1 u0 hu1 x hx
                    rcases mem_world_effects_full hv1 with ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
                    · exact List.mem_of_mem_erase hx1
                    · exact hx1
              exact hstep v.fuel v u hu
            have hc_u : c ∈ u.pending := by
              have hpl := world_answer_pending_lost hwu c (List.mem_append_left _ hcp)
              rcases List.mem_append.mp hpl with h | h
              · exact h
              · exfalso
                have hl_u : ∀ x ∈ u.lost, x ∈ v.lost := by
                  have hstep : ∀ (n : Nat) (v0 : Db.World (Q ⊕ Req) (A ⊕ Ans W)) (u0 : Db.World (Q ⊕ Req) (A ⊕ Ans W)),
                      u0 ∈ v0.expand (Worker.handler cfg q app) ctxs n → ∀ x ∈ u0.lost, x ∈ v0.lost := by
                    intro n; induction n with
                    | zero => intro v0 u0 hu0; simp only [World.expand, List.mem_singleton] at hu0; subst hu0; exact fun _ h => h
                    | succ n ihn =>
                      intro v0 u0 hu0 x hx
                      simp only [World.expand, List.mem_cons, List.mem_flatMap] at hu0
                      rcases hu0 with rfl | ⟨v1, hv1, hu1⟩
                      · exact hx
                      · have hx1 := ihn v1 u0 hu1 x hx
                        rcases mem_world_effects_full hv1 with ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
                        · exact hx1
                        · exact List.mem_of_mem_erase hx1
                  exact hstep v.fuel v u hu
                exact hlost v (hd ▸ hv) c (hl_u c h) hhigh
            exact hpend v (hd ▸ hv) c (hp_u c hc_u) hhigh
          · intro w hw c hcl hhigh
            obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hws.1 (hd' ▸ hw)
            have hpl := world_answer_pending_lost hwu c (List.mem_append_right _ hcl)
            rcases List.mem_append.mp hpl with h | h
            · have hp_u : ∀ x ∈ u.pending, x ∈ v.pending := by
                have hstep : ∀ (n : Nat) (v0 : Db.World (Q ⊕ Req) (A ⊕ Ans W)) (u0 : Db.World (Q ⊕ Req) (A ⊕ Ans W)),
                    u0 ∈ v0.expand (Worker.handler cfg q app) ctxs n → ∀ x ∈ u0.pending, x ∈ v0.pending := by
                  intro n; induction n with
                  | zero => intro v0 u0 hu0; simp only [World.expand, List.mem_singleton] at hu0; subst hu0; exact fun _ h => h
                  | succ n ihn =>
                    intro v0 u0 hu0 x hx
                    simp only [World.expand, List.mem_cons, List.mem_flatMap] at hu0
                    rcases hu0 with rfl | ⟨v1, hv1, hu1⟩
                    · exact hx
                    · have hx1 := ihn v1 u0 hu1 x hx
                      rcases mem_world_effects_full hv1 with ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
                      · exact List.mem_of_mem_erase hx1
                      · exact hx1
                exact hstep v.fuel v u hu
              have hid := hpend v (hd ▸ hv) c (hp_u c h) hhigh
              exact hno_lost_of_id c.id hid (m + 1) w hw c hcl rfl
            · have hl_u : ∀ x ∈ u.lost, x ∈ v.lost := by
                have hstep : ∀ (n : Nat) (v0 : Db.World (Q ⊕ Req) (A ⊕ Ans W)) (u0 : Db.World (Q ⊕ Req) (A ⊕ Ans W)),
                    u0 ∈ v0.expand (Worker.handler cfg q app) ctxs n → ∀ x ∈ u0.lost, x ∈ v0.lost := by
                  intro n; induction n with
                  | zero => intro v0 u0 hu0; simp only [World.expand, List.mem_singleton] at hu0; subst hu0; exact fun _ h => h
                  | succ n ihn =>
                    intro v0 u0 hu0 x hx
                    simp only [World.expand, List.mem_cons, List.mem_flatMap] at hu0
                    rcases hu0 with rfl | ⟨v1, hv1, hu1⟩
                    · exact hx
                    · have hx1 := ihn v1 u0 hu1 x hx
                      rcases mem_world_effects_full hv1 with ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
                      · exact hx1
                      · exact List.mem_of_mem_erase hx1
                exact hstep v.fuel v u hu
              exact hlost v (hd ▸ hv) c (hl_u c h) hhigh
        | tick _ _ | ran _ _ _ | submit _ =>
          exact ⟨by rw [hc']; exact hout, (hst_eq hws.1).1, (hst_eq hws.1).2⟩
      | output out =>
        obtain ⟨hmem, hc'⟩ := SysState.step_output.mp hst
        cases out with
        | store c =>
          refine ⟨fun c' hc'm => hout c' (List.mem_of_mem_erase (hc' ▸ hc'm)), ?_, ?_⟩
          · intro w hw c' hc'p hhigh
            rw [← hd', hws.1, hd] at hw
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
            unfold World.send at hc'p
            split at hc'p
            · rcases List.mem_append.mp hc'p with h | h
              · exact hpend v hv c' h hhigh
              · simp only [List.mem_singleton] at h; subst h
                exact hout c' hmem hhigh
            · exact hpend v hv c' hc'p hhigh
          · intro w hw c' hc'l hhigh
            rw [← hd', hws.1, hd] at hw
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
            unfold World.send at hc'l
            split at hc'l
            · exact hlost v hv c' hc'l hhigh
            · exact hlost v hv c' hc'l hhigh
        | run _ _ _ _ =>
          exact ⟨fun c' hc'm => hout c' (List.mem_of_mem_erase (hc' ▸ hc'm)),
            (hst_eq hws.1).1, (hst_eq hws.1).2⟩
      | drop _ =>
        have hc' := (SysState.step_drop.mp hst).2.2
        exact ⟨by rw [hc']; exact hout, (hst_eq hws.1).1, (hst_eq hws.1).2⟩
      | tick _ =>
        have hc' := SysState.step_tick.mp hst
        exact ⟨by rw [hc']; exact hout, (hst_eq hws.1).1, (hst_eq hws.1).2⟩
      | timeout i _ =>
        cases i; obtain ⟨-, hmem, -⟩ := SysState.step_timeout.mp hst
        rw [worker_timers_nil m] at hmem; cases hmem
      | crash i =>
        cases i; rw [(worker_crash_state hev).2.2]
        exact ⟨hout, (hst_eq hws.1).1, (hst_eq hws.1).2⟩
      | start i =>
        cases i; rw [(worker_start_state hev).2.2]
        exact ⟨hout, (hst_eq hws.1).1, (hst_eq hws.1).2⟩
      | restart =>
        rw [(worker_restart_state hev).2.2]
        exact ⟨by simp, (hst_eq hws.1).1, (hst_eq hws.1).2⟩
      | deliver e =>
        obtain ⟨-, -, -, hout'⟩ := worker_deliver_state hev
        refine ⟨?_, (hst_eq hws.1).1, (hst_eq hws.1).2⟩
        intro c hc hhigh
        rw [hout', List.mem_append] at hc
        rcases hc with hc | hc
        · exact hout c hc hhigh
        · exact ⟨m, e, c, hev, mem_of_mem_emits hc, hhigh, rfl⟩
      | duplicate e =>
        obtain ⟨-, -, -, hout'⟩ := worker_duplicate_state hev
        refine ⟨?_, (hst_eq hws.1).1, (hst_eq hws.1).2⟩
        intro c hc hhigh
        rw [hout', List.mem_append] at hc
        rcases hc with hc | hc
        · exact hout c hc hhigh
        · exfalso
          have hge := (highClaim_salt_post_n0 hstore hfits hsteady hclock hsalt_pos hsalt_post hsalt_pre
            (mem_of_mem_emits hc) hhigh).1
          exact (hsteady.1 m hge).2.2.2 e hev

private theorem up_stays_steady {r : Run cfg env} {n₀ m₁ m₂ : Nat} (hsteady : Steady r n₀)
    (hm₁ : n₀ ≤ m₁) (hle : m₁ ≤ m₂) (hup : (r.state m₁).up () = true) :
    (r.state m₂).up () = true := by
  induction m₂, hle using le_induction with
  | base => exact hup
  | succ j hj ih =>
    have hjm : n₀ ≤ j := Nat.le_trans hm₁ hj
    have hnc := hsteady.1 j hjm
    cases hevj : r.event j with
    | none => rw [System.Run.step_none hevj]; exact ih
    | some ev =>
      have hst := System.Run.step_some hevj
      cases ev with
      | input _ => rw [SysState.step_input.mp hst]; exact ih
      | output _ => rw [(SysState.step_output.mp hst).2]; exact ih
      | tick _ => rw [SysState.step_tick.mp hst]; exact ih
      | crash i => cases i; exact absurd hevj hnc.1
      | restart => exact absurd hevj hnc.2.1
      | drop e => exact absurd hevj (hnc.2.2.1 e)
      | duplicate e => exact absurd hevj (hnc.2.2.2 e)
      | timeout i _ =>
        cases i; obtain ⟨-, hmem, -⟩ := SysState.step_timeout.mp hst
        rw [worker_timers_nil j] at hmem; cases hmem
      | start i =>
        cases i; obtain ⟨hdown, -, -⟩ := SysState.step_start.mp hst
        rw [ih] at hdown; cases hdown
      | deliver e =>
        obtain ⟨-, -, hc'⟩ := SysState.step_deliver.mp hst
        rcases e with ⟨src, dst, msg⟩; cases dst
        rw [hc', worker_handle_eq]; exact ih

private theorem claims_stay_until_reply {r : Run cfg env} {n₀ : Nat} {horizon : Int64}
    (hsteady : Steady r n₀) (hclock : Clock r n₀ horizon)
    {id : Nat} {now_ms : Int64} (hhigh : horizon < now_ms + Int64.ofNat cfg.jobs.lease_ms)
    {m₁ m₂ : Nat} (hm₁ : n₀ ≤ m₁) (hle : m₁ ≤ m₂) (hup : (r.state m₁).up () = true)
    (hin : (id, now_ms) ∈ ((r.state m₁).state ()).claims)
    (hno_del : ∀ j e rep, m₁ ≤ j → j < m₂ → r.event j = some (.deliver e) →
      e.msg = .store rep → rep.id ≠ id) :
    (id, now_ms) ∈ ((r.state m₂).state ()).claims := by
  induction m₂, hle using le_induction with
  | base => exact hin
  | succ j hj ih =>
    have hjm : n₀ ≤ j := Nat.le_trans hm₁ hj
    have hnc := hsteady.1 j hjm
    have hprev := ih (fun i e rep hi hij => hno_del i e rep hi (Nat.lt_trans hij (Nat.lt_succ_self _)))
    cases hevj : r.event j with
    | none => rw [System.Run.step_none hevj]; exact hprev
    | some ev =>
      have hst := System.Run.step_some hevj
      cases ev with
      | input _ => rw [SysState.step_input.mp hst]; exact hprev
      | output _ => rw [(SysState.step_output.mp hst).2]; exact hprev
      | tick _ => rw [SysState.step_tick.mp hst]; exact hprev
      | crash i => cases i; exact absurd hevj hnc.1
      | restart => exact absurd hevj hnc.2.1
      | drop e => exact absurd hevj (hnc.2.2.1 e)
      | duplicate e => exact absurd hevj (hnc.2.2.2 e)
      | timeout i _ =>
        cases i; obtain ⟨-, hmem, -⟩ := SysState.step_timeout.mp hst
        rw [worker_timers_nil j] at hmem; cases hmem
      | start i =>
        cases i
        obtain ⟨hdown, -, -⟩ := SysState.step_start.mp hst
        have hupj := up_stays_steady hsteady hm₁ hj hup
        rw [hupj] at hdown; cases hdown
      | deliver e =>
        obtain ⟨hmem, hstate, -, -⟩ := worker_deliver_state hevj
        rw [hstate]
        cases hmsg : e.msg with
        | tick t salt =>
          have htle : t ≤ horizon := by
            obtain ⟨salt₀, _, hs_post, _⟩ := hclock.2.2.2
            exact (state_time_inv hclock hs_post j).1 e hmem t salt hmsg |>.1
          have hleased : Worker.leased cfg t now_ms = true := by
            simp only [Worker.leased, decide_eq_true_eq]
            exact Int64.lt_of_le_of_lt htle hhigh
          have hfl : ∀ s0 : Worker.State, (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
            intro s0; unfold Worker.flush; split <;> simp [Worker.call]
          have hli : ∀ s0 : Worker.State, (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
            intro s0; unfold Worker.list; split <;> simp [Worker.call]
          simp only [Worker.step, Worker.tick]
          rw [hli, hfl]
          split
          · exact List.mem_filter.mpr ⟨hprev, hleased⟩
          · exact List.mem_filter.mpr ⟨hprev, hleased⟩
        | store rep =>
          have hne := hno_del j e rep hj (Nat.lt_succ_self _) hevj hmsg
          have hcn_mono : ∀ s0 : Worker.State, ∀ cl ∈ s0.claims,
              cl ∈ (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.claims := by
            intro s0 cl hcl; unfold Worker.claimNext; split
            · split
              · exact hcl
              · exact List.mem_append_left _ hcl
            · exact hcl
          have hfn : ∀ s0 : Worker.State, (Worker.finished (Q := Q) cfg s0 rep).1.claims = s0.claims := by
            intro s0; unfold Worker.finished; split
            · split
              · rfl
              · unfold Worker.flushReady; split
                · unfold Worker.flush; split <;> simp [Worker.call]
                · rfl
            · unfold Worker.flushReady; split
              · unfold Worker.flush; split <;> simp [Worker.call]
              · rfl
          have hen : ∀ s0 : Worker.State, ∀ cl ∈ s0.claims, cl ∈ (Worker.enlisted (Q := Q) cfg s0 rep).1.claims := by
            intro s0 cl hcl; unfold Worker.enlisted; split
            · apply hcn_mono
              cases rep.result with
              | committed a => cases a with | inl _ => exact hcl | inr a => cases a <;> exact hcl
              | failed _ | unknown => exact hcl
            · exact hcl
          simp only [Worker.step, Worker.stored]
          rw [hfn]
          apply hen
          unfold Worker.claimed; split
          · next cl hfind =>
            have hcl_id : cl.1 = rep.id := by simpa using List.find?_some hfind
            have hcl_ne : cl ≠ (id, now_ms) := fun heq => hne (hcl_id ▸ congrArg Prod.fst heq)
            have hin_er : (id, now_ms) ∈ ((r.state j).state ()).claims.erase cl :=
              (List.mem_erase_of_ne (Ne.symm hcl_ne)).mpr hprev
            have hst_cl : (Worker.started (Q := Q) (A := A) (W := W) cfg { (r.state j).state () with claims := ((r.state j).state ()).claims.erase cl } cl.2 rep.result).1.claims =
                ((r.state j).state ()).claims.erase cl := by
              unfold Worker.started; split <;> rfl
            rw [← hst_cl] at hin_er
            exact hcn_mono _ _ hin_er
          · exact hprev
        | ran _ _ _ =>
          have hfr : ∀ s0 : Worker.State, (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
            intro s0; unfold Worker.flushReady; split
            · unfold Worker.flush; split <;> simp [Worker.call]
            · rfl
          simp only [Worker.step, Worker.ran]
          split <;> rw [hfr] <;> exact hprev
        | submit _ => simp [Worker.step, Worker.call, hprev]

private theorem highClaim_reply_not_k {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)} (hfair : r.Fair)
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {n₀ salt₀ wait_ms : Nat} {horizon k : Int64} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.event m = some (.input (.tick t salt)) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.event m = some (.input (.tick t salt)) → salt ≠ salt₀)
    (hcommits : StoreCommits r n₀ wait_ms) (hnoatt : ∀ m, ¬Attempted r k m)
    {m : Nat} {rep : Db.Reply (A ⊕ Ans W)}
    (hev : r.event m = some (.input (.store rep))) (hid : IsHighClaimId r horizon k rep.id) :
    ∃ a, rep.result = .committed a ∧ ∀ j, a = .inr (.claimed (some j)) → j.id ≠ k := by
  obtain ⟨m_c, e, c, hevc, hce, hhigh, hcid_eq⟩ := hid
  obtain ⟨hge, -, hsalt'⟩ := highClaim_salt_post_n0 hstore hfits hsteady hclock hsalt_pos hsalt_post hsalt_pre hce hhigh
  obtain ⟨now_ms, hreq, hgt⟩ := hhigh
  have hright : c.request.isRight := by rw [hreq]; rfl
  obtain ⟨hmem_c, hst_c, -, -⟩ := worker_deliver_state hevc
  have hsalt_m1 : ((r.state (m_c + 1)).state ()).salt = some salt₀ := by rw [hst_c]; exact hsalt'
  obtain ⟨m_out, m_ans, a, hm_out, hlt, hev_out, hev_ans, hgone_out, huniq, hno_rep, -, -⟩ :=
    fresh_call_post_n0 hfair hstore hsteady hsalt_pos hsalt_pre hcommits hge hevc hsalt_m1 hce hright
  have hpost_gone := (committed_call_post hstore hlt hev_out hgone_out huniq hev_ans
    (P := fun _ _ => True) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)).2
  have hm_eq : m = m_ans := by
    by_cases h1 : m < m_ans
    · exact absurd hcid_eq.symm (hno_rep m rep h1 hev)
    · by_cases h2 : m_ans < m
      · exfalso
        obtain ⟨d, h1d, hd⟩ := Option.map_eq_some_iff.mp (hstore m)
        obtain ⟨d', h2d, -⟩ := Option.map_eq_some_iff.mp (hstore (m + 1))
        have hws := world_step_store h1d h2d
        rw [hev] at hws
        exact allow_not_gone hws.1 (fun w hw => hcid_eq ▸ hpost_gone m h2 w (hd ▸ hw) w (Db.expand_self w _))
      · omega
  rw [hm_eq, hev_ans] at hev
  simp only [Option.some.injEq, Event.input.injEq, Worker.In.store.injEq] at hev
  subst hev
  refine ⟨a, rfl, fun j ha hjk => ?_⟩
  subst ha
  obtain ⟨hnow, -, hcl_in, -⟩ := step_claim_emits hce hreq
  rw [← hst_c, ← hnow] at hcl_in
  have hup_m1 : (r.state (m_c + 1)).up () = true := by
    have hst := System.Run.step_some hevc
    obtain ⟨hup_c, -, hc'⟩ := SysState.step_deliver.mp hst
    rcases e with ⟨src, dst, msg⟩; cases dst
    rw [hc', worker_handle_eq]; exact hup_c
  obtain ⟨-, hnum, -⟩ := (Worker.step_calls_numbered (cfg := cfg) ((r.state m_c).state ()) e.msg).1
  obtain ⟨kc, hklo, hkhi, hcid⟩ := hnum c hce
  rw [← hst_c, hsalt_m1] at hcid
  rw [← hst_c] at hkhi
  simp only [Option.getD_some] at hcid
  have hklt : kc < 2 ^ 64 := Nat.lt_trans hkhi (hsteady.2 (m_c + 1))
  have hnet_no_rep : ∀ t, m_c + 1 ≤ t → t ≤ m_ans →
      ∀ e' ∈ (r.state t).net, ∀ rep', e'.msg = .store rep' → rep'.id ≠ c.id := by
    intro t ht1 ht2
    induction t, ht1 using le_induction with
    | base =>
      have hn := (post_n0_fresh_inv hstore hsteady hsalt_pos hsalt_pre m_c hge).2.2
      obtain ⟨-, -, hnet_c, -⟩ := worker_deliver_state hevc
      intro e' he' rep' hmsg
      rw [hnet_c] at he'
      exact fun heq => hn e' (List.mem_of_mem_erase he') rep' hmsg kc hklo hklt (heq.trans hcid)
    | succ t ht ih =>
      have hprev := ih (Nat.le_of_succ_le ht2)
      have htn0 : n₀ ≤ t := Nat.le_trans hge (Nat.le_trans (Nat.le_succ _) ht)
      have hnc := hsteady.1 t htn0
      cases hevt : r.event t with
      | none => rw [System.Run.step_none hevt]; exact hprev
      | some ev =>
        have hst := System.Run.step_some hevt
        cases ev with
        | input x =>
          have hc' := SysState.step_input.mp hst
          intro e' he' rep' hmsg
          rw [hc'] at he'
          simp only [List.mem_append, List.mem_singleton] at he'
          rcases he' with he' | rfl
          · exact hprev e' he' rep' hmsg
          · cases x with
            | store rep0 =>
              simp only [Worker.In.store.injEq] at hmsg; subst hmsg
              exact hno_rep t rep0 ht2 hevt
            | tick _ _ | ran _ _ _ | submit _ => cases hmsg
        | output _ => rw [(SysState.step_output.mp hst).2]; exact hprev
        | tick _ => rw [SysState.step_tick.mp hst]; exact hprev
        | crash i => cases i; exact absurd hevt hnc.1
        | restart => exact absurd hevt hnc.2.1
        | drop e' => exact absurd hevt (hnc.2.2.1 e')
        | duplicate e' => exact absurd hevt (hnc.2.2.2 e')
        | timeout i _ =>
          cases i; obtain ⟨-, hmem, -⟩ := SysState.step_timeout.mp hst
          rw [worker_timers_nil t] at hmem; cases hmem
        | start i => cases i; rw [(worker_start_state hevt).2.1]; exact hprev
        | deliver e0 =>
          obtain ⟨-, -, hnet0, -⟩ := worker_deliver_state hevt
          intro e' he' rep' hmsg
          exact hprev e' (List.mem_of_mem_erase (hnet0 ▸ he')) rep' hmsg
  let env_ans : Envelope (Worker.sig Q A W R) := ⟨none, (), .store ⟨c.id, .committed (.inr (.claimed (some j)))⟩⟩
  have hmem_ans : env_ans ∈ (r.state (m_ans + 1)).net := by
    have hc' := SysState.step_input.mp (System.Run.step_some hev_ans)
    rw [hc']; simp [env_ans]
  obtain ⟨m_del, hm_del, hev_del⟩ := delivered_steady hfair hsteady
    (Nat.le_trans hge (Nat.le_trans (Nat.le_of_lt hm_out) (Nat.le_trans (Nat.le_of_lt hlt) (Nat.le_succ _))))
    (fun u hu => up_stays_steady hsteady (Nat.le_trans hge (Nat.le_succ _))
      (Nat.le_trans (Nat.le_trans hm_out (Nat.le_of_lt hlt)) (Nat.le_trans (Nat.le_succ _) hu)) hup_m1)
    hmem_ans
  -- No other store reply with rep'.id = c.id exists in net after m_ans either!
  have hno_other_del : ∀ t e' rep', m_c + 1 ≤ t → t < m_del → r.event t = some (.deliver e') →
      e'.msg = .store rep' → rep'.id ≠ c.id := by
    intro t e' rep' ht1 ht2 hevt hmsg
    by_cases hta : t ≤ m_ans
    · exact hnet_no_rep t ht1 hta e' (worker_deliver_state hevt).1 rep' hmsg
    · have hgt_a : m_ans < t := Nat.lt_of_not_ge hta
      intro heq
      exfalso
      let cnt := fun (net : List (Envelope (Worker.sig Q A W R))) =>
        net.countP fun x => match x.msg with | .store rep0 => rep0.id == c.id | _ => false
      have hcnt_ans : cnt (r.state m_ans).net = 0 := by
        simp only [cnt, List.countP_eq_zero]
        intro x hx; cases hxm : x.msg with
        | store rep0 => simpa using hnet_no_rep m_ans (Nat.le_trans hm_out (Nat.le_of_lt hlt)) (Nat.le_refl _) x hx rep0 hxm
        | tick _ _ | ran _ _ _ | submit _ => simp
      have hcnt_a1 : cnt (r.state (m_ans + 1)).net = 1 := by
        have hc' := SysState.step_input.mp (System.Run.step_some hev_ans)
        rw [hc']; simp only [cnt, List.countP_append, List.countP_singleton]; simp only [cnt] at hcnt_ans; simp [hcnt_ans]
      have hcnt_dec : ∀ i, m_ans + 1 ≤ i → cnt (r.state i).net ≤ 1 ∧
          (cnt (r.state i).net = 0 → ∀ u, i ≤ u → cnt (r.state u).net = 0) := by
        have hstep_le : ∀ i, m_ans + 1 ≤ i → cnt (r.state (i + 1)).net ≤ cnt (r.state i).net := by
          intro i hi
          have hin0 : n₀ ≤ i := Nat.le_trans hge (Nat.le_trans (Nat.le_of_lt hm_out) (Nat.le_trans (Nat.le_of_lt hlt) (Nat.le_trans (Nat.le_succ _) hi)))
          have hnc := hsteady.1 i hin0
          cases hevi : r.event i with
          | none => rw [System.Run.step_none hevi]; exact Nat.le_refl _
          | some ev =>
            have hst := System.Run.step_some hevi
            cases ev with
            | input x =>
              have hc' := SysState.step_input.mp hst
              rw [hc']; simp only [cnt, List.countP_append, List.countP_singleton]
              cases x with
              | store rep0 =>
                have hne0 : rep0.id ≠ c.id := by
                  intro heq0
                  obtain ⟨d, h1d, hd⟩ := Option.map_eq_some_iff.mp (hstore i)
                  obtain ⟨d', h2d, -⟩ := Option.map_eq_some_iff.mp (hstore (i + 1))
                  have hws := world_step_store h1d h2d
                  rw [hevi] at hws
                  exact allow_not_gone hws.1 (fun w hw => heq0 ▸ hpost_gone i hi w (hd ▸ hw) w (Db.expand_self w _))
                simp [beq_false_of_ne hne0]
              | tick _ _ | ran _ _ _ | submit _ => simp
            | output _ => rw [(SysState.step_output.mp hst).2]; exact Nat.le_refl _
            | tick _ => rw [SysState.step_tick.mp hst]; exact Nat.le_refl _
            | crash i' => cases i'; exact absurd hevi hnc.1
            | restart => exact absurd hevi hnc.2.1
            | drop e0 => exact absurd hevi (hnc.2.2.1 e0)
            | duplicate e0 => exact absurd hevi (hnc.2.2.2 e0)
            | timeout i' _ =>
              cases i'; obtain ⟨-, hmem, -⟩ := SysState.step_timeout.mp hst
              rw [worker_timers_nil i] at hmem; cases hmem
            | start i' => cases i'; rw [(worker_start_state hevi).2.1]; exact Nat.le_refl _
            | deliver e0 =>
              rw [(worker_deliver_state hevi).2.2.1]
              exact List.Sublist.countP_le List.erase_sublist
        have hmono_le : ∀ i u, m_ans + 1 ≤ i → i ≤ u → cnt (r.state u).net ≤ cnt (r.state i).net := by
          intro i u hi hiu
          induction u, hiu using le_induction with
          | base => exact Nat.le_refl _
          | succ u hu ihu => exact Nat.le_trans (hstep_le u (Nat.le_trans hi hu)) ihu
        intro i hi
        exact ⟨Nat.le_trans (hmono_le (m_ans + 1) i (Nat.le_refl _) hi) (by omega),
          fun h0 u hiu => Nat.eq_zero_of_le_zero (h0 ▸ hmono_le i u hi hiu)⟩
      have h1t : cnt (r.state t).net = 1 := by
        have hle1 := (hcnt_dec t hgt_a).1
        have hpos : 0 < cnt (r.state t).net := by
          simp only [cnt, List.countP_pos_iff]
          exact ⟨e', (worker_deliver_state hevt).1, by simp [hmsg, heq]⟩
        omega
      have h0t1 : cnt (r.state (t + 1)).net = 0 := by
        rw [(worker_deliver_state hevt).2.2.1]
        have h0 := countP_eq_one_erase h1t (worker_deliver_state hevt).1 (by simp [hmsg, heq])
        simp only [cnt, List.countP_eq_zero]
        exact fun y hy => by simp [h0 y hy]
      have h0del := (hcnt_dec (t + 1) (Nat.le_trans hgt_a (Nat.le_succ _))).2 h0t1 m_del ht2
      have hpos_del : 0 < cnt (r.state m_del).net := by
        simp only [cnt, List.countP_pos_iff]
        exact ⟨env_ans, (worker_deliver_state hev_del).1, by simp [env_ans]⟩
      omega
  have hcl_at_del := claims_stay_until_reply hsteady hclock hgt (Nat.le_trans hge (Nat.le_succ _))
    (Nat.le_trans (Nat.le_trans hm_out (Nat.le_of_lt hlt)) (Nat.le_trans (Nat.le_succ _) hm_del))
    hup_m1 hcl_in hno_other_del
  obtain ⟨-, hst_del, -, hout_del⟩ := worker_deliver_state hev_del
  have hfind : ∃ cl, ((r.state m_del).state ()).claims.find? (fun x => x.1 == c.id) = some cl := by
    cases hf : ((r.state m_del).state ()).claims.find? (fun x => x.1 == c.id) with
    | some cl => exact ⟨cl, rfl⟩
    | none =>
      have hnone := List.find?_eq_none.mp hf (c.id, now_ms) hcl_at_del
      simp at hnone
  obtain ⟨cl, hcl_find⟩ := hfind
  have hrun_in : Worker.Out.run j.run j.lease cfg.attempt_ms j.work ∈ (r.state (m_del + 1)).outbox := by
    rw [hout_del, List.mem_append]
    right
    apply mem_emits_of_mem
    simp only [env_ans, Worker.step, Worker.stored, Worker.claimed, hcl_find, Worker.started, Worker.attempt]
    simp
  obtain ⟨m_run, -, hev_run⟩ := output_taken_steady hfair hsteady
    (Nat.le_trans hge (Nat.le_trans (Nat.le_of_lt hm_out) (Nat.le_trans (Nat.le_of_lt hlt)
      (Nat.le_trans (Nat.le_succ _) (Nat.le_trans hm_del (Nat.le_succ _)))))) hrun_in
  exact hnoatt m_run ⟨j.run, j.lease, cfg.attempt_ms, j.work, hev_run, hjk⟩

private def KReady (q : Queue W) (jobs : Jobs.Config) (horizon k : Int64) (db : Db) : Prop :=
  givenUpIn q jobs k db = true ∨
    ∃ j ∈ q.jobs db, j.id = k ∧ j.status = .pending ∧ j.due_ms ≤ horizon

private def KWorld (r : Run cfg env) (q : Queue W) (horizon k : Int64)
    (w : Db.World (Q ⊕ Req) (A ⊕ Ans W)) : Prop :=
  KReady q cfg.jobs horizon k w.db ∨
    ∃ p ∈ w.done, ∃ j, p.2 = .inr (.claimed (some j)) ∧ j.id = k ∧ IsHighClaimId r horizon k p.1

omit [DecidableEq W] [DecidableEq R] in
private theorem kready_of_adds {horizon k : Int64} {enq : Job W → Prop} {α : Type} {t : Txn α}
    (ht : t.All (q.Adds enq)) {db db' : Db} {a : α}
    (hK : KReady q cfg.jobs horizon k db)
    (hrun : t.run db = .ok (a, db')) :
    KReady q cfg.jobs horizon k db' := by
  have hkeep : ∀ j ∈ q.jobs db, j ∈ q.jobs db' := fun j hj => by
    have hstep := ht.keeps (I := fun d => j ∈ q.jobs d) (fun _ hop _ _ _ hI ha => by
      obtain ⟨r, hr, hrj⟩ := Queue.mem_jobs.mp hI
      exact Queue.mem_jobs.mpr ⟨r, (adds_row_mem hop ha).2 r hr, hrj⟩) db a db' hj hrun
    exact hstep
  rcases hK with hgu | ⟨j, hj, hjk, hst, hdue⟩
  · left
    simp only [givenUpIn, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hgu ⊢
    obtain ⟨j, hj, h1, h2⟩ := hgu
    exact ⟨j, hkeep j hj, h1, h2⟩
  · exact .inr ⟨j, hkeep j hj, hjk, hst, hdue⟩

omit [DecidableEq W] [DecidableEq R] in
private theorem kready_of_finishAll {horizon k now : Int64} :
    ∀ {os : List Outcome} {db db' : Db} {bs : List Bool},
      (∀ o ∈ os, o.id ≠ k) → q.Functional db →
      KReady q cfg.jobs horizon k db →
      (q.finishAll cfg.jobs now os).run db = .ok (bs, db') →
      KReady q cfg.jobs horizon k db'
  | [], _, _, _, _, _, hK, hrun => by simp [Queue.finishAll] at hrun; exact hrun.2 ▸ hK
  | o :: os, db, db', _, hno, hF, hK, hrun => by
    simp only [Queue.finishAll, Txn.bind_eq] at hrun
    obtain ⟨_, db1, h1, h2⟩ := Txn.run_bind_ok_inv hrun
    have hF1 := (Queue.finish_keeps cfg.jobs o.id o.lease now o.verdict db _ db1 hF h1).1
    have ho_ne : o.id ≠ k := hno o List.mem_cons_self
    have hkeep_k : ∀ j ∈ q.jobs db, j.id = k → j ∈ q.jobs db1 := by
      intro j hj hjk
      simp only [Queue.finish, Txn.bind_eq] at h1
      obtain ⟨r, db0, h0, h'⟩ := Txn.run_bind_ok_inv h1
      obtain ⟨rfl, hget⟩ := Queue.get_mem h0
      cases r with
      | none => simp at h'; exact h'.2 ▸ hj
      | some j0 =>
        obtain ⟨-, hj0id⟩ := hget j0 rfl
        simp only at h'
        split at h'
        · have hne : j.id ≠ (cfg.jobs.finished now j0 o.verdict).id := by
            have := (Queue.finished_same cfg.jobs now j0 o.verdict).1
            rw [this, hj0id, hjk]; exact Ne.symm ho_ne
          exact update_other_mem h' hj hne
        · simp at h'; exact h'.2 ▸ hj
    have hK1 : KReady q cfg.jobs horizon k db1 := by
      rcases hK with hgu | ⟨j, hj, hjk, hst, hdue⟩
      · left
        simp only [givenUpIn, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hgu ⊢
        obtain ⟨j, hj, ⟨hjk, hst⟩, hsp⟩ := hgu
        exact ⟨j, hkeep_k j hj hjk, ⟨hjk, hst⟩, hsp⟩
      · exact .inr ⟨j, hkeep_k j hj hjk, hjk, hst, hdue⟩
    obtain ⟨_, db2, h3, h4⟩ := Txn.run_bind_ok_inv h2
    simp at h4
    exact h4.2 ▸ kready_of_finishAll (fun x hx => hno x (List.mem_cons_of_mem _ hx)) hF1 hK1 h3

omit [DecidableEq W] [DecidableEq R] in
private theorem kready_of_claim_nonhigh {horizon k id now : Int64}
    (hnh : id = k → now + Int64.ofNat cfg.jobs.lease_ms ≤ horizon)
    {db db' : Db} {res : Option (Job W)} (hF : q.Functional db) (hU : q.KeyUnique db)
    (hK : KReady q cfg.jobs horizon k db)
    (hrun : (q.claim cfg.jobs id now).run db = .ok (res, db')) :
    KReady q cfg.jobs horizon k db' := by
  simp only [Queue.claim, Txn.bind_eq] at hrun
  obtain ⟨r, db1, h1, h2⟩ := Txn.run_bind_ok_inv hrun
  obtain ⟨rfl, hget⟩ := Queue.get_mem h1
  cases r with
  | none => simp at h2; exact h2.2 ▸ hK
  | some j0 =>
    obtain ⟨hj0, hj0id⟩ := hget j0 rfl
    simp only at h2
    split at h2
    · next hcond =>
      obtain ⟨_, db2, h3, h4⟩ := Txn.run_bind_ok_inv h2
      simp at h4
      rw [← h4.2]
      have hsame_id : (cfg.jobs.claimed now j0).id = j0.id := by unfold Jobs.Config.claimed; split <;> rfl
      have hsame_key : (cfg.jobs.claimed now j0).key = j0.key := by unfold Jobs.Config.claimed; split <;> rfl
      by_cases hid : id = k
      · have hj0k : j0.id = k := hj0id.trans hid
        have hmem := (update_exact_same hU hj0 hsame_id hsame_key h3).1
        unfold Jobs.Config.claimed at hmem
        split at hmem
        · next hsp =>
          left
          simp only [givenUpIn, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
          exact ⟨_, hmem, ⟨hj0k, rfl⟩, hsp⟩
        · exact .inr ⟨_, hmem, hj0k, hcond.1, hnh hid⟩
      · rcases hK with hgu | ⟨j, hj, hjk, hst, hdue⟩
        · left
          simp only [givenUpIn, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hgu ⊢
          obtain ⟨j, hj, ⟨hjk, hst⟩, hsp⟩ := hgu
          exact ⟨j, update_other_mem h3 hj (by rw [hsame_id, hj0id, hjk]; exact Ne.symm hid), ⟨hjk, hst⟩, hsp⟩
        · exact .inr ⟨j, update_other_mem h3 hj (by rw [hsame_id, hj0id, hjk]; exact Ne.symm hid), hjk, hst, hdue⟩
    · simp at h2; exact h2.2 ▸ hK

omit [DecidableEq W] [DecidableEq R] in
private theorem kready_of_claim_high {horizon k now : Int64}
    {db db' : Db} {res : Option (Job W)} (hU : q.KeyUnique db)
    (hK : KReady q cfg.jobs horizon k db)
    (hrun : (q.claim cfg.jobs k now).run db = .ok (res, db')) :
    KReady q cfg.jobs horizon k db' ∨ ∃ j, res = some j ∧ j.id = k := by
  simp only [Queue.claim, Txn.bind_eq] at hrun
  obtain ⟨r, db1, h1, h2⟩ := Txn.run_bind_ok_inv hrun
  obtain ⟨rfl, hget⟩ := Queue.get_mem h1
  cases r with
  | none => simp at h2; exact .inl (h2.2 ▸ hK)
  | some j0 =>
    obtain ⟨hj0, hj0id⟩ := hget j0 rfl
    simp only at h2
    split at h2
    · next hcond =>
      obtain ⟨_, db2, h3, h4⟩ := Txn.run_bind_ok_inv h2
      simp at h4
      obtain ⟨hres, rfl⟩ := h4
      have hsame_id : (cfg.jobs.claimed now j0).id = j0.id := by unfold Jobs.Config.claimed; split <;> rfl
      have hsame_key : (cfg.jobs.claimed now j0).key = j0.key := by unfold Jobs.Config.claimed; split <;> rfl
      have hmem := (update_exact_same hU hj0 hsame_id hsame_key h3).1
      unfold Jobs.Config.claimed at hres hmem
      split at hres
      · next hsp =>
        left; left
        simp only [givenUpIn, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
        simp only [hsp, ↓reduceIte] at hmem
        exact ⟨_, hmem, ⟨hj0id, rfl⟩, hsp⟩
      · next hnsp =>
        right
        simp only [hcond.1, ↓reduceIte] at hres
        exact ⟨_, hres.symm, hj0id⟩
    · simp at h2; exact .inl (h2.2 ▸ hK)

private theorem mem_erase_of_ne_any {α : Type} {inst : BEq α} [LawfulBEq α]
    {l : List α} {a b : α} (hne : a ≠ b) (h : a ∈ l) : a ∈ @List.erase α inst l b :=
  (@List.mem_erase_of_ne α inst _ a b l hne).mpr h

private theorem kworld_inv {horizon k : Int64} (hready : StartReady q horizon start)
    (hadds : AddsReady q horizon app) {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)} (hfair : r.Fair)
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {n₀ salt₀ wait_ms : Nat} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.event m = some (.input (.tick t salt)) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.event m = some (.input (.tick t salt)) → salt ≠ salt₀)
    (hcommits : StoreCommits r n₀ wait_ms) (hnoatt : ∀ m, ¬Attempted r k m)
    {n : Nat} (hcomm : Committed q k (store n)) (hdue : DueBy q horizon k (store n)) :
    ∀ m, n ≤ m → ∀ w ∈ (store m).worlds,
      ∀ w' ∈ w.expand (Worker.handler cfg q app) ctxs w.fuel,
        KWorld r q horizon k w' := by
  have hstep_ef : ∀ w w' : Db.World (Q ⊕ Req) (A ⊕ Ans W),
      q.Functional w.db → q.KeyUnique w.db →
      (∀ sc ∈ w.pending ++ w.lost, ∀ now os, sc.request = .inr (.finish now os) → ∀ o ∈ os, o.id ≠ k) →
      (∀ x ∈ w.pending, HighClaim cfg horizon k x → IsHighClaimId r horizon k x.id) →
      (∀ x ∈ w.lost, ¬HighClaim cfg horizon k x) →
      KWorld r q horizon k w →
      w' ∈ w.effects (Worker.handler cfg q app) ctxs →
      KWorld r q horizon k w' := by
    intro w w' hF hU hnok hp_hi hl_nh hKW hw'
    have hnonhigh : ∀ c ctx a db',
        (∀ now os, c.request = .inr (.finish now os) → ∀ o ∈ os, o.id ≠ k) →
        ¬HighClaim cfg horizon k c →
        KReady q cfg.jobs horizon k w.db →
        ((Worker.handler cfg q app).txnAt ctx c.request).run w.db = .ok (a, db') →
        KReady q cfg.jobs horizon k db' := by
      intro c ctx a db' hno hnh hK hok
      cases hreq : c.request with
      | inl qx =>
        rw [hreq] at hok
        obtain ⟨_, h0, -⟩ := Queue.run_map _ _ hok
        exact kready_of_adds (addsReady_pending hadds ctx qx) hK h0
      | inr req =>
        rw [hreq] at hok
        obtain ⟨_, h0, -⟩ := Queue.run_map _ _ hok
        cases req with
        | due now lim =>
          simp only [Queue.handler, Query.txn_map] at h0
          obtain ⟨_, hd, -⟩ := Queue.run_map _ _ h0
          have hdb := (Query.txn_reads (q.listDue now lim)).run hd
          exact hdb ▸ hK
        | claim id now =>
          simp only [Queue.handler] at h0
          obtain ⟨_, hq0, -⟩ := Queue.run_map _ _ h0
          refine kready_of_claim_nonhigh (fun hid => ?_) hF hU hK hq0
          by_cases hgt : horizon < now + Int64.ofNat cfg.jobs.lease_ms
          · exact absurd ⟨now, hid ▸ hreq, hgt⟩ hnh
          · exact Int64.not_lt.mp hgt
        | finish now os =>
          simp only [Queue.handler] at h0
          obtain ⟨_, hq0, -⟩ := Queue.run_map _ _ h0
          exact kready_of_finishAll (hno now os hreq) hF hK hq0
    rcases mem_world_effects_full hw' with ⟨c, hc, ctx, _, a, db', hok, rfl⟩ | ⟨c, hc, ctx, _, a, db', hok, rfl⟩
    · rcases hKW with hK | ⟨p, hp, j, hp2, hjk, hpi⟩
      · by_cases hhigh : HighClaim cfg horizon k c
        · obtain ⟨now_ms, hreq, hgt⟩ := hhigh
          rw [hreq] at hok
          obtain ⟨a0, h0, rfl⟩ := Queue.run_map _ _ hok
          simp only [Queue.handler] at h0
          obtain ⟨res, hq0, rfl⟩ := Queue.run_map _ _ h0
          rcases kready_of_claim_high hU hK hq0 with hK' | ⟨j, rfl, hjk⟩
          · exact .inl hK'
          · exact .inr ⟨(c.id, .inr (.claimed (some j))), List.mem_append_right _ (List.mem_singleton_self _),
              j, rfl, hjk, hp_hi c hc ⟨now_ms, hreq, hgt⟩⟩
        · exact .inl (hnonhigh c ctx a db' (hnok c (List.mem_append_left _ hc)) hhigh hK hok)
      · exact .inr ⟨p, List.mem_append_left _ hp, j, hp2, hjk, hpi⟩
    · rcases hKW with hK | ⟨p, hp, j, hp2, hjk, hpi⟩
      · exact .inl (hnonhigh c ctx a db' (hnok c (List.mem_append_right _ hc)) (hl_nh c hc) hK hok)
      · exact .inr ⟨p, hp, j, hp2, hjk, hpi⟩
  have hstep_ex : ∀ (n : Nat) (w : Db.World (Q ⊕ Req) (A ⊕ Ans W)),
      (∀ w' ∈ w.expand (Worker.handler cfg q app) ctxs n, q.Functional w'.db ∧ q.KeyUnique w'.db) →
      (∀ sc ∈ w.pending ++ w.lost, ∀ now os, sc.request = .inr (.finish now os) → ∀ o ∈ os, o.id ≠ k) →
      (∀ x ∈ w.pending, HighClaim cfg horizon k x → IsHighClaimId r horizon k x.id) →
      (∀ x ∈ w.lost, ¬HighClaim cfg horizon k x) →
      KWorld r q horizon k w →
      ∀ w' ∈ w.expand (Worker.handler cfg q app) ctxs n, KWorld r q horizon k w' := by
    intro n; induction n with
    | zero => intro w _ _ _ _ hKW w' hw'; simp only [World.expand, List.mem_singleton] at hw'; subst hw'; exact hKW
    | succ n ih =>
      intro w hFU hnok hp_hi hl_nh hKW w' hw'
      simp only [World.expand, List.mem_cons, List.mem_flatMap] at hw'
      rcases hw' with rfl | ⟨v, hv, hw'⟩
      · exact hKW
      · have hFUw := hFU w (by simp [World.expand])
        have hKWv := hstep_ef w v hFUw.1 hFUw.2 hnok hp_hi hl_nh hKW hv
        have hp_hi_v : ∀ x ∈ v.pending, HighClaim cfg horizon k x → IsHighClaimId r horizon k x.id := by
          rcases mem_world_effects_full hv with ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
          · exact fun x hx => hp_hi x (List.mem_of_mem_erase hx)
          · exact hp_hi
        have hl_nh_v : ∀ x ∈ v.lost, ¬HighClaim cfg horizon k x := by
          rcases mem_world_effects_full hv with ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
          · exact hl_nh
          · exact fun x hx => hl_nh x (List.mem_of_mem_erase hx)
        have hnok_v : ∀ sc ∈ v.pending ++ v.lost, ∀ now os, sc.request = .inr (.finish now os) → ∀ o ∈ os, o.id ≠ k := by
          rcases mem_world_effects_full hv with ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
          · intro sc hsc
            rcases List.mem_append.mp hsc with h | h
            · exact hnok sc (List.mem_append_left _ (List.mem_of_mem_erase h))
            · exact hnok sc (List.mem_append_right _ h)
          · intro sc hsc
            rcases List.mem_append.mp hsc with h | h
            · exact hnok sc (List.mem_append_left _ h)
            · exact hnok sc (List.mem_append_right _ (List.mem_of_mem_erase h))
        exact ih v (fun u hu => hFU u (by simp only [World.expand, List.mem_cons, List.mem_flatMap]; exact .inr ⟨v, hv, hu⟩))
          hnok_v hp_hi_v hl_nh_v hKWv w' hw'
  have hbase : ∀ m, n ≤ m → ∀ w ∈ (store m).worlds, KWorld r q horizon k w := by
    intro m hm
    induction m, hm using le_induction with
    | base =>
      intro w hw
      obtain ⟨j, hj, hjk⟩ := hcomm w hw
      have hjd := hdue w hw j hj hjk
      obtain ⟨dn, hseenn, hdn⟩ := Option.map_eq_some_iff.mp (hstore n)
      have hS := ((no_ran_of_no_attempt hready hadds hstore hnoatt n dn hseenn).2.2.2.2.2 w (hdn ▸ hw) w (Db.expand_self w _)).1 j hj hjk
      left
      rcases hS with hpend | ⟨hfail, hsp⟩
      · exact .inr ⟨j, hj, hjk, hpend, hjd⟩
      · left; simp only [givenUpIn, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
        exact ⟨j, hj, ⟨hjk, hfail⟩, hsp⟩
    | succ m hm ih =>
      obtain ⟨d, h1, hd⟩ := Option.map_eq_some_iff.mp (hstore m)
      obtain ⟨d', h2, hd'⟩ := Option.map_eq_some_iff.mp (hstore (m + 1))
      have hws := world_step_store h1 h2
      intro w hw
      cases hev : r.event m with
      | none => rw [hev] at hws; exact ih w (by rw [← hd, ← hws.1, hd']; exact hw)
      | some ev =>
        rw [hev] at hws
        cases ev with
        | input x =>
          cases x with
          | store rep =>
            obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hws.1 (hd' ▸ hw)
            have hinv_v := db_invs hready hadds hstore m v (hd ▸ hv)
            have hnok_v := ((no_ran_of_no_attempt hready hadds hstore hnoatt m d h1).2.2.2.2.2 v hv v (Db.expand_self v _)).2
            have hhi_m := highClaim_emitted_only_deliver (k := k) hfair hstore hfits hsteady hclock hsalt_pos hsalt_post hsalt_pre hcommits m
            have hKWu := hstep_ex v.fuel v (fun u' hu' => ⟨(hinv_v u' hu').1, (hinv_v u' hu').2.1⟩) hnok_v
              (hhi_m.2.1 v (hd ▸ hv)) (hhi_m.2.2 v (hd ▸ hv)) (ih v (hd ▸ hv)) u hu
            rcases hKWu with hKu | ⟨p, hp, j, hp2, hjk, hpi⟩
            · exact .inl (by rw [World.answer_db u rep w hwu]; exact hKu)
            · right
              refine ⟨p, ?_, j, hp2, hjk, hpi⟩
              by_cases hpid : rep.id = p.1
              · obtain ⟨a, hres, hnotk⟩ := highClaim_reply_not_k hfair hstore hfits hsteady hclock hsalt_pos
                  hsalt_post hsalt_pre hcommits hnoatt hev (hpid ▸ hpi)
                rcases rep with ⟨rid, rres⟩
                simp only at hpid hres; subst hpid; subst hres
                simp only [World.answer] at hwu; split at hwu
                · simp only [List.mem_singleton] at hwu; subst hwu
                  have hne_p : p ≠ (p.1, a) := fun heq =>
                    hnotk j (by rw [← hp2]; exact (congrArg Prod.snd heq).symm) hjk
                  exact mem_erase_of_ne_any hne_p hp
                · cases hwu
              · rcases rep with ⟨rid, rres⟩
                simp only at hpid
                simp only [World.answer] at hwu
                cases rres with
                | committed a =>
                  simp only at hwu; split at hwu
                  · simp only [List.mem_singleton] at hwu; subst hwu
                    exact mem_erase_of_ne_any (fun heq => hpid (congrArg Prod.fst heq).symm) hp
                  · cases hwu
                | failed _ =>
                  simp only at hwu; split at hwu
                  · simp only [List.mem_singleton] at hwu; subst hwu; exact hp
                  · split at hwu
                    · simp only [List.mem_singleton] at hwu; subst hwu; exact hp
                    · cases hwu
                | unknown =>
                  simp only at hwu; split at hwu
                  · simp only [List.mem_singleton] at hwu; subst hwu; exact hp
                  · next d0 _ hfind =>
                    simp only [List.mem_singleton] at hwu; subst hwu
                    have hd0 : d0.1 = rid := by simpa using List.find?_some hfind
                    exact mem_erase_of_ne_any (fun heq => hpid (hd0 ▸ congrArg Prod.fst heq).symm) hp
                  · split at hwu
                    · simp only [List.mem_singleton] at hwu; subst hwu; exact hp
                    · cases hwu
          | ran _ _ _ | tick _ _ | submit _ =>
            exact ih w (by rw [← hd, ← hws.1, hd']; exact hw)
        | output out =>
          cases out with
          | store c =>
            rw [← hd', hws.1, hd] at hw
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
            unfold World.send; split <;> exact ih v hv
          | run _ _ _ _ => exact ih w (by rw [← hd, ← hws.1, hd']; exact hw)
        | deliver _ | crash _ | start _ | restart | drop _ | duplicate _ | timeout _ _ | tick _ =>
          exact ih w (by rw [← hd, ← hws.1, hd']; exact hw)
  intro m hm w hw w' hw'
  obtain ⟨dm, hseenm, hdm⟩ := Option.map_eq_some_iff.mp (hstore m)
  have hinv := db_invs hready hadds hstore m w hw
  have hnok := ((no_ran_of_no_attempt hready hadds hstore hnoatt m dm hseenm).2.2.2.2.2 w (hdm ▸ hw) w (Db.expand_self w _)).2
  have hhi_m := highClaim_emitted_only_deliver (k := k) hfair hstore hfits hsteady hclock hsalt_pos hsalt_post hsalt_pre hcommits m
  exact hstep_ex w.fuel w (fun u hu => ⟨(hinv u hu).1, (hinv u hu).2.1⟩) hnok (hhi_m.2.1 w hw) (hhi_m.2.2 w hw) (hbase m hm w hw) w' hw'

private theorem kready_when_no_highClaim {horizon k : Int64} (hready : StartReady q horizon start)
    (hadds : AddsReady q horizon app) {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)} (hfair : r.Fair)
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {n₀ salt₀ wait_ms : Nat} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.event m = some (.input (.tick t salt)) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.event m = some (.input (.tick t salt)) → salt ≠ salt₀)
    (hcommits : StoreCommits r n₀ wait_ms) (hnoatt : ∀ m, ¬Attempted r k m)
    {n m : Nat} (hcomm : Committed q k (store n)) (hdue : DueBy q horizon k (store n))
    (hm : n ≤ m)
    (hgone_hi : ∀ id, IsHighClaimId r horizon k id → ∀ w ∈ (store m).worlds, Gone id w) :
    ∀ w ∈ (store m).worlds, ∀ w' ∈ w.expand (Worker.handler cfg q app) ctxs w.fuel,
      KReady q cfg.jobs horizon k w'.db := by
  intro w hw w' hw'
  rcases kworld_inv hready hadds hfair hstore hfits hsteady hclock hsalt_pos hsalt_post hsalt_pre
      hcommits hnoatt hcomm hdue m hm w hw w' hw' with hK | ⟨p, hp, _, _, _, hpi⟩
  · exact hK
  · exact absurd rfl ((gone_expand _ w (hgone_hi p.1 hpi w hw) w' hw').2.2.1 p hp)

end KReadyInv

/-! ## Reaching the steady horizon regime (`m_ready`, `m_quiet`, and `highClaims_gone_at_due`) -/

section SteadyReady

variable {Q A W R : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R]
variable {D S E : Type} {cfg : Worker.Config R} {q : Queue W} {app : Handler Q A}
variable {clients : Outside (Worker.sig Q A W R) D} {dbcfg : Db.Config} {start : Db}
variable {svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E} {event : Q → Option E}
variable {ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx app.ids)} {env : EnvModel (Worker.sig Q A W R)}

private theorem horizon_tick_after {r : Run cfg env} {n₀ salt₀ : Nat} {horizon : Int64}
    (hclock : Clock r n₀ horizon)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.event m = some (.input (.tick t salt)) → salt = salt₀) :
    ∃ m_t1, n₀ ≤ m_t1 ∧
      r.event m_t1 = some (.input (.tick horizon salt₀)) ∧
      (∀ m t salt, m_t1 ≤ m → r.event m = some (.input (.tick t salt)) → t = horizon ∧ salt = salt₀) ∧
      (∀ m, m_t1 ≤ m → ∃ m', m ≤ m' ∧ r.event m' = some (.input (.tick horizon salt₀))) := by
  obtain ⟨m_t1, t1, s1, hm_t1, hge1, hev1⟩ := hclock.2.2.1 n₀ horizon (Nat.le_refl _) (Int64.le_refl _)
  have hle1 := (hclock.1 m_t1 t1 s1 hev1).1
  have ht1 : t1 = horizon := Int64.le_antisymm hle1 hge1
  have hs1 : s1 = salt₀ := hsalt_post m_t1 t1 s1 hm_t1 hev1
  subst t1; subst s1
  have hall : ∀ m t salt, m_t1 ≤ m → r.event m = some (.input (.tick t salt)) → t = horizon ∧ salt = salt₀ := by
    intro m t salt hm hev
    have hle := (hclock.1 m t salt hev).1
    have hs := hsalt_post m t salt (Nat.le_trans hm_t1 hm) hev
    by_cases heq : m = m_t1
    · subst heq; rw [hev1] at hev; cases hev; exact ⟨rfl, rfl⟩
    · have hlt : m_t1 < m := Nat.lt_of_le_of_ne hm (Ne.symm heq)
      have hge := hclock.2.1 m_t1 m horizon t salt₀ salt hm_t1 hlt hev1 hev
      exact ⟨Int64.le_antisymm hle hge, hs⟩
  refine ⟨m_t1, hm_t1, hev1, hall, fun m hm => ?_⟩
  obtain ⟨m', t', s', hm', _, hev'⟩ := hclock.2.2.1 m horizon (Nat.le_trans hm_t1 hm) (Int64.le_refl _)
  obtain ⟨rfl, rfl⟩ := hall m' t' s' (Nat.le_trans hm hm') hev'
  exact ⟨m', hm', hev'⟩

private theorem countP_erase_mem {α : Type} [DecidableEq α] (p : α → Bool) :
    ∀ (l : List α) {x : α}, x ∈ l → (l.erase x).countP p = l.countP p - (if p x then 1 else 0)
  | [], _, h => nomatch h
  | a :: l, x, hx => by
    simp only [List.erase_cons]
    by_cases hax : a = x
    · subst hax
      simp only [beq_self_eq_true, ↓reduceIte, List.countP_cons]
      cases p a <;> simp
    · have hbeq : (a == x) = false := beq_false_of_ne hax
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.countP_cons]
      have hxl : x ∈ l := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
      rw [countP_erase_mem p l hxl]
      have hpos : (if p x then 1 else 0) ≤ l.countP p := by
        cases hpx : p x
        · simp
        · simp only [↓reduceIte]
          exact Nat.succ_le_of_lt (List.countP_pos_iff.mpr ⟨x, hxl, hpx⟩)
      cases p a <;> omega

private def badTick (horizon : Int64) (salt₀ : Nat) (e : Envelope (Worker.sig Q A W R)) : Bool :=
  match e.msg with
  | .tick t salt => decide (t ≠ horizon ∨ salt ≠ salt₀)
  | _ => false

private theorem clean_bad_ticks {r : Run cfg env} {n₀ salt₀ m_t1 : Nat} {horizon : Int64}
    (hfair : r.Fair) (hsteady : Steady r n₀) (hm_t1 : n₀ ≤ m_t1)
    (hall : ∀ m t salt, m_t1 ≤ m → r.event m = some (.input (.tick t salt)) → t = horizon ∧ salt = salt₀) :
    ∃ m_clean, m_t1 + 1 ≤ m_clean ∧
      ∀ m, m_clean ≤ m → ∀ e ∈ (r.state m).net, ∀ t salt, e.msg = .tick t salt → t = horizon ∧ salt = salt₀ := by
  have hstep_le : ∀ m, m_t1 + 1 ≤ m →
      ((r.state (m + 1)).net.countP (badTick horizon salt₀)) ≤
        ((r.state m).net.countP (badTick horizon salt₀)) := by
    intro m hm
    have hm0 : n₀ ≤ m := by omega
    cases hev : r.event m with
    | none => rw [System.Run.step_none hev]; exact Nat.le_refl _
    | some ev =>
      have hst := System.Run.step_some hev
      cases ev with
      | input x =>
        rw [SysState.step_input.mp hst, List.countP_append, List.countP_singleton]
        have hbad : badTick horizon salt₀ ⟨none, (), x⟩ = false := by
          cases x with
          | tick t salt =>
            obtain ⟨rfl, rfl⟩ := hall m t salt (by omega) hev
            simp [badTick]
          | store _ | ran _ _ _ | submit _ => rfl
        simp [hbad]
      | deliver e =>
        obtain ⟨hmem, -, hnet, -⟩ := worker_deliver_state hev
        rw [hnet, countP_erase_mem _ _ hmem]
        exact Nat.sub_le _ _
      | duplicate e => exact absurd hev ((hsteady.1 m hm0).2.2.2 e)
      | drop e => exact absurd hev ((hsteady.1 m hm0).2.2.1 e)
      | timeout i _ =>
        cases i; obtain ⟨-, hmem, -⟩ := SysState.step_timeout.mp hst
        rw [worker_timers_nil m] at hmem; cases hmem
      | output _ => rw [(SysState.step_output.mp hst).2]; exact Nat.le_refl _
      | crash i => cases i; exact absurd hev (hsteady.1 m hm0).1
      | start i => cases i; rw [(worker_start_state hev).2.1]; exact Nat.le_refl _
      | restart => exact absurd hev (hsteady.1 m hm0).2.1
      | tick _ => rw [SysState.step_tick.mp hst]; exact Nat.le_refl _
  have hmono : ∀ m₁ m₂, m_t1 + 1 ≤ m₁ → m₁ ≤ m₂ →
      ((r.state m₂).net.countP (badTick horizon salt₀)) ≤
        ((r.state m₁).net.countP (badTick horizon salt₀)) := by
    intro m₁ m₂ hm₁ hle
    induction m₂, hle using le_induction with
    | base => exact Nat.le_refl _
    | succ m hle ih => exact Nat.le_trans (hstep_le m (by omega)) ih
  suffices hzero : ∀ k m, m_t1 + 1 ≤ m → ((r.state m).net.countP (badTick horizon salt₀)) ≤ k →
      ∃ m_clean, m ≤ m_clean ∧ ((r.state m_clean).net.countP (badTick horizon salt₀)) = 0 by
    obtain ⟨m_clean, hm_cl, hz⟩ := hzero _ (m_t1 + 1) (Nat.le_refl _) (Nat.le_refl _)
    refine ⟨m_clean, hm_cl, fun m hm e he t salt hmsg => ?_⟩
    have hzm : ((r.state m).net.countP (badTick horizon salt₀)) = 0 :=
      Nat.eq_zero_of_le_zero (hz ▸ hmono m_clean m hm_cl hm)
    have hbf : badTick horizon salt₀ e = false := by
      cases hb : badTick horizon salt₀ e
      · rfl
      · exfalso
        have hpos : 0 < ((r.state m).net.countP (badTick horizon salt₀)) :=
          List.countP_pos_iff.mpr ⟨e, he, hb⟩
        omega
    simp only [badTick, hmsg, decide_eq_false_iff_not, not_or, Classical.not_not] at hbf
    exact hbf
  intro k
  induction k with
  | zero => intro m _ hle; exact ⟨m, Nat.le_refl _, Nat.eq_zero_of_le_zero hle⟩
  | succ k ih =>
    intro m hm hle
    by_cases hz : ((r.state m).net.countP (badTick horizon salt₀)) = 0
    · exact ⟨m, Nat.le_refl _, hz⟩
    · have hpos : 0 < ((r.state m).net.countP (badTick horizon salt₀)) := Nat.pos_of_ne_zero hz
      obtain ⟨e, he, hbad⟩ := List.countP_pos_iff.mp hpos
      obtain ⟨m', hm', hdel⟩ := handled_steady hfair hsteady (by omega) he
      obtain ⟨hmem', -, hnet', -⟩ := worker_deliver_state hdel
      have hlt : ((r.state (m' + 1)).net.countP (badTick horizon salt₀)) ≤ k := by
        rw [hnet', countP_erase_mem _ _ hmem', hbad]; simp only [↓reduceIte]
        have hle' := hmono m m' hm hm'
        have hpos' : 0 < ((r.state m').net.countP (badTick horizon salt₀)) :=
          List.countP_pos_iff.mpr ⟨e, hmem', hbad⟩
        omega
      obtain ⟨m_clean, hmc, hzc⟩ := ih (m' + 1) (by omega) hlt
      exact ⟨m_clean, by omega, hzc⟩

private theorem salt_time_inv {r : Run cfg env} {n₀ salt₀ : Nat} {horizon : Int64}
    (hclock : Clock r n₀ horizon)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.event m = some (.input (.tick t salt)) → salt = salt₀) :
    ∀ m,
      let s := (r.state m).state ()
      (s.salt = none → s.listed = [] ∧ s.listing = none ∧ s.claims = [] ∧ s.finish = none ∧ s.running = []) ∧
      (∀ sv, s.salt = some sv →
        s.now_ms ≤ horizon ∧ (sv ≠ salt₀ → s.now_ms.toInt + cfg.jobs.lease_ms + cfg.claim_ms ≤ horizon.toInt)) := by
  intro m
  induction m with
  | zero =>
    rw [r.init]
    simp [SysState.init, SysState.startActor, SysState.settle, SysState.performAll,
      SysState.blank, Worker.system, Worker.actor]
  | succ m ih =>
    obtain ⟨hnone, hsome⟩ := ih
    have hnet_t := (state_time_inv hclock hsalt_post m).1
    cases hev : r.event m with
    | none => rw [System.Run.step_none hev]; exact ⟨hnone, hsome⟩
    | some ev =>
      have hst := System.Run.step_some hev
      cases ev with
      | input _ => rw [SysState.step_input.mp hst]; exact ⟨hnone, hsome⟩
      | output _ => rw [(SysState.step_output.mp hst).2]; exact ⟨hnone, hsome⟩
      | drop _ => rw [(SysState.step_drop.mp hst).2.2]; exact ⟨hnone, hsome⟩
      | tick _ => rw [SysState.step_tick.mp hst]; exact ⟨hnone, hsome⟩
      | timeout i _ =>
        cases i; obtain ⟨-, hmem, -⟩ := SysState.step_timeout.mp hst
        rw [worker_timers_nil m] at hmem; cases hmem
      | crash i => cases i; rw [(worker_crash_state hev).1]; exact ⟨hnone, hsome⟩
      | start i =>
        cases i; rw [(worker_start_state hev).1]
        exact ⟨fun _ => by simp, fun sv hsv => hsome sv hsv⟩
      | restart =>
        rw [(worker_restart_state hev).1]
        simp
      | deliver e =>
        obtain ⟨hmem, hstate, -, -⟩ := worker_deliver_state hev
        rw [hstate]
        cases hmsg : e.msg with
        | tick t salt =>
          have ht := hnet_t e hmem t salt hmsg
          refine ⟨fun h => (by rw [step_salt_eq] at h; cases h), fun sv hsv => ?_⟩
          rw [step_salt_eq] at hsv; cases hsv
          rw [step_now_eq]; exact ht
        | store rep =>
          refine ⟨fun h => ?_, fun sv hsv => ?_⟩
          · rw [step_salt_eq] at h
            obtain ⟨hli, hlg, hcl, hfn, hru⟩ := hnone h
            have hcl_eq : (Worker.claimed (Q := Q) cfg ((r.state m).state ()) rep).1 = (r.state m).state () := by
              unfold Worker.claimed; rw [hcl]; rfl
            have hen_eq : (Worker.enlisted (Q := Q) cfg ((r.state m).state ()) rep).1 = (r.state m).state () := by
              unfold Worker.enlisted; rw [hlg]; simp
            have hfl_eq : (Worker.flush (Q := Q) (A := A) (W := W) cfg ((r.state m).state ())).1 = (r.state m).state () := by
              unfold Worker.flush; simp [h]
            have hfr_eq : (Worker.flushReady (Q := Q) (A := A) (W := W) cfg ((r.state m).state ())).1 = (r.state m).state () := by
              unfold Worker.flushReady
              split
              · exact hfl_eq
              · rfl
            have hfn_eq : (Worker.finished (Q := Q) cfg ((r.state m).state ()) rep).1 = (r.state m).state () := by
              unfold Worker.finished; rw [hfn]; simp [hfr_eq]
            simp only [Worker.step, Worker.stored, hcl_eq, hen_eq, hfn_eq]
            exact ⟨hli, hlg, hcl, hfn, hru⟩
          · rw [step_salt_eq] at hsv; rw [step_now_eq]; exact hsome sv hsv
        | ran id lease reply =>
          refine ⟨fun h => ?_, fun sv hsv => ?_⟩
          · rw [step_salt_eq] at h
            obtain ⟨hli, hlg, hcl, hfn, hru⟩ := hnone h
            have hfl_id (s0 : Worker.State) (hs0 : s0.salt = none) :
                (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1 = s0 := by
              unfold Worker.flush; simp [hs0]
            have hfr_id (s0 : Worker.State) (hs0 : s0.salt = none) :
                (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1 = s0 := by
              unfold Worker.flushReady
              split
              · exact hfl_id s0 hs0
              · rfl
            simp only [Worker.step, Worker.ran]
            split
            · rw [hfr_id _ (by exact h)]; simp [hli, hlg, hcl, hfn, hru]
            · rw [hfr_id _ (by exact h)]; simp [hli, hlg, hcl, hfn, hru]
          · rw [step_salt_eq] at hsv; rw [step_now_eq]; exact hsome sv hsv
        | submit qx =>
          refine ⟨fun h => ?_, fun sv hsv => ?_⟩
          · rw [step_salt_eq] at h
            obtain ⟨hli, hlg, hcl, hfn, hru⟩ := hnone h
            simpa [Worker.step, Worker.call] using And.intro hli (And.intro hlg (And.intro hcl (And.intro hfn hru)))
          · rw [step_salt_eq] at hsv; rw [step_now_eq]; exact hsome sv hsv
      | duplicate e =>
        obtain ⟨hmem, hstate, -, -⟩ := worker_duplicate_state hev
        rw [hstate]
        cases hmsg : e.msg with
        | tick t salt =>
          have ht := hnet_t e hmem t salt hmsg
          refine ⟨fun h => (by rw [step_salt_eq] at h; cases h), fun sv hsv => ?_⟩
          rw [step_salt_eq] at hsv; cases hsv
          rw [step_now_eq]; exact ht
        | store rep =>
          refine ⟨fun h => ?_, fun sv hsv => ?_⟩
          · rw [step_salt_eq] at h
            obtain ⟨hli, hlg, hcl, hfn, hru⟩ := hnone h
            have hcl_eq : (Worker.claimed (Q := Q) cfg ((r.state m).state ()) rep).1 = (r.state m).state () := by
              unfold Worker.claimed; rw [hcl]; rfl
            have hen_eq : (Worker.enlisted (Q := Q) cfg ((r.state m).state ()) rep).1 = (r.state m).state () := by
              unfold Worker.enlisted; rw [hlg]; simp
            have hfl_eq : (Worker.flush (Q := Q) (A := A) (W := W) cfg ((r.state m).state ())).1 = (r.state m).state () := by
              unfold Worker.flush; simp [h]
            have hfr_eq : (Worker.flushReady (Q := Q) (A := A) (W := W) cfg ((r.state m).state ())).1 = (r.state m).state () := by
              unfold Worker.flushReady
              split
              · exact hfl_eq
              · rfl
            have hfn_eq : (Worker.finished (Q := Q) cfg ((r.state m).state ()) rep).1 = (r.state m).state () := by
              unfold Worker.finished; rw [hfn]; simp [hfr_eq]
            simp only [Worker.step, Worker.stored, hcl_eq, hen_eq, hfn_eq]
            exact ⟨hli, hlg, hcl, hfn, hru⟩
          · rw [step_salt_eq] at hsv; rw [step_now_eq]; exact hsome sv hsv
        | ran id lease reply =>
          refine ⟨fun h => ?_, fun sv hsv => ?_⟩
          · rw [step_salt_eq] at h
            obtain ⟨hli, hlg, hcl, hfn, hru⟩ := hnone h
            have hfl_id (s0 : Worker.State) (hs0 : s0.salt = none) :
                (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1 = s0 := by
              unfold Worker.flush; simp [hs0]
            have hfr_id (s0 : Worker.State) (hs0 : s0.salt = none) :
                (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1 = s0 := by
              unfold Worker.flushReady
              split
              · exact hfl_id s0 hs0
              · rfl
            simp only [Worker.step, Worker.ran]
            split
            · rw [hfr_id _ (by exact h)]; simp [hli, hlg, hcl, hfn, hru]
            · rw [hfr_id _ (by exact h)]; simp [hli, hlg, hcl, hfn, hru]
          · rw [step_salt_eq] at hsv; rw [step_now_eq]; exact hsome sv hsv
        | submit qx =>
          refine ⟨fun h => ?_, fun sv hsv => ?_⟩
          · rw [step_salt_eq] at h
            obtain ⟨hli, hlg, hcl, hfn, hru⟩ := hnone h
            simpa [Worker.step, Worker.call] using And.intro hli (And.intro hlg (And.intro hcl (And.intro hfn hru)))
          · rw [step_salt_eq] at hsv; rw [step_now_eq]; exact hsome sv hsv

private def PostCallOrigin (r : Run cfg env) (n₀ salt₀ m : Nat) (id : Nat) (since_ms : Int64) : Prop :=
  ∃ m_c e c k, n₀ ≤ m_c ∧ m_c < m ∧ r.event m_c = some (.deliver e) ∧
    ((r.state (m_c + 1)).state ()).salt = some salt₀ ∧
    Effect.emit (Worker.Out.store c) ∈ (Worker.step cfg ((r.state m_c).state ()) e.msg).2 ∧
    c.request.isRight ∧ c.id = id ∧ since_ms = ((r.state (m_c + 1)).state ()).now_ms ∧
    id = Worker.callNumber salt₀ k ∧ k < ((r.state m).state ()).nextCall

private theorem postCallOrigin_mono {r : Run cfg env} {n₀ salt₀ m : Nat} {id : Nat} {since_ms : Int64}
    (hsteady : Steady r n₀) (h : PostCallOrigin r n₀ salt₀ m id since_ms) :
    PostCallOrigin r n₀ salt₀ (m + 1) id since_ms := by
  obtain ⟨m_c, e, c, k, hm_c0, hm_clt, hev, hsalt, hc, hright, hcid, hnow, hcn, hklt⟩ := h
  have hle := nextCall_step_le hsteady (by omega : n₀ ≤ m)
  exact ⟨m_c, e, c, k, hm_c0, Nat.lt_succ_of_lt hm_clt, hev, hsalt, hc, hright, hcid, hnow, hcn,
    Nat.lt_of_lt_of_le hklt hle⟩

private def OldCallEntry (cfg : Worker.Config R) (horizon : Int64) (salt₀ : Nat) (id : Nat) (since_ms : Int64) : Prop :=
  since_ms.toInt + cfg.jobs.lease_ms + cfg.claim_ms ≤ horizon.toInt ∧
  ∀ k, k < 2 ^ 64 → id ≠ Worker.callNumber salt₀ k

private def RunOrigin (r : Run cfg env) (n₀ m : Nat) (a : Worker.Attempt) : Prop :=
  a.since_ms.toInt + cfg.jobs.lease_ms + cfg.claim_ms ≤ ((r.state m).state ()).now_ms.toInt ∨
  ∃ m_s e run w, n₀ ≤ m_s ∧ m_s < m ∧ r.event m_s = some (.deliver e) ∧
    Effect.emit (Worker.Out.run run a.lease cfg.attempt_ms w) ∈ (Worker.step cfg ((r.state m_s).state ()) e.msg).2 ∧
    run.job = a.id

private theorem origin_inv {r : Run cfg env} {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)}
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {n₀ salt₀ : Nat} {horizon : Int64} (hsteady : Steady r n₀) (hclock : Clock r n₀ horizon)
    (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.event m = some (.input (.tick t salt)) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.event m = some (.input (.tick t salt)) → salt ≠ salt₀) :
    ∀ m,
      let s := (r.state m).state ()
      (∀ cl ∈ s.claims, OldCallEntry cfg horizon salt₀ cl.1 cl.2 ∨ PostCallOrigin r n₀ salt₀ m cl.1 cl.2) ∧
      (∀ li, s.listing = some li → OldCallEntry cfg horizon salt₀ li.1 li.2 ∨ PostCallOrigin r n₀ salt₀ m li.1 li.2) ∧
      (∀ fn, s.finish = some fn →
        OldCallEntry cfg horizon salt₀ fn.1 fn.2 ∨ (s.sent ≠ [] ∧ PostCallOrigin r n₀ salt₀ m fn.1 fn.2)) ∧
      (∀ a ∈ s.running,
        a.since_ms.toInt + cfg.jobs.lease_ms + cfg.claim_ms ≤ horizon.toInt ∨
        ∃ m_s e run w, n₀ ≤ m_s ∧ m_s < m ∧ r.event m_s = some (.deliver e) ∧
          Effect.emit (Worker.Out.run run a.lease cfg.attempt_ms w) ∈ (Worker.step cfg ((r.state m_s).state ()) e.msg).2 ∧
          run.job = a.id) := by
  -- Helper: a fresh call entry made at step `m` (deliver or duplicate) with `s0` satisfies `OldCallEntry ∨ PostCallOrigin`
  have hmk_entry : ∀ (m : Nat) (e : Envelope (Worker.sig Q A W R)) (s0 : Worker.State) (c : Db.Call (Q ⊕ Req)),
      (r.event m = some (.deliver e) ∨ r.event m = some (.duplicate e)) →
      s0.salt = ((r.state (m + 1)).state ()).salt →
      s0.now_ms = ((r.state (m + 1)).state ()).now_ms →
      s0.nextCall < ((r.state (m + 1)).state ()).nextCall →
      s0.salt.isSome →
      Effect.emit (Worker.Out.store c) ∈ (Worker.step cfg ((r.state m).state ()) e.msg).2 →
      c.request.isRight → c.id = s0.callId →
      OldCallEntry cfg horizon salt₀ s0.callId s0.now_ms ∨ PostCallOrigin r n₀ salt₀ (m + 1) s0.callId s0.now_ms := by
    intro m e s0 c hev hsalt hnow hlt hsome hc hright hcid
    have hst_m1 := salt_time_inv hclock hsalt_post (m + 1)
    cases hs : s0.salt with
    | none => simp [hs] at hsome
    | some sv =>
      have hsalt1 : ((r.state (m + 1)).state ()).salt = some sv := by rw [← hsalt, hs]
      by_cases hsv : sv = salt₀
      · subst hsv
        have hm0 : n₀ ≤ m := by
          refine Classical.byContradiction fun hlt0 => ?_
          have hne := (pre_n0_no_salt0 hstore hsteady hsalt_pos hsalt_pre (m + 1) (by omega)).1
          exact hne hsalt1
        rcases hev with hev | hev
        · right
          refine ⟨m, e, c, s0.nextCall, hm0, Nat.lt_succ_self m, hev, hsalt1, hc, hright, hcid, hnow, ?_, hlt⟩
          simp [Worker.State.callId, hs]
        · exact absurd hev ((hsteady.1 m hm0).2.2.2 e)
      · left
        have htime := (hst_m1.2 sv hsalt1).2 hsv
        rw [← hnow] at htime
        refine ⟨htime, fun k hk => ?_⟩
        simp only [Worker.State.callId, hs, Option.getD_some]
        have hs0lt : s0.nextCall < 2 ^ 64 := Nat.lt_trans hlt (hsteady.2 (m + 1))
        exact callNumber_ne_of_salt_ne hsv hs0lt hk
  intro m
  induction m with
  | zero =>
    rw [r.init]
    simp [SysState.init, SysState.startActor, SysState.settle, SysState.performAll,
      SysState.blank, Worker.system, Worker.actor]
  | succ m ih =>
    obtain ⟨ih_cl, ih_li, ih_fn, ih_ru⟩ := ih
    have hstep_old_post : ∀ {id : Nat} {t : Int64},
        (OldCallEntry cfg horizon salt₀ id t ∨ PostCallOrigin r n₀ salt₀ m id t) →
        (OldCallEntry cfg horizon salt₀ id t ∨ PostCallOrigin r n₀ salt₀ (m + 1) id t) := by
      intro id t h
      rcases h with h | h
      · exact .inl h
      · exact .inr (postCallOrigin_mono hsteady h)
    have hstep_ru : ∀ {a : Worker.Attempt},
        (a.since_ms.toInt + cfg.jobs.lease_ms + cfg.claim_ms ≤ horizon.toInt ∨
          ∃ m_s e run w, n₀ ≤ m_s ∧ m_s < m ∧ r.event m_s = some (.deliver e) ∧
            Effect.emit (Worker.Out.run run a.lease cfg.attempt_ms w) ∈ (Worker.step cfg ((r.state m_s).state ()) e.msg).2 ∧
            run.job = a.id) →
        (a.since_ms.toInt + cfg.jobs.lease_ms + cfg.claim_ms ≤ horizon.toInt ∨
          ∃ m_s e run w, n₀ ≤ m_s ∧ m_s < m + 1 ∧ r.event m_s = some (.deliver e) ∧
            Effect.emit (Worker.Out.run run a.lease cfg.attempt_ms w) ∈ (Worker.step cfg ((r.state m_s).state ()) e.msg).2 ∧
            run.job = a.id) := by
      intro a h
      rcases h with h | ⟨m_s, e, run, w, h1, h2, h3, h4, h5⟩
      · exact .inl h
      · exact .inr ⟨m_s, e, run, w, h1, Nat.lt_succ_of_lt h2, h3, h4, h5⟩
    cases hev : r.event m with
    | none =>
      rw [System.Run.step_none hev]
      refine ⟨fun cl h => hstep_old_post (ih_cl cl h), fun li h => hstep_old_post (ih_li li h),
        fun fn h => ?_, fun a h => hstep_ru (ih_ru a h)⟩
      rcases ih_fn fn h with h | ⟨hsent, hp⟩
      · exact .inl h
      · exact .inr ⟨hsent, postCallOrigin_mono hsteady hp⟩
    | some ev =>
      have hst := System.Run.step_some hev
      have hsame : (r.state (m + 1)).state () = (r.state m).state () →
          (∀ cl ∈ ((r.state (m + 1)).state ()).claims, OldCallEntry cfg horizon salt₀ cl.1 cl.2 ∨ PostCallOrigin r n₀ salt₀ (m + 1) cl.1 cl.2) ∧
          (∀ li, ((r.state (m + 1)).state ()).listing = some li → OldCallEntry cfg horizon salt₀ li.1 li.2 ∨ PostCallOrigin r n₀ salt₀ (m + 1) li.1 li.2) ∧
          (∀ fn, ((r.state (m + 1)).state ()).finish = some fn →
            OldCallEntry cfg horizon salt₀ fn.1 fn.2 ∨ (((r.state (m + 1)).state ()).sent ≠ [] ∧ PostCallOrigin r n₀ salt₀ (m + 1) fn.1 fn.2)) ∧
          (∀ a ∈ ((r.state (m + 1)).state ()).running,
            a.since_ms.toInt + cfg.jobs.lease_ms + cfg.claim_ms ≤ horizon.toInt ∨
            ∃ m_s e run w, n₀ ≤ m_s ∧ m_s < m + 1 ∧ r.event m_s = some (.deliver e) ∧
              Effect.emit (Worker.Out.run run a.lease cfg.attempt_ms w) ∈ (Worker.step cfg ((r.state m_s).state ()) e.msg).2 ∧
              run.job = a.id) := by
        intro h; rw [h]
        refine ⟨fun cl hc => hstep_old_post (ih_cl cl hc), fun li hl => hstep_old_post (ih_li li hl),
          fun fn hf => ?_, fun a ha => hstep_ru (ih_ru a ha)⟩
        rcases ih_fn fn hf with hf | ⟨hsent, hp⟩
        · exact .inl hf
        · exact .inr ⟨hsent, postCallOrigin_mono hsteady hp⟩
      have hstep_both : ∀ (e : Envelope (Worker.sig Q A W R))
          (hevd : r.event m = some (.deliver e) ∨ r.event m = some (.duplicate e))
          (hstate : (r.state (m + 1)).state () = (Worker.step cfg ((r.state m).state ()) e.msg).1),
          (∀ cl ∈ ((r.state (m + 1)).state ()).claims, OldCallEntry cfg horizon salt₀ cl.1 cl.2 ∨ PostCallOrigin r n₀ salt₀ (m + 1) cl.1 cl.2) ∧
          (∀ li, ((r.state (m + 1)).state ()).listing = some li → OldCallEntry cfg horizon salt₀ li.1 li.2 ∨ PostCallOrigin r n₀ salt₀ (m + 1) li.1 li.2) ∧
          (∀ fn, ((r.state (m + 1)).state ()).finish = some fn →
            OldCallEntry cfg horizon salt₀ fn.1 fn.2 ∨ (((r.state (m + 1)).state ()).sent ≠ [] ∧ PostCallOrigin r n₀ salt₀ (m + 1) fn.1 fn.2)) ∧
          (∀ a ∈ ((r.state (m + 1)).state ()).running,
            a.since_ms.toInt + cfg.jobs.lease_ms + cfg.claim_ms ≤ horizon.toInt ∨
            ∃ m_s e' run w, n₀ ≤ m_s ∧ m_s < m + 1 ∧ r.event m_s = some (.deliver e') ∧
              Effect.emit (Worker.Out.run run a.lease cfg.attempt_ms w) ∈ (Worker.step cfg ((r.state m_s).state ()) e'.msg).2 ∧
              run.job = a.id) := by
        intro e hevd hstate
        let s := (r.state m).state ()
        have hflush_fields (s0 : Worker.State) :
            (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims ∧
            (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing ∧
            (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.running = s0.running ∧
            (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.now_ms = s0.now_ms ∧
            (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.salt = s0.salt ∧
            s0.nextCall ≤ (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.nextCall := by
          unfold Worker.flush; split
          · exact ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
          · simp [Worker.call]
        have hfr_fields (s0 : Worker.State) :
            (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims ∧
            (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing ∧
            (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.running = s0.running ∧
            (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.now_ms = s0.now_ms ∧
            (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.salt = s0.salt ∧
            s0.nextCall ≤ (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.nextCall := by
          unfold Worker.flushReady; split
          · exact hflush_fields s0
          · exact ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
        have hlist_fields (s0 : Worker.State) :
            (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims ∧
            (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.finish = s0.finish ∧
            (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.sent = s0.sent ∧
            (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.running = s0.running ∧
            (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.now_ms = s0.now_ms ∧
            (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.salt = s0.salt ∧
            s0.nextCall ≤ (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.nextCall := by
          unfold Worker.list; split
          · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
          · simp [Worker.call]
        have hflush_fn : ∀ (s0 : Worker.State)
            (hsub : ∀ eff ∈ (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).2,
              eff ∈ (Worker.step cfg s e.msg).2)
            (hsalt0 : s0.salt = ((r.state (m + 1)).state ()).salt)
            (hnow0 : s0.now_ms = ((r.state (m + 1)).state ()).now_ms)
            (hnc : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.nextCall ≤ ((r.state (m + 1)).state ()).nextCall)
            (hprev : ∀ fn, s0.finish = some fn →
              OldCallEntry cfg horizon salt₀ fn.1 fn.2 ∨ (s0.sent ≠ [] ∧ PostCallOrigin r n₀ salt₀ (m + 1) fn.1 fn.2))
            (fn : Nat × Int64),
            (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.finish = some fn →
            OldCallEntry cfg horizon salt₀ fn.1 fn.2 ∨
              ((Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.sent ≠ [] ∧ PostCallOrigin r n₀ salt₀ (m + 1) fn.1 fn.2) := by
          intro s0 hsub hsalt0 hnow0 hnc hprev fn hfn
          unfold Worker.flush at hfn hsub hnc ⊢
          split at hfn
          · next hcond =>
            simp only [hcond, ↓reduceIte]
            exact hprev fn hfn
          · next hcond =>
            simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hsub hnc ⊢
            simp only [Option.some.injEq] at hfn
            subst hfn
            simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hcond
            have hsome : s0.salt.isSome := by cases hs : s0.salt <;> simp [hs] at hcond ⊢
            have hans_ne : s0.answers ≠ [] := by
              cases ha : s0.answers with
              | nil => simp [ha] at hcond
              | cons _ _ => exact List.cons_ne_nil _ _
            have hsent_ne : s0.answers.take cfg.finish_max.val ≠ [] := by
              cases ha : s0.answers with
              | nil => exact absurd ha hans_ne
              | cons a as =>
                cases hfm : cfg.finish_max.val with
                | zero => exact absurd hfm (Nat.ne_of_gt cfg.finish_max.2)
                | succ k => simp
            have hlt : s0.nextCall < ((r.state (m + 1)).state ()).nextCall := by
              simp only [Worker.call] at hnc; omega
            have hmem_eff : Effect.emit (Worker.Out.store ⟨s0.callId, .inr (.finish s0.now_ms (s0.answers.take cfg.finish_max.val))⟩) ∈
                (Worker.step cfg s e.msg).2 := hsub _ (by simp [Worker.call])
            rcases hmk_entry m e s0 _ hevd hsalt0 hnow0 hlt hsome hmem_eff rfl rfl with hold | hpost
            · exact .inl hold
            · exact .inr ⟨hsent_ne, hpost⟩
        have hfr_fn : ∀ (s0 : Worker.State)
            (hsub : ∀ eff ∈ (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).2,
              eff ∈ (Worker.step cfg s e.msg).2)
            (hsalt0 : s0.salt = ((r.state (m + 1)).state ()).salt)
            (hnow0 : s0.now_ms = ((r.state (m + 1)).state ()).now_ms)
            (hnc : (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.nextCall ≤ ((r.state (m + 1)).state ()).nextCall)
            (hprev : ∀ fn, s0.finish = some fn →
              OldCallEntry cfg horizon salt₀ fn.1 fn.2 ∨ (s0.sent ≠ [] ∧ PostCallOrigin r n₀ salt₀ (m + 1) fn.1 fn.2))
            (fn : Nat × Int64),
            (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.finish = some fn →
            OldCallEntry cfg horizon salt₀ fn.1 fn.2 ∨
              ((Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.sent ≠ [] ∧ PostCallOrigin r n₀ salt₀ (m + 1) fn.1 fn.2) := by
          intro s0 hsub hsalt0 hnow0 hnc hprev fn hfn
          unfold Worker.flushReady at hfn hsub hnc ⊢
          split at hfn
          · next hr =>
            simp only [hr, ↓reduceIte] at hsub hnc ⊢
            exact hflush_fn s0 hsub hsalt0 hnow0 hnc hprev fn hfn
          · next hr =>
            simp only [hr, Bool.false_eq_true, ↓reduceIte]
            exact hprev fn hfn
        have hcn_claims : ∀ (s0 : Worker.State)
            (hsub : ∀ eff ∈ (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).2,
              eff ∈ (Worker.step cfg s e.msg).2)
            (hsalt0 : s0.salt = ((r.state (m + 1)).state ()).salt)
            (hnow0 : s0.now_ms = ((r.state (m + 1)).state ()).now_ms)
            (hnc : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.nextCall ≤ ((r.state (m + 1)).state ()).nextCall)
            (hsome : s0.listed ≠ [] → s0.salt.isSome)
            (hprev : ∀ cl ∈ s0.claims, OldCallEntry cfg horizon salt₀ cl.1 cl.2 ∨ PostCallOrigin r n₀ salt₀ (m + 1) cl.1 cl.2)
            (cl : Nat × Int64),
            cl ∈ (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.claims →
            OldCallEntry cfg horizon salt₀ cl.1 cl.2 ∨ PostCallOrigin r n₀ salt₀ (m + 1) cl.1 cl.2 := by
          intro s0 hsub hsalt0 hnow0 hnc hsome hprev cl hcl
          unfold Worker.claimNext at hcl hsub hnc
          split at hcl
          · next id rest hli =>
            split at hcl
            · exact hprev cl hcl
            · next hfree =>
              rw [hli] at hsub hnc
              simp only [hfree, ↓reduceIte] at hsub hnc
              simp only [List.mem_append, List.mem_singleton] at hcl
              rcases hcl with hcl | rfl
              · exact hprev cl hcl
              · have hlt : s0.nextCall < ((r.state (m + 1)).state ()).nextCall := by
                  simp only [Worker.call] at hnc; omega
                have hmem_eff : Effect.emit (Worker.Out.store ⟨s0.callId, .inr (.claim id s0.now_ms)⟩) ∈
                    (Worker.step cfg s e.msg).2 := hsub _ (by simp [Worker.call])
                exact hmk_entry m e s0 _ hevd hsalt0 hnow0 hlt (hsome (by rw [hli]; exact List.cons_ne_nil _ _))
                  hmem_eff rfl rfl
          · exact hprev cl hcl
        cases hmsg : e.msg with
        | tick now_ms salt =>
          let s1 : Worker.State := { Worker.expire cfg s now_ms with now_ms := now_ms, salt := some salt }
          let s2 : Worker.State := if Worker.waiting cfg s1.finish now_ms then s1 else Worker.unsent s1
          have hfl_f := hflush_fields s2
          have hli_f := hlist_fields (Worker.flush (Q := Q) (A := A) (W := W) cfg s2).1
          have hs2_salt : s2.salt = some salt := by dsimp only [s2]; split <;> rfl
          have hs2_now : s2.now_ms = now_ms := by dsimp only [s2]; split <;> rfl
          have hstate_tick : (r.state (m + 1)).state () =
              (Worker.list (Q := Q) (A := A) (W := W) cfg (Worker.flush (Q := Q) (A := A) (W := W) cfg s2).1).1 := by
            rw [hstate, hmsg]; rfl
          have hs_salt1 : ((r.state (m + 1)).state ()).salt = some salt := by
            rw [hstate_tick, hli_f.2.2.2.2.2.1, hfl_f.2.2.2.2.1, hs2_salt]
          have hs_now1 : ((r.state (m + 1)).state ()).now_ms = now_ms := by
            rw [hstate_tick, hli_f.2.2.2.2.1, hfl_f.2.2.2.1, hs2_now]
          have hnc_fl : (Worker.flush (Q := Q) (A := A) (W := W) cfg s2).1.nextCall ≤ ((r.state (m + 1)).state ()).nextCall := by
            rw [hstate_tick]; exact hli_f.2.2.2.2.2.2
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro cl hcl
            rw [hstate_tick, hli_f.1, hfl_f.1] at hcl
            have hcl1 : cl ∈ s.claims := by
              have : s2.claims = (Worker.expire cfg s now_ms).claims := by dsimp only [s2]; split <;> rfl
              rw [this] at hcl; exact (List.mem_filter.mp hcl).1
            exact hstep_old_post (ih_cl cl hcl1)
          · intro li hli
            rw [hstate_tick] at hli
            have hsub_li : ∀ eff ∈ (Worker.list (Q := Q) (A := A) (W := W) cfg (Worker.flush (Q := Q) (A := A) (W := W) cfg s2).1).2,
                eff ∈ (Worker.step cfg s e.msg).2 := by
              intro eff heff; rw [hmsg]; simp only [Worker.step, Worker.tick, List.mem_append]
              exact .inr heff
            unfold Worker.list at hli hsub_li
            split at hli
            · rw [hfl_f.2.1] at hli
              have : s2.listing = s.listing := by dsimp only [s2]; split <;> rfl
              rw [this] at hli
              exact hstep_old_post (ih_li li hli)
            · next hcond =>
              simp only [hcond] at hsub_li
              simp only [Option.some.injEq] at hli
              subst hli
              let sfl := (Worker.flush (Q := Q) (A := A) (W := W) cfg s2).1
              have hsfl_salt : sfl.salt = ((r.state (m + 1)).state ()).salt := by
                rw [hs_salt1, hfl_f.2.2.2.2.1, hs2_salt]
              have hsfl_now : sfl.now_ms = ((r.state (m + 1)).state ()).now_ms := by
                rw [hs_now1, hfl_f.2.2.2.1, hs2_now]
              have hlt : sfl.nextCall < ((r.state (m + 1)).state ()).nextCall := by
                dsimp only [sfl]; rw [hstate_tick]; unfold Worker.list
                split
                · next hc => exact absurd hc hcond
                · simp [Worker.call]
              have hsome : sfl.salt.isSome := by rw [hfl_f.2.2.2.2.1, hs2_salt]; rfl
              have hmem_eff : Effect.emit (Worker.Out.store ⟨sfl.callId, .inr (.due sfl.now_ms (cfg.spread.val * Worker.free cfg sfl))⟩) ∈
                  (Worker.step cfg s e.msg).2 := hsub_li _ (by simp [Worker.call, sfl])
              exact hmk_entry m e sfl _ hevd hsfl_salt hsfl_now hlt hsome hmem_eff rfl rfl
          · intro fn hfn
            rw [hstate_tick, hli_f.2.1] at hfn
            rw [hstate_tick, hli_f.2.2.1]
            refine hflush_fn s2 (fun eff heff => by rw [hmsg]; simp only [Worker.step, Worker.tick, List.mem_append]; exact .inl heff)
              (by rw [hs_salt1, hs2_salt]) (by rw [hs_now1, hs2_now]) hnc_fl ?_ fn hfn
            intro fn0 hfn0
            dsimp only [s2] at hfn0 ⊢
            split at hfn0
            · next hw =>
              simp only [hw, ↓reduceIte]
              rcases ih_fn fn0 hfn0 with h | ⟨hsent, hp⟩
              · exact .inl h
              · exact .inr ⟨hsent, postCallOrigin_mono hsteady hp⟩
            · cases hfn0
          · intro a ha
            rw [hstate_tick, hli_f.2.2.2.1, hfl_f.2.2.1] at ha
            have ha1 : a ∈ s.running := by
              have : s2.running = (Worker.expire cfg s now_ms).running := by dsimp only [s2]; split <;> rfl
              rw [this] at ha; exact (List.mem_filter.mp ha).1
            exact hstep_ru (ih_ru a ha1)
        | store rep =>
          have hs_now1 : ((r.state (m + 1)).state ()).now_ms = s.now_ms := by
            rw [hstate, hmsg, step_now_eq]
          have hs_salt1 : ((r.state (m + 1)).state ()).salt = s.salt := by
            rw [hstate, hmsg, step_salt_eq]
          let s_cl := (Worker.claimed (Q := Q) cfg s rep).1
          let s_en := (Worker.enlisted (Q := Q) cfg s_cl rep).1
          have hstate_st : (r.state (m + 1)).state () = (Worker.finished (Q := Q) cfg s_en rep).1 := by
            rw [hstate, hmsg]; rfl
          have hcn_f (s0 : Worker.State) :
              (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing ∧
              (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.finish = s0.finish ∧
              (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.sent = s0.sent ∧
              (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.running = s0.running ∧
              (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.now_ms = s0.now_ms ∧
              (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.salt = s0.salt ∧
              s0.nextCall ≤ (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.nextCall := by
            unfold Worker.claimNext; split
            · split <;> simp [Worker.call]
            · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
          have hst_f (s0 : Worker.State) (t0 : Int64) :
              (Worker.started (Q := Q) (A := A) (W := W) cfg s0 t0 rep.result).1.claims = s0.claims ∧
              (Worker.started (Q := Q) (A := A) (W := W) cfg s0 t0 rep.result).1.listing = s0.listing ∧
              (Worker.started (Q := Q) (A := A) (W := W) cfg s0 t0 rep.result).1.finish = s0.finish ∧
              (Worker.started (Q := Q) (A := A) (W := W) cfg s0 t0 rep.result).1.sent = s0.sent ∧
              (Worker.started (Q := Q) (A := A) (W := W) cfg s0 t0 rep.result).1.now_ms = s0.now_ms ∧
              (Worker.started (Q := Q) (A := A) (W := W) cfg s0 t0 rep.result).1.salt = s0.salt ∧
              (Worker.started (Q := Q) (A := A) (W := W) cfg s0 t0 rep.result).1.nextCall = s0.nextCall := by
            unfold Worker.started; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          have hfn_f (s0 : Worker.State) :
              (Worker.finished (Q := Q) cfg s0 rep).1.claims = s0.claims ∧
              (Worker.finished (Q := Q) cfg s0 rep).1.listing = s0.listing ∧
              (Worker.finished (Q := Q) cfg s0 rep).1.running = s0.running ∧
              s0.nextCall ≤ (Worker.finished (Q := Q) cfg s0 rep).1.nextCall := by
            unfold Worker.finished; split
            · split
              · exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩
              · have hf := hfr_fields { s0 with finish := none, sent := [] }
                exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.2.2⟩
            · have hf := hfr_fields s0
              exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.2.2⟩
          have hcl_f :
              s_cl.listing = s.listing ∧ s_cl.finish = s.finish ∧ s_cl.sent = s.sent ∧
              s_cl.now_ms = s.now_ms ∧ s_cl.salt = s.salt ∧ s.nextCall ≤ s_cl.nextCall := by
            dsimp only [s_cl]; unfold Worker.claimed; split
            · next cl0 _ =>
              let s_st := (Worker.started (Q := Q) (A := A) (W := W) cfg { s with claims := s.claims.erase cl0 } cl0.2 rep.result).1
              have hsf := hst_f { s with claims := s.claims.erase cl0 } cl0.2
              have hcf := hcn_f s_st
              exact ⟨hcf.1.trans hsf.2.1, hcf.2.1.trans hsf.2.2.1, hcf.2.2.1.trans hsf.2.2.2.1,
                hcf.2.2.2.2.1.trans hsf.2.2.2.2.1, hcf.2.2.2.2.2.1.trans hsf.2.2.2.2.2.1,
                Nat.le_trans (Nat.le_of_eq hsf.2.2.2.2.2.2.symm) hcf.2.2.2.2.2.2⟩
            · exact ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
          have hen_f :
              s_en.finish = s_cl.finish ∧ s_en.sent = s_cl.sent ∧ s_en.running = s_cl.running ∧
              s_en.now_ms = s_cl.now_ms ∧ s_en.salt = s_cl.salt ∧ s_cl.nextCall ≤ s_en.nextCall := by
            dsimp only [s_en]; unfold Worker.enlisted; split
            · let s_mid : Worker.State := match rep.result with
                | .committed (.inr (.due ids)) =>
                  { s_cl with listing := none, listed := Worker.chosen cfg s_cl ids, turn := s_cl.turn + 1 }
                | _ => { s_cl with listing := none }
              have hmid : s_mid.finish = s_cl.finish ∧ s_mid.sent = s_cl.sent ∧ s_mid.running = s_cl.running ∧
                  s_mid.now_ms = s_cl.now_ms ∧ s_mid.salt = s_cl.salt ∧ s_mid.nextCall = s_cl.nextCall := by
                dsimp only [s_mid]; cases rep.result with
                | committed a => cases a with | inl _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | inr a => cases a <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                | failed _ | unknown => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
              have hcf := hcn_f s_mid
              exact ⟨hcf.2.1.trans hmid.1, hcf.2.2.1.trans hmid.2.1, hcf.2.2.2.1.trans hmid.2.2.1,
                hcf.2.2.2.2.1.trans hmid.2.2.2.1, hcf.2.2.2.2.2.1.trans hmid.2.2.2.2.1,
                Nat.le_trans (Nat.le_of_eq hmid.2.2.2.2.2.symm) hcf.2.2.2.2.2.2⟩
            · exact ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
          have hcl_ok : ∀ cl ∈ s_cl.claims,
              OldCallEntry cfg horizon salt₀ cl.1 cl.2 ∨ PostCallOrigin r n₀ salt₀ (m + 1) cl.1 cl.2 := by
            intro cl hcl
            dsimp only [s_cl] at hcl
            unfold Worker.claimed at hcl
            split at hcl
            · next cl0 hfind =>
              have hsome_s : s.salt.isSome := by
                cases hs : s.salt with
                | none =>
                  have hne := (salt_time_inv hclock hsalt_post m).1 hs
                  rw [hne.2.2.1] at hfind; cases hfind
                | some _ => rfl
              let s_st := (Worker.started (Q := Q) (A := A) (W := W) cfg { s with claims := s.claims.erase cl0 } cl0.2 rep.result).1
              have hsub_cn : ∀ eff ∈ (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s_st).2,
                  eff ∈ (Worker.step cfg s e.msg).2 := by
                intro eff heff; rw [hmsg]
                simp only [Worker.step, Worker.stored, List.mem_append]
                left; left; unfold Worker.claimed; rw [hfind]
                exact List.mem_append_right _ heff
              have hnc_cn : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s_st).1.nextCall ≤
                  ((r.state (m + 1)).state ()).nextCall := by
                have h1 : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s_st).1 = s_cl := by
                  dsimp only [s_cl]; unfold Worker.claimed; rw [hfind]
                rw [h1, hstate_st]; exact Nat.le_trans hen_f.2.2.2.2.2 (hfn_f _).2.2.2
              refine hcn_claims s_st hsub_cn (by rw [hs_salt1, (hst_f _ _).2.2.2.2.2.1])
                (by rw [hs_now1, (hst_f _ _).2.2.2.2.1]) hnc_cn
                (fun _ => by rw [(hst_f _ _).2.2.2.2.2.1]; exact hsome_s) ?_ cl hcl
              intro cl1 hcl1
              rw [(hst_f _ _).1] at hcl1
              exact hstep_old_post (ih_cl cl1 (List.mem_of_mem_erase hcl1))
            · exact hstep_old_post (ih_cl cl hcl)
          refine ⟨?_, ?_, ?_, ?_⟩
          · -- claims
            intro cl hcl
            rw [hstate_st, (hfn_f _).1] at hcl
            dsimp only [s_en] at hcl
            unfold Worker.enlisted at hcl
            split at hcl
            · next hli =>
              have hsome_s : s.salt.isSome := by
                cases hs : s.salt with
                | none =>
                  have hne := (salt_time_inv hclock hsalt_post m).1 hs
                  rw [hcl_f.1, hne.2.1] at hli; cases hli
                | some _ => rfl
              let s_mid : Worker.State := match rep.result with
                | .committed (.inr (.due ids)) =>
                  { s_cl with listing := none, listed := Worker.chosen cfg s_cl ids, turn := s_cl.turn + 1 }
                | _ => { s_cl with listing := none }
              have hmid_f : s_mid.salt = s_cl.salt ∧ s_mid.now_ms = s_cl.now_ms ∧ s_mid.claims = s_cl.claims := by
                dsimp only [s_mid]; cases rep.result with
                | committed a => cases a with | inl _ => exact ⟨rfl, rfl, rfl⟩ | inr a => cases a <;> exact ⟨rfl, rfl, rfl⟩
                | failed _ | unknown => exact ⟨rfl, rfl, rfl⟩
              have hsub_cn : ∀ eff ∈ (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s_mid).2,
                  eff ∈ (Worker.step cfg s e.msg).2 := by
                intro eff heff; rw [hmsg]
                simp only [Worker.step, Worker.stored, List.mem_append]
                left; right; unfold Worker.enlisted; dsimp only [s_cl] at hli; simp only [hli, ↓reduceIte]; exact heff
              have hnc_cn : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s_mid).1.nextCall ≤
                  ((r.state (m + 1)).state ()).nextCall := by
                have h1 : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s_mid).1 = s_en := by
                  dsimp only [s_en]; unfold Worker.enlisted
                  split
                  · rfl
                  · next hn => exact absurd hli hn
                rw [h1, hstate_st]; exact (hfn_f _).2.2.2
              refine hcn_claims s_mid hsub_cn (by rw [hs_salt1, hmid_f.1, hcl_f.2.2.2.2.1])
                (by rw [hs_now1, hmid_f.2.1, hcl_f.2.2.2.1]) hnc_cn
                (fun _ => by rw [hmid_f.1, hcl_f.2.2.2.2.1]; exact hsome_s)
                (fun cl1 hcl1 => hcl_ok cl1 (hmid_f.2.2 ▸ hcl1)) cl hcl
            · exact hcl_ok cl hcl
          · -- listing
            intro li hli
            rw [hstate_st, (hfn_f _).2.1] at hli
            dsimp only [s_en] at hli
            unfold Worker.enlisted at hli
            split at hli
            · rw [(hcn_f _).1] at hli
              cases hres : rep.result with
              | committed a =>
                cases a with
                | inl _ => simp [hres] at hli
                | inr a => cases a <;> simp [hres] at hli
              | failed _ | unknown => simp [hres] at hli
            · rw [hcl_f.1] at hli; exact hstep_old_post (ih_li li hli)
          · -- finish
            intro fn hfn
            rw [hstate_st] at hfn ⊢
            unfold Worker.finished at hfn ⊢
            split at hfn
            · next hm_fn =>
              simp only [hm_fn, ↓reduceIte]
              split at hfn
              · cases hfn
              · next hag =>
                simp only [hag, Bool.false_eq_true, ↓reduceIte]
                have hsub_fr : ∀ eff ∈ (Worker.flushReady (Q := Q) (A := A) (W := W) cfg { s_en with finish := none, sent := [] }).2,
                    eff ∈ (Worker.step cfg s e.msg).2 := by
                  intro eff heff; rw [hmsg]
                  simp only [Worker.step, Worker.stored, List.mem_append]
                  right; unfold Worker.finished; dsimp only [s_en, s_cl] at hm_fn
                  simp only [hm_fn, ↓reduceIte, hag, Bool.false_eq_true]
                  exact heff
                have hnc_fr : (Worker.flushReady (Q := Q) (A := A) (W := W) cfg { s_en with finish := none, sent := [] }).1.nextCall ≤
                    ((r.state (m + 1)).state ()).nextCall := by
                  rw [hstate_st]; unfold Worker.finished; simp [hm_fn, hag]
                exact hfr_fn _ hsub_fr (by rw [hs_salt1, hen_f.2.2.2.2.1, hcl_f.2.2.2.2.1])
                  (by rw [hs_now1, hen_f.2.2.2.1, hcl_f.2.2.2.1]) hnc_fr (fun _ h => by cases h) fn hfn
            · next hm_fn =>
              simp only [hm_fn, ↓reduceIte]
              have hsub_fr : ∀ eff ∈ (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s_en).2,
                  eff ∈ (Worker.step cfg s e.msg).2 := by
                intro eff heff; rw [hmsg]
                simp only [Worker.step, Worker.stored, List.mem_append]
                right; unfold Worker.finished; dsimp only [s_en, s_cl] at hm_fn
                simp only [hm_fn, ↓reduceIte]
                exact heff
              have hnc_fr : (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s_en).1.nextCall ≤
                  ((r.state (m + 1)).state ()).nextCall := by
                rw [hstate_st]; unfold Worker.finished; simp [hm_fn]
              refine hfr_fn _ hsub_fr (by rw [hs_salt1, hen_f.2.2.2.2.1, hcl_f.2.2.2.2.1])
                (by rw [hs_now1, hen_f.2.2.2.1, hcl_f.2.2.2.1]) hnc_fr ?_ fn hfn
              intro fn0 hfn0
              rw [hen_f.1, hcl_f.2.1] at hfn0
              rw [hen_f.2.1, hcl_f.2.2.1]
              rcases ih_fn fn0 hfn0 with h | ⟨hsent, hp⟩
              · exact .inl h
              · exact .inr ⟨hsent, postCallOrigin_mono hsteady hp⟩
          · -- running
            intro a ha
            rw [hstate_st, (hfn_f _).2.2.1, hen_f.2.2.1] at ha
            dsimp only [s_cl] at ha
            unfold Worker.claimed at ha
            split at ha
            · next cl0 hfind =>
              rw [(hcn_f _).2.2.2.1] at ha
              unfold Worker.started at ha
              split at ha
              · next j hres =>
                simp only [List.mem_append, List.mem_singleton] at ha
                rcases ha with ha | rfl
                · exact hstep_ru (ih_ru a ha)
                · by_cases hm0 : n₀ ≤ m
                  · rcases hevd with hevd | hevd
                    · right
                      refine ⟨m, e, j.run, j.work, hm0, Nat.lt_succ_self m, hevd, ?_, rfl⟩
                      rw [hmsg]; simp only [Worker.step, Worker.stored, List.mem_append]
                      left; left; unfold Worker.claimed; rw [hfind]
                      apply List.mem_append_left
                      unfold Worker.started; rw [hres]; simp [Worker.attempt]
                    · exact absurd hevd ((hsteady.1 m hm0).2.2.2 e)
                  · left
                    have hcl0_mem := List.mem_of_find?_eq_some hfind
                    rcases ih_cl cl0 hcl0_mem with hold | ⟨m_c, _, _, _, hm_c0, hm_clt, _⟩
                    · exact hold.1
                    · omega
              · exact hstep_ru (ih_ru a ha)
            · exact hstep_ru (ih_ru a ha)
        | ran id lease reply =>
          have hs_now1 : ((r.state (m + 1)).state ()).now_ms = s.now_ms := by
            rw [hstate, hmsg, step_now_eq]
          have hs_salt1 : ((r.state (m + 1)).state ()).salt = s.salt := by
            rw [hstate, hmsg, step_salt_eq]
          let mkVerdict : Rpc.Reply R → Verdict
            | .answer r => cfg.classify r
            | .unknown => .retry "no answer by the deadline"
          let verdict : Verdict := mkVerdict reply
          let s_r : Worker.State := { s with running := s.running.filter fun a => !(a.id = id ∧ a.lease = lease) }
          let s_arg : Worker.State :=
            if Worker.free cfg s_r = 0 then s_r
            else { s_r with answers := s_r.answers ++ [⟨id, lease, verdict⟩] }
          have hstate_ran : (r.state (m + 1)).state () = (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s_arg).1 := by
            rw [hstate, hmsg]; simp only [Worker.step, Worker.ran]
            dsimp only [s_arg, s_r, verdict, mkVerdict, s]
            split
            · rfl
            · cases reply <;> rfl
          have harg_f : s_arg.claims = s.claims ∧ s_arg.listing = s.listing ∧ s_arg.finish = s.finish ∧
              s_arg.sent = s.sent ∧ s_arg.running = s_r.running ∧ s_arg.now_ms = s.now_ms ∧ s_arg.salt = s.salt := by
            dsimp only [s_arg]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro cl hcl
            rw [hstate_ran, (hfr_fields _).1, harg_f.1] at hcl
            exact hstep_old_post (ih_cl cl hcl)
          · intro li hli
            rw [hstate_ran, (hfr_fields _).2.1, harg_f.2.1] at hli
            exact hstep_old_post (ih_li li hli)
          · intro fn hfn
            rw [hstate_ran] at hfn ⊢
            have hsub_fr : ∀ eff ∈ (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s_arg).2,
                eff ∈ (Worker.step cfg s e.msg).2 := by
              intro eff heff; rw [hmsg]; simp only [Worker.step, Worker.ran]
              dsimp only [s_arg, s_r, verdict, mkVerdict] at heff
              split at heff
              · next hf => simp only [hf, ↓reduceIte]; exact heff
              · next hf => simp only [hf, ↓reduceIte]; cases reply <;> exact heff
            refine hfr_fn s_arg hsub_fr (by rw [hs_salt1, harg_f.2.2.2.2.2.2])
              (by rw [hs_now1, harg_f.2.2.2.2.2.1]) (by rw [hstate_ran]; exact Nat.le_refl _) ?_ fn hfn
            intro fn0 hfn0
            rw [harg_f.2.2.1] at hfn0; rw [harg_f.2.2.2.1]
            rcases ih_fn fn0 hfn0 with h | ⟨hsent, hp⟩
            · exact .inl h
            · exact .inr ⟨hsent, postCallOrigin_mono hsteady hp⟩
          · intro a ha
            rw [hstate_ran, (hfr_fields _).2.2.1, harg_f.2.2.2.2.1] at ha
            exact hstep_ru (ih_ru a (List.mem_filter.mp ha).1)
        | submit qx =>
          have hst_sub : (r.state (m + 1)).state () = { s with nextCall := s.nextCall + 1 } := by
            rw [hstate, hmsg]; rfl
          rw [hst_sub]
          refine ⟨fun cl h => hstep_old_post (ih_cl cl h), fun li h => hstep_old_post (ih_li li h),
            fun fn h => ?_, fun a h => hstep_ru (ih_ru a h)⟩
          rcases ih_fn fn h with h | ⟨hsent, hp⟩
          · exact .inl h
          · exact .inr ⟨hsent, postCallOrigin_mono hsteady hp⟩
      cases ev with
      | input _ => exact hsame (by rw [SysState.step_input.mp hst])
      | output _ => exact hsame (by rw [(SysState.step_output.mp hst).2])
      | drop _ => exact hsame (by rw [(SysState.step_drop.mp hst).2.2])
      | tick _ => exact hsame (by rw [SysState.step_tick.mp hst])
      | timeout i _ =>
        cases i; obtain ⟨-, hmem, -⟩ := SysState.step_timeout.mp hst
        rw [worker_timers_nil m] at hmem; cases hmem
      | crash i => cases i; exact hsame (worker_crash_state hev).1
      | start i =>
        cases i; rw [(worker_start_state hev).1]; simp
      | restart =>
        rw [(worker_restart_state hev).1]; simp
      | deliver e => exact hstep_both e (.inl hev) (worker_deliver_state hev).2.1
      | duplicate e => exact hstep_both e (.inr hev) (worker_duplicate_state hev).2.1

private theorem claims_count_post_n0 {r : Run cfg env} {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)}
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {n₀ salt₀ : Nat} {horizon : Int64} (hsteady : Steady r n₀) (hclock : Clock r n₀ horizon)
    (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.event m = some (.input (.tick t salt)) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.event m = some (.input (.tick t salt)) → salt ≠ salt₀) :
    ∀ m, n₀ ≤ m → ∀ k, k < 2 ^ 64 →
      (((r.state m).state ()).claims.countP (·.1 == Worker.callNumber salt₀ k)) ≤ 1 ∧
      (((r.state m).state ()).nextCall ≤ k →
        (((r.state m).state ()).claims.countP (·.1 == Worker.callNumber salt₀ k)) = 0) := by
  have hcn_step (s0 : Worker.State) (hlt64 : s0.nextCall < 2 ^ 64)
      (hih : ∀ k, k < 2 ^ 64 →
        (s0.claims.countP (·.1 == Worker.callNumber salt₀ k)) ≤ 1 ∧
        (s0.nextCall ≤ k → (s0.claims.countP (·.1 == Worker.callNumber salt₀ k)) = 0)) :
      ∀ k, k < 2 ^ 64 →
        ((Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.claims.countP (·.1 == Worker.callNumber salt₀ k)) ≤ 1 ∧
        ((Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.nextCall ≤ k →
          ((Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.claims.countP (·.1 == Worker.callNumber salt₀ k)) = 0) := by
    intro k hk
    unfold Worker.claimNext; split
    · split
      · exact hih k hk
      · simp only [Worker.call, List.countP_append, List.countP_singleton]
        have hne_call : ∀ hle : s0.nextCall + 1 ≤ k, (s0.callId == Worker.callNumber salt₀ k) = false := by
          intro hle
          refine beq_false_of_ne ?_
          unfold Worker.State.callId
          by_cases hs : s0.salt.getD 0 = salt₀
          · rw [hs]; exact callNumber_ne_of_lt (by omega) hk
          · exact callNumber_ne_of_salt_ne hs hlt64 hk
        constructor
        · by_cases heq : s0.callId = Worker.callNumber salt₀ k
          · have hkeq : s0.nextCall = k := by
              unfold Worker.State.callId at heq
              by_cases hs : s0.salt.getD 0 = salt₀
              · rw [hs] at heq
                refine Classical.byContradiction fun hne => ?_
                rcases Nat.lt_or_gt_of_ne hne with h | h
                · exact callNumber_ne_of_lt h hk heq
                · exact callNumber_ne_of_lt h hlt64 heq.symm
              · exact absurd heq (callNumber_ne_of_salt_ne hs hlt64 hk)
            rw [(hih k hk).2 (Nat.le_of_eq hkeq), heq]; simp
          · have hbf : (s0.callId == Worker.callNumber salt₀ k) = false := beq_false_of_ne heq
            simp [hbf, (hih k hk).1]
        · intro hle
          rw [(hih k hk).2 (by omega), hne_call hle]; simp
    · exact hih k hk
  intro m hm
  induction m, hm using le_induction with
  | base =>
    intro k hk
    have hor := (origin_inv hstore hsteady hclock hsalt_pos hsalt_post hsalt_pre n₀).1
    have hzero : (((r.state n₀).state ()).claims.countP (·.1 == Worker.callNumber salt₀ k)) = 0 := by
      rw [List.countP_eq_zero]
      intro cl hcl
      simp only [beq_iff_eq]
      rcases hor cl hcl with hold | ⟨m_c, _, _, _, hm_c0, hm_clt, _⟩
      · exact hold.2 k hk
      · omega
    exact ⟨by omega, fun _ => hzero⟩
  | succ m hm ih =>
    intro k hk
    cases hev : r.event m with
    | none => rw [System.Run.step_none hev]; exact ih k hk
    | some ev =>
      have hst := System.Run.step_some hev
      cases ev with
      | input _ => rw [SysState.step_input.mp hst]; exact ih k hk
      | output _ => rw [(SysState.step_output.mp hst).2]; exact ih k hk
      | drop e => exact absurd hev ((hsteady.1 m hm).2.2.1 e)
      | duplicate e => exact absurd hev ((hsteady.1 m hm).2.2.2 e)
      | crash i => cases i; exact absurd hev (hsteady.1 m hm).1
      | restart => exact absurd hev (hsteady.1 m hm).2.1
      | tick _ => rw [SysState.step_tick.mp hst]; exact ih k hk
      | timeout i _ =>
        cases i; obtain ⟨-, hmem, -⟩ := SysState.step_timeout.mp hst
        rw [worker_timers_nil m] at hmem; cases hmem
      | start i =>
        cases i; rw [(worker_start_state hev).1]; simp
      | deliver e =>
        obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hev
        have hnc_le := nextCall_step_le hsteady hm
        have hlt64_m : ((r.state m).state ()).nextCall < 2 ^ 64 := hsteady.2 m
        have hlt64_m1 : ((r.state (m + 1)).state ()).nextCall < 2 ^ 64 := hsteady.2 (m + 1)
        rw [hstate]
        cases hmsg : e.msg with
        | tick now_ms salt =>
          have hfl_c (s0 : Worker.State) : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
            unfold Worker.flush; split <;> simp [Worker.call]
          have hli_c (s0 : Worker.State) : (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
            unfold Worker.list; split <;> simp [Worker.call]
          have hcl_eq : (Worker.step (Q := Q) (A := A) (W := W) cfg ((r.state m).state ()) (.tick now_ms salt)).1.claims =
              ((r.state m).state ()).claims.filter (Worker.leased cfg now_ms ·.2) := by
            simp only [Worker.step, Worker.tick, hli_c, hfl_c]; split <;> rfl
          rw [hcl_eq]
          have hsub : (((r.state m).state ()).claims.filter (Worker.leased cfg now_ms ·.2)).Sublist
              ((r.state m).state ()).claims := List.filter_sublist
          have hle_c := List.Sublist.countP_le (p := fun cl : Nat × Int64 => cl.1 == Worker.callNumber salt₀ k) hsub
          refine ⟨Nat.le_trans hle_c (ih k hk).1, fun hle => ?_⟩
          rw [← hmsg, ← hstate] at hle
          exact Nat.eq_zero_of_le_zero (Nat.le_trans hle_c (Nat.le_of_eq ((ih k hk).2 (Nat.le_trans hnc_le hle))))
        | ran id lease reply =>
          have hfr_c (s0 : Worker.State) : (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
            unfold Worker.flushReady; split
            · unfold Worker.flush; split <;> simp [Worker.call]
            · rfl
          have hcl_eq : (Worker.step (Q := Q) (A := A) (W := W) cfg ((r.state m).state ()) (.ran id lease reply)).1.claims =
              ((r.state m).state ()).claims := by
            simp only [Worker.step, Worker.ran]; split <;> rw [hfr_c]
          rw [hcl_eq]
          refine ⟨(ih k hk).1, fun hle => ?_⟩
          rw [← hmsg, ← hstate] at hle
          exact (ih k hk).2 (Nat.le_trans hnc_le hle)
        | submit qx =>
          simp only [Worker.step, Worker.call]
          exact ⟨(ih k hk).1, fun hle => (ih k hk).2 (by omega)⟩
        | store rep =>
          have hfr_c (s0 : Worker.State) : (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
            unfold Worker.flushReady; split
            · unfold Worker.flush; split <;> simp [Worker.call]
            · rfl
          have hfn_c (s0 : Worker.State) : (Worker.finished (Q := Q) cfg s0 rep).1.claims = s0.claims := by
            unfold Worker.finished; split
            · split
              · rfl
              · exact hfr_c _
            · exact hfr_c _
          have hfn_nc (s0 : Worker.State) : s0.nextCall ≤ (Worker.finished (Q := Q) cfg s0 rep).1.nextCall := by
            unfold Worker.finished; split
            · split
              · exact Nat.le_refl _
              · unfold Worker.flushReady; split
                · unfold Worker.flush; split <;> simp [Worker.call]
                · exact Nat.le_refl _
            · unfold Worker.flushReady; split
              · unfold Worker.flush; split <;> simp [Worker.call]
              · exact Nat.le_refl _
          have hstep1 : ∀ k', k' < 2 ^ 64 →
              ((Worker.claimed (Q := Q) cfg ((r.state m).state ()) rep).1.claims.countP (·.1 == Worker.callNumber salt₀ k')) ≤ 1 ∧
              ((Worker.claimed (Q := Q) cfg ((r.state m).state ()) rep).1.nextCall ≤ k' →
                ((Worker.claimed (Q := Q) cfg ((r.state m).state ()) rep).1.claims.countP (·.1 == Worker.callNumber salt₀ k')) = 0) := by
            unfold Worker.claimed; split
            · next cl0 _ =>
              let s_st := (Worker.started (Q := Q) (A := A) (W := W) cfg { (r.state m).state () with claims := ((r.state m).state ()).claims.erase cl0 } cl0.2 rep.result).1
              have hst_c : s_st.claims = ((r.state m).state ()).claims.erase cl0 := by
                dsimp only [s_st]; unfold Worker.started; split <;> rfl
              have hst_nc : s_st.nextCall = ((r.state m).state ()).nextCall := by
                dsimp only [s_st]; unfold Worker.started; split <;> rfl
              refine hcn_step s_st (hst_nc ▸ hlt64_m) fun k' hk' => ?_
              rw [hst_c, hst_nc]
              have hle_e := List.Sublist.countP_le (p := fun cl : Nat × Int64 => cl.1 == Worker.callNumber salt₀ k')
                (List.erase_sublist (l := ((r.state m).state ()).claims) (a := cl0))
              exact ⟨Nat.le_trans hle_e (ih k' hk').1, fun hle => Nat.eq_zero_of_le_zero (Nat.le_trans hle_e (Nat.le_of_eq ((ih k' hk').2 hle)))⟩
            · exact ih
          have hcl_lt64 : (Worker.claimed (Q := Q) cfg ((r.state m).state ()) rep).1.nextCall < 2 ^ 64 := by
            have hcn_nc (s0 : Worker.State) : s0.nextCall ≤ (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.nextCall := by
              unfold Worker.claimNext; split
              · split <;> simp [Worker.call]
              · exact Nat.le_refl _
            have hen_nc : (Worker.claimed (Q := Q) cfg ((r.state m).state ()) rep).1.nextCall ≤
                (Worker.enlisted (Q := Q) cfg (Worker.claimed (Q := Q) cfg ((r.state m).state ()) rep).1 rep).1.nextCall := by
              unfold Worker.enlisted; split
              · refine Nat.le_trans ?_ (hcn_nc _)
                cases rep.result with
                | committed a => cases a with | inl _ => exact Nat.le_refl _ | inr a => cases a <;> exact Nat.le_refl _
                | failed _ | unknown => exact Nat.le_refl _
              · exact Nat.le_refl _
            have htot := Nat.le_trans hen_nc (hfn_nc _)
            rw [hstate, hmsg] at hlt64_m1
            exact Nat.lt_of_le_of_lt htot hlt64_m1
          let s_cl := (Worker.claimed (Q := Q) cfg ((r.state m).state ()) rep).1
          have hstep2 : ∀ k', k' < 2 ^ 64 →
              ((Worker.enlisted (Q := Q) cfg s_cl rep).1.claims.countP (·.1 == Worker.callNumber salt₀ k')) ≤ 1 ∧
              ((Worker.enlisted (Q := Q) cfg s_cl rep).1.nextCall ≤ k' →
                ((Worker.enlisted (Q := Q) cfg s_cl rep).1.claims.countP (·.1 == Worker.callNumber salt₀ k')) = 0) := by
            unfold Worker.enlisted; split
            · let s_mid : Worker.State := match rep.result with
                | .committed (.inr (.due ids)) =>
                  { s_cl with listing := none, listed := Worker.chosen cfg s_cl ids, turn := s_cl.turn + 1 }
                | _ => { s_cl with listing := none }
              have hmid_f : s_mid.claims = s_cl.claims ∧ s_mid.nextCall = s_cl.nextCall := by
                dsimp only [s_mid]; cases rep.result with
                | committed a => cases a with | inl _ => exact ⟨rfl, rfl⟩ | inr a => cases a <;> exact ⟨rfl, rfl⟩
                | failed _ | unknown => exact ⟨rfl, rfl⟩
              exact hcn_step s_mid (hmid_f.2 ▸ hcl_lt64) fun k' hk' => by
                rw [hmid_f.1, hmid_f.2]; exact hstep1 k' hk'
            · exact hstep1
          simp only [Worker.step, Worker.stored]
          rw [hfn_c]
          exact ⟨(hstep2 k hk).1, fun hle => (hstep2 k hk).2 (Nat.le_trans (hfn_nc _) hle)⟩

private theorem call_cleared_after_delivery {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)}
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {n₀ salt₀ : Nat} {horizon : Int64} (hsteady : Steady r n₀) (hclock : Clock r n₀ horizon)
    (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.event m = some (.input (.tick t salt)) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.event m = some (.input (.tick t salt)) → salt ≠ salt₀)
    {m_c m_del k : Nat} {a : A ⊕ Ans W}
    (hm_c : n₀ ≤ m_c) (hm_lt : m_c < m_del)
    (hk_lt : k < ((r.state (m_c + 1)).state ()).nextCall)
    (hdel : r.event m_del = some (.deliver ⟨none, (), .store ⟨Worker.callNumber salt₀ k, .committed a⟩⟩)) :
    ∀ m, m_del < m →
      (∀ cl ∈ ((r.state m).state ()).claims, cl.1 ≠ Worker.callNumber salt₀ k) ∧
      ((r.state m).state ()).listing.map (·.1) ≠ some (Worker.callNumber salt₀ k) ∧
      ((r.state m).state ()).finish.map (·.1) ≠ some (Worker.callNumber salt₀ k) := by
  have hk_lt64 : k < 2 ^ 64 := Nat.lt_trans hk_lt (hsteady.2 (m_c + 1))
  have hk_lt_at : ∀ m, m_c + 1 ≤ m → k < ((r.state m).state ()).nextCall := fun m hm =>
    Nat.lt_of_lt_of_le hk_lt (nextCall_mono hsteady (by omega) hm)
  -- Helper: any step at `m ≥ m_c + 1` with `id` absent keeps `id` absent (since `k < nextCall m`)
  have hno_new_cn (s0 : Worker.State) (hlt : k < s0.nextCall) (hlt64 : s0.nextCall < 2 ^ 64)
      (hprev : ∀ cl ∈ s0.claims, cl.1 ≠ Worker.callNumber salt₀ k) :
      ∀ cl ∈ (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.claims, cl.1 ≠ Worker.callNumber salt₀ k := by
    intro cl hcl
    unfold Worker.claimNext at hcl; split at hcl
    · split at hcl
      · exact hprev cl hcl
      · simp only [List.mem_append, List.mem_singleton] at hcl
        rcases hcl with hcl | rfl
        · exact hprev cl hcl
        · unfold Worker.State.callId
          by_cases hs : s0.salt.getD 0 = salt₀
          · rw [hs]; exact Ne.symm (callNumber_ne_of_lt hlt hlt64)
          · exact callNumber_ne_of_salt_ne hs hlt64 hk_lt64
    · exact hprev cl hcl
  have hno_new_fl (s0 : Worker.State) (hlt : k < s0.nextCall) (hlt64 : s0.nextCall < 2 ^ 64)
      (hprev : s0.finish.map (·.1) ≠ some (Worker.callNumber salt₀ k)) :
      (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.finish.map (·.1) ≠ some (Worker.callNumber salt₀ k) := by
    unfold Worker.flush; split
    · exact hprev
    · simp only [Option.map_some, ne_eq, Option.some.injEq]
      unfold Worker.State.callId
      by_cases hs : s0.salt.getD 0 = salt₀
      · rw [hs]; exact Ne.symm (callNumber_ne_of_lt hlt hlt64)
      · exact callNumber_ne_of_salt_ne hs hlt64 hk_lt64
  have hno_new_fr (s0 : Worker.State) (hlt : k < s0.nextCall) (hlt64 : s0.nextCall < 2 ^ 64)
      (hprev : s0.finish.map (·.1) ≠ some (Worker.callNumber salt₀ k)) :
      (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.finish.map (·.1) ≠ some (Worker.callNumber salt₀ k) := by
    unfold Worker.flushReady; split
    · exact hno_new_fl s0 hlt hlt64 hprev
    · exact hprev
  have hno_new_li (s0 : Worker.State) (hlt : k < s0.nextCall) (hlt64 : s0.nextCall < 2 ^ 64)
      (hprev : s0.listing.map (·.1) ≠ some (Worker.callNumber salt₀ k)) :
      (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.listing.map (·.1) ≠ some (Worker.callNumber salt₀ k) := by
    unfold Worker.list; split
    · exact hprev
    · simp only [Option.map_some, ne_eq, Option.some.injEq]
      unfold Worker.State.callId
      by_cases hs : s0.salt.getD 0 = salt₀
      · rw [hs]; exact Ne.symm (callNumber_ne_of_lt hlt hlt64)
      · exact callNumber_ne_of_salt_ne hs hlt64 hk_lt64
  have hbase :
      (∀ cl ∈ ((r.state (m_del + 1)).state ()).claims, cl.1 ≠ Worker.callNumber salt₀ k) ∧
      ((r.state (m_del + 1)).state ()).listing.map (·.1) ≠ some (Worker.callNumber salt₀ k) ∧
      ((r.state (m_del + 1)).state ()).finish.map (·.1) ≠ some (Worker.callNumber salt₀ k) := by
    obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hdel
    rw [hstate]
    let s := (r.state m_del).state ()
    let rep : Db.Reply (A ⊕ Ans W) := ⟨Worker.callNumber salt₀ k, .committed a⟩
    have hlt_s : k < s.nextCall := hk_lt_at m_del (by omega)
    have hlt64_s : s.nextCall < 2 ^ 64 := hsteady.2 m_del
    have hlt64_1 : (Worker.step (Q := Q) cfg s (.store rep)).1.nextCall < 2 ^ 64 := by
      rw [← hstate]; exact hsteady.2 (m_del + 1)
    have hcnt := (claims_count_post_n0 hstore hsteady hclock hsalt_pos hsalt_post hsalt_pre m_del (by omega) k hk_lt64).1
    have hcl_abs : ∀ cl ∈ (Worker.claimed (Q := Q) cfg s rep).1.claims, cl.1 ≠ Worker.callNumber salt₀ k := by
      unfold Worker.claimed; split
      · next cl0 hfind =>
        have hcl0_mem := List.mem_of_find?_eq_some hfind
        have hcl0_id : cl0.1 = Worker.callNumber salt₀ k := by simpa [rep] using List.find?_some hfind
        have hzero_er : (s.claims.erase cl0).countP (·.1 == Worker.callNumber salt₀ k) = 0 := by
          have hcnt' : s.claims.countP (·.1 == Worker.callNumber salt₀ k) ≤ 1 := hcnt
          rw [countP_erase_mem _ _ hcl0_mem]; simp only [hcl0_id, beq_self_eq_true, ↓reduceIte]; omega
        have her_abs : ∀ cl ∈ s.claims.erase cl0, cl.1 ≠ Worker.callNumber salt₀ k := by
          intro cl hcl heq
          have hpos : 0 < (s.claims.erase cl0).countP (·.1 == Worker.callNumber salt₀ k) :=
            List.countP_pos_iff.mpr ⟨cl, hcl, by simpa using heq⟩
          omega
        let s_st := (Worker.started (Q := Q) (A := A) (W := W) cfg { s with claims := s.claims.erase cl0 } cl0.2 rep.result).1
        have hst_c : s_st.claims = s.claims.erase cl0 := by dsimp only [s_st]; unfold Worker.started; split <;> rfl
        have hst_nc : s_st.nextCall = s.nextCall := by dsimp only [s_st]; unfold Worker.started; split <;> rfl
        exact hno_new_cn s_st (hst_nc ▸ hlt_s) (hst_nc ▸ hlt64_s) (hst_c ▸ her_abs)
      · next hnone =>
        intro cl hcl heq
        have := List.find?_eq_none.mp hnone cl hcl
        simp [rep, heq] at this
    let s_cl := (Worker.claimed (Q := Q) cfg s rep).1
    let s_en := (Worker.enlisted (Q := Q) cfg s_cl rep).1
    have hcn_nc (s0 : Worker.State) : s0.nextCall ≤ (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.nextCall := by
      unfold Worker.claimNext; split
      · split <;> simp [Worker.call]
      · exact Nat.le_refl _
    have hfn_nc (s0 : Worker.State) : s0.nextCall ≤ (Worker.finished (Q := Q) cfg s0 rep).1.nextCall := by
      unfold Worker.finished; split
      · split
        · exact Nat.le_refl _
        · unfold Worker.flushReady; split
          · unfold Worker.flush; split <;> simp [Worker.call]
          · exact Nat.le_refl _
      · unfold Worker.flushReady; split
        · unfold Worker.flush; split <;> simp [Worker.call]
        · exact Nat.le_refl _
    have hfn_c (s0 : Worker.State) : (Worker.finished (Q := Q) cfg s0 rep).1.claims = s0.claims := by
      unfold Worker.finished; split
      · split
        · rfl
        · unfold Worker.flushReady; split
          · unfold Worker.flush; split <;> simp [Worker.call]
          · rfl
      · unfold Worker.flushReady; split
        · unfold Worker.flush; split <;> simp [Worker.call]
        · rfl
    have hfn_li (s0 : Worker.State) : (Worker.finished (Q := Q) cfg s0 rep).1.listing = s0.listing := by
      unfold Worker.finished; split
      · split
        · rfl
        · unfold Worker.flushReady; split
          · unfold Worker.flush; split <;> simp [Worker.call]
          · rfl
      · unfold Worker.flushReady; split
        · unfold Worker.flush; split <;> simp [Worker.call]
        · rfl
    have hcl_nc : s.nextCall ≤ s_cl.nextCall := by
      dsimp only [s_cl]; unfold Worker.claimed; split
      · refine Nat.le_trans ?_ (hcn_nc _); unfold Worker.started; split <;> exact Nat.le_refl _
      · exact Nat.le_refl _
    have hen_nc : s_cl.nextCall ≤ s_en.nextCall := by
      dsimp only [s_en]; unfold Worker.enlisted; split
      · refine Nat.le_trans ?_ (hcn_nc _)
        cases rep.result with
        | committed a => cases a with | inl _ => exact Nat.le_refl _ | inr a => cases a <;> exact Nat.le_refl _
        | failed _ | unknown => exact Nat.le_refl _
      · exact Nat.le_refl _
    have hs_en_lt64 : s_en.nextCall < 2 ^ 64 := Nat.lt_of_le_of_lt (hfn_nc _) hlt64_1
    have hs_cl_lt64 : s_cl.nextCall < 2 ^ 64 := Nat.lt_of_le_of_lt hen_nc hs_en_lt64
    have hen_cl_abs : ∀ cl ∈ s_en.claims, cl.1 ≠ Worker.callNumber salt₀ k := by
      dsimp only [s_en]; unfold Worker.enlisted; split
      · let s_mid : Worker.State := match rep.result with
          | .committed (.inr (.due ids)) =>
            { s_cl with listing := none, listed := Worker.chosen cfg s_cl ids, turn := s_cl.turn + 1 }
          | _ => { s_cl with listing := none }
        have hmid : s_mid.claims = s_cl.claims ∧ s_mid.nextCall = s_cl.nextCall := by
          dsimp only [s_mid]; cases rep.result with
          | committed a => cases a with | inl _ => exact ⟨rfl, rfl⟩ | inr a => cases a <;> exact ⟨rfl, rfl⟩
          | failed _ | unknown => exact ⟨rfl, rfl⟩
        exact hno_new_cn s_mid (hmid.2 ▸ Nat.lt_of_lt_of_le hlt_s hcl_nc) (hmid.2 ▸ hs_cl_lt64) (hmid.1 ▸ hcl_abs)
      · exact hcl_abs
    have hen_li_abs : s_en.listing.map (·.1) ≠ some (Worker.callNumber salt₀ k) := by
      dsimp only [s_en]; unfold Worker.enlisted; split
      · have hcn_li (s0 : Worker.State) : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing := by
          unfold Worker.claimNext; split
          · split <;> rfl
          · rfl
        rw [hcn_li]
        cases rep.result with
        | committed a =>
          cases a with
          | inl _ => simp
          | inr a => cases a <;> simp
        | failed _ | unknown => simp
      · next hne => exact hne
    have hfn_abs : (Worker.finished (Q := Q) cfg s_en rep).1.finish.map (·.1) ≠ some (Worker.callNumber salt₀ k) := by
      unfold Worker.finished; split
      · simp only [rep, Worker.again, Bool.false_eq_true, ↓reduceIte]
        exact hno_new_fr _ (Nat.lt_of_lt_of_le hlt_s (Nat.le_trans hcl_nc hen_nc)) hs_en_lt64 (by simp)
      · next hne =>
        exact hno_new_fr _ (Nat.lt_of_lt_of_le hlt_s (Nat.le_trans hcl_nc hen_nc)) hs_en_lt64 hne
    simp only [Worker.step, Worker.stored]
    rw [hfn_c, hfn_li]
    exact ⟨hen_cl_abs, hen_li_abs, hfn_abs⟩
  intro m hm
  induction m, hm using le_induction with
  | base => exact hbase
  | succ m hm ih =>
    have hm0 : n₀ ≤ m := by omega
    have hlt_m : k < ((r.state m).state ()).nextCall := hk_lt_at m (by omega)
    have hlt64_m : ((r.state m).state ()).nextCall < 2 ^ 64 := hsteady.2 m
    have hlt64_m1 : ((r.state (m + 1)).state ()).nextCall < 2 ^ 64 := hsteady.2 (m + 1)
    cases hev : r.event m with
    | none => rw [System.Run.step_none hev]; exact ih
    | some ev =>
      have hst := System.Run.step_some hev
      cases ev with
      | input _ => rw [SysState.step_input.mp hst]; exact ih
      | output _ => rw [(SysState.step_output.mp hst).2]; exact ih
      | drop e => exact absurd hev ((hsteady.1 m hm0).2.2.1 e)
      | duplicate e => exact absurd hev ((hsteady.1 m hm0).2.2.2 e)
      | crash i => cases i; exact absurd hev (hsteady.1 m hm0).1
      | restart => exact absurd hev (hsteady.1 m hm0).2.1
      | tick _ => rw [SysState.step_tick.mp hst]; exact ih
      | timeout i _ =>
        cases i; obtain ⟨-, hmem, -⟩ := SysState.step_timeout.mp hst
        rw [worker_timers_nil m] at hmem; cases hmem
      | start i => cases i; rw [(worker_start_state hev).1]; simp
      | deliver e =>
        obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hev
        rw [hstate]
        let s := (r.state m).state ()
        cases hmsg : e.msg with
        | tick now_ms salt =>
          let s1 : Worker.State := { Worker.expire cfg s now_ms with now_ms := now_ms, salt := some salt }
          let s2 : Worker.State := if Worker.waiting cfg s1.finish now_ms then s1 else Worker.unsent s1
          have hfl_c (s0 : Worker.State) : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
            unfold Worker.flush; split <;> simp [Worker.call]
          have hfl_li (s0 : Worker.State) : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing := by
            unfold Worker.flush; split <;> simp [Worker.call]
          have hfl_nc (s0 : Worker.State) : s0.nextCall ≤ (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.nextCall := by
            unfold Worker.flush; split <;> simp [Worker.call]
          have hli_c (s0 : Worker.State) : (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
            unfold Worker.list; split <;> simp [Worker.call]
          have hli_fn (s0 : Worker.State) : (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.finish = s0.finish := by
            unfold Worker.list; split <;> simp [Worker.call]
          have hli_nc (s0 : Worker.State) : s0.nextCall ≤ (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.nextCall := by
            unfold Worker.list; split <;> simp [Worker.call]
          have hs2_nc : s2.nextCall = s.nextCall := by dsimp only [s2]; split <;> rfl
          have hs2_li : s2.listing = s.listing := by dsimp only [s2]; split <;> rfl
          have hs2_fn : s2.finish.map (·.1) ≠ some (Worker.callNumber salt₀ k) := by
            dsimp only [s2]; split
            · exact ih.2.2
            · simp [Worker.unsent]
          have hfl_lt64 : (Worker.flush (Q := Q) (A := A) (W := W) cfg s2).1.nextCall < 2 ^ 64 := by
            rw [hstate, hmsg] at hlt64_m1
            exact Nat.lt_of_le_of_lt (hli_nc _) hlt64_m1
          simp only [Worker.step, Worker.tick]
          refine ⟨?_, ?_, ?_⟩
          · intro cl hcl
            rw [hli_c, hfl_c] at hcl
            have : s2.claims = (Worker.expire cfg s now_ms).claims := by dsimp only [s2]; split <;> rfl
            rw [this] at hcl
            exact ih.1 cl (List.mem_filter.mp hcl).1
          · exact hno_new_li _ (Nat.lt_of_lt_of_le (hs2_nc ▸ hlt_m) (hfl_nc s2)) hfl_lt64 (by rw [hfl_li, hs2_li]; exact ih.2.1)
          · rw [hli_fn]
            exact hno_new_fl s2 (hs2_nc ▸ hlt_m) (hs2_nc ▸ hlt64_m) hs2_fn
        | ran id lease reply =>
          have hfr_c (s0 : Worker.State) : (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
            unfold Worker.flushReady; split
            · unfold Worker.flush; split <;> simp [Worker.call]
            · rfl
          have hfr_li (s0 : Worker.State) : (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing := by
            unfold Worker.flushReady; split
            · unfold Worker.flush; split <;> simp [Worker.call]
            · rfl
          simp only [Worker.step, Worker.ran]
          split
          · exact ⟨by rw [hfr_c]; exact ih.1, by rw [hfr_li]; exact ih.2.1, hno_new_fr _ hlt_m hlt64_m ih.2.2⟩
          · exact ⟨by rw [hfr_c]; exact ih.1, by rw [hfr_li]; exact ih.2.1, hno_new_fr _ hlt_m hlt64_m ih.2.2⟩
        | submit qx =>
          simpa [Worker.step, Worker.call] using ih
        | store rep =>
          let s_cl := (Worker.claimed (Q := Q) cfg s rep).1
          let s_en := (Worker.enlisted (Q := Q) cfg s_cl rep).1
          have hcn_nc (s0 : Worker.State) : s0.nextCall ≤ (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.nextCall := by
            unfold Worker.claimNext; split
            · split <;> simp [Worker.call]
            · exact Nat.le_refl _
          have hfn_nc (s0 : Worker.State) : s0.nextCall ≤ (Worker.finished (Q := Q) cfg s0 rep).1.nextCall := by
            unfold Worker.finished; split
            · split
              · exact Nat.le_refl _
              · unfold Worker.flushReady; split
                · unfold Worker.flush; split <;> simp [Worker.call]
                · exact Nat.le_refl _
            · unfold Worker.flushReady; split
              · unfold Worker.flush; split <;> simp [Worker.call]
              · exact Nat.le_refl _
          have hfn_c (s0 : Worker.State) : (Worker.finished (Q := Q) cfg s0 rep).1.claims = s0.claims := by
            unfold Worker.finished; split
            · split
              · rfl
              · unfold Worker.flushReady; split
                · unfold Worker.flush; split <;> simp [Worker.call]
                · rfl
            · unfold Worker.flushReady; split
              · unfold Worker.flush; split <;> simp [Worker.call]
              · rfl
          have hfn_li (s0 : Worker.State) : (Worker.finished (Q := Q) cfg s0 rep).1.listing = s0.listing := by
            unfold Worker.finished; split
            · split
              · rfl
              · unfold Worker.flushReady; split
                · unfold Worker.flush; split <;> simp [Worker.call]
                · rfl
            · unfold Worker.flushReady; split
              · unfold Worker.flush; split <;> simp [Worker.call]
              · rfl
          have hcl_nc : s.nextCall ≤ s_cl.nextCall := by
            dsimp only [s_cl]; unfold Worker.claimed; split
            · refine Nat.le_trans ?_ (hcn_nc _); unfold Worker.started; split <;> exact Nat.le_refl _
            · exact Nat.le_refl _
          have hen_nc : s_cl.nextCall ≤ s_en.nextCall := by
            dsimp only [s_en]; unfold Worker.enlisted; split
            · refine Nat.le_trans ?_ (hcn_nc _)
              cases rep.result with
              | committed a => cases a with | inl _ => exact Nat.le_refl _ | inr a => cases a <;> exact Nat.le_refl _
              | failed _ | unknown => exact Nat.le_refl _
            · exact Nat.le_refl _
          have hs_en_lt64 : s_en.nextCall < 2 ^ 64 := by
            rw [hstate, hmsg] at hlt64_m1; exact Nat.lt_of_le_of_lt (hfn_nc _) hlt64_m1
          have hs_cl_lt64 : s_cl.nextCall < 2 ^ 64 := Nat.lt_of_le_of_lt hen_nc hs_en_lt64
          have hcl_abs : ∀ cl ∈ s_cl.claims, cl.1 ≠ Worker.callNumber salt₀ k := by
            dsimp only [s_cl]; unfold Worker.claimed; split
            · next cl0 _ =>
              let s_st := (Worker.started (Q := Q) (A := A) (W := W) cfg { s with claims := s.claims.erase cl0 } cl0.2 rep.result).1
              have hst_c : s_st.claims = s.claims.erase cl0 := by dsimp only [s_st]; unfold Worker.started; split <;> rfl
              have hst_nc : s_st.nextCall = s.nextCall := by dsimp only [s_st]; unfold Worker.started; split <;> rfl
              exact hno_new_cn s_st (hst_nc ▸ hlt_m) (hst_nc ▸ hlt64_m) (hst_c ▸ fun cl h => ih.1 cl (List.mem_of_mem_erase h))
            · exact ih.1
          have hcl_li : s_cl.listing = s.listing := by
            dsimp only [s_cl]; unfold Worker.claimed; split
            · have hcn_li (s0 : Worker.State) : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing := by
                unfold Worker.claimNext; split
                · split <;> rfl
                · rfl
              rw [hcn_li]; unfold Worker.started; split <;> rfl
            · rfl
          have hcl_fn : s_cl.finish = s.finish := by
            dsimp only [s_cl]; unfold Worker.claimed; split
            · have hcn_fn (s0 : Worker.State) : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.finish = s0.finish := by
                unfold Worker.claimNext; split
                · split <;> rfl
                · rfl
              rw [hcn_fn]; unfold Worker.started; split <;> rfl
            · rfl
          have hen_cl_abs : ∀ cl ∈ s_en.claims, cl.1 ≠ Worker.callNumber salt₀ k := by
            dsimp only [s_en]; unfold Worker.enlisted; split
            · let s_mid : Worker.State := match rep.result with
                | .committed (.inr (.due ids)) =>
                  { s_cl with listing := none, listed := Worker.chosen cfg s_cl ids, turn := s_cl.turn + 1 }
                | _ => { s_cl with listing := none }
              have hmid : s_mid.claims = s_cl.claims ∧ s_mid.nextCall = s_cl.nextCall := by
                dsimp only [s_mid]; cases rep.result with
                | committed a => cases a with | inl _ => exact ⟨rfl, rfl⟩ | inr a => cases a <;> exact ⟨rfl, rfl⟩
                | failed _ | unknown => exact ⟨rfl, rfl⟩
              exact hno_new_cn s_mid (hmid.2 ▸ Nat.lt_of_lt_of_le hlt_m hcl_nc) (hmid.2 ▸ hs_cl_lt64) (hmid.1 ▸ hcl_abs)
            · exact hcl_abs
          have hen_li_abs : s_en.listing.map (·.1) ≠ some (Worker.callNumber salt₀ k) := by
            dsimp only [s_en]; unfold Worker.enlisted; split
            · have hcn_li (s0 : Worker.State) : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing := by
                unfold Worker.claimNext; split
                · split <;> rfl
                · rfl
              rw [hcn_li]
              cases rep.result with
              | committed a =>
                cases a with
                | inl _ => simp
                | inr a => cases a <;> simp
              | failed _ | unknown => simp
            · rw [hcl_li]; exact ih.2.1
          have hen_fn_abs : s_en.finish.map (·.1) ≠ some (Worker.callNumber salt₀ k) := by
            have : s_en.finish = s_cl.finish := by
              dsimp only [s_en]; unfold Worker.enlisted; split
              · have hcn_fn (s0 : Worker.State) : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.finish = s0.finish := by
                  unfold Worker.claimNext; split
                  · split <;> rfl
                  · rfl
                rw [hcn_fn]
                cases rep.result with
                | committed a => cases a with | inl _ => rfl | inr a => cases a <;> rfl
                | failed _ | unknown => rfl
              · rfl
            rw [this, hcl_fn]; exact ih.2.2
          have hfn_abs : (Worker.finished (Q := Q) cfg s_en rep).1.finish.map (·.1) ≠ some (Worker.callNumber salt₀ k) := by
            unfold Worker.finished; split
            · split
              · simp [Worker.unsent]
              · exact hno_new_fr _ (Nat.lt_of_lt_of_le hlt_m (Nat.le_trans hcl_nc hen_nc)) hs_en_lt64 (by simp)
            · exact hno_new_fr _ (Nat.lt_of_lt_of_le hlt_m (Nat.le_trans hcl_nc hen_nc)) hs_en_lt64 hen_fn_abs
          simp only [Worker.step, Worker.stored]
          rw [hfn_c, hfn_li]
          exact ⟨hen_cl_abs, hen_li_abs, hfn_abs⟩

omit [DecidableEq R] in
private theorem horizon_waiting_true {horizon : Int64} (hfits : Fits cfg horizon) {id : Nat} :
    Worker.waiting cfg (some (id, horizon)) horizon = true := by
  unfold Worker.waiting
  simp only [decide_eq_true_eq]
  rw [Int64.lt_iff_toInt_lt]
  have h1 : horizon.toInt + cfg.claim_ms < 2 ^ 63 := by
    have := hfits.2.2.2.2.2.2; omega
  have h2 : -(2 ^ 63 : Int) ≤ horizon.toInt + cfg.claim_ms := by
    have := hfits.1; omega
  have h3 : cfg.claim_ms < 2 ^ 63 := by
    have := hfits.1; have := hfits.2.2.2.2.2.2; omega
  have h4 : (horizon + Int64.ofNat cfg.claim_ms).toInt = horizon.toInt + cfg.claim_ms := by
    rw [Int64.toInt_add, Int64.toInt_ofNat_of_lt h3]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [h4]
  have := hfits.2.2.1
  omega

omit [DecidableEq R] in
private theorem old_not_waiting {horizon t : Int64} (hfits : Fits cfg horizon)
    (hle : t.toInt + cfg.jobs.lease_ms + cfg.claim_ms ≤ horizon.toInt) {id : Nat} :
    Worker.waiting cfg (some (id, t)) horizon = false := by
  unfold Worker.waiting
  simp only [decide_eq_false_iff_not]
  rw [Int64.lt_iff_toInt_lt]
  have h1 : t.toInt + cfg.claim_ms < 2 ^ 63 := by
    have := hfits.2.2.2.2.2.2; omega
  have h2 : -(2 ^ 63 : Int) ≤ t.toInt + cfg.claim_ms := by
    have := t.le_toInt; omega
  have h3 : cfg.claim_ms < 2 ^ 63 := by
    have := hfits.1; have := hfits.2.2.2.2.2.2; omega
  have h4 : (t + Int64.ofNat cfg.claim_ms).toInt = t.toInt + cfg.claim_ms := by
    rw [Int64.toInt_add, Int64.toInt_ofNat_of_lt h3]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [h4]; omega

omit [DecidableEq R] in
private theorem old_not_leased {horizon t : Int64} (hfits : Fits cfg horizon)
    (hle : t.toInt + cfg.jobs.lease_ms + cfg.claim_ms ≤ horizon.toInt) :
    Worker.leased cfg horizon t = false := by
  unfold Worker.leased
  simp only [decide_eq_false_iff_not]
  rw [Int64.lt_iff_toInt_lt]
  have h1 : t.toInt + cfg.jobs.lease_ms < 2 ^ 63 := by
    have := hfits.2.2.2.2.2.2; omega
  have h2 : -(2 ^ 63 : Int) ≤ t.toInt + cfg.jobs.lease_ms := by
    have := t.le_toInt; omega
  have h3 : cfg.jobs.lease_ms < 2 ^ 63 := by
    have := hfits.1; have := hfits.2.2.2.2.2.2; omega
  have h4 : (t + Int64.ofNat cfg.jobs.lease_ms).toInt = t.toInt + cfg.jobs.lease_ms := by
    rw [Int64.toInt_add, Int64.toInt_ofNat_of_lt h3]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [h4]; omega

/-- From `m_ready` on, the worker is up at `horizon` with `salt₀`, no stale ticks remain, and
every `claims`, `finish`, and `running` entry is post-`n₀`. From `m_quiet ≥ max m_ready n` on,
every `[n₀, m_ready)` worker store call is answered, delivered, and `Gone` from all worlds, so
every active `claims`, `finish`, or waiting `listing` entry was emitted at `≥ m_ready` with
`since_ms = horizon`. -/
private structure QuietRegime (r : Run cfg env) (store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W))
    (n₀ salt₀ n : Nat) (horizon : Int64) where
  m_ready : Nat
  m_quiet : Nat
  hm_n0 : n₀ ≤ m_ready
  hm_rq : m_ready ≤ m_quiet
  hm_nq : n ≤ m_quiet
  hup : ∀ m, m_ready ≤ m → (r.state m).up () = true
  hnow : ∀ m, m_ready ≤ m → ((r.state m).state ()).now_ms = horizon
  hsalt : ∀ m, m_ready ≤ m → ((r.state m).state ()).salt = some salt₀
  hticks_net : ∀ m, m_ready ≤ m → ∀ e ∈ (r.state m).net, ∀ t salt, e.msg = .tick t salt → t = horizon ∧ salt = salt₀
  hticks_inf : ∀ m, m_ready ≤ m → ∃ m', m ≤ m' ∧ r.event m' = some (.input (.tick horizon salt₀))
  hpre_gone : ∀ m_c e c, n₀ ≤ m_c → m_c < m_ready → r.event m_c = some (.deliver e) →
    ((r.state (m_c + 1)).state ()).salt = some salt₀ →
    Effect.emit (Worker.Out.store c) ∈ (Worker.step cfg ((r.state m_c).state ()) e.msg).2 →
    c.request.isRight →
    ∀ m, m_quiet ≤ m → ∀ w ∈ (store m).worlds, Gone c.id w
  hclaims : ∀ m, m_quiet ≤ m → ∀ cl ∈ ((r.state m).state ()).claims,
    cl.2 = horizon ∧
    ∃ m_c e c, m_ready ≤ m_c ∧ m_c < m ∧ r.event m_c = some (.deliver e) ∧
      Effect.emit (Worker.Out.store c) ∈ (Worker.step cfg ((r.state m_c).state ()) e.msg).2 ∧
      c.request.isRight ∧ c.id = cl.1
  hfinish : ∀ m, m_quiet ≤ m → ∀ fn, ((r.state m).state ()).finish = some fn →
    fn.2 = horizon ∧ ((r.state m).state ()).sent ≠ [] ∧
    ∃ m_f e c, m_ready ≤ m_f ∧ m_f < m ∧ r.event m_f = some (.deliver e) ∧
      Effect.emit (Worker.Out.store c) ∈ (Worker.step cfg ((r.state m_f).state ()) e.msg).2 ∧
      c.request.isRight ∧ c.id = fn.1
  hlisting : ∀ m, m_quiet ≤ m → ∀ li, ((r.state m).state ()).listing = some li →
    Worker.waiting cfg (some li) horizon = true →
    li.2 = horizon ∧
    ∃ m_l e c, m_ready ≤ m_l ∧ m_l < m ∧ r.event m_l = some (.deliver e) ∧
      Effect.emit (Worker.Out.store c) ∈ (Worker.step cfg ((r.state m_l).state ()) e.msg).2 ∧
      c.request.isRight ∧ c.id = li.1
  hrunning : ∀ m, m_ready ≤ m → ∀ a ∈ ((r.state m).state ()).running,
    ∃ m_s e run w, n₀ ≤ m_s ∧ m_s < m ∧ r.event m_s = some (.deliver e) ∧
      Effect.emit (Worker.Out.run run a.lease cfg.attempt_ms w) ∈ (Worker.step cfg ((r.state m_s).state ()) e.msg).2 ∧
      run.job = a.id

private theorem reach_quiet {r : Run cfg env} {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)}
    (hfair : r.Fair)
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {n₀ salt₀ wait_ms : Nat} {horizon : Int64} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.event m = some (.input (.tick t salt)) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.event m = some (.input (.tick t salt)) → salt ≠ salt₀)
    (hcommits : StoreCommits r n₀ wait_ms) (n : Nat) :
    Nonempty (QuietRegime r store n₀ salt₀ n horizon) := by
  obtain ⟨m_t1, hm_t1, _, hall_t, hinf_t⟩ := horizon_tick_after hclock hsalt_post
  obtain ⟨m_clean, hm_clean, hclean_net⟩ := clean_bad_ticks hfair hsteady hm_t1 hall_t
  obtain ⟨m_t2, hm_t2, hev_t2⟩ := hinf_t m_clean (by omega)
  obtain ⟨m_d2, hm_d2, hev_d2⟩ := input_delivered hfair hsteady (by omega) hev_t2
  let m_ready := m_d2 + 1
  have hm_n0 : n₀ ≤ m_ready := by omega
  have hup_d2 : (r.state m_ready).up () = true := by
    have hup_before : (r.state m_d2).up () = true := (SysState.step_deliver.mp (System.Run.step_some hev_d2)).1
    exact up_of_steady hsteady (by omega) hup_before
  have hup : ∀ m, m_ready ≤ m → (r.state m).up () = true := fun m hm =>
    up_stays_steady hsteady hm_n0 hm hup_d2
  have hnow_salt : ∀ m, m_ready ≤ m →
      ((r.state m).state ()).now_ms = horizon ∧ ((r.state m).state ()).salt = some salt₀ := by
    intro m hm
    induction m, hm using le_induction with
    | base =>
      obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hev_d2
      rw [hstate, step_now_eq, step_salt_eq]; exact ⟨rfl, rfl⟩
    | succ m hm ih =>
      have hm0 : n₀ ≤ m := by omega
      cases hev : r.event m with
      | none => rw [System.Run.step_none hev]; exact ih
      | some ev =>
        have hst := System.Run.step_some hev
        cases ev with
        | input _ => rw [SysState.step_input.mp hst]; exact ih
        | output _ => rw [(SysState.step_output.mp hst).2]; exact ih
        | drop e => exact absurd hev ((hsteady.1 m hm0).2.2.1 e)
        | duplicate e => exact absurd hev ((hsteady.1 m hm0).2.2.2 e)
        | crash i => cases i; exact absurd hev (hsteady.1 m hm0).1
        | restart => exact absurd hev (hsteady.1 m hm0).2.1
        | tick _ => rw [SysState.step_tick.mp hst]; exact ih
        | timeout i _ =>
          cases i; obtain ⟨-, hmem, -⟩ := SysState.step_timeout.mp hst
          rw [worker_timers_nil m] at hmem; cases hmem
        | start i =>
          cases i
          have hdown := (SysState.step_start.mp hst).1
          simp [hup m hm] at hdown
        | deliver e =>
          obtain ⟨hmem, hstate, -, -⟩ := worker_deliver_state hev
          rw [hstate]
          cases hmsg : e.msg with
          | tick t salt =>
            obtain ⟨rfl, rfl⟩ := hclean_net m (by omega) e hmem t salt hmsg
            rw [step_now_eq, step_salt_eq]; exact ⟨rfl, rfl⟩
          | store _ | ran _ _ _ | submit _ =>
            rw [step_now_eq, step_salt_eq]; exact ih
  -- No old `claims`, `finish`, or `running` survive `m_d2`, and none can be created at `≥ m_ready`!
  have hno_old : ∀ m, m_ready ≤ m →
      (∀ cl ∈ ((r.state m).state ()).claims, PostCallOrigin r n₀ salt₀ m cl.1 cl.2) ∧
      (∀ fn, ((r.state m).state ()).finish = some fn →
        ((r.state m).state ()).sent ≠ [] ∧ PostCallOrigin r n₀ salt₀ m fn.1 fn.2) ∧
      (∀ a ∈ ((r.state m).state ()).running,
        ∃ m_s e run w, n₀ ≤ m_s ∧ m_s < m ∧ r.event m_s = some (.deliver e) ∧
          Effect.emit (Worker.Out.run run a.lease cfg.attempt_ms w) ∈ (Worker.step cfg ((r.state m_s).state ()) e.msg).2 ∧
          run.job = a.id) := by
    have hor := origin_inv hstore hsteady hclock hsalt_pos hsalt_post hsalt_pre
    have hfl_c (s0 : Worker.State) : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
      unfold Worker.flush; split <;> simp [Worker.call]
    have hfl_r (s0 : Worker.State) : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.running = s0.running := by
      unfold Worker.flush; split <;> simp [Worker.call]
    have hfr_c (s0 : Worker.State) : (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
      unfold Worker.flushReady
      split
      · exact hfl_c _
      · rfl
    have hfr_r (s0 : Worker.State) : (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.running = s0.running := by
      unfold Worker.flushReady
      split
      · exact hfl_r _
      · rfl
    have hli_c (s0 : Worker.State) : (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
      unfold Worker.list; split <;> simp [Worker.call]
    have hli_fn (s0 : Worker.State) : (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.finish = s0.finish := by
      unfold Worker.list; split <;> simp [Worker.call]
    have hli_r (s0 : Worker.State) : (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.running = s0.running := by
      unfold Worker.list; split <;> simp [Worker.call]
    -- Helper: at `m ≥ m_ready`, any new entry has `since_ms = horizon` and `salt = some salt₀` so it cannot be `OldCallEntry`!
    -- Even better: show `¬OldCallEntry` directly from `leased`/`waiting` at `m_d2`, and inductively for `m ≥ m_ready`!
    have hnot_old_at_horizon : ∀ id, ¬OldCallEntry cfg horizon salt₀ id horizon := by
      intro id hold
      have h1 := hold.1
      have h2 := hfits.2.2.1; have h3 := hfits.2.2.2.1
      omega
    intro m hm
    induction m, hm using le_induction with
    | base =>
      obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hev_d2
      refine ⟨?_, ?_, ?_⟩
      · intro cl hcl
        rcases (hor m_ready).1 cl hcl with hold | hpost
        · exfalso
          rw [hstate] at hcl
          simp only [Worker.step, Worker.tick, hli_c, hfl_c] at hcl
          have hcl_ex : cl ∈ (Worker.expire cfg ((r.state m_d2).state ()) horizon).claims := by
            split at hcl <;> exact hcl
          have hle := (List.mem_filter.mp hcl_ex).2
          rw [old_not_leased hfits hold.1] at hle; cases hle
        · exact hpost
      · intro fn hfn
        rcases (hor m_ready).2.2.1 fn hfn with hold | hpost
        · exfalso
          rcases fn with ⟨fid, ft⟩
          rw [hstate] at hfn
          simp only [Worker.step, Worker.tick, hli_fn] at hfn
          let s1 : Worker.State := { Worker.expire cfg ((r.state m_d2).state ()) horizon with now_ms := horizon, salt := some salt₀ }
          let s2 : Worker.State := if Worker.waiting cfg s1.finish horizon then s1 else Worker.unsent s1
          have hfn' : (Worker.flush (Q := Q) (A := A) (W := W) cfg s2).1.finish = some (fid, ft) := hfn
          unfold Worker.flush at hfn'
          split at hfn'
          · dsimp only [s2] at hfn'
            split at hfn'
            · next hw =>
              rw [hfn'] at hw
              rw [old_not_waiting hfits hold.1] at hw; cases hw
            · cases hfn'
          · simp only [Option.some.injEq, Prod.mk.injEq] at hfn'
            have hs2_now : s2.now_ms = horizon := by dsimp only [s2]; split <;> rfl
            have hft : ft = horizon := hfn'.2.symm.trans hs2_now
            exact hnot_old_at_horizon fid (hft ▸ hold)
        · exact hpost
      · intro a ha
        rcases (hor m_ready).2.2.2 a ha with hold | hpost
        · exfalso
          rw [hstate] at ha
          simp only [Worker.step, Worker.tick, hli_r, hfl_r] at ha
          have ha_ex : a ∈ (Worker.expire cfg ((r.state m_d2).state ()) horizon).running := by
            split at ha <;> exact ha
          have hle := (List.mem_filter.mp ha_ex).2
          rw [old_not_leased hfits hold] at hle; cases hle
        · exact hpost
    | succ m hm ih =>
      have hm0 : n₀ ≤ m := by omega
      have hnow_m := (hnow_salt m hm).1
      have hsame_next : (r.state (m + 1)).state () = (r.state m).state () →
          (∀ cl ∈ ((r.state (m + 1)).state ()).claims, PostCallOrigin r n₀ salt₀ (m + 1) cl.1 cl.2) ∧
          (∀ fn, ((r.state (m + 1)).state ()).finish = some fn →
            ((r.state (m + 1)).state ()).sent ≠ [] ∧ PostCallOrigin r n₀ salt₀ (m + 1) fn.1 fn.2) ∧
          (∀ a ∈ ((r.state (m + 1)).state ()).running,
            ∃ m_s e run w, n₀ ≤ m_s ∧ m_s < m + 1 ∧ r.event m_s = some (.deliver e) ∧
              Effect.emit (Worker.Out.run run a.lease cfg.attempt_ms w) ∈ (Worker.step cfg ((r.state m_s).state ()) e.msg).2 ∧
              run.job = a.id) := by
        intro heq; rw [heq]
        exact ⟨fun cl h => postCallOrigin_mono hsteady (ih.1 cl h),
          fun fn h => ⟨(ih.2.1 fn h).1, postCallOrigin_mono hsteady (ih.2.1 fn h).2⟩,
          fun a h => by obtain ⟨m_s, e, run, w, h1, h2, h3, h4, h5⟩ := ih.2.2 a h
                        exact ⟨m_s, e, run, w, h1, Nat.lt_succ_of_lt h2, h3, h4, h5⟩⟩
      cases hev : r.event m with
      | none => exact hsame_next (by rw [System.Run.step_none hev])
      | some ev =>
        have hst := System.Run.step_some hev
        cases ev with
        | input _ => exact hsame_next (by rw [SysState.step_input.mp hst])
        | output _ => exact hsame_next (by rw [(SysState.step_output.mp hst).2])
        | drop e => exact absurd hev ((hsteady.1 m hm0).2.2.1 e)
        | duplicate e => exact absurd hev ((hsteady.1 m hm0).2.2.2 e)
        | crash i => cases i; exact absurd hev (hsteady.1 m hm0).1
        | restart => exact absurd hev (hsteady.1 m hm0).2.1
        | tick _ => exact hsame_next (by rw [SysState.step_tick.mp hst])
        | timeout i _ =>
          cases i; obtain ⟨-, hmem, -⟩ := SysState.step_timeout.mp hst
          rw [worker_timers_nil m] at hmem; cases hmem
        | start i =>
          cases i; have hdown := (SysState.step_start.mp hst).1; simp [hup m hm] at hdown
        | deliver e =>
          obtain ⟨hmem, hstate, -, -⟩ := worker_deliver_state hev
          -- Every new entry created at `m ≥ m_ready` has `since_ms = horizon` (or `m_s = m ≥ n₀`), so `OldCallEntry` is impossible!
          refine ⟨?_, ?_, ?_⟩
          · intro cl hcl
            rcases (hor (m + 1)).1 cl hcl with hold | hpost
            · exfalso
              by_cases hprev : cl ∈ ((r.state m).state ()).claims
              · obtain ⟨m_c, _, _, k, hm_c0, hm_clt, _, _, _, _, _, _, hcn, hklt⟩ := ih.1 cl hprev
                exact hold.2 k (Nat.lt_trans hklt (hsteady.2 m)) hcn
              · -- `cl` was added at step `m`, so `cl.2 = horizon`!
                rw [hstate] at hcl
                cases hmsg : e.msg with
                | tick now_ms salt =>
                  rw [hmsg] at hcl
                  simp only [Worker.step, Worker.tick, hli_c, hfl_c] at hcl
                  have : cl ∈ (Worker.expire cfg ((r.state m).state ()) now_ms).claims := by
                    split at hcl <;> exact hcl
                  exact hprev (List.mem_filter.mp this).1
                | ran _ _ _ =>
                  rw [hmsg] at hcl
                  simp only [Worker.step, Worker.ran] at hcl
                  split at hcl
                  · rw [hfr_c] at hcl; exact hprev hcl
                  · rw [hfr_c] at hcl; exact hprev hcl
                | submit _ => rw [hmsg] at hcl; exact hprev hcl
                | store rep =>
                  rw [hmsg] at hcl
                  have hfn_c (s0 : Worker.State) : (Worker.finished (Q := Q) cfg s0 rep).1.claims = s0.claims := by
                    unfold Worker.finished; split
                    · split
                      · rfl
                      · exact hfr_c _
                    · exact hfr_c _
                  have hcn_new (s0 : Worker.State) (hnow0 : s0.now_ms = horizon)
                      (hmem0 : cl ∈ (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.claims) :
                      cl ∈ s0.claims ∨ cl.2 = horizon := by
                    unfold Worker.claimNext at hmem0; split at hmem0
                    · split at hmem0
                      · exact .inl hmem0
                      · simp only [List.mem_append, List.mem_singleton] at hmem0
                        rcases hmem0 with h | rfl
                        · exact .inl h
                        · exact .inr hnow0
                    · exact .inl hmem0
                  simp only [Worker.step, Worker.stored, hfn_c] at hcl
                  let s_cl := (Worker.claimed (Q := Q) cfg ((r.state m).state ()) rep).1
                  have hs_cl_now : s_cl.now_ms = horizon := by
                    dsimp only [s_cl]; unfold Worker.claimed; split
                    · have hcn_n (s0 : Worker.State) : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.now_ms = s0.now_ms := by
                        unfold Worker.claimNext; split
                        · split <;> rfl
                        · rfl
                      dsimp only; rw [hcn_n]; unfold Worker.started; split <;> exact hnow_m
                    · exact hnow_m
                  have hcl_or : cl ∈ s_cl.claims ∨ cl.2 = horizon := by
                    unfold Worker.enlisted at hcl; split at hcl
                    · let s_mid : Worker.State := match rep.result with
                        | .committed (.inr (.due ids)) =>
                          { s_cl with listing := none, listed := Worker.chosen cfg s_cl ids, turn := s_cl.turn + 1 }
                        | _ => { s_cl with listing := none }
                      have hmid : s_mid.now_ms = horizon ∧ s_mid.claims = s_cl.claims := by
                        dsimp only [s_mid]; cases rep.result with
                        | committed a => cases a with | inl _ => exact ⟨hs_cl_now, rfl⟩ | inr a => cases a <;> exact ⟨hs_cl_now, rfl⟩
                        | failed _ | unknown => exact ⟨hs_cl_now, rfl⟩
                      have hcl_mid : cl ∈ (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s_mid).1.claims := hcl
                      rcases hcn_new s_mid hmid.1 hcl_mid with h | h
                      · exact .inl (hmid.2 ▸ h)
                      · exact .inr h
                    · exact .inl hcl
                  rcases hcl_or with hcl_cl | hcl_hz
                  · dsimp only [s_cl] at hcl_cl
                    unfold Worker.claimed at hcl_cl; split at hcl_cl
                    · next cl0 _ =>
                      let s_st := (Worker.started (Q := Q) (A := A) (W := W) cfg { (r.state m).state () with claims := ((r.state m).state ()).claims.erase cl0 } cl0.2 rep.result).1
                      have hst_n : s_st.now_ms = horizon := by dsimp only [s_st]; unfold Worker.started; split <;> exact hnow_m
                      have hst_c : s_st.claims = ((r.state m).state ()).claims.erase cl0 := by dsimp only [s_st]; unfold Worker.started; split <;> rfl
                      have hcl_st : cl ∈ (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s_st).1.claims := hcl_cl
                      rcases hcn_new s_st hst_n hcl_st with h | h
                      · rw [hst_c] at h; exact hprev (List.mem_of_mem_erase h)
                      · exact hnot_old_at_horizon cl.1 (h ▸ hold)
                    · exact hprev hcl_cl
                  · exact hnot_old_at_horizon cl.1 (hcl_hz ▸ hold)
            · exact hpost
          · intro fn hfn
            rcases (hor (m + 1)).2.2.1 fn hfn with hold | hpost
            · exfalso
              by_cases hprev : ((r.state m).state ()).finish = some fn
              · obtain ⟨-, m_f, _, _, k, _, _, _, _, _, _, _, _, hcn, hklt⟩ := ih.2.1 fn hprev
                exact hold.2 k (Nat.lt_trans hklt (hsteady.2 m)) hcn
              · -- `fn` was newly set at step `m`, so `fn.2 = horizon`!
                have hfl_new (s0 : Worker.State) (hnow0 : s0.now_ms = horizon)
                    (hf0 : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.finish = some fn) :
                    s0.finish = some fn ∨ fn.2 = horizon := by
                  unfold Worker.flush at hf0; split at hf0
                  · exact .inl hf0
                  · simp only [Option.some.injEq] at hf0; subst hf0; exact .inr hnow0
                have hfr_new (s0 : Worker.State) (hnow0 : s0.now_ms = horizon)
                    (hf0 : (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.finish = some fn) :
                    s0.finish = some fn ∨ fn.2 = horizon := by
                  unfold Worker.flushReady at hf0; split at hf0
                  · exact hfl_new s0 hnow0 hf0
                  · exact .inl hf0
                rw [hstate] at hfn
                cases hmsg : e.msg with
                | tick now_ms salt =>
                  rw [hmsg] at hfn
                  obtain ⟨ht, hs⟩ := hclean_net m (by omega) e hmem now_ms salt hmsg
                  subst now_ms; subst salt
                  simp only [Worker.step, Worker.tick, hli_fn] at hfn
                  let s1 : Worker.State := { Worker.expire cfg ((r.state m).state ()) horizon with now_ms := horizon, salt := some salt₀ }
                  let s2 : Worker.State := if Worker.waiting cfg s1.finish horizon then s1 else Worker.unsent s1
                  have hs2_now : s2.now_ms = horizon := by dsimp only [s2]; split <;> rfl
                  have hfn_s2 : (Worker.flush (Q := Q) (A := A) (W := W) cfg s2).1.finish = some fn := hfn
                  rcases hfl_new s2 hs2_now hfn_s2 with hs2_fn | hhz
                  · dsimp only [s2] at hs2_fn; split at hs2_fn
                    · exact hprev hs2_fn
                    · cases hs2_fn
                  · exact hnot_old_at_horizon fn.1 (hhz ▸ hold)
                | ran id lease reply =>
                  rw [hmsg] at hfn
                  simp only [Worker.step, Worker.ran] at hfn
                  split at hfn
                  · rcases hfr_new _ (by exact hnow_m) hfn with h | h
                    · exact hprev h
                    · exact hnot_old_at_horizon fn.1 (h ▸ hold)
                  · rcases hfr_new _ (by exact hnow_m) hfn with h | h
                    · exact hprev h
                    · exact hnot_old_at_horizon fn.1 (h ▸ hold)
                | submit _ => rw [hmsg] at hfn; exact hprev hfn
                | store rep =>
                  rw [hmsg] at hfn
                  simp only [Worker.step, Worker.stored] at hfn
                  let s_cl := (Worker.claimed (Q := Q) cfg ((r.state m).state ()) rep).1
                  let s_en := (Worker.enlisted (Q := Q) cfg s_cl rep).1
                  have hs_en_now : s_en.now_ms = horizon := by
                    have hcn_n (s0 : Worker.State) : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.now_ms = s0.now_ms := by
                      unfold Worker.claimNext; split
                      · split <;> rfl
                      · rfl
                    have hs_cl_n : s_cl.now_ms = horizon := by
                      dsimp only [s_cl]; unfold Worker.claimed; split
                      · dsimp only; rw [hcn_n]; unfold Worker.started; split <;> exact hnow_m
                      · exact hnow_m
                    dsimp only [s_en]; unfold Worker.enlisted; split
                    · rw [hcn_n]; cases rep.result with
                      | committed a => cases a with | inl _ => exact hs_cl_n | inr a => cases a <;> exact hs_cl_n
                      | failed _ | unknown => exact hs_cl_n
                    · exact hs_cl_n
                  have hs_en_fn : s_en.finish = ((r.state m).state ()).finish := by
                    have hcn_fn (s0 : Worker.State) : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.finish = s0.finish := by
                      unfold Worker.claimNext; split
                      · split <;> rfl
                      · rfl
                    have hs_cl_fn : s_cl.finish = ((r.state m).state ()).finish := by
                      dsimp only [s_cl]; unfold Worker.claimed; split
                      · dsimp only; rw [hcn_fn]; unfold Worker.started; split <;> rfl
                      · rfl
                    dsimp only [s_en]; unfold Worker.enlisted; split
                    · rw [hcn_fn]; cases rep.result with
                      | committed a => cases a with | inl _ => exact hs_cl_fn | inr a => cases a <;> exact hs_cl_fn
                      | failed _ | unknown => exact hs_cl_fn
                    · exact hs_cl_fn
                  have hfn_en : (Worker.finished (Q := Q) cfg s_en rep).1.finish = some fn := hfn
                  unfold Worker.finished at hfn_en; split at hfn_en
                  · split at hfn_en
                    · cases hfn_en
                    · rcases hfr_new _ (by exact hs_en_now) hfn_en with h | h
                      · cases h
                      · exact hnot_old_at_horizon fn.1 (h ▸ hold)
                  · rcases hfr_new _ hs_en_now hfn_en with h | h
                    · exact hprev (hs_en_fn ▸ h)
                    · exact hnot_old_at_horizon fn.1 (h ▸ hold)
            · exact hpost
          · intro a ha
            by_cases hprev : a ∈ ((r.state m).state ()).running
            · obtain ⟨m_s, e', run, w, h1, h2, h3, h4, h5⟩ := ih.2.2 a hprev
              exact ⟨m_s, e', run, w, h1, Nat.lt_succ_of_lt h2, h3, h4, h5⟩
            · -- `a` was newly added at step `m ≥ m_ready ≥ n₀`!
              rw [hstate] at ha
              cases hmsg : e.msg with
              | tick now_ms salt =>
                rw [hmsg] at ha
                simp only [Worker.step, Worker.tick, hli_r, hfl_r] at ha
                have : a ∈ (Worker.expire cfg ((r.state m).state ()) now_ms).running := by
                  split at ha <;> exact ha
                exact absurd (List.mem_filter.mp this).1 hprev
              | ran _ _ _ =>
                rw [hmsg] at ha
                simp only [Worker.step, Worker.ran] at ha
                split at ha
                · rw [hfr_r] at ha; exact absurd (List.mem_filter.mp ha).1 hprev
                · rw [hfr_r] at ha; exact absurd (List.mem_filter.mp ha).1 hprev
              | submit _ => rw [hmsg] at ha; exact absurd ha hprev
              | store rep =>
                rw [hmsg] at ha
                have hfn_r (s0 : Worker.State) : (Worker.finished (Q := Q) cfg s0 rep).1.running = s0.running := by
                  unfold Worker.finished; split
                  · split
                    · rfl
                    · exact hfr_r _
                  · exact hfr_r _
                have hcn_r (s0 : Worker.State) : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.running = s0.running := by
                  unfold Worker.claimNext; split
                  · split <;> rfl
                  · rfl
                have hen_r (s0 : Worker.State) : (Worker.enlisted (Q := Q) cfg s0 rep).1.running = s0.running := by
                  unfold Worker.enlisted; split
                  · rw [hcn_r]; cases rep.result with
                    | committed a => cases a with | inl _ => rfl | inr a => cases a <;> rfl
                    | failed _ | unknown => rfl
                  · rfl
                simp only [Worker.step, Worker.stored, hfn_r, hen_r] at ha
                unfold Worker.claimed at ha; split at ha
                · next cl0 hfind =>
                  dsimp only at ha
                  rw [hcn_r] at ha
                  unfold Worker.started at ha; split at ha
                  · next j hres =>
                    simp only [List.mem_append, List.mem_singleton] at ha
                    rcases ha with ha | rfl
                    · exact absurd ha hprev
                    · refine ⟨m, e, j.run, j.work, hm0, Nat.lt_succ_self m, hev, ?_, rfl⟩
                      rw [hmsg]; simp only [Worker.step, Worker.stored, List.mem_append]
                      left; left; unfold Worker.claimed; rw [hfind]
                      apply List.mem_append_left
                      unfold Worker.started; rw [hres]; simp [Worker.attempt]
                  · exact absurd ha hprev
                · exact absurd ha hprev
  -- Now construct `m_quiet ≥ max m_ready n` such that EVERY worker store call emitted in `[n₀, m_ready)`
  -- with `salt' = some salt₀` has its unique committed reply delivered BEFORE `m_quiet` AND is `Gone` for all `m ≥ m_quiet`!
  have hsingle_bound : ∀ (m_c : Nat) (e : Envelope (Worker.sig Q A W R)) (effs : List (Worker.Eff Q A W R)),
      n₀ ≤ m_c → r.event m_c = some (.deliver e) →
      ((r.state (m_c + 1)).state ()).salt = some salt₀ →
      (∀ eff ∈ effs, eff ∈ (Worker.step cfg ((r.state m_c).state ()) e.msg).2) →
      ∃ M, ∀ c, Effect.emit (Worker.Out.store c) ∈ effs → c.request.isRight →
        ∃ m_ans m_del a, m_c < m_ans ∧ m_ans < m_del ∧ m_del < M ∧
          r.event m_del = some (.deliver ⟨none, (), .store ⟨c.id, .committed a⟩⟩) ∧
          (∀ m, M ≤ m → ∀ w ∈ (store m).worlds, Gone c.id w) := by
    intro m_c e effs hm_c hev hsalt hsub
    induction effs with
    | nil => exact ⟨0, fun _ h => nomatch h⟩
    | cons eff rest ih =>
      obtain ⟨M_rest, hrest⟩ := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
      cases eff with
      | emit out =>
        cases out with
        | store c0 =>
          by_cases hr0 : c0.request.isRight
          · obtain ⟨m_out, m_ans, a0, hm_out, hm_ans, hev_out, hev_ans, hgone_out, huniq, -, -, -⟩ :=
              fresh_call_post_n0 hfair hstore hsteady hsalt_pos hsalt_pre hcommits hm_c hev hsalt
                (hsub _ List.mem_cons_self) hr0
            obtain ⟨m_del, hm_del, hev_del⟩ := input_delivered hfair hsteady (by omega) hev_ans
            have hgone_after : ∀ m, m_ans + 1 ≤ m → ∀ w ∈ (store m).worlds, Gone c0.id w := by
              have hpost := committed_call_post hstore hm_ans hev_out hgone_out huniq hev_ans
                (P := fun _ _ => True)
                (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
                (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
              intro m hm w hw
              exact hpost.2 m hm w hw w (Db.expand_self w _)
            refine ⟨max (m_del + 1) M_rest, fun c hc hrc => ?_⟩
            rcases List.mem_cons.mp hc with heq | hmem
            · cases heq
              exact ⟨m_ans, m_del, a0, by omega, hm_del, by omega, hev_del,
                fun m hm => hgone_after m (by omega)⟩
            · obtain ⟨ma, md, a', h1, h2, h3, h4, h5⟩ := hrest c hmem hrc
              exact ⟨ma, md, a', h1, h2, by omega, h4, fun m hm => h5 m (by omega)⟩
          · refine ⟨M_rest, fun c hc hrc => ?_⟩
            rcases List.mem_cons.mp hc with heq | hmem
            · cases heq; exact absurd hrc hr0
            · exact hrest c hmem hrc
        | run _ _ _ _ =>
          refine ⟨M_rest, fun c hc hrc => ?_⟩
          rcases List.mem_cons.mp hc with heq | hmem
          · cases heq
          · exact hrest c hmem hrc
      | send _ _ | after _ _ | cancel _ | stop =>
        refine ⟨M_rest, fun c hc hrc => ?_⟩
        rcases List.mem_cons.mp hc with heq | hmem
        · cases heq
        · exact hrest c hmem hrc
  have hall_pre : ∀ bound, ∃ M, max m_ready n ≤ M ∧
      ∀ m_c e c, n₀ ≤ m_c → m_c < bound → r.event m_c = some (.deliver e) →
        ((r.state (m_c + 1)).state ()).salt = some salt₀ →
        Effect.emit (Worker.Out.store c) ∈ (Worker.step cfg ((r.state m_c).state ()) e.msg).2 →
        c.request.isRight →
        ∃ m_del a, m_c < m_del ∧ m_del < M ∧
          r.event m_del = some (.deliver ⟨none, (), .store ⟨c.id, .committed a⟩⟩) ∧
          (∀ m, M ≤ m → ∀ w ∈ (store m).worlds, Gone c.id w) := by
    intro bound
    induction bound with
    | zero => exact ⟨max m_ready n, Nat.le_refl _, fun _ _ _ _ h => nomatch h⟩
    | succ b ih =>
      obtain ⟨M_prev, hM_prev, hprev⟩ := ih
      by_cases hbn0 : n₀ ≤ b
      · cases hev : r.event b with
        | none =>
          refine ⟨M_prev, hM_prev, fun m_c e c h1 h2 hev' => ?_⟩
          have hlt : m_c < b := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h2) (fun h => by rw [h, hev] at hev'; cases hev')
          exact hprev m_c e c h1 hlt hev'
        | some ev =>
          cases ev with
          | deliver e0 =>
            by_cases hsb : ((r.state (b + 1)).state ()).salt = some salt₀
            · obtain ⟨Mb, hMb⟩ := hsingle_bound b e0 _ hbn0 hev hsb (fun _ h => h)
              refine ⟨max M_prev Mb, by omega, fun m_c e c h1 h2 hev' hsalt hc hr => ?_⟩
              by_cases heqb : m_c = b
              · subst heqb
                rw [hev] at hev'; cases hev'
                obtain ⟨ma, md, a', h1', h2', h3', h4', h5'⟩ := hMb c hc hr
                exact ⟨md, a', by omega, by omega, h4', fun m hm => h5' m (by omega)⟩
              · obtain ⟨md, a', h1', h2', h3', h4'⟩ := hprev m_c e c h1 (by omega) hev' hsalt hc hr
                exact ⟨md, a', h1', by omega, h3', fun m hm => h4' m (by omega)⟩
            · refine ⟨M_prev, hM_prev, fun m_c e c h1 h2 hev' hsalt => ?_⟩
              have hlt : m_c < b := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h2) (fun h => by subst h; exact hsb hsalt)
              exact hprev m_c e c h1 hlt hev' hsalt
          | input _ | output _ | crash _ | start _ | restart | drop _ | duplicate _ | timeout _ _ | tick _ =>
            refine ⟨M_prev, hM_prev, fun m_c e c h1 h2 hev' => ?_⟩
            have hlt : m_c < b := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h2) (fun h => by rw [h, hev] at hev'; cases hev')
            exact hprev m_c e c h1 hlt hev'
      · refine ⟨M_prev, hM_prev, fun m_c e c h1 h2 => ?_⟩
        exact hprev m_c e c h1 (by omega)
  obtain ⟨m_quiet, hm_qge, hpre_all⟩ := hall_pre m_ready
  have hmust_be_ge_ready : ∀ m, m_quiet ≤ m → ∀ id since_ms,
      PostCallOrigin r n₀ salt₀ m id since_ms →
      (∀ m_c e c, m_ready ≤ m_c → m_c < m → r.event m_c = some (.deliver e) →
        Effect.emit (Worker.Out.store c) ∈ (Worker.step cfg ((r.state m_c).state ()) e.msg).2 →
        c.request.isRight → c.id = id → since_ms = horizon → False) →
      (∀ cl ∈ ((r.state m).state ()).claims, cl.1 ≠ id) ∧
      ((r.state m).state ()).listing.map (·.1) ≠ some id ∧
      ((r.state m).state ()).finish.map (·.1) ≠ some id := by
    intro m hm id since_ms hpo hno_ge
    obtain ⟨m_c, e, c, k, hm_c0, hm_clt, hev_c, hsalt_c, hc_mem, hrc, hcid, hnow_c, hcn, hklt⟩ := hpo
    by_cases hlt_r : m_c < m_ready
    · obtain ⟨m_del, a', h1, h2, hdel, _⟩ := hpre_all m_c e c hm_c0 hlt_r hev_c hsalt_c hc_mem hrc
      rw [hcid, hcn] at hdel
      -- Need `k < ((r.state (m_c + 1)).state ()).nextCall`
      obtain ⟨-, hstate_c, -, -⟩ := worker_deliver_state hev_c
      obtain ⟨-, hnum, -⟩ := (Worker.step_calls_numbered (cfg := cfg) ((r.state m_c).state ()) e.msg).1
      obtain ⟨k', -, hk'hi, hc'id⟩ := hnum c hc_mem
      rw [← hstate_c, hsalt_c] at hc'id
      rw [← hstate_c] at hk'hi
      simp only [Option.getD_some] at hc'id
      have hk_eq : k = k' := by
        have h1' : Worker.callNumber salt₀ k = Worker.callNumber salt₀ k' := by rw [← hcn, ← hcid, hc'id]
        have hklt64 : k < 2 ^ 64 := Nat.lt_trans hklt (hsteady.2 m)
        have hk'lt64 : k' < 2 ^ 64 := Nat.lt_trans hk'hi (hsteady.2 (m_c + 1))
        refine Classical.byContradiction fun hne => ?_
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · exact callNumber_ne_of_lt h hk'lt64 h1'
        · exact callNumber_ne_of_lt h hklt64 h1'.symm
      subst hk_eq
      have hclr := call_cleared_after_delivery hstore hsteady hclock hsalt_pos hsalt_post hsalt_pre hm_c0 h1 hk'hi hdel m (by omega)
      rw [← hcn] at hclr
      exact hclr
    · exfalso
      have hge_r : m_ready ≤ m_c := Nat.le_of_not_lt hlt_r
      have hnow_hz : since_ms = horizon := hnow_c.trans (hnow_salt (m_c + 1) (by omega)).1
      exact hno_ge m_c e c hge_r hm_clt hev_c hc_mem hrc hcid hnow_hz
  refine ⟨⟨m_ready, m_quiet, hm_n0, by omega, by omega, hup,
    fun m hm => (hnow_salt m hm).1, fun m hm => (hnow_salt m hm).2,
    fun m hm => hclean_net m (by omega),
    fun m hm => hinf_t m (by omega),
    fun m_c e c h1 h2 h3 h4 h5 h6 m hm => by
      obtain ⟨_, _, _, _, _, hgone⟩ := hpre_all m_c e c h1 h2 h3 h4 h5 h6
      exact hgone m hm,
    ?_, ?_, ?_, fun m hm => (hno_old m hm).2.2⟩⟩
  · -- claims
    intro m hm cl hcl
    have hpo := (hno_old m (by omega)).1 cl hcl
    refine Classical.byContradiction fun hnot => ?_
    have hclr := hmust_be_ge_ready m hm cl.1 cl.2 hpo (fun m_c e c h1 h2 h3 h4 h5 h6 h7 =>
      hnot ⟨h7, m_c, e, c, h1, h2, h3, h4, h5, h6⟩)
    exact hclr.1 cl hcl rfl
  · -- finish
    intro m hm fn hfn
    obtain ⟨hsent, hpo⟩ := (hno_old m (by omega)).2.1 fn hfn
    refine Classical.byContradiction fun hnot => ?_
    have hclr := hmust_be_ge_ready m hm fn.1 fn.2 hpo (fun m_c e c h1 h2 h3 h4 h5 h6 h7 =>
      hnot ⟨h7, hsent, m_c, e, c, h1, h2, h3, h4, h5, h6⟩)
    exact hclr.2.2 (by rw [hfn]; rfl)
  · -- listing
    intro m hm li hli hwait
    rcases (origin_inv hstore hsteady hclock hsalt_pos hsalt_post hsalt_pre m).2.1 li hli with hold | hpo
    · rw [old_not_waiting hfits hold.1] at hwait; cases hwait
    · refine Classical.byContradiction fun hnot => ?_
      have hclr := hmust_be_ge_ready m hm li.1 li.2 hpo (fun m_c e c h1 h2 h3 h4 h5 h6 h7 =>
        hnot ⟨h7, m_c, e, c, h1, h2, h3, h4, h5, h6⟩)
      exact hclr.2.1 (by rw [hli]; rfl)

/-- Whenever `Worker.list` fires a `.due` call at `m_due ≥ Q.m_quiet`, every `HighClaim` for job `k`
is `Gone` from all worlds at `m_ans_due` (the step where that `.due` call commits). -/
private theorem highClaims_gone_at_due {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)} (hfair : r.Fair)
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {n₀ salt₀ wait_ms n : Nat} {horizon k : Int64} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.event m = some (.input (.tick t salt)) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.event m = some (.input (.tick t salt)) → salt ≠ salt₀)
    (hcommits : StoreCommits r n₀ wait_ms)
    (qr : QuietRegime r store n₀ salt₀ n horizon)
    {m_due m_ans_due : Nat} {e_due : Envelope (Worker.sig Q A W R)}
    {c_due : Db.Call (Q ⊕ Req)} {lim : Nat}
    (hm_due : qr.m_quiet ≤ m_due)
    (hev_due : r.event m_due = some (.deliver e_due))
    (he_msg : e_due.msg = .tick horizon salt₀)
    (hc_due : Effect.emit (Worker.Out.store c_due) ∈ (Worker.step cfg ((r.state m_due).state ()) e_due.msg).2)
    (_hreq_due : c_due.request = .inr (.due horizon lim))
    (hm_ans : m_due < m_ans_due)
    (hno_rep_due : ∀ j rep, j < m_ans_due → r.event j = some (.input (.store rep)) → rep.id ≠ c_due.id)
    (hlisting_due : ((r.state (m_due + 1)).state ()).listing = some (c_due.id, horizon))
    (hlisted_due : ((r.state (m_due + 1)).state ()).listed = [])
    (hno_wait_claims : ((r.state m_due).state ()).claims.any (fun cl => Worker.waiting cfg (some cl) horizon) = false) :
    ∀ id, IsHighClaimId r horizon k id → ∀ w ∈ (store m_ans_due).worlds, Gone id w := by
  -- First, show that from `m_due + 1` to `m_ans_due`, `listing = some (c_due.id, horizon)` and `listed = []`,
  -- and NO `store` reply for `c_due.id` can be in `net`!
  have hno_store_net : ∀ (cid M : Nat),
      (∀ j rep, j < M → r.event j = some (.input (.store rep)) → rep.id ≠ cid) →
      ∀ m, m ≤ M → ∀ e ∈ (r.state m).net, ∀ rep, e.msg = .store rep → rep.id ≠ cid := by
    intro cid M hno_rep m hm
    induction m with
    | zero =>
      rw [r.init]; simp [SysState.init, SysState.startActor, SysState.settle, SysState.performAll,
        SysState.blank, Worker.system, Worker.actor]
    | succ m ih =>
      have ih' := ih (by omega)
      cases hev : r.event m with
      | none => rw [System.Run.step_none hev]; exact ih'
      | some ev =>
        have hst := System.Run.step_some hev
        cases ev with
        | input x =>
          intro e he rep hmsg
          rw [SysState.step_input.mp hst] at he
          simp only [List.mem_append, List.mem_singleton] at he
          rcases he with he | rfl
          · exact ih' e he rep hmsg
          · cases x with
            | store rep' => cases hmsg; exact hno_rep m rep (by omega) hev
            | tick _ _ | ran _ _ _ | submit _ => cases hmsg
        | output _ => rw [(SysState.step_output.mp hst).2]; exact ih'
        | drop _ => intro e he; exact ih' e (List.mem_of_mem_erase ((SysState.step_drop.mp hst).2.2 ▸ he))
        | tick _ => rw [SysState.step_tick.mp hst]; exact ih'
        | timeout i _ =>
          cases i; obtain ⟨-, hmem, -⟩ := SysState.step_timeout.mp hst
          rw [worker_timers_nil m] at hmem; cases hmem
        | crash i => cases i; intro e he; exact ih' e ((worker_crash_state hev).2.1 e he)
        | start i => cases i; rw [(worker_start_state hev).2.1]; exact ih'
        | restart => rw [(worker_restart_state hev).2.1]; simp
        | deliver e0 =>
          intro e he
          exact ih' e (List.mem_of_mem_erase ((worker_deliver_state hev).2.2.1 ▸ he))
        | duplicate e0 =>
          rw [(worker_duplicate_state hev).2.2.1]; exact ih'
  have hno_due_net := hno_store_net c_due.id m_ans_due hno_rep_due
  have hqr_n0 : n₀ ≤ qr.m_ready := qr.hm_n0
  have hqr_rq : qr.m_ready ≤ qr.m_quiet := qr.hm_rq
  have hstay_listed : ∀ m, m_due + 1 ≤ m → m ≤ m_ans_due →
      ((r.state m).state ()).listing = some (c_due.id, horizon) ∧
      ((r.state m).state ()).listed = [] := by
    intro m hm hle
    induction m, hm using le_induction with
    | base => exact ⟨hlisting_due, hlisted_due⟩
    | succ m hm ih =>
      have ih' := ih (by omega)
      have hm0 : n₀ ≤ m := by omega
      cases hev : r.event m with
      | none => rw [System.Run.step_none hev]; exact ih'
      | some ev =>
        have hst := System.Run.step_some hev
        cases ev with
        | input _ => rw [SysState.step_input.mp hst]; exact ih'
        | output _ => rw [(SysState.step_output.mp hst).2]; exact ih'
        | drop e => exact absurd hev ((hsteady.1 m hm0).2.2.1 e)
        | duplicate e => exact absurd hev ((hsteady.1 m hm0).2.2.2 e)
        | crash i => cases i; exact absurd hev (hsteady.1 m hm0).1
        | restart => exact absurd hev (hsteady.1 m hm0).2.1
        | tick _ => rw [SysState.step_tick.mp hst]; exact ih'
        | timeout i _ =>
          cases i; obtain ⟨-, hmem, -⟩ := SysState.step_timeout.mp hst
          rw [worker_timers_nil m] at hmem; cases hmem
        | start i =>
          cases i; have hdown := (SysState.step_start.mp hst).1; simp [qr.hup m (by omega)] at hdown
        | deliver e =>
          obtain ⟨hmem, hstate, -, -⟩ := worker_deliver_state hev
          rw [hstate]
          have hfl_ll (s0 : Worker.State) :
              (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing ∧
              (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.listed = s0.listed := by
            unfold Worker.flush; split <;> simp [Worker.call]
          have hfr_ll (s0 : Worker.State) :
              (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing ∧
              (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.listed = s0.listed := by
            unfold Worker.flushReady
            split
            · exact hfl_ll _
            · exact ⟨rfl, rfl⟩
          cases hmsg : e.msg with
          | tick t salt =>
            obtain ⟨ht, hs⟩ := qr.hticks_net m (by omega) e hmem t salt hmsg
            subst t; subst salt
            have hwait_li : Worker.waiting cfg (some (c_due.id, horizon)) horizon = true :=
              horizon_waiting_true hfits
            simp only [Worker.step, Worker.tick]
            let s1 : Worker.State := { Worker.expire cfg ((r.state m).state ()) horizon with now_ms := horizon, salt := some salt₀ }
            let s2 : Worker.State := if Worker.waiting cfg s1.finish horizon then s1 else Worker.unsent s1
            have hs2_ll : s2.listing = some (c_due.id, horizon) ∧ s2.listed = [] ∧ s2.now_ms = horizon := by
              dsimp only [s2]; split <;> exact ⟨ih'.1, ih'.2, rfl⟩
            have hfl_now : (Worker.flush (Q := Q) (A := A) (W := W) cfg s2).1.now_ms = horizon := by
              unfold Worker.flush
              split
              · exact hs2_ll.2.2
              · simp [Worker.call, hs2_ll.2.2]
            have hfl_s2 := hfl_ll s2
            have hli_s2 : (Worker.flush (Q := Q) (A := A) (W := W) cfg s2).1.listing = some (c_due.id, horizon) :=
              hfl_s2.1.trans hs2_ll.1
            have hls_s2 : (Worker.flush (Q := Q) (A := A) (W := W) cfg s2).1.listed = [] :=
              hfl_s2.2.trans hs2_ll.2.1
            unfold Worker.list
            rw [hli_s2, hfl_now, hwait_li]
            simp only [Bool.true_or, ↓reduceIte]
            exact ⟨hli_s2, hls_s2⟩
          | ran _ _ _ =>
            simp only [Worker.step, Worker.ran]
            split <;> exact ⟨(hfr_ll _).1.trans ih'.1, (hfr_ll _).2.trans ih'.2⟩
          | submit _ => exact ih'
          | store rep =>
            have hne : rep.id ≠ c_due.id := hno_due_net m (by omega) e hmem rep hmsg
            have hcl_ll : (Worker.claimed (Q := Q) cfg ((r.state m).state ()) rep).1.listing = some (c_due.id, horizon) ∧
                (Worker.claimed (Q := Q) cfg ((r.state m).state ()) rep).1.listed = [] := by
              unfold Worker.claimed; split
              · next cl0 _ =>
                have hst_ll (s0 : Worker.State) (t0 : Int64) :
                    (Worker.started (Q := Q) (A := A) (W := W) cfg s0 t0 rep.result).1.listing = s0.listing ∧
                    (Worker.started (Q := Q) (A := A) (W := W) cfg s0 t0 rep.result).1.listed = s0.listed := by
                  unfold Worker.started; split <;> exact ⟨rfl, rfl⟩
                have hcn_nil (s0 : Worker.State) (hl : s0.listed = []) :
                    (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1 = s0 := by
                  unfold Worker.claimNext; rw [hl]
                let s_st := (Worker.started (Q := Q) (A := A) (W := W) cfg
                  { (r.state m).state () with claims := ((r.state m).state ()).claims.erase cl0 } cl0.2 rep.result).1
                have hst_c := hst_ll { (r.state m).state () with claims := ((r.state m).state ()).claims.erase cl0 } cl0.2
                have hcn_eq : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s_st).1 = s_st :=
                  hcn_nil s_st (hst_c.2.trans ih'.2)
                dsimp only
                rw [hcn_eq]
                exact ⟨hst_c.1.trans ih'.1, hst_c.2.trans ih'.2⟩
              · exact ih'
            have hen_eq : (Worker.enlisted (Q := Q) cfg (Worker.claimed (Q := Q) cfg ((r.state m).state ()) rep).1 rep).1 =
                (Worker.claimed (Q := Q) cfg ((r.state m).state ()) rep).1 := by
              unfold Worker.enlisted
              rw [hcl_ll.1]
              have hne_opt : some c_due.id ≠ some rep.id := fun h => hne (Option.some.inj h).symm
              simp [hne_opt]
            have hfn_ll (s0 : Worker.State) :
                (Worker.finished (Q := Q) cfg s0 rep).1.listing = s0.listing ∧
                (Worker.finished (Q := Q) cfg s0 rep).1.listed = s0.listed := by
              unfold Worker.finished; split
              · split
                · exact ⟨rfl, rfl⟩
                · exact hfr_ll _
              · exact hfr_ll _
            simp only [Worker.step, Worker.stored]
            rw [(hfn_ll _).1, (hfn_ll _).2, hen_eq]
            exact hcl_ll
  -- Now prove no claim can be emitted at any `m ∈ [m_due, m_ans_due]`
  have hno_claim_between : ∀ m e c now_ms, m_due ≤ m → m ≤ m_ans_due →
      r.event m = some (.deliver e) →
      Effect.emit (Worker.Out.store c) ∈ (Worker.step cfg ((r.state m).state ()) e.msg).2 →
      c.request = .inr (.claim k now_ms) → False := by
    intro m e c now_ms hm1 hm2 hev hc hreq
    have hfl_no (s0 : Worker.State) : Effect.emit (Worker.Out.store c) ∈ (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).2 → False := by
      intro h; unfold Worker.flush at h; split at h
      · cases h
      · simp [Worker.call] at h; subst h; cases hreq
    have hli_no (s0 : Worker.State) : Effect.emit (Worker.Out.store c) ∈ (Worker.list (Q := Q) (A := A) (W := W) cfg s0).2 → False := by
      intro h; unfold Worker.list at h; split at h
      · cases h
      · simp [Worker.call] at h; subst h; cases hreq
    have hfr_no (s0 : Worker.State) : Effect.emit (Worker.Out.store c) ∈ (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).2 → False := by
      intro h; unfold Worker.flushReady at h; split at h
      · exact hfl_no _ h
      · cases h
    by_cases hmeq : m = m_due
    · subst hmeq
      rw [hev_due] at hev; cases hev
      rw [he_msg] at hc
      simp only [Worker.step, Worker.tick, List.mem_append] at hc
      rcases hc with hfl | hli
      · exact hfl_no _ hfl
      · exact hli_no _ hli
    · have hgt : m_due + 1 ≤ m := by omega
      obtain ⟨hli_m, hls_m⟩ := hstay_listed m hgt hm2
      cases hmsg : e.msg with
      | tick _ _ =>
        rw [hmsg] at hc; simp only [Worker.step, Worker.tick, List.mem_append] at hc
        rcases hc with h | h
        · exact hfl_no _ h
        · exact hli_no _ h
      | ran _ _ _ =>
        rw [hmsg] at hc; simp only [Worker.step, Worker.ran] at hc
        split at hc <;> exact hfr_no _ hc
      | submit _ =>
        rw [hmsg] at hc; simp [Worker.step, Worker.call] at hc; subst hc; cases hreq
      | store rep =>
        obtain ⟨hmem_e, -, -, -⟩ := worker_deliver_state hev
        have hne : rep.id ≠ c_due.id := hno_due_net m hm2 e hmem_e rep hmsg
        rw [hmsg] at hc; simp only [Worker.step, Worker.stored, List.mem_append] at hc
        rcases hc with (hcl | hen) | hfn
        · unfold Worker.claimed at hcl; split at hcl
          · next cl0 _ =>
            simp only [List.mem_append] at hcl
            rcases hcl with hst | hcn
            · unfold Worker.started at hst; split at hst
              · simp [Worker.attempt] at hst
              · cases hst
            · have hst_ls : (Worker.started (Q := Q) (A := A) (W := W) cfg
                  { (r.state m).state () with claims := ((r.state m).state ()).claims.erase cl0 } cl0.2 rep.result).1.listed = [] := by
                unfold Worker.started; split <;> exact hls_m
              unfold Worker.claimNext at hcn; rw [hst_ls] at hcn; cases hcn
          · cases hcl
        · have hcl_li : (Worker.claimed (Q := Q) cfg ((r.state m).state ()) rep).1.listing = some (c_due.id, horizon) := by
            unfold Worker.claimed; split
            · next cl0 _ =>
              have hst_ls : (Worker.started (Q := Q) (A := A) (W := W) cfg
                  { (r.state m).state () with claims := ((r.state m).state ()).claims.erase cl0 } cl0.2 rep.result).1.listed = [] := by
                unfold Worker.started; split <;> exact hls_m
              have hcn_nil (s0 : Worker.State) (hl : s0.listed = []) :
                  (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1 = s0 := by
                unfold Worker.claimNext; rw [hl]
              dsimp only; rw [hcn_nil _ hst_ls]; unfold Worker.started; split <;> exact hli_m
            · exact hli_m
          unfold Worker.enlisted at hen
          rw [hcl_li] at hen
          have hne_opt : some c_due.id ≠ some rep.id := fun h => hne (Option.some.inj h).symm
          simp [hne_opt] at hen
        · unfold Worker.finished at hfn; split at hfn
          · split at hfn
            · cases hfn
            · exact hfr_no _ hfn
          · exact hfr_no _ hfn
  -- Finally, check any `IsHighClaimId r horizon k id`
  intro id ⟨m_c, e_c, c, hev_c, hc_mem, ⟨now_c, hreq_c, hhi_c⟩, hcid⟩ w hw
  subst hcid
  have hpost_c := highClaim_salt_post_n0 hstore hfits hsteady hclock hsalt_pos hsalt_post hsalt_pre hc_mem ⟨now_c, hreq_c, hhi_c⟩
  have hsalt_c1 : ((r.state (m_c + 1)).state ()).salt = some salt₀ := by
    rw [(worker_deliver_state hev_c).2.1]; exact hpost_c.2.2
  have hright_c : c.request.isRight := by rw [hreq_c]; rfl
  by_cases hlt_r : m_c < qr.m_ready
  · exact qr.hpre_gone m_c e_c c hpost_c.1 hlt_r hev_c hsalt_c1 hc_mem hright_c m_ans_due (by omega) w hw
  · have hge_r : qr.m_ready ≤ m_c := Nat.le_of_not_lt hlt_r
    by_cases hlt_due : m_c < m_due
    · -- `c` was emitted at `m_c ∈ [m_ready, m_due)`, so its `now_ms = horizon`!
      obtain ⟨m_out_c, m_ans_c, a_c, hm_out_c, hm_ans_c, hev_out_c, hev_ans_c, hgone_out_c, huniq_c, hno_rep_c, -, -⟩ :=
        fresh_call_post_n0 hfair hstore hsteady hsalt_pos hsalt_pre hcommits hpost_c.1 hev_c hsalt_c1 hc_mem hright_c
      have hnow_mc : ((r.state m_c).state ()).now_ms = horizon := qr.hnow m_c hge_r
      obtain ⟨hnow_eq, -, hcl_in, -⟩ := step_claim_emits hc_mem hreq_c
      rw [hnow_mc] at hnow_eq hcl_in
      subst now_c
      have hlt_ans : m_ans_c < m_due := by
        refine Classical.byContradiction fun hge_ans => ?_
        have hstay := claims_stay_until_reply hsteady hclock hhi_c (by omega : n₀ ≤ m_c + 1) (by omega : m_c + 1 ≤ m_due)
          (qr.hup (m_c + 1) (by omega)) (by rw [(worker_deliver_state hev_c).2.1]; exact hcl_in)
          (fun j e rep hj1 hj2 hevj hmsgj =>
            hno_store_net c.id m_ans_c hno_rep_c j (by omega) e (worker_deliver_state hevj).1 rep hmsgj)
        have hany : (((r.state m_due).state ()).claims.any fun cl => Worker.waiting cfg (some cl) horizon) = true :=
          List.any_eq_true.mpr ⟨(c.id, horizon), hstay, horizon_waiting_true hfits⟩
        rw [hno_wait_claims] at hany; cases hany
      have hpost := committed_call_post hstore hm_ans_c hev_out_c hgone_out_c huniq_c hev_ans_c
        (P := fun _ _ => True)
        (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
        (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
      exact hpost.2 m_ans_due (by omega) w hw w (Db.expand_self w _)
    · by_cases hle_ans : m_c ≤ m_ans_due
      · exact absurd hreq_c (hno_claim_between m_c e_c c now_c (by omega) hle_ans hev_c hc_mem)
      · -- `m_ans_due < m_c`: `c` hasn't even been emitted yet at `m_ans_due`, so `Gone c.id` at `m_ans_due`!
        obtain ⟨-, hstate_c, -, -⟩ := worker_deliver_state hev_c
        obtain ⟨-, hnum, -⟩ := (Worker.step_calls_numbered (cfg := cfg) ((r.state m_c).state ()) e_c.msg).1
        obtain ⟨k_c, hk_lo, hk_hi, hcid_eq⟩ := hnum c hc_mem
        rw [← hstate_c, hsalt_c1] at hcid_eq
        rw [← hstate_c] at hk_hi
        simp only [Option.getD_some] at hcid_eq
        have hk_lt64 : k_c < 2 ^ 64 := Nat.lt_trans hk_hi (hsteady.2 (m_c + 1))
        have hmono := nextCall_mono hsteady (by omega : n₀ ≤ m_ans_due) (by omega : m_ans_due ≤ m_c)
        rw [hcid_eq]
        exact (post_n0_fresh_inv hstore hsteady hsalt_pos hsalt_pre m_ans_due (by omega)).2.1 w hw k_c
          (Nat.le_trans hmono hk_lo) hk_lt64

end SteadyReady

section ListingProgress

variable {Q A W R : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R]
variable {D S E : Type} {cfg : Worker.Config R} {q : Queue W} {app : Handler Q A}
variable {clients : Outside (Worker.sig Q A W R) D} {dbcfg : Db.Config} {start : Db}
variable {svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E} {event : Q → Option E}
variable {ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx app.ids)}
variable {env : EnvModel (Worker.sig Q A W R)}

private theorem exists_min {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ k < n, ¬P k := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases hlt : ∃ k < n, P k
    · obtain ⟨k, hk, hpk⟩ := hlt
      exact ih k hk hpk
    · exact ⟨n, hn, fun k hk hpk => hlt ⟨k, hk, hpk⟩⟩

private theorem net_mem_prev {r : Run cfg env} {m : Nat} {e : Envelope (Worker.sig Q A W R)}
    (hmem : e ∈ (r.state (m + 1)).net) :
    e ∈ (r.state m).net ∨ ∃ x, r.event m = some (.input x) ∧ e = ⟨none, (), x⟩ := by
  cases hev : r.event m with
  | none => left; rw [System.Run.step_none hev] at hmem; exact hmem
  | some ev =>
    have hst := System.Run.step_some hev
    cases ev with
    | input x =>
      rw [SysState.step_input.mp hst] at hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | rfl
      · exact .inl hmem
      · exact .inr ⟨x, rfl, rfl⟩
    | deliver e0 =>
      left; rw [(worker_deliver_state hev).2.2.1] at hmem; exact List.mem_of_mem_erase hmem
    | duplicate e0 =>
      left; rw [(worker_duplicate_state hev).2.2.1] at hmem; exact hmem
    | drop e0 =>
      left; obtain ⟨-, -, hnet⟩ := SysState.step_drop.mp hst; rw [hnet] at hmem
      exact List.mem_of_mem_erase hmem
    | timeout i _ =>
      cases i; obtain ⟨-, htm, -⟩ := SysState.step_timeout.mp hst
      rw [worker_timers_nil m] at htm; cases htm
    | output _ =>
      left; rw [(SysState.step_output.mp hst).2] at hmem; exact hmem
    | crash i =>
      cases i; left; exact (worker_crash_state hev).2.1 e hmem
    | start i =>
      cases i; left; rw [(worker_start_state hev).2.1] at hmem; exact hmem
    | restart =>
      rw [(worker_restart_state hev).2.1] at hmem; cases hmem
    | tick _ =>
      left; rw [SysState.step_tick.mp hst] at hmem; exact hmem

private theorem steady_state_eq_or_deliver {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)}
    {n₀ salt₀ n : Nat} {horizon : Int64} (hsteady : Steady r n₀)
    (qr : QuietRegime r store n₀ salt₀ n horizon)
    (j : Nat) (hj : qr.m_ready ≤ j) :
    ((r.state (j + 1)).state ()) = ((r.state j).state ()) ∨
      ∃ e, r.event j = some (.deliver e) := by
  have hj_n0 : n₀ ≤ j := Nat.le_trans qr.hm_n0 hj
  cases hev : r.event j with
  | none => left; rw [System.Run.step_none hev]
  | some ev =>
    have hst := System.Run.step_some hev
    cases ev with
    | deliver e => exact .inr ⟨e, rfl⟩
    | duplicate e => exact absurd hev ((hsteady.1 j hj_n0).2.2.2 e)
    | drop e => exact absurd hev ((hsteady.1 j hj_n0).2.2.1 e)
    | crash i => cases i; exact absurd hev (hsteady.1 j hj_n0).1
    | restart => exact absurd hev (hsteady.1 j hj_n0).2.1
    | timeout i _ =>
      cases i; obtain ⟨-, htm, -⟩ := SysState.step_timeout.mp hst
      rw [worker_timers_nil j] at htm; cases htm
    | start i =>
      cases i; obtain ⟨hdown, -, -⟩ := SysState.step_start.mp hst
      rw [qr.hup j hj] at hdown; cases hdown
    | input _ => left; rw [SysState.step_input.mp hst]
    | output _ => left; rw [(SysState.step_output.mp hst).2]
    | tick _ => left; rw [SysState.step_tick.mp hst]

private theorem worker_within_run {r : Run cfg env} :
    ∀ m, Worker.Within cfg ((r.state m).state ()) := by
  intro m
  induction m with
  | zero =>
    rw [r.init]
    exact Nat.zero_le _
  | succ m ih =>
    cases hev : r.event m with
    | none => rw [System.Run.step_none hev]; exact ih
    | some ev =>
      have hst := System.Run.step_some hev
      cases ev with
      | deliver e =>
        obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hev
        rw [hstate]
        cases e.msg with
        | tick t s => exact Worker.tick_within _ t s ih
        | store rep => exact Worker.stored_within _ rep ih
        | ran id lease rep => exact Worker.ran_within _ id lease rep ih
        | submit x => exact ih
      | duplicate e =>
        obtain ⟨-, hstate, -, -⟩ := worker_duplicate_state hev
        rw [hstate]
        cases e.msg with
        | tick t s => exact Worker.tick_within _ t s ih
        | store rep => exact Worker.stored_within _ rep ih
        | ran id lease rep => exact Worker.ran_within _ id lease rep ih
        | submit x => exact ih
      | crash i =>
        cases i; rw [(worker_crash_state hev).1]; exact ih
      | start i =>
        cases i; rw [(worker_start_state hev).1]; exact Nat.zero_le _
      | restart =>
        rw [(worker_restart_state hev).1]; exact Nat.zero_le _
      | timeout i _ =>
        cases i; obtain ⟨-, htm, -⟩ := SysState.step_timeout.mp hst
        rw [worker_timers_nil m] at htm; cases htm
      | input _ => rw [SysState.step_input.mp hst]; exact ih
      | output _ => rw [(SysState.step_output.mp hst).2]; exact ih
      | drop _ => rw [(SysState.step_drop.mp hst).2.2]; exact ih
      | tick _ => rw [SysState.step_tick.mp hst]; exact ih

private theorem finish_none_sent_nil {r : Run cfg env} :
    ∀ m, ((r.state m).state ()).finish = none → ((r.state m).state ()).sent = [] := by
  have hfl (s : Worker.State) (h : s.finish = none → s.sent = []) :
      (Worker.flush (Q := Q) (A := A) (W := W) cfg s).1.finish = none →
      (Worker.flush (Q := Q) (A := A) (W := W) cfg s).1.sent = [] := by
    unfold Worker.flush; split
    · exact h
    · intro hnone; cases hnone
  have hfr (s : Worker.State) (h : s.finish = none → s.sent = []) :
      (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s).1.finish = none →
      (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s).1.sent = [] := by
    unfold Worker.flushReady; split
    · exact hfl s h
    · exact h
  have hstep (s : Worker.State) (msg : Worker.In Q A W R) (h : s.finish = none → s.sent = []) :
      (Worker.step cfg s msg).1.finish = none → (Worker.step cfg s msg).1.sent = [] := by
    cases msg with
    | submit _ => exact h
    | tick t salt =>
      simp only [Worker.step, Worker.tick]
      have hli (s0 : Worker.State) :
          (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.finish = s0.finish ∧
          (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.sent = s0.sent := by
        unfold Worker.list; split <;> exact ⟨rfl, rfl⟩
      rw [(hli _).1, (hli _).2]
      refine hfl _ ?_
      split
      · exact h
      · intro _; rfl
    | ran id lease reply =>
      simp only [Worker.step, Worker.ran]
      split
      · exact hfr _ h
      · exact hfr _ h
    | store rep =>
      simp only [Worker.step, Worker.stored]
      have hcn (s0 : Worker.State) :
          (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.finish = s0.finish ∧
          (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.sent = s0.sent := by
        unfold Worker.claimNext; split
        · split <;> exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
      have hcl : (Worker.claimed (Q := Q) cfg s rep).1.finish = s.finish ∧
          (Worker.claimed (Q := Q) cfg s rep).1.sent = s.sent := by
        unfold Worker.claimed; split
        · next cl0 _ =>
          have hst (s0 : Worker.State) (t0 : Int64) :
              (Worker.started (Q := Q) (A := A) (W := W) cfg s0 t0 rep.result).1.finish = s0.finish ∧
              (Worker.started (Q := Q) (A := A) (W := W) cfg s0 t0 rep.result).1.sent = s0.sent := by
            unfold Worker.started; split <;> exact ⟨rfl, rfl⟩
          exact ⟨(hcn _).1.trans (hst { s with claims := s.claims.erase cl0 } cl0.2).1,
            (hcn _).2.trans (hst { s with claims := s.claims.erase cl0 } cl0.2).2⟩
        · exact ⟨rfl, rfl⟩
      let s_cl := (Worker.claimed (Q := Q) cfg s rep).1
      have hen : (Worker.enlisted (Q := Q) cfg s_cl rep).1.finish = s.finish ∧
          (Worker.enlisted (Q := Q) cfg s_cl rep).1.sent = s.sent := by
        unfold Worker.enlisted; split
        · have hm : (match rep.result with
              | .committed (.inr (.due ids)) => { s_cl with listing := none, listed := Worker.chosen cfg s_cl ids, turn := s_cl.turn + 1 }
              | _ => { s_cl with listing := none }).finish = s.finish ∧
            (match rep.result with
              | .committed (.inr (.due ids)) => { s_cl with listing := none, listed := Worker.chosen cfg s_cl ids, turn := s_cl.turn + 1 }
              | _ => { s_cl with listing := none }).sent = s.sent := by
            split <;> exact hcl
          exact ⟨(hcn _).1.trans hm.1, (hcn _).2.trans hm.2⟩
        · exact hcl
      unfold Worker.finished; split
      · split
        · intro _; rfl
        · exact hfr _ (fun _ => rfl)
      · exact hfr _ (by rw [hen.1, hen.2]; exact h)
  intro m
  induction m with
  | zero => intro _; rw [r.init]; rfl
  | succ m ih =>
    cases hev : r.event m with
    | none => rw [System.Run.step_none hev]; exact ih
    | some ev =>
      have hst := System.Run.step_some hev
      cases ev with
      | deliver e => rw [(worker_deliver_state hev).2.1]; exact hstep _ _ ih
      | duplicate e => rw [(worker_duplicate_state hev).2.1]; exact hstep _ _ ih
      | crash i => cases i; rw [(worker_crash_state hev).1]; exact ih
      | start i => cases i; rw [(worker_start_state hev).1]; intro _; rfl
      | restart => rw [(worker_restart_state hev).1]; intro _; rfl
      | timeout i _ =>
        cases i; obtain ⟨-, htm, -⟩ := SysState.step_timeout.mp hst
        rw [worker_timers_nil m] at htm; cases htm
      | input _ => rw [SysState.step_input.mp hst]; exact ih
      | output _ => rw [(SysState.step_output.mp hst).2]; exact ih
      | drop _ => rw [(SysState.step_drop.mp hst).2.2]; exact ih
      | tick _ => rw [SysState.step_tick.mp hst]; exact ih

private theorem unsent_eq_of_none (s0 : Worker.State) (hfn : s0.finish = none) (hsent : s0.sent = []) :
    Worker.unsent s0 = s0 := by
  cases s0; simp only at hfn hsent; subst hfn hsent; simp [Worker.unsent]

/-- Every post-`n₀` worker store call (with `salt = some salt₀` and `c.request.isRight`) has a
unique store reply input in the entire run — necessarily `.committed a` — and every store reply
envelope in the network with its `id` carries that same `.committed a` result. -/
private theorem post_n0_reply_only_committed {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)} (hfair : r.Fair)
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {n₀ salt₀ wait_ms : Nat} (hsteady : Steady r n₀) (hsalt_pos : 0 < salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.event m = some (.input (.tick t salt)) → salt ≠ salt₀)
    (hcommits : StoreCommits r n₀ wait_ms)
    {m_c : Nat} {e_c : Envelope (Worker.sig Q A W R)} {c : Db.Call (Q ⊕ Req)}
    (hm : n₀ ≤ m_c) (hev : r.event m_c = some (.deliver e_c))
    (hsalt : ((r.state (m_c + 1)).state ()).salt = some salt₀)
    (hc : Effect.emit (Worker.Out.store c) ∈ (Worker.step cfg ((r.state m_c).state ()) e_c.msg).2)
    (hright : c.request.isRight) :
    ∃ m_out m_ans a, m_c < m_out ∧ m_out < m_ans ∧
      r.event m_out = some (.output (.store c)) ∧
      r.event m_ans = some (.input (.store ⟨c.id, .committed a⟩)) ∧
      (∀ w ∈ (store m_out).worlds, Gone c.id w) ∧
      (∀ j c', m_out < j → r.event j = some (.output (.store c')) → c'.id ≠ c.id) ∧
      (∀ j rep, r.event j = some (.input (.store rep)) → rep.id = c.id →
        j = m_ans ∧ rep.result = .committed a) ∧
      (∀ m e rep, e ∈ (r.state m).net → e.msg = .store rep → rep.id = c.id →
        rep.result = .committed a) := by
  obtain ⟨m_out, m_ans, a, hm_out, hm_ans, hev_out, hev_ans, hgone_out, huniq, hno_rep, -, -⟩ :=
    fresh_call_post_n0 hfair hstore hsteady hsalt_pos hsalt_pre hcommits hm hev hsalt hc hright
  have hpost := committed_call_post hstore hm_ans hev_out hgone_out huniq hev_ans
    (P := fun _ _ => True)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
  have huniq_in : ∀ j rep, r.event j = some (.input (.store rep)) → rep.id = c.id →
      j = m_ans ∧ rep.result = .committed a := by
    intro j rep hevj hid
    by_cases hlt : j < m_ans
    · exact absurd hid (hno_rep j rep hlt hevj)
    · by_cases heq : j = m_ans
      · subst heq; rw [hev_ans] at hevj; cases hevj; exact ⟨rfl, rfl⟩
      · have hgt : m_ans + 1 ≤ j := by omega
        obtain ⟨d, hseen, hd⟩ := Option.map_eq_some_iff.mp (hstore j)
        obtain ⟨d', hseen', _⟩ := Option.map_eq_some_iff.mp (hstore (j + 1))
        have hws := world_step_store hseen hseen'
        rw [hevj, hd] at hws
        have hgone_j : ∀ w ∈ (store j).worlds, Gone rep.id w := by
          intro w hw; rw [hid]; exact hpost.2 j hgt w hw w (Db.expand_self w _)
        exact absurd (allow_not_gone hws.1 hgone_j) id
  have hnet_only : ∀ m e rep, e ∈ (r.state m).net → e.msg = .store rep → rep.id = c.id →
      rep.result = .committed a := by
    intro m
    induction m with
    | zero => intro e rep hmem; rw [r.init] at hmem; cases hmem
    | succ m ih =>
      intro e rep hmem hmsg hid
      rcases net_mem_prev hmem with hprev | ⟨x, hevx, rfl⟩
      · exact ih e rep hprev hmsg hid
      · dsimp only at hmsg; subst hmsg
        exact (huniq_in m rep hevx hid).2
  exact ⟨m_out, m_ans, a, hm_out, hm_ans, hev_out, hev_ans, hgone_out, huniq, huniq_in, hnet_only⟩

private theorem call_cleared_of_emit {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)}
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {n₀ salt₀ : Nat} {horizon : Int64} (hsteady : Steady r n₀) (hclock : Clock r n₀ horizon)
    (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.event m = some (.input (.tick t salt)) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.event m = some (.input (.tick t salt)) → salt ≠ salt₀)
    {m_c m_del : Nat} {e_c : Envelope (Worker.sig Q A W R)} {c : Db.Call (Q ⊕ Req)} {a : A ⊕ Ans W}
    (hm_c : n₀ ≤ m_c) (hev_c : r.event m_c = some (.deliver e_c))
    (hsalt : ((r.state (m_c + 1)).state ()).salt = some salt₀)
    (hc : Effect.emit (Worker.Out.store c) ∈ (Worker.step cfg ((r.state m_c).state ()) e_c.msg).2)
    (hm_lt : m_c < m_del)
    (hdel : r.event m_del = some (.deliver ⟨none, (), .store ⟨c.id, .committed a⟩⟩)) :
    ∀ m, m_del < m →
      (∀ cl ∈ ((r.state m).state ()).claims, cl.1 ≠ c.id) ∧
      ((r.state m).state ()).listing.map (·.1) ≠ some c.id ∧
      ((r.state m).state ()).finish.map (·.1) ≠ some c.id := by
  have hstate := (worker_deliver_state hev_c).2.1
  have hstep_salt : (Worker.step cfg ((r.state m_c).state ()) e_c.msg).1.salt = some salt₀ := by
    rw [← hstate]; exact hsalt
  obtain ⟨-, hnum, -⟩ := (Worker.step_calls_numbered (cfg := cfg) (Q := Q) (A := A) (W := W) ((r.state m_c).state ()) e_c.msg).1
  obtain ⟨k, -, hk_lt, hcid⟩ := hnum c hc
  rw [← hstate, hsalt] at hcid
  simp only [Option.getD_some] at hcid
  have hk_lt' : k < ((r.state (m_c + 1)).state ()).nextCall := by rw [hstate]; exact hk_lt
  rw [hcid] at hdel ⊢
  exact call_cleared_after_delivery hstore hsteady hclock hsalt_pos hsalt_post hsalt_pre
    hm_c hm_lt hk_lt' hdel

/-- No orphan `.ran` delivery from `m₀` onward: every delivered `.ran id lease reply` at `m ≥ m₀`
matches an attempt currently in `running`. -/
private def NoOrphanRanFrom (r : Run cfg env) (m₀ : Nat) : Prop :=
  ∀ m e id lease reply, m₀ ≤ m → r.event m = some (.deliver e) → e.msg = .ran id lease reply →
    ∃ a ∈ ((r.state m).state ()).running, a.id = id ∧ a.lease = lease

/-- Every attempt in `running` at `m ≥ qr.m_quiet` is eventually removed (either expired on a
horizon tick or answered by a `.ran` delivery). -/
private theorem running_eventually_removed {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)} (hfair : r.Fair)
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {n₀ salt₀ n : Nat} {horizon : Int64} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.event m = some (.input (.tick t salt)) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.event m = some (.input (.tick t salt)) → salt ≠ salt₀)
    (hanswered : Answered r n₀)
    (qr : QuietRegime r store n₀ salt₀ n horizon)
    {m : Nat} (hm : qr.m_quiet ≤ m) {a : Worker.Attempt}
    (ha : a ∈ ((r.state m).state ()).running) :
    ∃ m', m ≤ m' ∧ a ∉ ((r.state m').state ()).running := by
  have hqr_n0 := qr.hm_n0
  have hqr_rq := qr.hm_rq
  by_cases hleased : Worker.leased cfg horizon a.since_ms = false
  · obtain ⟨m_in, hm_in, hev_in⟩ := qr.hticks_inf m (by omega)
    obtain ⟨m_del, hm_del, hev_del⟩ :=
      input_delivered hfair hsteady (by omega) hev_in
    refine ⟨m_del + 1, by omega, ?_⟩
    obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hev_del
    rw [hstate]
    simp only [Worker.step, Worker.tick]
    have hli_ru (s0 : Worker.State) : (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.running = s0.running := by
      unfold Worker.list; split <;> rfl
    have hfl_ru (s0 : Worker.State) : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.running = s0.running := by
      unfold Worker.flush; split <;> rfl
    rw [hli_ru, hfl_ru]
    split
    · intro hmem; have hfilt := (List.mem_filter.mp hmem).2; rw [hleased] at hfilt; cases hfilt
    · intro hmem; have hfilt := (List.mem_filter.mp hmem).2; rw [hleased] at hfilt; cases hfilt
  · have hex_j : ∃ j, j ≤ m ∧ ∀ k, j ≤ k → k ≤ m → a ∈ ((r.state k).state ()).running :=
      ⟨m, Nat.le_refl _, fun k h1 h2 => by
        have hk : k = m := by omega
        rw [hk]; exact ha⟩
    obtain ⟨j₀, hj₀_spec, hj₀_min⟩ := exists_min hex_j
    have hj₀_pos : 0 < j₀ := by
      refine Classical.byContradiction fun h0 => ?_
      have hmem0 := hj₀_spec.2 0 (by omega) (by omega)
      rw [r.init] at hmem0; cases hmem0
    let m_s := j₀ - 1
    have hms_eq : m_s + 1 = j₀ := by omega
    have ha_not_ms : a ∉ ((r.state m_s).state ()).running := by
      intro hmem
      refine hj₀_min m_s (by omega) ⟨by omega, fun k h1 h2 => ?_⟩
      by_cases hkeq : k = m_s
      · rw [hkeq]; exact hmem
      · exact hj₀_spec.2 k (by omega) h2
    have ha_in_ms1 : a ∈ ((r.state (m_s + 1)).state ()).running := by
      rw [hms_eq]; exact hj₀_spec.2 j₀ (Nat.le_refl _) hj₀_spec.1
    have hms_n0 : n₀ ≤ m_s := by
      refine Classical.byContradiction fun hlt => ?_
      have horg := (origin_inv hstore hsteady hclock hsalt_pos hsalt_post hsalt_pre (m_s + 1)).2.2.2 a ha_in_ms1
      rcases horg with hold | ⟨m', _, _, _, hm'0, hm'lt, _⟩
      · have hst := salt_time_inv hclock hsalt_post (m_s + 1)
        cases hs : ((r.state (m_s + 1)).state ()).salt with
        | none =>
          have hnil := (hst.1 hs).2.2.2.2
          rw [hnil] at ha_in_ms1; cases ha_in_ms1
        | some sv =>
          have hle_h := Int64.le_iff_toInt_le.mp (hst.2 sv hs).1
          exact hleased (old_not_leased hfits (by omega))
      · omega
    have hemit : ∃ e run w, r.event m_s = some (.deliver e) ∧
        Effect.emit (Worker.Out.run run a.lease cfg.attempt_ms w) ∈
          (Worker.step cfg ((r.state m_s).state ()) e.msg).2 ∧
        run.job = a.id := by
      cases hev : r.event m_s with
      | none => rw [System.Run.step_none hev] at ha_in_ms1; exact absurd ha_in_ms1 ha_not_ms
      | some ev =>
        have hst := System.Run.step_some hev
        cases ev with
        | crash i => cases i; exact absurd hev (hsteady.1 m_s hms_n0).1
        | restart => exact absurd hev (hsteady.1 m_s hms_n0).2.1
        | duplicate e => exact absurd hev ((hsteady.1 m_s hms_n0).2.2.2 e)
        | drop e => exact absurd hev ((hsteady.1 m_s hms_n0).2.2.1 e)
        | timeout i _ =>
          cases i; obtain ⟨-, htm, -⟩ := SysState.step_timeout.mp hst
          rw [worker_timers_nil m_s] at htm; cases htm
        | start i =>
          cases i; rw [(worker_start_state hev).1] at ha_in_ms1; cases ha_in_ms1
        | input _ => rw [SysState.step_input.mp hst] at ha_in_ms1; exact absurd ha_in_ms1 ha_not_ms
        | output _ => rw [(SysState.step_output.mp hst).2] at ha_in_ms1; exact absurd ha_in_ms1 ha_not_ms
        | tick _ => rw [SysState.step_tick.mp hst] at ha_in_ms1; exact absurd ha_in_ms1 ha_not_ms
        | deliver e =>
          obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hev
          rw [hstate] at ha_in_ms1
          have hfl_ru (s0 : Worker.State) : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.running = s0.running := by
            unfold Worker.flush; split <;> rfl
          have hfr_ru (s0 : Worker.State) : (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.running = s0.running := by
            unfold Worker.flushReady; split
            · exact hfl_ru _
            · rfl
          cases hmsg : e.msg with
          | submit _ => rw [hmsg] at ha_in_ms1; exact absurd ha_in_ms1 ha_not_ms
          | tick t salt =>
            rw [hmsg] at ha_in_ms1; simp only [Worker.step, Worker.tick] at ha_in_ms1
            have hli_ru (s0 : Worker.State) : (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.running = s0.running := by
              unfold Worker.list; split <;> rfl
            rw [hli_ru, hfl_ru] at ha_in_ms1
            split at ha_in_ms1
            · exact absurd (List.mem_filter.mp ha_in_ms1).1 ha_not_ms
            · exact absurd (List.mem_filter.mp ha_in_ms1).1 ha_not_ms
          | ran id lease reply =>
            rw [hmsg] at ha_in_ms1; simp only [Worker.step, Worker.ran] at ha_in_ms1
            split at ha_in_ms1 <;> (rw [hfr_ru] at ha_in_ms1; exact absurd (List.mem_filter.mp ha_in_ms1).1 ha_not_ms)
          | store rep =>
            rw [hmsg] at ha_in_ms1; simp only [Worker.step, Worker.stored] at ha_in_ms1
            have hfn_ru (s0 : Worker.State) : (Worker.finished (Q := Q) cfg s0 rep).1.running = s0.running := by
              unfold Worker.finished; split
              · split
                · rfl
                · exact hfr_ru _
              · exact hfr_ru _
            have hcn_ru (s0 : Worker.State) : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.running = s0.running := by
              unfold Worker.claimNext; split
              · split <;> rfl
              · rfl
            have hen_ru (s0 : Worker.State) : (Worker.enlisted (Q := Q) cfg s0 rep).1.running = s0.running := by
              unfold Worker.enlisted; split
              · rw [hcn_ru]; split <;> rfl
              · rfl
            rw [hfn_ru, hen_ru] at ha_in_ms1
            unfold Worker.claimed at ha_in_ms1
            cases hfind : ((r.state m_s).state ()).claims.find? (·.1 == rep.id) with
            | none => rw [hfind] at ha_in_ms1; exact absurd ha_in_ms1 ha_not_ms
            | some cl0 =>
              rw [hfind] at ha_in_ms1; dsimp only at ha_in_ms1; rw [hcn_ru] at ha_in_ms1
              unfold Worker.started at ha_in_ms1
              cases hres : rep.result with
              | failed _ | unknown => rw [hres] at ha_in_ms1; exact absurd ha_in_ms1 ha_not_ms
              | committed av =>
                cases av with
                | inl _ => rw [hres] at ha_in_ms1; exact absurd ha_in_ms1 ha_not_ms
                | inr ans =>
                  cases ans with
                  | due _ | finished => rw [hres] at ha_in_ms1; exact absurd ha_in_ms1 ha_not_ms
                  | claimed oj =>
                    cases oj with
                    | none => rw [hres] at ha_in_ms1; exact absurd ha_in_ms1 ha_not_ms
                    | some j =>
                      rw [hres] at ha_in_ms1
                      simp only [List.mem_append, List.mem_singleton] at ha_in_ms1
                      rcases ha_in_ms1 with hmem | rfl
                      · exact absurd hmem ha_not_ms
                      · refine ⟨e, j.run, j.work, rfl, ?_, rfl⟩
                        rw [hmsg]; simp only [Worker.step, Worker.stored, List.mem_append]
                        left; left; unfold Worker.claimed; rw [hfind]
                        apply List.mem_append_left
                        unfold Worker.started; rw [hres]; simp [Worker.attempt]
    obtain ⟨e, run, w, hev_s, hc_run, hrun_job⟩ := hemit
    have hout_mem : Worker.Out.run run a.lease cfg.attempt_ms w ∈ (r.state (m_s + 1)).outbox := by
      rw [(worker_deliver_state hev_s).2.2.2]
      exact List.mem_append_right _ (mem_emits_of_mem hc_run)
    obtain ⟨m_out, hm_out, hev_out⟩ := output_taken_steady hfair hsteady (by omega) hout_mem
    obtain ⟨m_in, reply, hm_in, hev_in⟩ := hanswered m_out run a.lease cfg.attempt_ms w (by omega) hev_out
    rw [hrun_job] at hev_in
    obtain ⟨m_del, hm_del, hev_del⟩ :=
      input_delivered hfair hsteady (by omega) hev_in
    have ha_out : a ∉ ((r.state (m_del + 1)).state ()).running := by
      obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hev_del
      rw [hstate]
      simp only [Worker.step, Worker.ran]
      have hfl_ru (s0 : Worker.State) : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.running = s0.running := by
        unfold Worker.flush; split <;> rfl
      have hfr_ru (s0 : Worker.State) : (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.running = s0.running := by
        unfold Worker.flushReady; split
        · exact hfl_ru _
        · rfl
      split
      · rw [hfr_ru]; intro hm'; have hf := (List.mem_filter.mp hm').2; simp at hf
      · rw [hfr_ru]; intro hm'; have hf := (List.mem_filter.mp hm').2; simp at hf
    have hge : m ≤ m_del + 1 := by
      refine Classical.byContradiction fun hlt => ?_
      have hmem := hj₀_spec.2 (m_del + 1) (by omega) (by omega)
      exact ha_out hmem
    exact ⟨m_del + 1, hge, ha_out⟩

/-- A listing tick fires at `m_due` (in the quiet regime): the worker emits `.due horizon lim`
with `0 < lim`, sets `listing := some (c_due.id, horizon)` and `listed := []`, has no waiting
claims at `m_due`, and has `0 < free` after the tick. -/
private def ListFires (r : Run cfg env) (salt₀ : Nat) (horizon : Int64) (m_due : Nat) : Prop :=
  ∃ e_due c_due lim,
    r.event m_due = some (.deliver e_due) ∧
    e_due.msg = .tick horizon salt₀ ∧
    Effect.emit (Worker.Out.store c_due) ∈ (Worker.step cfg ((r.state m_due).state ()) e_due.msg).2 ∧
    c_due.request = .inr (.due horizon lim) ∧
    0 < lim ∧
    ((r.state (m_due + 1)).state ()).listing = some (c_due.id, horizon) ∧
    ((r.state (m_due + 1)).state ()).listed = [] ∧
    (((r.state m_due).state ()).claims.any fun cl => Worker.waiting cfg (some cl) horizon) = false ∧
    0 < Worker.free cfg ((r.state (m_due + 1)).state ())

/-- At any step `j ≥ qr.m_quiet`, if `listing` changes, either the new `listing` is `none` (via
`enlisted`) or `ListFires` holds at `j`. -/
private theorem listing_change_cases {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)}
    {n₀ salt₀ n : Nat} {horizon : Int64} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (qr : QuietRegime r store n₀ salt₀ n horizon)
    {j : Nat} (hj : qr.m_quiet ≤ j)
    (hne : ((r.state (j + 1)).state ()).listing ≠ ((r.state j).state ()).listing) :
    ((r.state (j + 1)).state ()).listing = none ∨ ListFires r salt₀ horizon j := by
  have hj_r : qr.m_ready ≤ j := Nat.le_trans qr.hm_rq hj
  rcases steady_state_eq_or_deliver hsteady qr j hj_r with hsame | ⟨e, hev⟩
  · exact absurd (congrArg Worker.State.listing hsame) hne
  · obtain ⟨hmem_e, hstate, -, -⟩ := worker_deliver_state hev
    have hfl_li (s0 : Worker.State) : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing := by
      unfold Worker.flush; split <;> rfl
    have hfr_li (s0 : Worker.State) : (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing := by
      unfold Worker.flushReady; split
      · exact hfl_li _
      · rfl
    cases hmsg : e.msg with
    | submit _ => rw [hstate, hmsg] at hne; exact absurd rfl hne
    | ran id lease reply =>
      rw [hstate, hmsg] at hne; simp only [Worker.step, Worker.ran] at hne
      split at hne <;> (rw [hfr_li] at hne; exact absurd rfl hne)
    | store rep =>
      left
      rw [hstate, hmsg] at hne ⊢
      simp only [Worker.step, Worker.stored] at hne ⊢
      have hfn_li (s0 : Worker.State) : (Worker.finished (Q := Q) cfg s0 rep).1.listing = s0.listing := by
        unfold Worker.finished; split
        · split
          · rfl
          · exact hfr_li _
        · exact hfr_li _
      have hcn_li (s0 : Worker.State) : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing := by
        unfold Worker.claimNext; split
        · split <;> rfl
        · rfl
      have hcl_li : (Worker.claimed (Q := Q) cfg ((r.state j).state ()) rep).1.listing = ((r.state j).state ()).listing := by
        unfold Worker.claimed; split
        · rw [hcn_li]; unfold Worker.started; split <;> rfl
        · rfl
      rw [hfn_li] at hne ⊢
      unfold Worker.enlisted at hne ⊢
      split at hne
      · next hmatch =>
        simp only [hmatch, ↓reduceIte]; rw [hcn_li]; split <;> rfl
      · rw [hcl_li] at hne; exact absurd rfl hne
    | tick t salt =>
      right
      obtain ⟨ht, hs⟩ := qr.hticks_net j hj_r e hmem_e t salt hmsg
      subst t; subst salt
      let s := (r.state j).state ()
      let s1 : Worker.State := { Worker.expire cfg s horizon with now_ms := horizon, salt := some salt₀ }
      let s2 : Worker.State := if Worker.waiting cfg s1.finish horizon then s1 else Worker.unsent s1
      let s3 : Worker.State := (Worker.flush (Q := Q) (A := A) (W := W) cfg s2).1
      have hs2_f : s2.listing = s.listing ∧ s2.now_ms = horizon ∧ s2.claims = s1.claims := by
        dsimp only [s2]; split <;> exact ⟨rfl, rfl, rfl⟩
      have hs3_f : s3.listing = s.listing ∧ s3.now_ms = horizon ∧ s3.claims = s1.claims := by
        have hfl_c (s0 : Worker.State) : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
          unfold Worker.flush; split <;> rfl
        have hfl_n (s0 : Worker.State) : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.now_ms = s0.now_ms := by
          unfold Worker.flush; split
          · rfl
          · simp [Worker.call]
        exact ⟨(hfl_li s2).trans hs2_f.1, (hfl_n s2).trans hs2_f.2.1, (hfl_c s2).trans hs2_f.2.2⟩
      have hst_eq : (r.state (j + 1)).state () = (Worker.list (Q := Q) (A := A) (W := W) cfg s3).1 := by
        rw [hstate, hmsg]; rfl
      rw [hst_eq] at hne
      unfold Worker.list at hne
      split at hne
      · exact absurd hs3_f.1 hne
      · next hcond =>
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, decide_eq_true_eq] at hcond
        have hfree_pos : 0 < Worker.free cfg s3 := Nat.pos_of_ne_zero hcond.2
        have hlim_pos : 0 < cfg.spread.val * Worker.free cfg s3 := Nat.mul_pos cfg.spread.property hfree_pos
        let c_due : Db.Call (Q ⊕ Req) := ⟨s3.callId, .inr (.due horizon (cfg.spread.val * Worker.free cfg s3))⟩
        have hli_eq : (Worker.list (Q := Q) (A := A) (W := W) cfg s3).1 =
            { (Worker.call (Q := Q) (A := A) (W := W) (R := R) s3 (.inr (.due s3.now_ms (cfg.spread.val * Worker.free cfg s3)))).1 with
              listing := some (s3.callId, s3.now_ms), listed := [] } := by
          unfold Worker.list
          have hcond' : (Worker.waiting cfg s3.listing s3.now_ms ||
              s3.claims.any (fun c => Worker.waiting cfg (some c) s3.now_ms) ||
              decide (Worker.free cfg s3 = 0)) = false := by
            simp [hcond.1.1, hcond.1.2, hcond.2]
          simp only [hcond', Bool.false_eq_true, ↓reduceIte]
        have hno_wait_s : (s.claims.any fun cl => Worker.waiting cfg (some cl) horizon) = false := by
          refine List.any_eq_false.mpr fun cl hcl => ?_
          have hcl_eq := (qr.hclaims j hj cl hcl).1
          have hleased_h : Worker.leased cfg horizon cl.2 = true := by
            rw [hcl_eq]
            unfold Worker.leased
            simp only [decide_eq_true_eq]
            rw [Int64.lt_iff_toInt_lt]
            have h1 : horizon.toInt + cfg.jobs.lease_ms < 2 ^ 63 := by
              have := hfits.2.2.2.2.2.2; omega
            have h2 : -(2 ^ 63 : Int) ≤ horizon.toInt + cfg.jobs.lease_ms := by
              have := hfits.1; omega
            have h3 : cfg.jobs.lease_ms < 2 ^ 63 := by
              have := hfits.1; have := hfits.2.2.2.2.2.2; omega
            have h4 : (horizon + Int64.ofNat cfg.jobs.lease_ms).toInt = horizon.toInt + cfg.jobs.lease_ms := by
              rw [Int64.toInt_add, Int64.toInt_ofNat_of_lt h3]
              exact Int.bmod_eq_of_le (by omega) (by omega)
            rw [h4]; have := hfits.2.2.2.1; omega
          have hcl3 : cl ∈ s3.claims := by
            rw [hs3_f.2.2]; exact List.mem_filter.mpr ⟨hcl, hleased_h⟩
          have h12 := hcond.1.2
          rw [hs3_f.2.1] at h12
          exact (List.any_eq_false.mp h12) cl hcl3
        refine ⟨e, c_due, cfg.spread.val * Worker.free cfg s3, hev, hmsg, ?_, rfl, hlim_pos, ?_, ?_, hno_wait_s, ?_⟩
        · rw [hmsg]; simp only [Worker.step, Worker.tick, List.mem_append]; right
          change Effect.emit (Worker.Out.store c_due) ∈ (Worker.list (Q := Q) (A := A) (W := W) cfg s3).2
          unfold Worker.list
          have hcond' : (Worker.waiting cfg s3.listing s3.now_ms ||
              s3.claims.any (fun c => Worker.waiting cfg (some c) s3.now_ms) ||
              decide (Worker.free cfg s3 = 0)) = false := by
            simp [hcond.1.1, hcond.1.2, hcond.2]
          rw [hcond']
          simp only [Bool.false_eq_true, ↓reduceIte, Worker.call, hs3_f.2.1, List.mem_singleton]
          rfl
        · rw [hst_eq, hli_eq, hs3_f.2.1]
        · rw [hst_eq, hli_eq]
        · rw [hst_eq, hli_eq]
          simp only [Worker.free, Worker.held, Worker.call]
          exact hfree_pos

/-- Helper: when a store reply matches `listing` on `deliver`, the resulting `listing` is `none`. -/
private theorem listing_none_of_enlist_match {r : Run cfg env} {j : Nat}
    {e : Envelope (Worker.sig Q A W R)} {rep : Db.Reply (A ⊕ Ans W)}
    (hev : r.event j = some (.deliver e)) (hmsg : e.msg = .store rep)
    (hmatch : ((r.state j).state ()).listing.map (·.1) = some rep.id) :
    ((r.state (j + 1)).state ()).listing = none := by
  obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hev
  rw [hstate, hmsg]; simp only [Worker.step, Worker.stored]
  have hfl_li (s0 : Worker.State) : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing := by
    unfold Worker.flush; split <;> rfl
  have hfr_li (s0 : Worker.State) : (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing := by
    unfold Worker.flushReady; split
    · exact hfl_li _
    · rfl
  have hfn_li (s0 : Worker.State) : (Worker.finished (Q := Q) cfg s0 rep).1.listing = s0.listing := by
    unfold Worker.finished; split
    · split
      · rfl
      · exact hfr_li _
    · exact hfr_li _
  have hcn_li (s0 : Worker.State) : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing := by
    unfold Worker.claimNext; split
    · split <;> rfl
    · rfl
  have hcl_li : (Worker.claimed (Q := Q) cfg ((r.state j).state ()) rep).1.listing = ((r.state j).state ()).listing := by
    unfold Worker.claimed; split
    · rw [hcn_li]; unfold Worker.started; split <;> rfl
    · rfl
  rw [hfn_li]; unfold Worker.enlisted; rw [hcl_li, hmatch]; simp only [↓reduceIte]; rw [hcn_li]; split <;> rfl

/-- Potential for draining a full worker (`free = 0`) when `enlisted` never fires. -/
private def drainPot (s : Worker.State) : Nat :=
  5 * s.listed.length + 4 * s.claims.length + 3 * s.running.length + 2 * s.answers.length + s.sent.length

/-- Starting from any `m ≥ qr.m_quiet`, the worker eventually reaches a state with `0 < free`. -/
private theorem drain_to_free {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)} (hfair : r.Fair)
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {n₀ salt₀ wait_ms n : Nat} {horizon : Int64} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.event m = some (.input (.tick t salt)) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.event m = some (.input (.tick t salt)) → salt ≠ salt₀)
    (hcommits : StoreCommits r n₀ wait_ms) (hanswered : Answered r n₀)
    (qr : QuietRegime r store n₀ salt₀ n horizon)
    {m : Nat} (hm : qr.m_quiet ≤ m) :
    ∃ m_free, m ≤ m_free ∧ 0 < Worker.free cfg ((r.state m_free).state ()) := by
  have hqr_n0 := qr.hm_n0
  have hqr_rq := qr.hm_rq
  refine Classical.byContradiction fun hno_free => ?_
  have hzero : ∀ j, m ≤ j → Worker.free cfg ((r.state j).state ()) = 0 := by
    intro j hj
    have h := mt (fun hpos => ⟨j, hj, hpos⟩) hno_free
    omega
  have hex_no_enlist : ∃ m', m ≤ m' ∧
      ∀ j, m' ≤ j → ∀ e rep, r.event j = some (.deliver e) → e.msg = .store rep →
        ((r.state j).state ()).listing.map (·.1) ≠ some rep.id := by
    by_cases hex : ∃ m', m ≤ m' ∧ ((r.state m').state ()).listing = none
    · obtain ⟨m', hm', hnone⟩ := hex
      have hstays : ∀ j, m' ≤ j → ((r.state j).state ()).listing = none := by
        intro j hj
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
        induction d with
        | zero => exact hnone
        | succ d ih =>
          rw [show m' + (d + 1) = (m' + d) + 1 by omega]
          by_cases heq : ((r.state ((m' + d) + 1)).state ()).listing = ((r.state (m' + d)).state ()).listing
          · exact heq.trans (ih (by omega))
          · rcases listing_change_cases hfits hsteady qr (by omega) heq with h0 | hlf
            · exact h0
            · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hpos⟩ := hlf
              have := hzero ((m' + d) + 1) (by omega); omega
      exact ⟨m', hm', fun j hj _ _ _ _ => by rw [hstays j hj]; simp⟩
    · exact ⟨m, Nat.le_refl _, fun j hj e rep hev hmsg hmatch =>
        hex ⟨j + 1, by omega, listing_none_of_enlist_match hev hmsg hmatch⟩⟩
  obtain ⟨m', hm', hno_enlist⟩ := hex_no_enlist
  have hfl_pot (s0 : Worker.State) (hfn : s0.finish = none → s0.sent = []) :
      drainPot (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1 ≤ drainPot s0 := by
    unfold Worker.flush; split
    · exact Nat.le_refl _
    · next hcond =>
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff] at hcond
      have hs0 := hfn (Option.isNone_iff_eq_none.mp hcond.1.2)
      simp only [drainPot, Worker.call, hs0, List.length_nil, List.length_take, List.length_drop]
      omega
  have hfr_pot (s0 : Worker.State) (hfn : s0.finish = none → s0.sent = []) :
      drainPot (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1 ≤ drainPot s0 := by
    unfold Worker.flushReady; split
    · exact hfl_pot s0 hfn
    · exact Nat.le_refl _
  have hcn_pot (s0 : Worker.State) :
      drainPot (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1 ≤ drainPot s0 := by
    cases hls : s0.listed with
    | nil => unfold Worker.claimNext; rw [hls]; exact Nat.le_refl _
    | cons id rest =>
      unfold Worker.claimNext; rw [hls]; dsimp only; split
      · simp only [drainPot]; rw [hls]; simp only [List.length_nil, List.length_cons]; omega
      · simp only [drainPot, Worker.call]; rw [hls]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hfin_not_again : ∀ j e rep fn, qr.m_quiet ≤ j → e ∈ (r.state j).net → e.msg = .store rep →
      ((r.state j).state ()).finish = some fn → rep.id = fn.1 → Worker.again rep.result = false := by
    intro j e rep fn hj hmem hmsg hfn hid
    obtain ⟨-, -, m_f, e_f, c_f, hmf_r, -, hev_f, hc_f, hright_f, hcid_f⟩ := qr.hfinish j hj fn hfn
    obtain ⟨-, -, a_f, -, -, -, -, -, -, -, hnet_only⟩ :=
      post_n0_reply_only_committed hfair hstore hsteady hsalt_pos hsalt_pre hcommits
        (by omega) hev_f (qr.hsalt (m_f + 1) (by omega)) hc_f hright_f
    rw [hnet_only j e rep hmem hmsg (hid.trans hcid_f.symm)]; rfl
  have hpot_step : ∀ j, m' ≤ j → drainPot ((r.state (j + 1)).state ()) ≤ drainPot ((r.state j).state ()) := by
    intro j hj
    have hj_q : qr.m_quiet ≤ j := by omega
    have hj_r : qr.m_ready ≤ j := by omega
    rcases steady_state_eq_or_deliver hsteady qr j hj_r with hsame | ⟨e, hev⟩
    · rw [hsame]; exact Nat.le_refl _
    · obtain ⟨hmem_e, hstate, -, -⟩ := worker_deliver_state hev
      rw [hstate]
      let s := (r.state j).state ()
      have hfn_s : s.finish = none → s.sent = [] := finish_none_sent_nil j
      cases hmsg : e.msg with
      | submit _ => exact Nat.le_refl _
      | tick t salt =>
        obtain ⟨ht, hs⟩ := qr.hticks_net j hj_r e hmem_e t salt hmsg
        subst t; subst salt
        simp only [Worker.step, Worker.tick]
        let s1 : Worker.State := { Worker.expire cfg s horizon with now_ms := horizon, salt := some salt₀ }
        let s2 : Worker.State := if Worker.waiting cfg s1.finish horizon then s1 else Worker.unsent s1
        have hs1_fn : s1.finish = s.finish ∧ s1.sent = s.sent := ⟨rfl, rfl⟩
        have hs2_eq : s2 = s1 := by
          dsimp only [s2]
          cases hfi : s1.finish with
          | none =>
            simp only [Worker.waiting, Bool.false_eq_true, ↓reduceIte]
            exact unsent_eq_of_none s1 hfi (hfn_s (hs1_fn.1.symm.trans hfi))
          | some fn =>
            cases fn with
            | mk fid ft =>
              have hfn_t : ft = horizon := (qr.hfinish j hj_q (fid, ft) (hs1_fn.1.symm.trans hfi)).1
              subst hfn_t
              simp [horizon_waiting_true hfits]
        have hfl_le : drainPot (Worker.flush (Q := Q) (A := A) (W := W) cfg s2).1 ≤ drainPot s2 :=
          hfl_pot s2 (by rw [hs2_eq]; exact hfn_s)
        have hli_le : drainPot (Worker.list (Q := Q) (A := A) (W := W) cfg
            (Worker.flush (Q := Q) (A := A) (W := W) cfg s2).1).1 ≤
            drainPot (Worker.flush (Q := Q) (A := A) (W := W) cfg s2).1 := by
          unfold Worker.list; split
          · exact Nat.le_refl _
          · simp only [drainPot, Worker.call, List.length_nil]; omega
        have hs1_le : drainPot s1 ≤ drainPot s := by
          have h1 := List.length_filter_le (fun a : Worker.Attempt => Worker.leased cfg horizon a.since_ms) s.running
          have h2 := List.length_filter_le (fun c : Nat × Int64 => Worker.leased cfg horizon c.2) s.claims
          simp only [drainPot, s1, Worker.expire]; omega
        exact Nat.le_trans hli_le (Nat.le_trans hfl_le (by rw [hs2_eq]; exact hs1_le))
      | ran id lease reply =>
        simp only [Worker.step, Worker.ran]
        have hfilt_le := List.length_filter_le (fun a : Worker.Attempt => !(a.id = id ∧ a.lease = lease)) s.running
        split
        · refine Nat.le_trans (hfr_pot _ hfn_s) ?_
          simp only [drainPot]; dsimp only [s] at hfilt_le; omega
        · next hfree =>
          have hf_s : Worker.free cfg s = 0 := hzero j (by omega)
          have hlt_ru : (s.running.filter fun a => !(a.id = id ∧ a.lease = lease)).length < s.running.length := by
            simp only [Worker.free, Worker.held, s] at hf_s hfree ⊢; omega
          refine Nat.le_trans (hfr_pot _ hfn_s) ?_
          simp only [drainPot, List.length_append, List.length_singleton]; dsimp only [s] at hlt_ru; omega
      | store rep =>
        simp only [Worker.step, Worker.stored]
        have hcl_fields : (Worker.claimed (Q := Q) cfg s rep).1.listing = s.listing ∧
            (Worker.claimed (Q := Q) cfg s rep).1.finish = s.finish ∧
            (Worker.claimed (Q := Q) cfg s rep).1.sent = s.sent := by
          have hcn_f (s0 : Worker.State) : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing ∧
              (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.finish = s0.finish ∧
              (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.sent = s0.sent := by
            unfold Worker.claimNext; split
            · split <;> exact ⟨rfl, rfl, rfl⟩
            · exact ⟨rfl, rfl, rfl⟩
          unfold Worker.claimed; split
          · next cl0 _ =>
            have hst_f (s0 : Worker.State) (t0 : Int64) :
                (Worker.started (Q := Q) (A := A) (W := W) cfg s0 t0 rep.result).1.listing = s0.listing ∧
                (Worker.started (Q := Q) (A := A) (W := W) cfg s0 t0 rep.result).1.finish = s0.finish ∧
                (Worker.started (Q := Q) (A := A) (W := W) cfg s0 t0 rep.result).1.sent = s0.sent := by
              unfold Worker.started; split <;> exact ⟨rfl, rfl, rfl⟩
            let hf := hst_f { s with claims := s.claims.erase cl0 } cl0.2
            exact ⟨(hcn_f _).1.trans hf.1, (hcn_f _).2.1.trans hf.2.1, (hcn_f _).2.2.trans hf.2.2⟩
          · exact ⟨rfl, rfl, rfl⟩
        have hen_eq : (Worker.enlisted (Q := Q) cfg (Worker.claimed (Q := Q) cfg s rep).1 rep).1 =
            (Worker.claimed (Q := Q) cfg s rep).1 := by
          unfold Worker.enlisted; rw [hcl_fields.1]
          have hne_li : s.listing.map (·.1) ≠ some rep.id := hno_enlist j hj e rep hev hmsg
          simp only [hne_li, ↓reduceIte]
        rw [hen_eq]
        have hfn_le : drainPot (Worker.finished (Q := Q) cfg (Worker.claimed (Q := Q) cfg s rep).1 rep).1 ≤
            drainPot (Worker.claimed (Q := Q) cfg s rep).1 := by
          unfold Worker.finished; split
          · next hmatch =>
            rw [hcl_fields.2.1] at hmatch
            cases hfi : s.finish with
            | none => rw [hfi] at hmatch; cases hmatch
            | some fn =>
              rw [hfi] at hmatch; simp only [Option.map_some, Option.some.injEq] at hmatch
              rw [hfin_not_again j e rep fn hj_q hmem_e hmsg hfi hmatch.symm]
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine Nat.le_trans (hfr_pot _ (fun _ => rfl)) ?_
              simp only [drainPot, List.length_nil]; omega
          · exact hfr_pot _ (by rw [hcl_fields.2.1, hcl_fields.2.2]; exact hfn_s)
        have hcl_le : drainPot (Worker.claimed (Q := Q) cfg s rep).1 ≤ drainPot s := by
          unfold Worker.claimed; split
          · next cl0 hfind =>
            have hmem_cl := List.mem_of_find?_eq_some hfind
            have hlen_er := List.length_erase_of_mem hmem_cl
            have hpos_cl := List.length_pos_of_mem hmem_cl
            refine Nat.le_trans (hcn_pot _) ?_
            unfold Worker.started; split
            · simp only [drainPot, List.length_append, List.length_singleton, hlen_er]; omega
            · simp only [drainPot, hlen_er]; omega
          · exact Nat.le_refl _
        exact Nat.le_trans hfn_le hcl_le
  have hpot_mono : ∀ j₁ j₂, m' ≤ j₁ → j₁ ≤ j₂ →
      drainPot ((r.state j₂).state ()) ≤ drainPot ((r.state j₁).state ()) := by
    intro j₁ j₂ hj1 hj2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj2
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      rw [show j₁ + (d + 1) = (j₁ + d) + 1 by omega]
      exact Nat.le_trans (hpot_step (j₁ + d) (by omega)) (ih (by omega))
  have hcontra : ∀ v j, m' ≤ j → drainPot ((r.state j).state ()) ≤ v → False := by
    intro v
    induction v with
    | zero =>
      intro j hj hle
      have hfree0 := hzero j (by omega)
      have hbm : 0 < cfg.jobs.batch_max := hfits.2.1
      simp only [Worker.free, Worker.held, drainPot] at hfree0 hle
      omega
    | succ v ih =>
      intro j hj hle
      have hcase_claims : ∀ k, m' ≤ k → drainPot ((r.state k).state ()) ≤ v + 1 →
          ((r.state k).state ()).claims ≠ [] → False := by
        intro k hk hlek hne
        cases hcl_eq : ((r.state k).state ()).claims with
        | nil => exact hne hcl_eq
        | cons cl _ =>
          have hcl_mem : cl ∈ ((r.state k).state ()).claims := by rw [hcl_eq]; exact List.mem_cons_self ..
          obtain ⟨-, m_c, e_c, c_c, hmc_r, -, hev_c, hc_c, hright_c, hcid_c⟩ := qr.hclaims k (by omega) cl hcl_mem
          obtain ⟨m_out, m_ans, a_c, hm_out, hm_ans, -, hev_ans, -, -, -, -⟩ :=
            post_n0_reply_only_committed hfair hstore hsteady hsalt_pos hsalt_pre hcommits
              (by omega) hev_c (qr.hsalt (m_c + 1) (by omega)) hc_c hright_c
          obtain ⟨m_del, hm_del, hev_del⟩ :=
            input_delivered hfair hsteady (by omega) hev_ans
          have hcleared := call_cleared_of_emit hstore hsteady hclock hsalt_pos hsalt_post hsalt_pre
            (by omega) hev_c (qr.hsalt (m_c + 1) (by omega)) hc_c (by omega) hev_del
          have hdel_ge : k ≤ m_del + 1 := by
            refine Classical.byContradiction fun hlt => ?_
            exact (hcleared k (by omega)).1 cl hcl_mem hcid_c.symm
          have hex_out : ∃ i, k ≤ i ∧ cl ∉ ((r.state i).state ()).claims :=
            ⟨m_del + 1, hdel_ge, fun hmem => (hcleared (m_del + 1) (Nat.le_refl _)).1 cl hmem hcid_c.symm⟩
          obtain ⟨i₀, hi₀_spec, hi₀_min⟩ := exists_min hex_out
          have hi₀_gt : k < i₀ := by
            refine Classical.byContradiction fun hle' => ?_
            have := hi₀_spec.1
            have : i₀ = k := by omega
            subst this; exact hi₀_spec.2 hcl_mem
          let i := i₀ - 1
          have hi_eq : i + 1 = i₀ := by omega
          have hcl_in_i : cl ∈ ((r.state i).state ()).claims :=
            Classical.byContradiction fun hnot => hi₀_min i (by omega) ⟨by omega, hnot⟩
          have hcl_out_i1 : cl ∉ ((r.state (i + 1)).state ()).claims := by rw [hi_eq]; exact hi₀_spec.2
          have hlt_pot : drainPot ((r.state (i + 1)).state ()) < drainPot ((r.state i).state ()) := by
            have hi_q : qr.m_quiet ≤ i := by omega
            have hi_r : qr.m_ready ≤ i := by omega
            rcases steady_state_eq_or_deliver hsteady qr i hi_r with hsame | ⟨e, hev_i⟩
            · rw [hsame] at hcl_out_i1; exact absurd hcl_in_i hcl_out_i1
            · obtain ⟨hmem_e, hstate_i, -, -⟩ := worker_deliver_state hev_i
              rw [hstate_i] at hcl_out_i1 ⊢
              let si := (r.state i).state ()
              have hfn_si : si.finish = none → si.sent = [] := finish_none_sent_nil i
              cases hmsg_i : e.msg with
              | submit _ => rw [hmsg_i] at hcl_out_i1; exact absurd hcl_in_i hcl_out_i1
              | ran id lease reply =>
                rw [hmsg_i] at hcl_out_i1; simp only [Worker.step, Worker.ran] at hcl_out_i1
                have hfl_cl (s0 : Worker.State) : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
                  unfold Worker.flush; split <;> rfl
                have hfr_cl (s0 : Worker.State) : (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
                  unfold Worker.flushReady; split
                  · exact hfl_cl _
                  · rfl
                split at hcl_out_i1 <;> (rw [hfr_cl] at hcl_out_i1; exact absurd hcl_in_i hcl_out_i1)
              | tick t salt =>
                obtain ⟨ht, hs⟩ := qr.hticks_net i hi_r e hmem_e t salt hmsg_i
                subst t; subst salt
                rw [hmsg_i] at hcl_out_i1
                simp only [Worker.step, Worker.tick] at hcl_out_i1 ⊢
                let s1 : Worker.State := { Worker.expire cfg si horizon with now_ms := horizon, salt := some salt₀ }
                let s2 : Worker.State := if Worker.waiting cfg s1.finish horizon then s1 else Worker.unsent s1
                have hs2_eq : s2 = s1 := by
                  dsimp only [s2]
                  cases hfi : s1.finish with
                  | none =>
                    simp only [Worker.waiting, Bool.false_eq_true, ↓reduceIte]
                    exact unsent_eq_of_none s1 hfi (hfn_si hfi)
                  | some fn =>
                    cases fn with
                    | mk fid ft =>
                      have hft : ft = horizon := (qr.hfinish i hi_q (fid, ft) hfi).1
                      subst hft; simp [horizon_waiting_true hfits]
                have hcl_not_s1 : cl ∉ s1.claims := by
                  have hli_cl (s0 : Worker.State) : (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
                    unfold Worker.list; split <;> rfl
                  have hfl_cl (s0 : Worker.State) : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
                    unfold Worker.flush; split <;> rfl
                  rw [hli_cl, hfl_cl] at hcl_out_i1
                  split at hcl_out_i1 <;> exact hcl_out_i1
                have hlt_cl : s1.claims.length < si.claims.length := by
                  have hnot_p : Worker.leased cfg horizon cl.2 = false := by
                    cases hp : Worker.leased cfg horizon cl.2 with
                    | false => rfl
                    | true => exact absurd (List.mem_filter.mpr ⟨hcl_in_i, hp⟩) hcl_not_s1
                  exact List.length_filter_lt_length_iff_exists.mpr ⟨cl, hcl_in_i, by simp [hnot_p]⟩
                have hru_le := List.length_filter_le (fun a : Worker.Attempt => Worker.leased cfg horizon a.since_ms) si.running
                have hli_le : drainPot (Worker.list (Q := Q) (A := A) (W := W) cfg
                    (Worker.flush (Q := Q) (A := A) (W := W) cfg s2).1).1 ≤
                    drainPot (Worker.flush (Q := Q) (A := A) (W := W) cfg s2).1 := by
                  unfold Worker.list; split
                  · exact Nat.le_refl _
                  · simp only [drainPot, Worker.call, List.length_nil]; omega
                have hfl_le : drainPot (Worker.flush (Q := Q) (A := A) (W := W) cfg s2).1 ≤ drainPot s2 :=
                  hfl_pot s2 (by rw [hs2_eq]; exact hfn_si)
                have hs1_lt : drainPot s1 < drainPot si := by
                  simp only [drainPot, s1, Worker.expire] at hlt_cl ⊢; omega
                exact Nat.lt_of_le_of_lt (Nat.le_trans hli_le hfl_le) (by rw [hs2_eq]; exact hs1_lt)
              | store rep =>
                rw [hmsg_i] at hcl_out_i1
                simp only [Worker.step, Worker.stored] at hcl_out_i1 ⊢
                have hfl_cl (s0 : Worker.State) : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
                  unfold Worker.flush; split <;> rfl
                have hfr_cl (s0 : Worker.State) : (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
                  unfold Worker.flushReady; split
                  · exact hfl_cl _
                  · rfl
                have hfn_cl (s0 : Worker.State) : (Worker.finished (Q := Q) cfg s0 rep).1.claims = s0.claims := by
                  unfold Worker.finished; split
                  · split
                    · rfl
                    · exact hfr_cl _
                  · exact hfr_cl _
                have hcl_fields : (Worker.claimed (Q := Q) cfg si rep).1.listing = si.listing ∧
                    (Worker.claimed (Q := Q) cfg si rep).1.finish = si.finish ∧
                    (Worker.claimed (Q := Q) cfg si rep).1.sent = si.sent := by
                  have hcn_f (s0 : Worker.State) : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing ∧
                      (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.finish = s0.finish ∧
                      (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.sent = s0.sent := by
                    unfold Worker.claimNext; split
                    · split <;> exact ⟨rfl, rfl, rfl⟩
                    · exact ⟨rfl, rfl, rfl⟩
                  unfold Worker.claimed; split
                  · next cl0 _ =>
                    have hst_f (s0 : Worker.State) (t0 : Int64) :
                        (Worker.started (Q := Q) (A := A) (W := W) cfg s0 t0 rep.result).1.listing = s0.listing ∧
                        (Worker.started (Q := Q) (A := A) (W := W) cfg s0 t0 rep.result).1.finish = s0.finish ∧
                        (Worker.started (Q := Q) (A := A) (W := W) cfg s0 t0 rep.result).1.sent = s0.sent := by
                      unfold Worker.started; split <;> exact ⟨rfl, rfl, rfl⟩
                    let hf := hst_f { si with claims := si.claims.erase cl0 } cl0.2
                    exact ⟨(hcn_f _).1.trans hf.1, (hcn_f _).2.1.trans hf.2.1, (hcn_f _).2.2.trans hf.2.2⟩
                  · exact ⟨rfl, rfl, rfl⟩
                have hen_eq : (Worker.enlisted (Q := Q) cfg (Worker.claimed (Q := Q) cfg si rep).1 rep).1 =
                    (Worker.claimed (Q := Q) cfg si rep).1 := by
                  unfold Worker.enlisted; rw [hcl_fields.1]
                  have hne_li : si.listing.map (·.1) ≠ some rep.id := hno_enlist i (by omega) e rep hev_i hmsg_i
                  simp only [hne_li, ↓reduceIte]
                rw [hen_eq] at hcl_out_i1 ⊢
                rw [hfn_cl] at hcl_out_i1
                have hfn_le : drainPot (Worker.finished (Q := Q) cfg (Worker.claimed (Q := Q) cfg si rep).1 rep).1 ≤
                    drainPot (Worker.claimed (Q := Q) cfg si rep).1 := by
                  unfold Worker.finished; split
                  · next hmatch =>
                    rw [hcl_fields.2.1] at hmatch
                    cases hfi : si.finish with
                    | none => rw [hfi] at hmatch; cases hmatch
                    | some fn =>
                      rw [hfi] at hmatch; simp only [Option.map_some, Option.some.injEq] at hmatch
                      rw [hfin_not_again i e rep fn hi_q hmem_e hmsg_i hfi hmatch.symm]
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      refine Nat.le_trans (hfr_pot _ (fun _ => rfl)) ?_
                      simp only [drainPot, List.length_nil]; omega
                  · exact hfr_pot _ (by rw [hcl_fields.2.1, hcl_fields.2.2]; exact hfn_si)
                unfold Worker.claimed at hcl_out_i1 ⊢
                cases hfind : ((r.state i).state ()).claims.find? (·.1 == rep.id) with
                | none => rw [hfind] at hcl_out_i1; exact absurd hcl_in_i hcl_out_i1
                | some cl0 =>
                  have hmem0 := List.mem_of_find?_eq_some hfind
                  have hlen0 := List.length_erase_of_mem hmem0
                  have hpos0 := List.length_pos_of_mem hmem0
                  unfold Worker.claimed at hfn_le; rw [hfind] at hfn_le
                  refine Nat.lt_of_le_of_lt hfn_le (Nat.lt_of_le_of_lt (hcn_pot _) ?_)
                  unfold Worker.started; split
                  · dsimp only [si]; simp only [drainPot, List.length_append, List.length_cons, List.length_nil, hlen0]; omega
                  · dsimp only [si]; simp only [drainPot, hlen0]; omega
          have hpot_i := hpot_mono k i hk (by omega)
          exact ih (i + 1) (by omega) (by omega)
      have hcase_running : ∀ k, m' ≤ k → drainPot ((r.state k).state ()) ≤ v + 1 →
          ((r.state k).state ()).running ≠ [] → False := by
        intro k hk hlek hne
        cases hru_eq : ((r.state k).state ()).running with
        | nil => exact hne hru_eq
        | cons a _ =>
          have ha_mem : a ∈ ((r.state k).state ()).running := by rw [hru_eq]; exact List.mem_cons_self ..
          obtain ⟨m_out, hm_out, ha_out⟩ :=
            running_eventually_removed hfair hstore hfits hsteady hclock hsalt_pos hsalt_post hsalt_pre
              hanswered qr (by omega) ha_mem
          obtain ⟨i₀, hi₀_spec, hi₀_min⟩ := exists_min (P := fun i => k ≤ i ∧ a ∉ ((r.state i).state ()).running) ⟨m_out, hm_out, ha_out⟩
          have hi₀_gt : k < i₀ := by
            refine Classical.byContradiction fun hle' => ?_
            have := hi₀_spec.1
            have : i₀ = k := by omega
            subst this; exact hi₀_spec.2 ha_mem
          let i := i₀ - 1
          have hi_eq : i + 1 = i₀ := by omega
          have ha_in_i : a ∈ ((r.state i).state ()).running :=
            Classical.byContradiction fun hnot => hi₀_min i (by omega) ⟨by omega, hnot⟩
          have ha_out_i1 : a ∉ ((r.state (i + 1)).state ()).running := by rw [hi_eq]; exact hi₀_spec.2
          have hlt_pot : drainPot ((r.state (i + 1)).state ()) < drainPot ((r.state i).state ()) := by
            have hi_q : qr.m_quiet ≤ i := by omega
            have hi_r : qr.m_ready ≤ i := by omega
            rcases steady_state_eq_or_deliver hsteady qr i hi_r with hsame | ⟨e, hev_i⟩
            · rw [hsame] at ha_out_i1; exact absurd ha_in_i ha_out_i1
            · obtain ⟨hmem_e, hstate_i, -, -⟩ := worker_deliver_state hev_i
              rw [hstate_i] at ha_out_i1 ⊢
              let si := (r.state i).state ()
              have hfn_si : si.finish = none → si.sent = [] := finish_none_sent_nil i
              cases hmsg_i : e.msg with
              | submit _ => rw [hmsg_i] at ha_out_i1; exact absurd ha_in_i ha_out_i1
              | store rep =>
                rw [hmsg_i] at ha_out_i1; simp only [Worker.step, Worker.stored] at ha_out_i1
                have hfl_ru (s0 : Worker.State) : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.running = s0.running := by
                  unfold Worker.flush; split <;> rfl
                have hfr_ru (s0 : Worker.State) : (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.running = s0.running := by
                  unfold Worker.flushReady; split
                  · exact hfl_ru _
                  · rfl
                have hfn_ru (s0 : Worker.State) : (Worker.finished (Q := Q) cfg s0 rep).1.running = s0.running := by
                  unfold Worker.finished; split
                  · split
                    · rfl
                    · exact hfr_ru _
                  · exact hfr_ru _
                have hcn_ru (s0 : Worker.State) : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.running = s0.running := by
                  unfold Worker.claimNext; split
                  · split <;> rfl
                  · rfl
                have hen_ru (s0 : Worker.State) : (Worker.enlisted (Q := Q) cfg s0 rep).1.running = s0.running := by
                  unfold Worker.enlisted; split
                  · rw [hcn_ru]; split <;> rfl
                  · rfl
                rw [hfn_ru, hen_ru] at ha_out_i1
                have hcl_sub : a ∈ (Worker.claimed (Q := Q) cfg si rep).1.running := by
                  unfold Worker.claimed; split
                  · rw [hcn_ru]; unfold Worker.started; split
                    · exact List.mem_append_left _ ha_in_i
                    · exact ha_in_i
                  · exact ha_in_i
                exact absurd hcl_sub ha_out_i1
              | tick t salt =>
                obtain ⟨ht, hs⟩ := qr.hticks_net i hi_r e hmem_e t salt hmsg_i
                subst t; subst salt
                rw [hmsg_i] at ha_out_i1
                simp only [Worker.step, Worker.tick] at ha_out_i1 ⊢
                let s1 : Worker.State := { Worker.expire cfg si horizon with now_ms := horizon, salt := some salt₀ }
                let s2 : Worker.State := if Worker.waiting cfg s1.finish horizon then s1 else Worker.unsent s1
                have hs2_eq : s2 = s1 := by
                  dsimp only [s2]
                  cases hfi : s1.finish with
                  | none =>
                    simp only [Worker.waiting, Bool.false_eq_true, ↓reduceIte]
                    exact unsent_eq_of_none s1 hfi (hfn_si hfi)
                  | some fn =>
                    cases fn with
                    | mk fid ft =>
                      have hft : ft = horizon := (qr.hfinish i hi_q (fid, ft) hfi).1
                      subst hft; simp [horizon_waiting_true hfits]
                have ha_not_s1 : a ∉ s1.running := by
                  have hli_ru (s0 : Worker.State) : (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.running = s0.running := by
                    unfold Worker.list; split <;> rfl
                  have hfl_ru (s0 : Worker.State) : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.running = s0.running := by
                    unfold Worker.flush; split <;> rfl
                  rw [hli_ru, hfl_ru] at ha_out_i1
                  split at ha_out_i1 <;> exact ha_out_i1
                have hlt_ru : s1.running.length < si.running.length := by
                  have hnot_p : Worker.leased cfg horizon a.since_ms = false := by
                    cases hp : Worker.leased cfg horizon a.since_ms with
                    | false => rfl
                    | true => exact absurd (List.mem_filter.mpr ⟨ha_in_i, hp⟩) ha_not_s1
                  exact List.length_filter_lt_length_iff_exists.mpr ⟨a, ha_in_i, by simp [hnot_p]⟩
                have hcl_le := List.length_filter_le (fun c : Nat × Int64 => Worker.leased cfg horizon c.2) si.claims
                have hli_le : drainPot (Worker.list (Q := Q) (A := A) (W := W) cfg
                    (Worker.flush (Q := Q) (A := A) (W := W) cfg s2).1).1 ≤
                    drainPot (Worker.flush (Q := Q) (A := A) (W := W) cfg s2).1 := by
                  unfold Worker.list; split
                  · exact Nat.le_refl _
                  · simp only [drainPot, Worker.call, List.length_nil]; omega
                have hfl_le : drainPot (Worker.flush (Q := Q) (A := A) (W := W) cfg s2).1 ≤ drainPot s2 :=
                  hfl_pot s2 (by rw [hs2_eq]; exact hfn_si)
                have hs1_lt : drainPot s1 < drainPot si := by
                  simp only [drainPot, s1, Worker.expire] at hlt_ru ⊢; omega
                exact Nat.lt_of_le_of_lt (Nat.le_trans hli_le hfl_le) (by rw [hs2_eq]; exact hs1_lt)
              | ran id lease reply =>
                rw [hmsg_i] at ha_out_i1
                simp only [Worker.step, Worker.ran] at ha_out_i1 ⊢
                have hfl_ru (s0 : Worker.State) : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.running = s0.running := by
                  unfold Worker.flush; split <;> rfl
                have hfr_ru (s0 : Worker.State) : (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.running = s0.running := by
                  unfold Worker.flushReady; split
                  · exact hfl_ru _
                  · rfl
                have ha_not_sr : a ∉ (si.running.filter fun x => !(x.id = id ∧ x.lease = lease)) := by
                  split at ha_out_i1 <;> (rw [hfr_ru] at ha_out_i1; exact ha_out_i1)
                have hlt_ru : (si.running.filter fun x => !(x.id = id ∧ x.lease = lease)).length < si.running.length := by
                  have hnot_p : (!(decide (a.id = id ∧ a.lease = lease))) = false := by
                    cases hp : !(decide (a.id = id ∧ a.lease = lease)) with
                    | false => rfl
                    | true => exact absurd (List.mem_filter.mpr ⟨ha_in_i, hp⟩) ha_not_sr
                  exact List.length_filter_lt_length_iff_exists.mpr ⟨a, ha_in_i, by rw [hnot_p]; decide⟩
                split
                · refine Nat.lt_of_le_of_lt (hfr_pot _ hfn_si) ?_
                  simp only [drainPot]; dsimp only [si] at hlt_ru; omega
                · refine Nat.lt_of_le_of_lt (hfr_pot _ hfn_si) ?_
                  simp only [drainPot, List.length_append, List.length_singleton]; dsimp only [si] at hlt_ru; omega
          have hpot_i := hpot_mono k i hk (by omega)
          exact ih (i + 1) (by omega) (by omega)
      have hcase_finish : ∀ k fn, m' ≤ k → drainPot ((r.state k).state ()) ≤ v + 1 →
          ((r.state k).state ()).finish = some fn → False := by
        intro k fn hk hlek hfn
        obtain ⟨-, -, m_f, e_f, c_f, hmf_r, -, hev_f, hc_f, hright_f, hcid_f⟩ := qr.hfinish k (by omega) fn hfn
        obtain ⟨m_out, m_ans, a_f, hm_out, hm_ans, -, hev_ans, -, -, -, -⟩ :=
          post_n0_reply_only_committed hfair hstore hsteady hsalt_pos hsalt_pre hcommits
            (by omega) hev_f (qr.hsalt (m_f + 1) (by omega)) hc_f hright_f
        obtain ⟨m_del, hm_del, hev_del⟩ :=
          input_delivered hfair hsteady (by omega) hev_ans
        have hcleared := call_cleared_of_emit hstore hsteady hclock hsalt_pos hsalt_post hsalt_pre
          (by omega) hev_f (qr.hsalt (m_f + 1) (by omega)) hc_f (by omega) hev_del
        have hdel_ge : k ≤ m_del + 1 := by
          refine Classical.byContradiction fun hlt => ?_
          have hne := (hcleared k (by omega)).2.2
          rw [hfn, hcid_f] at hne; exact hne rfl
        obtain ⟨i₀, hi₀_spec, hi₀_min⟩ := exists_min
          (P := fun i => k ≤ i ∧ ((r.state i).state ()).finish ≠ some fn)
          ⟨m_del + 1, hdel_ge, fun h => by
            have hne := (hcleared (m_del + 1) (Nat.le_refl _)).2.2
            rw [h, hcid_f] at hne; exact hne rfl⟩
        have hi₀_gt : k < i₀ := by
          refine Classical.byContradiction fun hle' => ?_
          have := hi₀_spec.1
          have : i₀ = k := by omega
          subst this; exact hi₀_spec.2 hfn
        let i := i₀ - 1
        have hi_eq : i + 1 = i₀ := by omega
        have hfn_i : ((r.state i).state ()).finish = some fn :=
          Classical.byContradiction fun hnot => hi₀_min i (by omega) ⟨by omega, hnot⟩
        have hfn_i1 : ((r.state (i + 1)).state ()).finish ≠ some fn := by rw [hi_eq]; exact hi₀_spec.2
        have hlt_pot : drainPot ((r.state (i + 1)).state ()) < drainPot ((r.state i).state ()) := by
          have hi_q : qr.m_quiet ≤ i := by omega
          have hi_r : qr.m_ready ≤ i := by omega
          have hsent_ne : ((r.state i).state ()).sent ≠ [] := (qr.hfinish i hi_q fn hfn_i).2.1
          rcases steady_state_eq_or_deliver hsteady qr i hi_r with hsame | ⟨e, hev_i⟩
          · rw [hsame] at hfn_i1; exact absurd hfn_i hfn_i1
          · obtain ⟨hmem_e, hstate_i, -, -⟩ := worker_deliver_state hev_i
            rw [hstate_i] at hfn_i1 ⊢
            let si := (r.state i).state ()
            have hfl_fn (s0 : Worker.State) (hf : s0.finish = some fn) :
                (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.finish = some fn := by
              unfold Worker.flush; simp [hf]
            have hfr_fn (s0 : Worker.State) (hf : s0.finish = some fn) :
                (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.finish = some fn := by
              unfold Worker.flushReady; split
              · exact hfl_fn s0 hf
              · exact hf
            cases hmsg_i : e.msg with
            | submit _ => rw [hmsg_i] at hfn_i1; exact absurd hfn_i hfn_i1
            | ran id lease reply =>
              rw [hmsg_i] at hfn_i1; simp only [Worker.step, Worker.ran] at hfn_i1
              split at hfn_i1 <;> (refine absurd (hfr_fn _ ?_) hfn_i1; exact hfn_i)
            | tick t salt =>
              obtain ⟨ht, hs⟩ := qr.hticks_net i hi_r e hmem_e t salt hmsg_i
              subst t; subst salt
              rw [hmsg_i] at hfn_i1; simp only [Worker.step, Worker.tick] at hfn_i1
              have hli_fn (s0 : Worker.State) : (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.finish = s0.finish := by
                unfold Worker.list; split <;> rfl
              rw [hli_fn] at hfn_i1
              have hw : Worker.waiting cfg (some fn) horizon = true := by
                cases fn with | mk fid ft =>
                  have hft : ft = horizon := (qr.hfinish i hi_q (fid, ft) hfn_i).1
                  subst hft; exact horizon_waiting_true hfits
              have h1 : (if Worker.waiting cfg (Worker.expire cfg si horizon).finish horizon then
                  { Worker.expire cfg si horizon with now_ms := horizon, salt := some salt₀ }
                  else Worker.unsent { Worker.expire cfg si horizon with now_ms := horizon, salt := some salt₀ }).finish = some fn := by
                simp only [Worker.expire, si, hfn_i, hw, ↓reduceIte]
              exact absurd (hfl_fn _ h1) hfn_i1
            | store rep =>
              rw [hmsg_i] at hfn_i1
              simp only [Worker.step, Worker.stored] at hfn_i1 ⊢
              have hcl_fields : (Worker.claimed (Q := Q) cfg si rep).1.listing = si.listing ∧
                  (Worker.claimed (Q := Q) cfg si rep).1.finish = si.finish ∧
                  (Worker.claimed (Q := Q) cfg si rep).1.sent = si.sent := by
                have hcn_f (s0 : Worker.State) : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing ∧
                    (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.finish = s0.finish ∧
                    (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.sent = s0.sent := by
                  unfold Worker.claimNext; split
                  · split <;> exact ⟨rfl, rfl, rfl⟩
                  · exact ⟨rfl, rfl, rfl⟩
                unfold Worker.claimed; split
                · next cl0 _ =>
                  have hst_f (s0 : Worker.State) (t0 : Int64) :
                      (Worker.started (Q := Q) (A := A) (W := W) cfg s0 t0 rep.result).1.listing = s0.listing ∧
                      (Worker.started (Q := Q) (A := A) (W := W) cfg s0 t0 rep.result).1.finish = s0.finish ∧
                      (Worker.started (Q := Q) (A := A) (W := W) cfg s0 t0 rep.result).1.sent = s0.sent := by
                    unfold Worker.started; split <;> exact ⟨rfl, rfl, rfl⟩
                  let hf := hst_f { si with claims := si.claims.erase cl0 } cl0.2
                  exact ⟨(hcn_f _).1.trans hf.1, (hcn_f _).2.1.trans hf.2.1, (hcn_f _).2.2.trans hf.2.2⟩
                · exact ⟨rfl, rfl, rfl⟩
              have hen_eq : (Worker.enlisted (Q := Q) cfg (Worker.claimed (Q := Q) cfg si rep).1 rep).1 =
                  (Worker.claimed (Q := Q) cfg si rep).1 := by
                unfold Worker.enlisted; rw [hcl_fields.1]
                have hne_li : si.listing.map (·.1) ≠ some rep.id := hno_enlist i (by omega) e rep hev_i hmsg_i
                simp only [hne_li, ↓reduceIte]
              rw [hen_eq] at hfn_i1 ⊢
              have hcl_le : drainPot (Worker.claimed (Q := Q) cfg si rep).1 ≤ drainPot si := by
                unfold Worker.claimed; split
                · next cl0 hfind =>
                  have hmem0 := List.mem_of_find?_eq_some hfind
                  have hlen0 := List.length_erase_of_mem hmem0
                  have hpos0 := List.length_pos_of_mem hmem0
                  refine Nat.le_trans (hcn_pot _) ?_
                  unfold Worker.started; split
                  · simp only [drainPot, List.length_append, List.length_singleton, hlen0]; omega
                  · simp only [drainPot, hlen0]; omega
                · exact Nat.le_refl _
              unfold Worker.finished at hfn_i1 ⊢
              split at hfn_i1
              · next hmatch =>
                simp only [hmatch, ↓reduceIte]
                rw [hcl_fields.2.1, hfn_i] at hmatch
                simp only [Option.map_some, Option.some.injEq] at hmatch
                rw [hfin_not_again i e rep fn hi_q hmem_e hmsg_i hfn_i hmatch.symm]
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hpos_sent : 0 < (Worker.claimed (Q := Q) cfg si rep).1.sent.length := by
                  rw [hcl_fields.2.2]; exact List.length_pos_iff.mpr hsent_ne
                refine Nat.lt_of_le_of_lt (hfr_pot _ (fun _ => rfl)) ?_
                refine Nat.lt_of_lt_of_le ?_ hcl_le
                simp only [drainPot, List.length_nil]; omega
              · exact absurd (hfr_fn _ (hcl_fields.2.1.trans hfn_i)) hfn_i1
        have hpot_i := hpot_mono k i hk (by omega)
        exact ih (i + 1) (by omega) (by omega)
      by_cases hcl : ((r.state j).state ()).claims ≠ []
      · exact hcase_claims j hj hle hcl
      · by_cases hru : ((r.state j).state ()).running ≠ []
        · exact hcase_running j hj hle hru
        · cases hfi : ((r.state j).state ()).finish with
          | some fn => exact hcase_finish j fn hj hle hfi
          | none =>
            obtain ⟨m_in, hm_in, hev_in⟩ := qr.hticks_inf j (by omega)
            obtain ⟨m_tk, hm_tk, hev_tk⟩ :=
              input_delivered hfair hsteady (by omega) hev_in
            have hpot_tk : drainPot ((r.state m_tk).state ()) ≤ v + 1 :=
              Nat.le_trans (hpot_mono j m_tk hj (by omega)) hle
            by_cases hcl_tk : ((r.state m_tk).state ()).claims ≠ []
            · exact hcase_claims m_tk (by omega) hpot_tk hcl_tk
            · by_cases hru_tk : ((r.state m_tk).state ()).running ≠ []
              · exact hcase_running m_tk (by omega) hpot_tk hru_tk
              · cases hfi_tk : ((r.state m_tk).state ()).finish with
                | some fn => exact hcase_finish m_tk fn (by omega) hpot_tk hfi_tk
                | none =>
                  have hcl0 : ((r.state m_tk).state ()).claims = [] := Classical.not_not.mp hcl_tk
                  have hru0 : ((r.state m_tk).state ()).running = [] := Classical.not_not.mp hru_tk
                  have hsent0 : ((r.state m_tk).state ()).sent = [] := finish_none_sent_nil m_tk hfi_tk
                  have hans_pos : 0 < ((r.state m_tk).state ()).answers.length := by
                    have hfree0 := hzero m_tk (by omega)
                    have hbm := hfits.2.1
                    simp only [Worker.free, Worker.held, hcl0, hru0, hsent0, List.length_nil] at hfree0
                    omega
                  have hlt_tk : drainPot ((r.state (m_tk + 1)).state ()) < drainPot ((r.state m_tk).state ()) := by
                    obtain ⟨-, hstate_tk, -, -⟩ := worker_deliver_state hev_tk
                    rw [hstate_tk]
                    simp only [Worker.step, Worker.tick]
                    let s := (r.state m_tk).state ()
                    let s1 : Worker.State := { Worker.expire cfg s horizon with now_ms := horizon, salt := some salt₀ }
                    let s2 : Worker.State := if Worker.waiting cfg s1.finish horizon then s1 else Worker.unsent s1
                    have hs2_f : s2.salt = some salt₀ ∧ s2.finish = none ∧ s2.answers = s.answers ∧
                        s2.sent = [] ∧ s2.claims = [] ∧ s2.running = [] ∧ s2.listed = s.listed := by
                      have h1 : s1.finish = none := hfi_tk
                      have h2 : s1.sent = [] := hsent0
                      have h3 : s1.claims = [] := by simp [s1, Worker.expire, s, hcl0]
                      have h4 : s1.running = [] := by simp [s1, Worker.expire, s, hru0]
                      dsimp only [s2]
                      rw [h1]; simp only [Worker.waiting, Bool.false_eq_true, ↓reduceIte, Worker.unsent, h2, List.nil_append]
                      exact ⟨rfl, trivial, rfl, trivial, h3, h4, rfl⟩
                    have hli_le : drainPot (Worker.list (Q := Q) (A := A) (W := W) cfg
                        (Worker.flush (Q := Q) (A := A) (W := W) cfg s2).1).1 ≤
                        drainPot (Worker.flush (Q := Q) (A := A) (W := W) cfg s2).1 := by
                      unfold Worker.list; split
                      · exact Nat.le_refl _
                      · simp only [drainPot, Worker.call, List.length_nil]; omega
                    refine Nat.lt_of_le_of_lt hli_le ?_
                    unfold Worker.flush
                    have hne_ans : s2.answers.isEmpty = false := by
                      rw [hs2_f.2.2.1]; exact List.isEmpty_eq_false_iff.mpr (List.length_pos_iff.mp hans_pos)
                    rw [hs2_f.1, hs2_f.2.1, hne_ans]
                    simp only [Option.isNone_some, Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
                    have hfmax : 0 < cfg.finish_max.val := cfg.finish_max.property
                    simp only [drainPot, Worker.call, hs2_f.2.2.1, hs2_f.2.2.2.2.1, hs2_f.2.2.2.2.2.1,
                      hs2_f.2.2.2.2.2.2, List.length_nil, List.length_take, List.length_drop]
                    dsimp only [s]
                    rw [hcl0, hru0, hsent0]
                    simp only [List.length_nil]
                    omega
                  exact ih (m_tk + 1) (by omega) (by omega)
  exact hcontra (drainPot ((r.state m').state ())) m' (Nat.le_refl _) (Nat.le_refl _)

/-- Under `NoOrphanRanFrom r m₁`, from any `m ≥ max qr.m_quiet m₁`, `ListFires` eventually occurs. -/
private theorem reach_list_fires {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)} (hfair : r.Fair)
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {n₀ salt₀ wait_ms n m₁ : Nat} {horizon : Int64} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.event m = some (.input (.tick t salt)) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.event m = some (.input (.tick t salt)) → salt ≠ salt₀)
    (hcommits : StoreCommits r n₀ wait_ms) (hanswered : Answered r n₀)
    (qr : QuietRegime r store n₀ salt₀ n horizon)
    (hnoorph : NoOrphanRanFrom r m₁)
    {m : Nat} (hm_q : qr.m_quiet ≤ m) (hm_1 : m₁ ≤ m) :
    ∃ m_due, m ≤ m_due ∧ ListFires r salt₀ horizon m_due := by
  have hqr_n0 := qr.hm_n0
  have hqr_rq := qr.hm_rq
  refine Classical.byContradiction fun hno_lf => ?_
  have hnlf : ∀ j, m ≤ j → ¬ListFires r salt₀ horizon j := fun j hj hlf => hno_lf ⟨j, hj, hlf⟩
  have hex_ma : ∃ m_a, m ≤ m_a ∧
      (∀ j, m_a ≤ j → Worker.waiting cfg ((r.state j).state ()).listing horizon = false) ∧
      (∀ j, m_a ≤ j → ∀ e rep, r.event j = some (.deliver e) → e.msg = .store rep →
        ((r.state j).state ()).listing.map (·.1) ≠ some rep.id) := by
    by_cases hex : ∃ m_a, m ≤ m_a ∧ ((r.state m_a).state ()).listing = none
    · obtain ⟨m_a, hm_a, hnone⟩ := hex
      have hstays : ∀ j, m_a ≤ j → ((r.state j).state ()).listing = none := by
        intro j hj
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
        induction d with
        | zero => exact hnone
        | succ d ih =>
          rw [show m_a + (d + 1) = (m_a + d) + 1 by omega]
          by_cases heq : ((r.state ((m_a + d) + 1)).state ()).listing = ((r.state (m_a + d)).state ()).listing
          · exact heq.trans (ih (by omega))
          · rcases listing_change_cases hfits hsteady qr (by omega) heq with h0 | hlf
            · exact h0
            · exact absurd hlf (hnlf (m_a + d) (by omega))
      exact ⟨m_a, hm_a, fun j hj => by rw [hstays j hj]; rfl, fun j hj _ _ _ _ => by rw [hstays j hj]; simp⟩
    · have hconst : ∀ j, m ≤ j → ((r.state j).state ()).listing = ((r.state m).state ()).listing := by
        intro j hj
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
        induction d with
        | zero => rfl
        | succ d ih =>
          rw [show m + (d + 1) = (m + d) + 1 by omega]
          by_cases heq : ((r.state ((m + d) + 1)).state ()).listing = ((r.state (m + d)).state ()).listing
          · exact heq.trans (ih (by omega))
          · rcases listing_change_cases hfits hsteady qr (by omega) heq with h0 | hlf
            · exact absurd ⟨(m + d) + 1, by omega, h0⟩ hex
            · exact absurd hlf (hnlf (m + d) (by omega))
      have hnot_wait : Worker.waiting cfg ((r.state m).state ()).listing horizon = false := by
        cases hli : ((r.state m).state ()).listing with
        | none => rfl
        | some li =>
          cases hw : Worker.waiting cfg (some li) horizon with
          | false => rfl
          | true =>
            exfalso
            obtain ⟨-, m_l, e_l, c_l, hml_r, -, hev_l, hc_l, hright_l, hcid_l⟩ := qr.hlisting m hm_q li hli hw
            obtain ⟨m_out, m_ans, a_l, hm_out, hm_ans, -, hev_ans, -, -, -, -⟩ :=
              post_n0_reply_only_committed hfair hstore hsteady hsalt_pos hsalt_pre hcommits
                (by omega) hev_l (qr.hsalt (m_l + 1) (by omega)) hc_l hright_l
            obtain ⟨m_del, hm_del, hev_del⟩ :=
              input_delivered hfair hsteady (by omega) hev_ans
            have hcleared := call_cleared_of_emit hstore hsteady hclock hsalt_pos hsalt_post hsalt_pre
              (by omega) hev_l (qr.hsalt (m_l + 1) (by omega)) hc_l (by omega) hev_del
            have hdel_ge : m ≤ m_del + 1 := by
              refine Classical.byContradiction fun hlt => ?_
              have hne := (hcleared m (by omega)).2.1
              rw [hli, hcid_l] at hne; exact hne rfl
            have hsame := hconst (m_del + 1) hdel_ge
            have hne := (hcleared (m_del + 1) (Nat.le_refl _)).2.1
            rw [hsame, hli, hcid_l] at hne; exact hne rfl
      exact ⟨m, Nat.le_refl _, fun j hj => by rw [hconst j hj]; exact hnot_wait,
        fun j hj e rep hev hmsg hmatch => hex ⟨j + 1, by omega, listing_none_of_enlist_match hev hmsg hmatch⟩⟩
  obtain ⟨m_a, hm_a, hwait_false, hno_enlist⟩ := hex_ma
  let psi (s : Worker.State) : Nat := 2 * s.listed.length + s.claims.length
  have hpsi_step : ∀ j, m_a ≤ j → psi ((r.state (j + 1)).state ()) ≤ psi ((r.state j).state ()) := by
    intro j hj
    rcases steady_state_eq_or_deliver hsteady qr j (by omega) with hsame | ⟨e, hev⟩
    · rw [hsame]; exact Nat.le_refl _
    · obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hev
      rw [hstate]
      let s := (r.state j).state ()
      have hfl_p (s0 : Worker.State) : psi (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1 = psi s0 := by
        unfold Worker.flush; split <;> rfl
      have hfr_p (s0 : Worker.State) : psi (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1 = psi s0 := by
        unfold Worker.flushReady; split
        · exact hfl_p _
        · rfl
      cases hmsg : e.msg with
      | submit _ => exact Nat.le_refl _
      | ran _ _ _ =>
        simp only [Worker.step, Worker.ran]; split <;> (rw [hfr_p]; exact Nat.le_refl _)
      | tick t salt =>
        simp only [Worker.step, Worker.tick]
        have hli_p (s0 : Worker.State) : psi (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1 ≤ psi s0 := by
          unfold Worker.list; split
          · exact Nat.le_refl _
          · simp only [psi, Worker.call, List.length_nil]; omega
        refine Nat.le_trans (hli_p _) ?_
        rw [hfl_p]
        have hcl_le := List.length_filter_le (fun c : Nat × Int64 => Worker.leased cfg t c.2) s.claims
        split
        · simp only [psi, Worker.expire]; dsimp only [s] at hcl_le ⊢; omega
        · simp only [psi, Worker.unsent, Worker.expire]; dsimp only [s] at hcl_le ⊢; omega
      | store rep =>
        simp only [Worker.step, Worker.stored]
        have hfn_p (s0 : Worker.State) : psi (Worker.finished (Q := Q) cfg s0 rep).1 = psi s0 := by
          unfold Worker.finished; split
          · split
            · rfl
            · exact hfr_p _
          · exact hfr_p _
        have hcl_li : (Worker.claimed (Q := Q) cfg s rep).1.listing = s.listing := by
          have hcn_li (s0 : Worker.State) : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing := by
            unfold Worker.claimNext; split
            · split <;> rfl
            · rfl
          unfold Worker.claimed; split
          · rw [hcn_li]; unfold Worker.started; split <;> rfl
          · rfl
        have hen_eq : (Worker.enlisted (Q := Q) cfg (Worker.claimed (Q := Q) cfg s rep).1 rep).1 =
            (Worker.claimed (Q := Q) cfg s rep).1 := by
          unfold Worker.enlisted; rw [hcl_li]
          have hne_li : s.listing.map (·.1) ≠ some rep.id := hno_enlist j hj e rep hev hmsg
          simp only [hne_li, ↓reduceIte]
        rw [hfn_p, hen_eq]
        have hcn_p (s0 : Worker.State) : psi (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1 ≤ psi s0 := by
          cases hls : s0.listed with
          | nil => unfold Worker.claimNext; rw [hls]; exact Nat.le_refl _
          | cons id rest =>
            unfold Worker.claimNext; rw [hls]; dsimp only; split
            · simp only [psi]; rw [hls]; simp only [List.length_nil, List.length_cons]; omega
            · simp only [psi, Worker.call]; rw [hls]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
        unfold Worker.claimed; split
        · next cl0 hfind =>
          have hmem0 := List.mem_of_find?_eq_some hfind
          have hlen0 := List.length_erase_of_mem hmem0
          refine Nat.le_trans (hcn_p _) ?_
          unfold Worker.started; split <;> (simp only [psi, hlen0]; dsimp only [s]; omega)
        · exact Nat.le_refl _
  have hpsi_mono : ∀ j₁ j₂, m_a ≤ j₁ → j₁ ≤ j₂ → psi ((r.state j₂).state ()) ≤ psi ((r.state j₁).state ()) := by
    intro j₁ j₂ hj1 hj2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj2
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      rw [show j₁ + (d + 1) = (j₁ + d) + 1 by omega]
      exact Nat.le_trans (hpsi_step (j₁ + d) (by omega)) (ih (by omega))
  have hex_mb : ∃ m_b, m_a ≤ m_b ∧ ((r.state m_b).state ()).claims = [] := by
    have haux : ∀ v k, m_a ≤ k → psi ((r.state k).state ()) ≤ v →
        ∃ m_b, k ≤ m_b ∧ ((r.state m_b).state ()).claims = [] := by
      intro v
      induction v with
      | zero =>
        intro k _ hle
        exact ⟨k, Nat.le_refl _, List.eq_nil_of_length_eq_zero (by simp only [psi] at hle; omega)⟩
      | succ v ih =>
        intro k hk hle
        cases hcl_eq : ((r.state k).state ()).claims with
        | nil => exact ⟨k, Nat.le_refl _, hcl_eq⟩
        | cons cl _ =>
          have hcl_mem : cl ∈ ((r.state k).state ()).claims := by rw [hcl_eq]; exact List.mem_cons_self ..
          obtain ⟨-, m_c, e_c, c_c, hmc_r, -, hev_c, hc_c, hright_c, hcid_c⟩ := qr.hclaims k (by omega) cl hcl_mem
          obtain ⟨m_out, m_ans, a_c, hm_out, hm_ans, -, hev_ans, -, -, -, -⟩ :=
            post_n0_reply_only_committed hfair hstore hsteady hsalt_pos hsalt_pre hcommits
              (by omega) hev_c (qr.hsalt (m_c + 1) (by omega)) hc_c hright_c
          obtain ⟨m_del, hm_del, hev_del⟩ :=
            input_delivered hfair hsteady (by omega) hev_ans
          have hcleared := call_cleared_of_emit hstore hsteady hclock hsalt_pos hsalt_post hsalt_pre
            (by omega) hev_c (qr.hsalt (m_c + 1) (by omega)) hc_c (by omega) hev_del
          have hdel_ge : k ≤ m_del + 1 := by
            refine Classical.byContradiction fun hlt => ?_
            exact (hcleared k (by omega)).1 cl hcl_mem hcid_c.symm
          obtain ⟨i₀, hi₀_spec, hi₀_min⟩ := exists_min
            (P := fun i => k ≤ i ∧ cl ∉ ((r.state i).state ()).claims)
            ⟨m_del + 1, hdel_ge, fun hmem => (hcleared (m_del + 1) (Nat.le_refl _)).1 cl hmem hcid_c.symm⟩
          have hi₀_gt : k < i₀ := by
            refine Classical.byContradiction fun hle' => ?_
            have := hi₀_spec.1
            have : i₀ = k := by omega
            subst this; exact hi₀_spec.2 hcl_mem
          let i := i₀ - 1
          have hi_eq : i + 1 = i₀ := by omega
          have hcl_in_i : cl ∈ ((r.state i).state ()).claims :=
            Classical.byContradiction fun hnot => hi₀_min i (by omega) ⟨by omega, hnot⟩
          have hcl_out_i1 : cl ∉ ((r.state (i + 1)).state ()).claims := by rw [hi_eq]; exact hi₀_spec.2
          have hlt_psi : psi ((r.state (i + 1)).state ()) < psi ((r.state i).state ()) := by
            rcases steady_state_eq_or_deliver hsteady qr i (by omega) with hsame | ⟨e, hev_i⟩
            · rw [hsame] at hcl_out_i1; exact absurd hcl_in_i hcl_out_i1
            · obtain ⟨-, hstate_i, -, -⟩ := worker_deliver_state hev_i
              rw [hstate_i] at hcl_out_i1 ⊢
              let si := (r.state i).state ()
              have hfl_cl (s0 : Worker.State) : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
                unfold Worker.flush; split <;> rfl
              have hfr_cl (s0 : Worker.State) : (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
                unfold Worker.flushReady; split
                · exact hfl_cl _
                · rfl
              have hfl_p (s0 : Worker.State) : psi (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1 = psi s0 := by
                unfold Worker.flush; split <;> rfl
              have hfr_p (s0 : Worker.State) : psi (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1 = psi s0 := by
                unfold Worker.flushReady; split
                · exact hfl_p _
                · rfl
              cases hmsg_i : e.msg with
              | submit _ => rw [hmsg_i] at hcl_out_i1; exact absurd hcl_in_i hcl_out_i1
              | ran _ _ _ =>
                rw [hmsg_i] at hcl_out_i1; simp only [Worker.step, Worker.ran] at hcl_out_i1
                split at hcl_out_i1 <;> (rw [hfr_cl] at hcl_out_i1; exact absurd hcl_in_i hcl_out_i1)
              | tick t salt =>
                rw [hmsg_i] at hcl_out_i1
                simp only [Worker.step, Worker.tick] at hcl_out_i1 ⊢
                have hli_cl (s0 : Worker.State) : (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
                  unfold Worker.list; split <;> rfl
                rw [hli_cl, hfl_cl] at hcl_out_i1
                have hcl_not_exp : cl ∉ (Worker.expire cfg si t).claims := by
                  split at hcl_out_i1 <;> exact hcl_out_i1
                have hlt_cl : (Worker.expire cfg si t).claims.length < si.claims.length := by
                  have hnot_p : Worker.leased cfg t cl.2 = false := by
                    cases hp : Worker.leased cfg t cl.2 with
                    | false => rfl
                    | true => exact absurd (List.mem_filter.mpr ⟨hcl_in_i, hp⟩) hcl_not_exp
                  exact List.length_filter_lt_length_iff_exists.mpr ⟨cl, hcl_in_i, by simp [hnot_p]⟩
                have hli_p (s0 : Worker.State) : psi (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1 ≤ psi s0 := by
                  unfold Worker.list; split
                  · exact Nat.le_refl _
                  · simp only [psi, Worker.call, List.length_nil]; omega
                refine Nat.lt_of_le_of_lt (hli_p _) ?_
                rw [hfl_p]
                split
                · simp only [psi, Worker.expire] at hlt_cl ⊢; dsimp only [si] at hlt_cl; omega
                · simp only [psi, Worker.unsent, Worker.expire] at hlt_cl ⊢; dsimp only [si] at hlt_cl; omega
              | store rep =>
                rw [hmsg_i] at hcl_out_i1
                simp only [Worker.step, Worker.stored] at hcl_out_i1 ⊢
                have hfn_cl (s0 : Worker.State) : (Worker.finished (Q := Q) cfg s0 rep).1.claims = s0.claims := by
                  unfold Worker.finished; split
                  · split
                    · rfl
                    · exact hfr_cl _
                  · exact hfr_cl _
                have hfn_p (s0 : Worker.State) : psi (Worker.finished (Q := Q) cfg s0 rep).1 = psi s0 := by
                  unfold Worker.finished; split
                  · split
                    · rfl
                    · exact hfr_p _
                  · exact hfr_p _
                have hcl_li : (Worker.claimed (Q := Q) cfg si rep).1.listing = si.listing := by
                  have hcn_li (s0 : Worker.State) : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing := by
                    unfold Worker.claimNext; split
                    · split <;> rfl
                    · rfl
                  unfold Worker.claimed; split
                  · rw [hcn_li]; unfold Worker.started; split <;> rfl
                  · rfl
                have hen_eq : (Worker.enlisted (Q := Q) cfg (Worker.claimed (Q := Q) cfg si rep).1 rep).1 =
                    (Worker.claimed (Q := Q) cfg si rep).1 := by
                  unfold Worker.enlisted; rw [hcl_li]
                  have hne_li : si.listing.map (·.1) ≠ some rep.id := hno_enlist i (by omega) e rep hev_i hmsg_i
                  simp only [hne_li, ↓reduceIte]
                dsimp only [si] at hen_eq
                rw [hfn_cl, hen_eq] at hcl_out_i1
                rw [hfn_p, hen_eq]
                have hcn_p (s0 : Worker.State) : psi (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1 ≤ psi s0 := by
                  cases hls : s0.listed with
                  | nil => unfold Worker.claimNext; rw [hls]; exact Nat.le_refl _
                  | cons id rest =>
                    unfold Worker.claimNext; rw [hls]; dsimp only; split
                    · simp only [psi]; rw [hls]; simp only [List.length_nil, List.length_cons]; omega
                    · simp only [psi, Worker.call]; rw [hls]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
                unfold Worker.claimed at hcl_out_i1 ⊢
                cases hfind : ((r.state i).state ()).claims.find? (·.1 == rep.id) with
                | none => rw [hfind] at hcl_out_i1; exact absurd hcl_in_i hcl_out_i1
                | some cl0 =>
                  have hmem0 := List.mem_of_find?_eq_some hfind
                  have hlen0 := List.length_erase_of_mem hmem0
                  have hpos0 := List.length_pos_of_mem hmem0
                  refine Nat.lt_of_le_of_lt (hcn_p _) ?_
                  unfold Worker.started; split <;> (simp only [psi, hlen0]; omega)
          have hpsi_i := hpsi_mono k i hk (by omega)
          obtain ⟨m_b, hm_b, hnil⟩ := ih (i + 1) (by omega) (by omega)
          exact ⟨m_b, by omega, hnil⟩
    exact haux (psi ((r.state m_a).state ())) m_a (Nat.le_refl _) (Nat.le_refl _)
  obtain ⟨m_b, hm_b, hclaims_nil_mb⟩ := hex_mb
  have hclaims_nil : ∀ j, m_b ≤ j → ((r.state j).state ()).claims = [] := by
    intro j hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    induction d with
    | zero => exact hclaims_nil_mb
    | succ d ih =>
      have ih' := ih (by omega)
      rw [show m_b + (d + 1) = (m_b + d) + 1 by omega]
      rcases steady_state_eq_or_deliver hsteady qr (m_b + d) (by omega) with hsame | ⟨e, hev⟩
      · rw [hsame]; exact ih'
      · obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hev
        rw [hstate]
        have hfl_cl (s0 : Worker.State) : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
          unfold Worker.flush; split <;> rfl
        have hfr_cl (s0 : Worker.State) : (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
          unfold Worker.flushReady; split
          · exact hfl_cl _
          · rfl
        cases hmsg : e.msg with
        | submit _ => exact ih'
        | ran _ _ _ => simp only [Worker.step, Worker.ran]; split <;> (rw [hfr_cl]; exact ih')
        | tick t salt =>
          simp only [Worker.step, Worker.tick]
          have hli_cl (s0 : Worker.State) : (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
            unfold Worker.list; split <;> rfl
          rw [hli_cl, hfl_cl]
          split <;> simp [Worker.unsent, Worker.expire, ih']
        | store rep =>
          simp only [Worker.step, Worker.stored]
          have hfn_cl (s0 : Worker.State) : (Worker.finished (Q := Q) cfg s0 rep).1.claims = s0.claims := by
            unfold Worker.finished; split
            · split
              · rfl
              · exact hfr_cl _
            · exact hfr_cl _
          have hcl_eq : (Worker.claimed (Q := Q) cfg ((r.state (m_b + d)).state ()) rep).1 = (r.state (m_b + d)).state () := by
            unfold Worker.claimed; rw [ih']; rfl
          have hen_eq : (Worker.enlisted (Q := Q) cfg ((r.state (m_b + d)).state ()) rep).1 = (r.state (m_b + d)).state () := by
            unfold Worker.enlisted
            have hne_li := hno_enlist (m_b + d) (by omega) e rep hev hmsg
            simp only [hne_li, ↓reduceIte]
          rw [hfn_cl, hcl_eq, hen_eq]; exact ih'
  obtain ⟨m_c, hm_c, hfree_mc⟩ :=
    drain_to_free hfair hstore hfits hsteady hclock hsalt_pos hsalt_post hsalt_pre hcommits hanswered qr (by omega : qr.m_quiet ≤ m_b)
  have hheld_mono : ∀ j, m_c ≤ j → Worker.held ((r.state (j + 1)).state ()) ≤ Worker.held ((r.state j).state ()) := by
    intro j hj
    rcases steady_state_eq_or_deliver hsteady qr j (by omega) with hsame | ⟨e, hev⟩
    · rw [hsame]; exact Nat.le_refl _
    · obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hev
      rw [hstate]
      let s := (r.state j).state ()
      cases hmsg : e.msg with
      | submit _ => exact Nat.le_refl _
      | tick t salt =>
        simp only [Worker.step, Worker.tick]
        rw [Worker.list_held]
        refine Nat.le_trans (Worker.flush_held _) ?_
        have hr := List.length_filter_le (fun a : Worker.Attempt => Worker.leased cfg t a.since_ms) s.running
        have hc := List.length_filter_le (fun c : Nat × Int64 => Worker.leased cfg t c.2) s.claims
        split
        · simp only [Worker.held, Worker.expire]; dsimp only [s] at hr hc; omega
        · rw [Worker.unsent_held]; simp only [Worker.held, Worker.expire]; dsimp only [s] at hr hc; omega
      | store rep =>
        simp only [Worker.step, Worker.stored]
        have hcl_eq : (Worker.claimed (Q := Q) cfg s rep).1 = s := by
          unfold Worker.claimed; rw [hclaims_nil j (by omega)]; rfl
        have hen_eq : (Worker.enlisted (Q := Q) cfg s rep).1 = s := by
          unfold Worker.enlisted
          have hne_li : s.listing.map (·.1) ≠ some rep.id := hno_enlist j (by omega) e rep hev hmsg
          simp only [hne_li, ↓reduceIte]
        rw [hcl_eq, hen_eq]
        exact Worker.finished_held s rep
      | ran id lease reply =>
        simp only [Worker.step, Worker.ran]
        obtain ⟨a, ha_mem, ha_id, ha_le⟩ := hnoorph j e id lease reply (by omega) hev hmsg
        have hlt_ru : (s.running.filter fun x => !(x.id = id ∧ x.lease = lease)).length < s.running.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨a, ha_mem, by simp [ha_id, ha_le]⟩
        split
        · refine Nat.le_trans (Worker.flushReady_held _) ?_
          simp only [Worker.held]; dsimp only [s] at hlt_ru; omega
        · refine Nat.le_trans (Worker.flushReady_held _) ?_
          simp only [Worker.held, List.length_append, List.length_singleton]; dsimp only [s] at hlt_ru; omega
  have hfree_pos : ∀ j, m_c ≤ j → 0 < Worker.free cfg ((r.state j).state ()) := by
    intro j hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    induction d with
    | zero => exact hfree_mc
    | succ d ih =>
      rw [show m_c + (d + 1) = (m_c + d) + 1 by omega]
      have h1 := hheld_mono (m_c + d) (by omega)
      have h2 := ih (by omega)
      simp only [Worker.free] at h2 ⊢; omega
  obtain ⟨m_in, hm_in, hev_in⟩ := qr.hticks_inf m_c (by omega)
  obtain ⟨m_tk, hm_tk, hev_tk⟩ :=
    input_delivered hfair hsteady (by omega) hev_in
  have hlf_tk : ListFires r salt₀ horizon m_tk := by
    obtain ⟨-, hstate_tk, -, -⟩ := worker_deliver_state hev_tk
    let s := (r.state m_tk).state ()
    let s1 : Worker.State := { Worker.expire cfg s horizon with now_ms := horizon, salt := some salt₀ }
    let s2 : Worker.State := if Worker.waiting cfg s1.finish horizon then s1 else Worker.unsent s1
    let s3 : Worker.State := (Worker.flush (Q := Q) (A := A) (W := W) cfg s2).1
    have hcl_s : s.claims = [] := hclaims_nil m_tk (by omega)
    have hwait_s : Worker.waiting cfg s.listing horizon = false := hwait_false m_tk (by omega)
    have hfree_s : 0 < Worker.free cfg s := hfree_pos m_tk (by omega)
    have hs3_f : s3.listing = s.listing ∧ s3.now_ms = horizon ∧ s3.claims = [] ∧ 0 < Worker.free cfg s3 := by
      have hfl_li (s0 : Worker.State) : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing := by
        unfold Worker.flush; split <;> rfl
      have hfl_cl (s0 : Worker.State) : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
        unfold Worker.flush; split <;> rfl
      have hfl_n (s0 : Worker.State) : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.now_ms = s0.now_ms := by
        unfold Worker.flush; split
        · rfl
        · simp [Worker.call]
      have hs1_cl : s1.claims = [] := by simp [s1, Worker.expire, hcl_s]
      have hs2_f : s2.listing = s.listing ∧ s2.now_ms = horizon ∧ s2.claims = [] := by
        dsimp only [s2]; split <;> exact ⟨rfl, rfl, hs1_cl⟩
      have hs2_held : Worker.held s2 ≤ Worker.held s := by
        have hr := List.length_filter_le (fun a : Worker.Attempt => Worker.leased cfg horizon a.since_ms) s.running
        have hc := List.length_filter_le (fun c : Nat × Int64 => Worker.leased cfg horizon c.2) s.claims
        dsimp only [s2]; split
        · simp only [Worker.held, s1, Worker.expire]; omega
        · rw [Worker.unsent_held]; simp only [Worker.held, s1, Worker.expire]; omega
      have hs3_held : Worker.held s3 ≤ Worker.held s := Nat.le_trans (Worker.flush_held s2) hs2_held
      refine ⟨(hfl_li s2).trans hs2_f.1, (hfl_n s2).trans hs2_f.2.1, (hfl_cl s2).trans hs2_f.2.2, ?_⟩
      simp only [Worker.free] at hfree_s ⊢; omega
    have hcond : (Worker.waiting cfg s3.listing s3.now_ms ||
        s3.claims.any (fun c => Worker.waiting cfg (some c) s3.now_ms) ||
        decide (Worker.free cfg s3 = 0)) = false := by
      rw [hs3_f.1, hs3_f.2.1, hs3_f.2.2.1, hwait_s]
      have hne0 : Worker.free cfg s3 ≠ 0 := Nat.ne_of_gt hs3_f.2.2.2
      simp [hne0]
    let c_due : Db.Call (Q ⊕ Req) := ⟨s3.callId, .inr (.due horizon (cfg.spread.val * Worker.free cfg s3))⟩
    have hno_wait_claims : (((r.state m_tk).state ()).claims.any fun cl => Worker.waiting cfg (some cl) horizon) = false := by
      have : ((r.state m_tk).state ()).claims = [] := hcl_s
      rw [this]; rfl
    refine ⟨⟨none, (), .tick horizon salt₀⟩, c_due, cfg.spread.val * Worker.free cfg s3, hev_tk, rfl, ?_, rfl,
      Nat.mul_pos cfg.spread.property hs3_f.2.2.2, ?_, ?_, hno_wait_claims, ?_⟩
    · simp only [Worker.step, Worker.tick, List.mem_append]; right
      change Effect.emit (Worker.Out.store c_due) ∈ (Worker.list (Q := Q) (A := A) (W := W) cfg s3).2
      unfold Worker.list
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte, Worker.call, hs3_f.2.1, List.mem_singleton]
      rfl
    · rw [hstate_tk]
      change (Worker.list (Q := Q) (A := A) (W := W) cfg s3).1.listing = some (c_due.id, horizon)
      unfold Worker.list
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte, hs3_f.2.1]; rfl
    · rw [hstate_tk]
      change (Worker.list (Q := Q) (A := A) (W := W) cfg s3).1.listed = []
      unfold Worker.list
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [hstate_tk]
      change 0 < Worker.free cfg (Worker.list (Q := Q) (A := A) (W := W) cfg s3).1
      unfold Worker.list
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte, Worker.free, Worker.held, Worker.call]
      exact hs3_f.2.2.2
  exact hnlf m_tk (by omega) hlf_tk

/-- Bundle describing one complete listing cycle: fired at `m_due`, observed at `m_out_due`,
committed at `m_ans_due` with `.due ids`, and delivered at `m_del`. -/
private structure ListingCycle (r : Run cfg env) (store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W))
    (salt₀ : Nat) (horizon : Int64) (m_start : Nat) where
  m_due : Nat
  m_out_due : Nat
  m_ans_due : Nat
  m_del : Nat
  e_due : Envelope (Worker.sig Q A W R)
  c_due : Db.Call (Q ⊕ Req)
  lim : Nat
  e_del : Envelope (Worker.sig Q A W R)
  ids : List Int64
  hm_due : m_start ≤ m_due
  hm_out : m_due < m_out_due
  hm_ans : m_out_due < m_ans_due
  hm_del : m_ans_due < m_del
  hev_due : r.event m_due = some (.deliver e_due)
  he_msg : e_due.msg = .tick horizon salt₀
  hc_due : Effect.emit (Worker.Out.store c_due) ∈ (Worker.step cfg ((r.state m_due).state ()) e_due.msg).2
  hreq_due : c_due.request = .inr (.due horizon lim)
  hlim_pos : 0 < lim
  hev_out : r.event m_out_due = some (.output (.store c_due))
  hev_ans : r.event m_ans_due = some (.input (.store ⟨c_due.id, .committed (.inr (.due ids))⟩))
  hgone_out : ∀ w ∈ (store m_out_due).worlds, Gone c_due.id w
  huniq_out : ∀ j c', m_out_due < j → r.event j = some (.output (.store c')) → c'.id ≠ c_due.id
  hno_rep : ∀ j rep, j < m_ans_due → r.event j = some (.input (.store rep)) → rep.id ≠ c_due.id
  hlisting_due : ((r.state (m_due + 1)).state ()).listing = some (c_due.id, horizon)
  hlisted_due : ((r.state (m_due + 1)).state ()).listed = []
  hno_wait_claims : (((r.state m_due).state ()).claims.any fun cl => Worker.waiting cfg (some cl) horizon) = false
  hev_del : r.event m_del = some (.deliver e_del)
  hmsg_del : e_del.msg = .store ⟨c_due.id, .committed (.inr (.due ids))⟩
  hlisting_del : ((r.state m_del).state ()).listing = some (c_due.id, horizon)
  hlisted_del : ((r.state m_del).state ()).listed = []
  hclaims_del : ((r.state m_del).state ()).claims = []
  hfree_del : 0 < Worker.free cfg ((r.state m_del).state ())
  hturn_del : ((r.state m_del).state ()).turn = ((r.state m_due).state ()).turn
  hlisting_after : ((r.state (m_del + 1)).state ()).listing = none
  hturn_after : ((r.state (m_del + 1)).state ()).turn = ((r.state m_due).state ()).turn + 1

/-- Complete a `ListFires` event at `m_due ≥ max qr.m_quiet m₁` into a full `ListingCycle`. -/
private theorem complete_listing_cycle {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)} (hfair : r.Fair)
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {n₀ salt₀ wait_ms n m₁ m_start m_due : Nat} {horizon : Int64}
    (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hsalt_pos : 0 < salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.event m = some (.input (.tick t salt)) → salt ≠ salt₀)
    (hcommits : StoreCommits r n₀ wait_ms)
    (qr : QuietRegime r store n₀ salt₀ n horizon)
    (hnoorph : NoOrphanRanFrom r m₁)
    (hm_start : m_start ≤ m_due) (hm_q : qr.m_quiet ≤ m_due) (hm_1 : m₁ ≤ m_due)
    (hlf : ListFires r salt₀ horizon m_due) :
    ∃ lc : ListingCycle r store salt₀ horizon m_start, lc.m_due = m_due := by
  obtain ⟨e_due, c_due, lim, hev_due, he_msg, hc_due, hreq_due, hlim_pos,
    hlisting_due, hlisted_due, hno_wait_claims, hfree_due⟩ := hlf
  have hqr_n0 := qr.hm_n0
  have hqr_rq := qr.hm_rq
  have hdue_n0 : n₀ ≤ m_due := by omega
  have hdue_r : qr.m_ready ≤ m_due := by omega
  have hright_due : c_due.request.isRight := by rw [hreq_due]; rfl
  obtain ⟨m_out_due, m_ans_due, a_due, hm_out, hm_ans, hev_out, hev_ans,
    hgone_out, huniq_out, huniq_in, hnet_only⟩ :=
    post_n0_reply_only_committed hfair hstore hsteady hsalt_pos hsalt_pre hcommits
      hdue_n0 hev_due (qr.hsalt (m_due + 1) (by omega)) hc_due hright_due
  have ha_due : ∃ ids, a_due = .inr (.due ids) := by
    have hpost := committed_call_post hstore hm_ans hev_out hgone_out huniq_out hev_ans
      (P := fun a _ => ∃ ids, a = .inr (.due ids))
      (fun w ctx a db' hrun _ => by
        rw [hreq_due] at hrun
        simp only [Worker.handler, beside, Queue.handler, Query.txn_map] at hrun
        obtain ⟨b, hb, rfl⟩ := Queue.run_map _ _ hrun
        obtain ⟨ids, _, rfl⟩ := Queue.run_map _ _ hb
        exact ⟨ids, rfl⟩)
      (fun _ _ _ hp _ => hp) (fun _ _ _ _ hp _ => hp) (fun _ _ _ hp => hp)
    cases hw : (store (m_ans_due + 1)).worlds with
    | nil => exact absurd hw (store_worlds_ne_nil hstore (m_ans_due + 1))
    | cons w _ => exact hpost.1 w (hw ▸ List.mem_cons_self ..)
  obtain ⟨ids, rfl⟩ := ha_due
  have hno_rep : ∀ j rep, j < m_ans_due → r.event j = some (.input (.store rep)) → rep.id ≠ c_due.id :=
    fun j rep hlt hevj hid => by have := (huniq_in j rep hevj hid).1; omega
  obtain ⟨m_del0, hm_del0, hev_del0⟩ :=
    input_delivered hfair hsteady (by omega) hev_ans
  have hex_del : ∃ j, m_due + 1 ≤ j ∧ ∃ e rep, r.event j = some (.deliver e) ∧ e.msg = .store rep ∧ rep.id = c_due.id :=
    ⟨m_del0, by omega, ⟨none, (), .store ⟨c_due.id, .committed (.inr (.due ids))⟩⟩,
      ⟨c_due.id, .committed (.inr (.due ids))⟩, hev_del0, rfl, rfl⟩
  obtain ⟨m_del, hm_del_spec, hm_del_min⟩ := exists_min hex_del
  obtain ⟨e_del, rep_del, hev_del, hmsg_del_raw, hrep_id⟩ := hm_del_spec.2
  have hnet_no_before : ∀ j, j ≤ m_ans_due → ∀ e ∈ (r.state j).net, ∀ rep, e.msg = .store rep → rep.id ≠ c_due.id := by
    intro j
    induction j with
    | zero => intro _ e hm; rw [r.init] at hm; cases hm
    | succ j ih =>
      intro hj e hmem rep hmsg
      rcases net_mem_prev hmem with hprev | ⟨x, hevx, rfl⟩
      · exact ih (by omega) e hprev rep hmsg
      · dsimp only at hmsg; subst hmsg; exact hno_rep j rep (by omega) hevx
  have hm_ans_lt_del : m_ans_due < m_del := by
    refine Classical.byContradiction fun hle => ?_
    exact hnet_no_before m_del (by omega) e_del (worker_deliver_state hev_del).1 rep_del hmsg_del_raw hrep_id
  have hrep_eq : rep_del = ⟨c_due.id, .committed (.inr (.due ids))⟩ := by
    have hres_eq := hnet_only m_del e_del rep_del (worker_deliver_state hev_del).1 hmsg_del_raw hrep_id
    cases rep_del; dsimp only at hrep_id hres_eq; subst hrep_id; rw [hres_eq]
  have hmsg_del : e_del.msg = .store ⟨c_due.id, .committed (.inr (.due ids))⟩ := by
    rw [hmsg_del_raw, hrep_eq]
  have hclaims_due : ((r.state m_due).state ()).claims = [] := by
    cases hc : ((r.state m_due).state ()).claims with
    | nil => rfl
    | cons cl _ =>
      have hmem : cl ∈ ((r.state m_due).state ()).claims := by rw [hc]; exact List.mem_cons_self ..
      have hcl_t := (qr.hclaims m_due hm_q cl hmem).1
      have hw_cl : Worker.waiting cfg (some cl) horizon = true := by
        cases cl with | mk cid ct => dsimp only at hcl_t; subst hcl_t; exact horizon_waiting_true hfits
      have hany : (((r.state m_due).state ()).claims.any fun cl => Worker.waiting cfg (some cl) horizon) = true :=
        List.any_eq_true.mpr ⟨cl, hmem, hw_cl⟩
      rw [hno_wait_claims] at hany; cases hany
  have hclaims_due1 : ((r.state (m_due + 1)).state ()).claims = [] ∧
      ((r.state (m_due + 1)).state ()).turn = ((r.state m_due).state ()).turn := by
    obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hev_due
    rw [hstate, he_msg]; simp only [Worker.step, Worker.tick]
    have hli_f (s0 : Worker.State) : (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims ∧
        (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.turn = s0.turn := by
      unfold Worker.list; split <;> exact ⟨rfl, rfl⟩
    have hfl_f (s0 : Worker.State) : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims ∧
        (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.turn = s0.turn := by
      unfold Worker.flush; split <;> exact ⟨rfl, rfl⟩
    rw [(hli_f _).1, (hli_f _).2, (hfl_f _).1, (hfl_f _).2]
    split <;> simp [Worker.unsent, Worker.expire, hclaims_due]
  have hstay : ∀ j, m_due + 1 ≤ j → j ≤ m_del →
      ((r.state j).state ()).listing = some (c_due.id, horizon) ∧
      ((r.state j).state ()).listed = [] ∧
      ((r.state j).state ()).claims = [] ∧
      ((r.state j).state ()).turn = ((r.state m_due).state ()).turn ∧
      0 < Worker.free cfg ((r.state j).state ()) := by
    intro j hj1 hj2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj1
    induction d with
    | zero => exact ⟨hlisting_due, hlisted_due, hclaims_due1.1, hclaims_due1.2, hfree_due⟩
    | succ d ih =>
      have ih' := ih (by omega) (by omega)
      rw [show (m_due + 1) + (d + 1) = ((m_due + 1) + d) + 1 by omega]
      let k := (m_due + 1) + d
      have hk_lt_del : k < m_del := by omega
      rcases steady_state_eq_or_deliver hsteady qr k (by omega) with hsame | ⟨e, hev_k⟩
      · rw [hsame]; exact ih'
      · obtain ⟨hmem_e, hstate_k, -, -⟩ := worker_deliver_state hev_k
        rw [hstate_k]
        let sk := (r.state k).state ()
        have hfl_f (s0 : Worker.State) : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing ∧
            (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.listed = s0.listed ∧
            (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims ∧
            (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.turn = s0.turn := by
          unfold Worker.flush; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
        have hfr_f (s0 : Worker.State) : (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing ∧
            (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.listed = s0.listed ∧
            (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims ∧
            (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.turn = s0.turn := by
          unfold Worker.flushReady; split
          · exact hfl_f s0
          · exact ⟨rfl, rfl, rfl, rfl⟩
        cases hmsg_k : e.msg with
        | submit _ => exact ih'
        | tick t salt =>
          obtain ⟨ht, hs⟩ := qr.hticks_net k (by omega) e hmem_e t salt hmsg_k
          subst t; subst salt
          simp only [Worker.step, Worker.tick]
          let s1 : Worker.State := { Worker.expire cfg sk horizon with now_ms := horizon, salt := some salt₀ }
          let s2 : Worker.State := if Worker.waiting cfg s1.finish horizon then s1 else Worker.unsent s1
          have hs2_f : s2.listing = some (c_due.id, horizon) ∧ s2.listed = [] ∧ s2.claims = [] ∧
              s2.turn = ((r.state m_due).state ()).turn ∧ s2.now_ms = horizon := by
            have hcl1 : s1.claims = [] := by simp [s1, Worker.expire, sk, k, ih'.2.2.1]
            dsimp only [s2]; split <;> exact ⟨ih'.1, ih'.2.1, hcl1, ih'.2.2.2.1, rfl⟩
          have hfl_n : (Worker.flush (Q := Q) (A := A) (W := W) cfg s2).1.now_ms = horizon := by
            unfold Worker.flush; split
            · exact hs2_f.2.2.2.2
            · simp [Worker.call, hs2_f.2.2.2.2]
          have hli_s2 : (Worker.flush (Q := Q) (A := A) (W := W) cfg s2).1.listing = some (c_due.id, horizon) :=
            (hfl_f s2).1.trans hs2_f.1
          have hlist_noop : (Worker.list (Q := Q) (A := A) (W := W) cfg
              (Worker.flush (Q := Q) (A := A) (W := W) cfg s2).1).1 =
              (Worker.flush (Q := Q) (A := A) (W := W) cfg s2).1 := by
            unfold Worker.list
            rw [hli_s2, hfl_n, horizon_waiting_true hfits]
            simp only [Bool.true_or, ↓reduceIte]
          rw [hlist_noop]
          have hs2_held : Worker.held s2 ≤ Worker.held sk := by
            have hr := List.length_filter_le (fun a : Worker.Attempt => Worker.leased cfg horizon a.since_ms) sk.running
            have hc := List.length_filter_le (fun c : Nat × Int64 => Worker.leased cfg horizon c.2) sk.claims
            dsimp only [s2]; split
            · simp only [Worker.held, s1, Worker.expire]; omega
            · rw [Worker.unsent_held]; simp only [Worker.held, s1, Worker.expire]; omega
          have hfree_fl : 0 < Worker.free cfg (Worker.flush (Q := Q) (A := A) (W := W) cfg s2).1 := by
            have h1 := Nat.le_trans (Worker.flush_held (Q := Q) (A := A) (W := W) (cfg := cfg) s2) hs2_held
            have h2 := ih'.2.2.2.2
            simp only [Worker.free] at h2 ⊢; dsimp only [sk, k] at h1; omega
          exact ⟨hli_s2, (hfl_f s2).2.1.trans hs2_f.2.1, (hfl_f s2).2.2.1.trans hs2_f.2.2.1,
            (hfl_f s2).2.2.2.trans hs2_f.2.2.2.1, hfree_fl⟩
        | ran id lease reply =>
          simp only [Worker.step, Worker.ran]
          obtain ⟨a, ha_mem, ha_id, ha_le⟩ := hnoorph k e id lease reply (by omega) hev_k hmsg_k
          have hlt_ru : (sk.running.filter fun x => !(x.id = id ∧ x.lease = lease)).length < sk.running.length :=
            List.length_filter_lt_length_iff_exists.mpr ⟨a, ha_mem, by simp [ha_id, ha_le]⟩
          split
          · refine ⟨(hfr_f _).1.trans ih'.1, (hfr_f _).2.1.trans ih'.2.1,
              (hfr_f _).2.2.1.trans ih'.2.2.1, (hfr_f _).2.2.2.trans ih'.2.2.2.1, ?_⟩
            have h1 := Worker.flushReady_held (Q := Q) (A := A) (W := W) (cfg := cfg)
              { sk with running := sk.running.filter fun x => !(x.id = id ∧ x.lease = lease) }
            have h2 := ih'.2.2.2.2
            simp only [Worker.free, Worker.held] at h1 h2 ⊢; dsimp only [sk, k] at hlt_ru h1 ⊢; omega
          · refine ⟨(hfr_f _).1.trans ih'.1, (hfr_f _).2.1.trans ih'.2.1,
              (hfr_f _).2.2.1.trans ih'.2.2.1, (hfr_f _).2.2.2.trans ih'.2.2.2.1, ?_⟩
            simp only [Worker.free]
            refine Nat.lt_of_lt_of_le ?_ (Nat.sub_le_sub_left (Worker.flushReady_held (Q := Q) (A := A) (W := W) (cfg := cfg) _) _)
            have h2 := ih'.2.2.2.2
            simp only [Worker.free, Worker.held, List.length_append, List.length_cons, List.length_nil] at h2 ⊢
            dsimp only [sk, k] at hlt_ru ⊢; omega
        | store rep =>
          have hne_id : rep.id ≠ c_due.id := fun hid =>
            hm_del_min k hk_lt_del ⟨by omega, e, rep, hev_k, hmsg_k, hid⟩
          simp only [Worker.step, Worker.stored]
          have hcl_eq : (Worker.claimed (Q := Q) cfg sk rep).1 = sk := by
            unfold Worker.claimed; rw [ih'.2.2.1]; rfl
          have hen_eq : (Worker.enlisted (Q := Q) cfg sk rep).1 = sk := by
            unfold Worker.enlisted; rw [ih'.1]
            have hne_opt : some c_due.id ≠ some rep.id := fun h => hne_id (Option.some.inj h).symm
            simp [hne_opt]
          rw [hcl_eq, hen_eq]
          have hfn_f : (Worker.finished (Q := Q) cfg sk rep).1.listing = sk.listing ∧
              (Worker.finished (Q := Q) cfg sk rep).1.listed = sk.listed ∧
              (Worker.finished (Q := Q) cfg sk rep).1.claims = sk.claims ∧
              (Worker.finished (Q := Q) cfg sk rep).1.turn = sk.turn := by
            unfold Worker.finished; split
            · split
              · exact ⟨rfl, rfl, rfl, rfl⟩
              · exact hfr_f _
            · exact hfr_f _
          have hfree' : 0 < Worker.free cfg (Worker.finished (Q := Q) cfg sk rep).1 := by
            have h1 := Worker.finished_held (cfg := cfg) (Q := Q) sk rep
            have h2 := ih'.2.2.2.2
            simp only [Worker.free] at h2 ⊢; dsimp only [sk, k] at h1 ⊢; omega
          exact ⟨hfn_f.1.trans ih'.1, hfn_f.2.1.trans ih'.2.1, hfn_f.2.2.1.trans ih'.2.2.1,
            hfn_f.2.2.2.trans ih'.2.2.2.1, hfree'⟩
  have hdel_st := hstay m_del hm_del_spec.1 (Nat.le_refl _)
  have hafter : ((r.state (m_del + 1)).state ()).listing = none ∧
      ((r.state (m_del + 1)).state ()).turn = ((r.state m_due).state ()).turn + 1 := by
    obtain ⟨-, hstate_del, -, -⟩ := worker_deliver_state hev_del
    rw [hstate_del, hmsg_del]; simp only [Worker.step, Worker.stored]
    let sd := (r.state m_del).state ()
    have hcl_eq : (Worker.claimed (Q := Q) (A := A) (W := W) cfg sd ⟨c_due.id, .committed (.inr (.due ids))⟩).1 = sd := by
      unfold Worker.claimed; rw [hdel_st.2.2.1]; rfl
    rw [hcl_eq]
    have hfl_lt (s0 : Worker.State) : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing ∧
        (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.turn = s0.turn := by
      unfold Worker.flush; split <;> exact ⟨rfl, rfl⟩
    have hfr_lt (s0 : Worker.State) : (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing ∧
        (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.turn = s0.turn := by
      unfold Worker.flushReady; split
      · exact hfl_lt _
      · exact ⟨rfl, rfl⟩
    have hfn_lt (s0 : Worker.State) :
        (Worker.finished (Q := Q) (A := A) (W := W) cfg s0 ⟨c_due.id, .committed (.inr (.due ids))⟩).1.listing = s0.listing ∧
        (Worker.finished (Q := Q) (A := A) (W := W) cfg s0 ⟨c_due.id, .committed (.inr (.due ids))⟩).1.turn = s0.turn := by
      unfold Worker.finished; split
      · split
        · exact ⟨rfl, rfl⟩
        · exact hfr_lt _
      · exact hfr_lt _
    have hcn_lt (s0 : Worker.State) : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing ∧
        (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.turn = s0.turn := by
      unfold Worker.claimNext; split
      · split <;> exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    rw [(hfn_lt _).1, (hfn_lt _).2]
    unfold Worker.enlisted; rw [hdel_st.1]; simp only [Option.map_some, ↓reduceIte]
    rw [(hcn_lt _).1, (hcn_lt _).2, hdel_st.2.2.2.1]
    exact ⟨rfl, rfl⟩
  exact ⟨{
    m_due, m_out_due, m_ans_due, m_del, e_due, c_due, lim, e_del, ids
    hm_due := hm_start
    hm_out, hm_ans
    hm_del := hm_ans_lt_del
    hev_due, he_msg, hc_due, hreq_due, hlim_pos, hev_out, hev_ans
    hgone_out, huniq_out, hno_rep, hlisting_due, hlisted_due, hno_wait_claims
    hev_del, hmsg_del
    hlisting_del := hdel_st.1
    hlisted_del := hdel_st.2.1
    hclaims_del := hdel_st.2.2.1
    hfree_del := hdel_st.2.2.2.2
    hturn_del := hdel_st.2.2.2.1
    hlisting_after := hafter.1
    hturn_after := hafter.2
  }, rfl⟩

/-- Starting from `m ≥ max qr.m_quiet m₁` with `listing = none`, taking the EARLIEST `ListFires`
at `≥ m` keeps `turn` equal to `turn(m)` up to delivery and increments `turn` by `+1` afterwards. -/
private theorem reach_next_listing_from_none {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)} (hfair : r.Fair)
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {n₀ salt₀ wait_ms n m₁ m : Nat} {horizon : Int64}
    (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.event m = some (.input (.tick t salt)) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.event m = some (.input (.tick t salt)) → salt ≠ salt₀)
    (hcommits : StoreCommits r n₀ wait_ms) (hanswered : Answered r n₀)
    (qr : QuietRegime r store n₀ salt₀ n horizon)
    (hnoorph : NoOrphanRanFrom r m₁)
    (hm_q : qr.m_quiet ≤ m) (hm_1 : m₁ ≤ m)
    (hnone : ((r.state m).state ()).listing = none) :
    ∃ lc : ListingCycle r store salt₀ horizon m,
      ((r.state lc.m_del).state ()).turn = ((r.state m).state ()).turn ∧
      ((r.state (lc.m_del + 1)).state ()).turn = ((r.state m).state ()).turn + 1 := by
  have hqr_rq := qr.hm_rq
  obtain ⟨m_due, hspec, hmin⟩ := exists_min (reach_list_fires hfair hstore hfits hsteady hclock
    hsalt_pos hsalt_post hsalt_pre hcommits hanswered qr hnoorph hm_q hm_1)
  have hconst : ∀ j, m ≤ j → j ≤ m_due →
      ((r.state j).state ()).listing = none ∧ ((r.state j).state ()).turn = ((r.state m).state ()).turn := by
    intro j hj1 hj2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj1
    induction d with
    | zero => exact ⟨hnone, rfl⟩
    | succ d ih =>
      have ih' := ih (by omega) (by omega)
      rw [show m + (d + 1) = (m + d) + 1 by omega]
      have hnlf : ¬ListFires r salt₀ horizon (m + d) := fun hlf =>
        hmin (m + d) (by omega) ⟨by omega, hlf⟩
      have hli_none : ((r.state ((m + d) + 1)).state ()).listing = none := by
        by_cases heq : ((r.state ((m + d) + 1)).state ()).listing = ((r.state (m + d)).state ()).listing
        · exact heq.trans ih'.1
        · rcases listing_change_cases hfits hsteady qr (by omega) heq with h0 | hlf
          · exact h0
          · exact absurd hlf hnlf
      have hturn_eq : ((r.state ((m + d) + 1)).state ()).turn = ((r.state (m + d)).state ()).turn := by
        rcases steady_state_eq_or_deliver hsteady qr (m + d) (by omega) with hsame | ⟨e, hev⟩
        · rw [hsame]
        · rw [(worker_deliver_state hev).2.1]
          have hfl_t (s0 : Worker.State) : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.turn = s0.turn := by
            unfold Worker.flush; split <;> rfl
          have hfr_t (s0 : Worker.State) : (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.turn = s0.turn := by
            unfold Worker.flushReady; split
            · exact hfl_t _
            · rfl
          cases e.msg with
          | submit _ => rfl
          | ran _ _ _ => simp only [Worker.step, Worker.ran]; split <;> rw [hfr_t]
          | tick t salt =>
            simp only [Worker.step, Worker.tick]
            have hli_t (s0 : Worker.State) : (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.turn = s0.turn := by
              unfold Worker.list; split <;> rfl
            rw [hli_t, hfl_t]; split <;> rfl
          | store rep =>
            simp only [Worker.step, Worker.stored]
            have hfn_t (s0 : Worker.State) : (Worker.finished (Q := Q) cfg s0 rep).1.turn = s0.turn := by
              unfold Worker.finished; split
              · split
                · rfl
                · exact hfr_t _
              · exact hfr_t _
            have hcn_f (s0 : Worker.State) : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.listing = s0.listing ∧
                (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.turn = s0.turn := by
              unfold Worker.claimNext; split
              · split <;> exact ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
            have hcl_f : (Worker.claimed (Q := Q) cfg ((r.state (m + d)).state ()) rep).1.listing = none ∧
                (Worker.claimed (Q := Q) cfg ((r.state (m + d)).state ()) rep).1.turn = ((r.state (m + d)).state ()).turn := by
              unfold Worker.claimed; split
              · next cl0 _ =>
                have hst_f (s0 : Worker.State) (t0 : Int64) :
                    (Worker.started (Q := Q) (A := A) (W := W) cfg s0 t0 rep.result).1.listing = s0.listing ∧
                    (Worker.started (Q := Q) (A := A) (W := W) cfg s0 t0 rep.result).1.turn = s0.turn := by
                  unfold Worker.started; split <;> exact ⟨rfl, rfl⟩
                let hf := hst_f { (r.state (m + d)).state () with claims := ((r.state (m + d)).state ()).claims.erase cl0 } cl0.2
                exact ⟨(hcn_f _).1.trans (hf.1.trans ih'.1), (hcn_f _).2.trans hf.2⟩
              · exact ⟨ih'.1, rfl⟩
            rw [hfn_t]; unfold Worker.enlisted; rw [hcl_f.1]; simp only [Option.map_none, reduceCtorEq, ↓reduceIte]
            exact hcl_f.2
      exact ⟨hli_none, hturn_eq.trans ih'.2⟩
  obtain ⟨lc, hlc_due⟩ := complete_listing_cycle hfair hstore hfits hsteady hsalt_pos hsalt_pre hcommits qr hnoorph
    hspec.1 (by omega) (by omega) hspec.2
  have hturn_due : ((r.state lc.m_due).state ()).turn = ((r.state m).state ()).turn := by
    rw [hlc_due]; exact (hconst m_due hspec.1 (Nat.le_refl _)).2
  exact ⟨lc, lc.hturn_del.trans hturn_due, by rw [lc.hturn_after, hturn_due]⟩

/-- From any `m ≥ max qr.m_quiet m₁` under `NoOrphanRanFrom r m₁`, reaches a `ListingCycle` whose
delivery has `(salt₀ + turn) % cfg.spread.val = 0`, so `Worker.chosen` picks the earliest jobs! -/
private theorem reach_earliest_listing {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)} (hfair : r.Fair)
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {n₀ salt₀ wait_ms n m₁ m : Nat} {horizon : Int64}
    (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.event m = some (.input (.tick t salt)) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.event m = some (.input (.tick t salt)) → salt ≠ salt₀)
    (hcommits : StoreCommits r n₀ wait_ms) (hanswered : Answered r n₀)
    (qr : QuietRegime r store n₀ salt₀ n horizon)
    (hnoorph : NoOrphanRanFrom r m₁)
    (hm_q : qr.m_quiet ≤ m) (hm_1 : m₁ ≤ m) :
    ∃ lc : ListingCycle r store salt₀ horizon m,
      (salt₀ + ((r.state lc.m_del).state ()).turn) % cfg.spread.val = 0 := by
  obtain ⟨m_due0, hm_due0, hlf0⟩ :=
    reach_list_fires hfair hstore hfits hsteady hclock hsalt_pos hsalt_post hsalt_pre hcommits hanswered qr hnoorph hm_q hm_1
  obtain ⟨lc0, _⟩ := complete_listing_cycle hfair hstore hfits hsteady hsalt_pos hsalt_pre hcommits qr hnoorph
    hm_due0 (by omega) (by omega) hlf0
  have hiter : ∀ d m0, m ≤ m0 → ((r.state m0).state ()).listing = none →
      ∃ lc : ListingCycle r store salt₀ horizon m0,
        ((r.state lc.m_del).state ()).turn = ((r.state m0).state ()).turn + d := by
    intro d
    induction d with
    | zero =>
      intro m0 hm0 hnone
      obtain ⟨lc, ht_del, _⟩ := reach_next_listing_from_none hfair hstore hfits hsteady hclock
        hsalt_pos hsalt_post hsalt_pre hcommits hanswered qr hnoorph (by omega) (by omega) hnone
      exact ⟨lc, by omega⟩
    | succ d ih =>
      intro m0 hm0 hnone
      obtain ⟨lc1, -, ht_after⟩ := reach_next_listing_from_none hfair hstore hfits hsteady hclock
        hsalt_pos hsalt_post hsalt_pre hcommits hanswered qr hnoorph (by omega) (by omega) hnone
      obtain ⟨lc2, ht2⟩ := ih (lc1.m_del + 1) (by have := lc1.hm_due; have := lc1.hm_out; have := lc1.hm_ans; have := lc1.hm_del; omega) lc1.hlisting_after
      refine ⟨{ lc2 with hm_due := by have := lc1.hm_due; have := lc1.hm_out; have := lc1.hm_ans; have := lc1.hm_del; have := lc2.hm_due; omega }, ?_⟩
      rw [ht2, ht_after]; omega
  let m0 := lc0.m_del + 1
  have hm0 : m ≤ m0 := by have := lc0.hm_due; have := lc0.hm_out; have := lc0.hm_ans; have := lc0.hm_del; omega
  let rem := (salt₀ + ((r.state m0).state ()).turn) % cfg.spread.val
  let d := (cfg.spread.val - rem) % cfg.spread.val
  obtain ⟨lc, hturn⟩ := hiter d m0 hm0 lc0.hlisting_after
  refine ⟨{ lc with hm_due := Nat.le_trans hm0 lc.hm_due }, ?_⟩
  rw [hturn]
  have hsp : 0 < cfg.spread.val := cfg.spread.property
  have hrem_lt : rem < cfg.spread.val := Nat.mod_lt _ hsp
  have hmod : (salt₀ + (((r.state m0).state ()).turn + d)) % cfg.spread.val =
      (rem + d) % cfg.spread.val := by
    rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_mod]
  rw [hmod]
  dsimp only [d]
  by_cases hrem0 : rem = 0
  · simp [hrem0]
  · rw [Nat.mod_eq_of_lt (by omega : cfg.spread.val - rem < cfg.spread.val)]
    rw [show rem + (cfg.spread.val - rem) = cfg.spread.val by omega, Nat.mod_self]

end ListingProgress

/-! ## Main progress proof and public contract theorems -/

section MainProof

private theorem horizon_leased_true {R : Type} {cfg : Worker.Config R} {horizon : Int64}
    (hfits : Fits cfg horizon) :
    Worker.leased cfg horizon horizon = true := by
  simp only [Worker.leased, decide_eq_true_eq]
  rw [Int64.lt_iff_toInt_lt]
  have h1 : horizon.toInt + cfg.jobs.lease_ms < 2 ^ 63 := by
    have := hfits.2.2.2.2.2.2; omega
  have h2 : -(2 ^ 63 : Int) ≤ horizon.toInt + cfg.jobs.lease_ms := by
    have := hfits.1; omega
  have h3 : cfg.jobs.lease_ms < 2 ^ 63 := by
    have := hfits.1; have := hfits.2.2.2.2.2.2; omega
  have h4 : (horizon + Int64.ofNat cfg.jobs.lease_ms).toInt = horizon.toInt + cfg.jobs.lease_ms := by
    rw [Int64.toInt_add, Int64.toInt_ofNat_of_lt h3]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [h4]; have := hfits.2.2.2.1; omega

private theorem mem_of_mem_erase_any {α : Type} {_ : BEq α} {x y : α} :
    ∀ {l : List α}, x ∈ l.erase y → x ∈ l
  | [], h => nomatch h
  | a :: l, h => by
    simp only [List.erase_cons] at h
    cases hbeq : (a == y)
    · rw [hbeq] at h; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_mem_erase_any h)
    · rw [hbeq] at h; simp only [↓reduceIte] at h
      exact List.mem_cons_of_mem _ h

private theorem countP_erase_eq_of_false {α : Type} [DecidableEq α] (p : α → Bool) {x : α}
    (hp : p x = false) : ∀ l : List α, (l.erase x).countP p = l.countP p
  | [] => rfl
  | y :: ys => by
    simp only [List.erase_cons]
    by_cases hyx : y = x
    · subst hyx; simp [hp]
    · simp only [beq_iff_eq, hyx, ↓reduceIte, List.countP_cons]
      rw [countP_erase_eq_of_false p hp ys]

variable {Q A W R : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R]
variable {D S E : Type} {cfg : Worker.Config R} {q : Queue W} {app : Handler Q A}
variable {clients : Outside (Worker.sig Q A W R) D} {dbcfg : Db.Config} {start : Db}
variable {svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E} {event : Q → Option E}
variable {ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx app.ids)} {env : EnvModel (Worker.sig Q A W R)}

private def listMax {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => max (f x) (listMax f xs)

private theorem le_listMax {α : Type} (f : α → Nat) {x : α} :
    ∀ {l : List α}, x ∈ l → f x ≤ listMax f l
  | [], h => nomatch h
  | y :: ys, h => by
    simp only [listMax]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_listMax f h) (Nat.le_max_right _ _)

private theorem listMax_le {α : Type} (f : α → Nat) {k : Nat} :
    ∀ {l : List α}, (∀ x ∈ l, f x ≤ k) → listMax f l ≤ k
  | [], _ => Nat.zero_le _
  | x :: _, h =>
    Nat.max_le.mpr ⟨h x List.mem_cons_self,
      listMax_le f fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, l₂, hnd, hsub => by
    obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
    have hx_in : x ∈ l₂ := hsub x List.mem_cons_self
    have hsub' : ∀ y ∈ xs, y ∈ l₂.erase x := fun y hy =>
      (List.mem_erase_of_ne (a := y) (b := x) (fun heq => hx_not (heq ▸ hy))).mpr
        (hsub y (List.mem_cons_of_mem _ hy))
    have ih := nodup_length_le_of_subset hxs_nd hsub'
    have hlen := List.length_erase_of_mem hx_in
    have hpos := List.length_pos_of_mem hx_in
    simp only [List.length_cons]; omega

private theorem bounded_mono_stabilizes {f : Nat → Nat} {B : Nat}
    (hmono : ∀ m, f m ≤ f (m + 1)) (hbound : ∀ m, f m ≤ B) :
    ∃ m₁, ∀ m, m₁ ≤ m → f m = f m₁ := by
  have hmono_le : ∀ a b, a ≤ b → f a ≤ f b := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      rw [show a + (d + 1) = (a + d) + 1 by omega]
      exact Nat.le_trans (ih (by omega)) (hmono (a + d))
  have haux : ∀ k m₀, B - f m₀ ≤ k → ∃ m₁, m₀ ≤ m₁ ∧ ∀ m, m₁ ≤ m → f m = f m₁ := by
    intro k
    induction k with
    | zero =>
      intro m₀ hk
      refine ⟨m₀, Nat.le_refl _, fun m hm => ?_⟩
      have h1 := hmono_le m₀ m hm
      have h2 := hbound m
      omega
    | succ k ih =>
      intro m₀ hk
      by_cases hex : ∃ m, m₀ ≤ m ∧ f m₀ < f m
      · obtain ⟨m, hm, hlt⟩ := hex
        obtain ⟨m₁, hm₁, hstab⟩ := ih m (by have := hbound m; omega)
        exact ⟨m₁, by omega, hstab⟩
      · refine ⟨m₀, Nat.le_refl _, fun m hm => ?_⟩
        have h1 := hmono_le m₀ m hm
        have h2 : ¬f m₀ < f m := fun hlt => hex ⟨m, hm, hlt⟩
        omega
  obtain ⟨m₁, -, hstab⟩ := haux B 0 (by omega)
  exact ⟨m₁, hstab⟩

private theorem net_src_none {r : Run cfg env} :
    ∀ m, ∀ e ∈ (r.state m).net, e.src = none := by
  intro m
  induction m with
  | zero =>
    intro e hm; rw [r.init] at hm; cases hm
  | succ m ih =>
    intro e hm
    rcases net_mem_prev hm with hprev | ⟨x, -, rfl⟩
    · exact ih e hprev
    · rfl

private theorem claim_emitted_after_absent {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)}
    {n₀ salt₀ n m₁ m₂ m_c : Nat} {horizon : Int64}
    (hsteady : Steady r n₀)
    (qr : QuietRegime r store n₀ salt₀ n horizon)
    (_hm₁ : qr.m_quiet ≤ m₁) (hm₁₂ : m₁ ≤ m₂)
    {cl : Nat × Int64} {e_c : Envelope (Worker.sig Q A W R)} {c_c : Db.Call (Q ⊕ Req)}
    (hmc_r : qr.m_ready ≤ m_c) (hev_c : r.event m_c = some (.deliver e_c))
    (hc_c : Effect.emit (Worker.Out.store c_c) ∈ (Worker.step cfg ((r.state m_c).state ()) e_c.msg).2)
    (hcid_c : c_c.id = cl.1)
    (hnot : cl ∉ ((r.state m₁).state ()).claims)
    (hin : cl ∈ ((r.state m₂).state ()).claims) :
    m₁ ≤ m_c := by
  have hqr_n0 := qr.hm_n0
  have hqr_rq := qr.hm_rq
  refine Classical.byContradiction fun hlt => ?_
  have hmc_lt : m_c + 1 ≤ m₁ := by omega
  have hstate_c := (worker_deliver_state hev_c).2.1
  obtain ⟨-, hnum, -⟩ := (Worker.step_calls_numbered (cfg := cfg) (Q := Q) (A := A) (W := W)
    ((r.state m_c).state ()) e_c.msg).1
  obtain ⟨k, -, hk_lt, hcn⟩ := hnum c_c hc_c
  rw [← hstate_c, qr.hsalt (m_c + 1) (by omega)] at hcn
  simp only [Option.getD_some] at hcn
  have hk_lt1 : k < ((r.state (m_c + 1)).state ()).nextCall := by rw [hstate_c]; exact hk_lt
  have hno_add : ∀ j, m₁ ≤ j → cl ∉ ((r.state j).state ()).claims := by
    intro j hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    induction d with
    | zero => exact hnot
    | succ d ih =>
      have ih' := ih (by omega)
      rw [show m₁ + (d + 1) = (m₁ + d) + 1 by omega]
      let i := m₁ + d
      rcases steady_state_eq_or_deliver hsteady qr i (by omega) with hsame | ⟨e, hev_i⟩
      · rw [hsame]; exact ih'
      · obtain ⟨-, hstate_i, -, -⟩ := worker_deliver_state hev_i
        rw [hstate_i]
        have hk_lt_i : k < ((r.state i).state ()).nextCall :=
          Nat.lt_of_lt_of_le hk_lt1 (nextCall_mono hsteady (by omega) (by omega))
        have hlt64_i : ((r.state i).state ()).nextCall < 2 ^ 64 := hsteady.2 i
        have hsalt_i : ((r.state i).state ()).salt = some salt₀ := qr.hsalt i (by omega)
        have hfl_cl (s0 : Worker.State) : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
          unfold Worker.flush; split <;> rfl
        have hfr_cl (s0 : Worker.State) : (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
          unfold Worker.flushReady; split
          · exact hfl_cl _
          · rfl
        have hcn_no (s0 : Worker.State) (hs0_salt : s0.salt = some salt₀)
            (hs0_nc : k < s0.nextCall) (hs0_64 : s0.nextCall < 2 ^ 64)
            (h0 : cl ∉ s0.claims) :
            cl ∉ (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.claims := by
          unfold Worker.claimNext; split
          · split
            · exact h0
            · simp only [List.mem_append, List.mem_singleton]
              rintro (hm | hpair)
              · exact h0 hm
              · have hfst : cl.1 = s0.callId := congrArg Prod.fst hpair
                simp only [Worker.State.callId, hs0_salt, Option.getD_some] at hfst
                have heq_cn : Worker.callNumber salt₀ k = Worker.callNumber salt₀ s0.nextCall := by
                  rw [← hcn, hcid_c, hfst]
                exact absurd (Worker.callNumber_inj (Nat.lt_trans hs0_nc hs0_64) hs0_64 heq_cn).2 (by omega)
          · exact h0
        cases hmsg : e.msg with
        | submit _ => exact ih'
        | ran _ _ _ =>
          simp only [Worker.step, Worker.ran]; split <;> (rw [hfr_cl]; exact ih')
        | tick t salt =>
          simp only [Worker.step, Worker.tick]
          have hli_cl (s0 : Worker.State) : (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.claims = s0.claims := by
            unfold Worker.list; split <;> rfl
          rw [hli_cl, hfl_cl]
          split <;> exact fun hm => ih' (List.mem_filter.mp hm).1
        | store rep =>
          simp only [Worker.step, Worker.stored]
          have hfn_cl (s0 : Worker.State) : (Worker.finished (Q := Q) cfg s0 rep).1.claims = s0.claims := by
            unfold Worker.finished; split
            · split
              · rfl
              · exact hfr_cl _
            · exact hfr_cl _
          rw [hfn_cl]
          have hcl_res : cl ∉ (Worker.claimed (Q := Q) cfg ((r.state i).state ()) rep).1.claims ∧
              (Worker.claimed (Q := Q) cfg ((r.state i).state ()) rep).1.salt = some salt₀ ∧
              ((r.state i).state ()).nextCall ≤ (Worker.claimed (Q := Q) cfg ((r.state i).state ()) rep).1.nextCall := by
            unfold Worker.claimed; split
            · next cl0 _ =>
              have hst_f (s0 : Worker.State) (t0 : Int64) :
                  (Worker.started (Q := Q) (A := A) (W := W) cfg s0 t0 rep.result).1.claims = s0.claims ∧
                  (Worker.started (Q := Q) (A := A) (W := W) cfg s0 t0 rep.result).1.salt = s0.salt ∧
                  (Worker.started (Q := Q) (A := A) (W := W) cfg s0 t0 rep.result).1.nextCall = s0.nextCall := by
                unfold Worker.started; split <;> exact ⟨rfl, rfl, rfl⟩
              have hcn_sn (s0 : Worker.State) :
                  (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.salt = s0.salt ∧
                  s0.nextCall ≤ (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.nextCall := by
                unfold Worker.claimNext; split
                · split
                  · exact ⟨rfl, Nat.le_refl _⟩
                  · simp [Worker.call]
                · exact ⟨rfl, Nat.le_refl _⟩
              let s' := (Worker.started (Q := Q) (A := A) (W := W) cfg
                { (r.state i).state () with claims := ((r.state i).state ()).claims.erase cl0 } cl0.2 rep.result).1
              have hf := hst_f { (r.state i).state () with claims := ((r.state i).state ()).claims.erase cl0 } cl0.2
              have hnot' : cl ∉ s'.claims := by rw [hf.1]; exact fun hm => ih' (List.mem_of_mem_erase hm)
              refine ⟨hcn_no s' (hf.2.1.trans hsalt_i) (by rw [hf.2.2]; exact hk_lt_i)
                (by rw [hf.2.2]; exact hlt64_i) hnot',
                (hcn_sn s').1.trans (hf.2.1.trans hsalt_i), ?_⟩
              exact Nat.le_trans (Nat.le_of_eq hf.2.2.symm) (hcn_sn s').2
            · exact ⟨ih', hsalt_i, Nat.le_refl _⟩
          have hen_nc_le : (Worker.claimed (Q := Q) cfg ((r.state i).state ()) rep).1.nextCall < 2 ^ 64 := by
            have h64_1 := hsteady.2 (i + 1)
            rw [hstate_i, hmsg] at h64_1
            have hstep_le : (Worker.claimed (Q := Q) cfg ((r.state i).state ()) rep).1.nextCall ≤
                (Worker.step (Q := Q) cfg ((r.state i).state ()) (.store rep)).1.nextCall := by
              simp only [Worker.step, Worker.stored]
              have hfl_nc (s0 : Worker.State) : s0.nextCall ≤ (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.nextCall := by
                unfold Worker.flush; split
                · exact Nat.le_refl _
                · simp [Worker.call]
              have hfr_nc (s0 : Worker.State) : s0.nextCall ≤ (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.nextCall := by
                unfold Worker.flushReady; split
                · exact hfl_nc _
                · exact Nat.le_refl _
              have hfn_nc (s0 : Worker.State) : s0.nextCall ≤ (Worker.finished (Q := Q) cfg s0 rep).1.nextCall := by
                unfold Worker.finished; split
                · split
                  · exact Nat.le_refl _
                  · exact hfr_nc { s0 with finish := none, sent := [] }
                · exact hfr_nc s0
              have hcn_nc (s0 : Worker.State) : s0.nextCall ≤ (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.nextCall := by
                unfold Worker.claimNext; split
                · split
                  · exact Nat.le_refl _
                  · simp [Worker.call]
                · exact Nat.le_refl _
              have hen_nc (s0 : Worker.State) : s0.nextCall ≤ (Worker.enlisted (Q := Q) cfg s0 rep).1.nextCall := by
                unfold Worker.enlisted; split
                · refine Nat.le_trans ?_ (hcn_nc _); split <;> exact Nat.le_refl _
                · exact Nat.le_refl _
              exact Nat.le_trans (hen_nc _) (hfn_nc _)
            exact Nat.lt_of_le_of_lt hstep_le h64_1
          unfold Worker.enlisted; split
          · split
            · exact hcn_no _ hcl_res.2.1 (Nat.lt_of_lt_of_le hk_lt_i hcl_res.2.2) hen_nc_le hcl_res.1
            · exact hcn_no _ hcl_res.2.1 (Nat.lt_of_lt_of_le hk_lt_i hcl_res.2.2) hen_nc_le hcl_res.1
          · exact hcl_res.1
  exact hno_add m₂ hm₁₂ hin

omit [DecidableEq W] [DecidableEq R] in
private theorem claim_some_inv {id now : Int64} {db db' : Db} {j : Job W}
    (hrun : (q.claim cfg.jobs id now).run db = .ok (some j, db')) :
    j.id = id ∧ isDueIn q now id db = true := by
  simp only [Queue.claim, Txn.bind_eq] at hrun
  obtain ⟨r, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv hrun
  obtain ⟨hdb1, hget⟩ := Queue.get_mem h₁
  cases r with
  | none => simp at h₂
  | some j₀ =>
    have hj₀ : j₀ ∈ q.jobs db ∧ j₀.id = id := hget j₀ rfl
    simp only at h₂
    split at h₂
    · next hcond =>
      obtain ⟨_, _, -, h₄⟩ := Txn.run_bind_ok_inv h₂
      simp only [Pure.pure, Txn.run, Except.ok.injEq, Prod.mk.injEq] at h₄
      split at h₄
      · injection h₄.1 with hj_eq
        rw [← hj_eq]
        refine ⟨by unfold Jobs.Config.claimed; split <;> exact hj₀.2, List.any_eq_true.mpr ⟨j₀, hj₀.1, ?_⟩⟩
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        exact ⟨⟨hj₀.2, hcond.1⟩, hcond.2⟩
      · cases h₄.1
    · simp at h₂

private def IsHorizonCall (horizon : Int64) (c : Db.Call (Q ⊕ Req)) : Bool :=
  match c.request with
  | .inl _ => true
  | .inr (.due _ _) => true
  | .inr (.claim _ t) => decide (t = horizon)
  | .inr (.finish t _) => decide (t = horizon)

private def isEarlyOut (horizon : Int64) : Worker.Out Q W → Bool
  | .store c => !IsHorizonCall horizon c
  | .run _ _ _ _ => false

private theorem step_emits_horizon {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)}
    {n₀ salt₀ n j : Nat} {horizon : Int64}
    (qr : QuietRegime r store n₀ salt₀ n horizon)
    (hj : qr.m_ready ≤ j) {e : Envelope (Worker.sig Q A W R)} {c : Db.Call (Q ⊕ Req)}
    (hev : r.event j = some (.deliver e))
    (hc : Effect.emit (Worker.Out.store c) ∈ (Worker.step cfg ((r.state j).state ()) e.msg).2) :
    IsHorizonCall horizon c = true := by
  have hnow := qr.hnow j hj
  have hmem_e := (worker_deliver_state hev).1
  have hfl_hor (s0 : Worker.State) (hn : s0.now_ms = horizon)
      (h : Effect.emit (Worker.Out.store c) ∈ (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).2) :
      IsHorizonCall horizon c = true := by
    unfold Worker.flush at h; split at h
    · cases h
    · simp only [Worker.call, List.mem_singleton, Effect.emit.injEq, Worker.Out.store.injEq] at h
      subst h; simp [IsHorizonCall, hn]
  have hfr_hor (s0 : Worker.State) (hn : s0.now_ms = horizon)
      (h : Effect.emit (Worker.Out.store c) ∈ (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).2) :
      IsHorizonCall horizon c = true := by
    unfold Worker.flushReady at h; split at h
    · exact hfl_hor s0 hn h
    · cases h
  have hcn_hor (s0 : Worker.State) (hn : s0.now_ms = horizon)
      (h : Effect.emit (Worker.Out.store c) ∈ (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).2) :
      IsHorizonCall horizon c = true := by
    unfold Worker.claimNext at h; split at h
    · split at h
      · cases h
      · simp only [Worker.call, List.mem_singleton, Effect.emit.injEq, Worker.Out.store.injEq] at h
        subst h; simp [IsHorizonCall, hn]
    · cases h
  have hli_hor (s0 : Worker.State)
      (h : Effect.emit (Worker.Out.store c) ∈ (Worker.list (Q := Q) (A := A) (W := W) cfg s0).2) :
      IsHorizonCall horizon c = true := by
    unfold Worker.list at h; split at h
    · cases h
    · simp only [Worker.call, List.mem_singleton, Effect.emit.injEq, Worker.Out.store.injEq] at h
      subst h; rfl
  cases hmsg : e.msg with
  | submit qx =>
    rw [hmsg] at hc; simp only [Worker.step, Worker.call, List.mem_singleton, Effect.emit.injEq,
      Worker.Out.store.injEq] at hc
    subst hc; rfl
  | tick t salt =>
    obtain ⟨ht, hs⟩ := qr.hticks_net j hj e hmem_e t salt hmsg
    subst t; subst salt
    rw [hmsg] at hc; simp only [Worker.step, Worker.tick, List.mem_append] at hc
    rcases hc with hc | hc
    · refine hfl_hor _ ?_ hc; split <;> rfl
    · exact hli_hor _ hc
  | ran id lease reply =>
    rw [hmsg] at hc; simp only [Worker.step, Worker.ran] at hc
    split at hc
    · exact hfr_hor _ (by exact hnow) hc
    · exact hfr_hor _ (by exact hnow) hc
  | store rep =>
    rw [hmsg] at hc; simp only [Worker.step, Worker.stored, List.mem_append] at hc
    have hcl_now : (Worker.claimed (Q := Q) cfg ((r.state j).state ()) rep).1.now_ms = horizon := by
      have hcn_n (s0 : Worker.State) : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.now_ms = s0.now_ms := by
        unfold Worker.claimNext; split
        · split
          · rfl
          · simp [Worker.call]
        · rfl
      unfold Worker.claimed; split
      · rw [hcn_n]; unfold Worker.started; split <;> exact hnow
      · exact hnow
    have hen_now : (Worker.enlisted (Q := Q) cfg (Worker.claimed (Q := Q) cfg ((r.state j).state ()) rep).1 rep).1.now_ms = horizon := by
      have hcn_n (s0 : Worker.State) : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.now_ms = s0.now_ms := by
        unfold Worker.claimNext; split
        · split
          · rfl
          · simp [Worker.call]
        · rfl
      unfold Worker.enlisted; split
      · rw [hcn_n]; split <;> exact hcl_now
      · exact hcl_now
    rcases hc with (hc | hc) | hc
    · unfold Worker.claimed at hc; split at hc
      · simp only [List.mem_append] at hc
        rcases hc with hc | hc
        · unfold Worker.started at hc; split at hc
          · simp [Worker.attempt] at hc
          · cases hc
        · refine hcn_hor _ ?_ hc; unfold Worker.started; split <;> exact hnow
      · cases hc
    · unfold Worker.enlisted at hc; split at hc
      · refine hcn_hor _ ?_ hc; split <;> exact hcl_now
      · cases hc
    · unfold Worker.finished at hc; split at hc
      · split at hc
        · cases hc
        · exact hfr_hor _ (by exact hen_now) hc
      · exact hfr_hor _ (by exact hen_now) hc

private theorem clean_early_outbox {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)} (hfair : r.Fair)
    {n₀ salt₀ n : Nat} {horizon : Int64} (hsteady : Steady r n₀)
    (qr : QuietRegime r store n₀ salt₀ n horizon) :
    ∃ m_hor, qr.m_quiet ≤ m_hor ∧
      ∀ m c, m_hor ≤ m → r.event m = some (.output (.store c)) → IsHorizonCall horizon c = true := by
  have hqr_n0 := qr.hm_n0
  have hqr_rq := qr.hm_rq
  have hcount_step : ∀ j, qr.m_ready ≤ j →
      (r.state (j + 1)).outbox.countP (isEarlyOut horizon) ≤ (r.state j).outbox.countP (isEarlyOut horizon) := by
    intro j hj
    cases hev : r.event j with
    | none => rw [System.Run.step_none hev]; exact Nat.le_refl _
    | some ev =>
      have hst := System.Run.step_some hev
      cases ev with
      | crash i => cases i; exact absurd hev (hsteady.1 j (by omega)).1
      | restart => exact absurd hev (hsteady.1 j (by omega)).2.1
      | drop e => exact absurd hev ((hsteady.1 j (by omega)).2.2.1 e)
      | duplicate e => exact absurd hev ((hsteady.1 j (by omega)).2.2.2 e)
      | timeout i _ =>
        cases i; obtain ⟨-, htm, -⟩ := SysState.step_timeout.mp hst
        rw [worker_timers_nil j] at htm; cases htm
      | start i =>
        cases i; obtain ⟨hdown, -, -⟩ := SysState.step_start.mp hst
        rw [qr.hup j hj] at hdown; cases hdown
      | input _ => rw [SysState.step_input.mp hst]; exact Nat.le_refl _
      | tick _ => rw [SysState.step_tick.mp hst]; exact Nat.le_refl _
      | output o =>
        obtain ⟨hmem, hst'⟩ := SysState.step_output.mp hst
        rw [hst']; dsimp only
        by_cases hp : isEarlyOut horizon o = true
        · have := countP_erase_mem (isEarlyOut horizon) (r.state j).outbox hmem
          simp only [hp, ↓reduceIte] at this; omega
        · exact Nat.le_of_eq (countP_erase_eq_of_false (isEarlyOut horizon) (Bool.eq_false_iff.mpr hp) _)
      | deliver e =>
        obtain ⟨-, -, -, hout⟩ := worker_deliver_state hev
        rw [hout, List.countP_append]
        have hzero : (Effect.emits (Worker.step cfg ((r.state j).state ()) e.msg).2).countP (isEarlyOut horizon) = 0 := by
          refine List.countP_eq_zero.mpr fun o ho => ?_
          have heff := mem_of_mem_emits ho
          cases o with
          | run _ _ _ _ => simp [isEarlyOut]
          | store c =>
            have hhor := step_emits_horizon qr hj hev heff
            simp [isEarlyOut, hhor]
        omega
  have hcount_mono : ∀ j₁ j₂, qr.m_ready ≤ j₁ → j₁ ≤ j₂ →
      (r.state j₂).outbox.countP (isEarlyOut horizon) ≤ (r.state j₁).outbox.countP (isEarlyOut horizon) := by
    intro j₁ j₂ hj1 hj2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj2
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      rw [show j₁ + (d + 1) = (j₁ + d) + 1 by omega]
      exact Nat.le_trans (hcount_step (j₁ + d) (by omega)) (ih (by omega))
  have hdrain : ∀ k m, qr.m_quiet ≤ m → (r.state m).outbox.countP (isEarlyOut horizon) ≤ k →
      ∃ m_hor, m ≤ m_hor ∧ (r.state m_hor).outbox.countP (isEarlyOut horizon) = 0 := by
    intro k
    induction k with
    | zero => intro m _ hle; exact ⟨m, Nat.le_refl _, by omega⟩
    | succ k ih =>
      intro m hm hle
      by_cases h0 : (r.state m).outbox.countP (isEarlyOut horizon) = 0
      · exact ⟨m, Nat.le_refl _, h0⟩
      · have hpos : 0 < (r.state m).outbox.countP (isEarlyOut horizon) := Nat.pos_of_ne_zero h0
        obtain ⟨o, ho_mem, ho_p⟩ := List.countP_pos_iff.mp hpos
        obtain ⟨m_out, hm_out, hev_out⟩ := output_taken_steady hfair hsteady (by omega) ho_mem
        obtain ⟨hmem_out, hst_out⟩ := SysState.step_output.mp (System.Run.step_some hev_out)
        have hdrop : (r.state (m_out + 1)).outbox.countP (isEarlyOut horizon) + 1 =
            (r.state m_out).outbox.countP (isEarlyOut horizon) := by
          rw [hst_out]; dsimp only
          have h1 := countP_erase_mem (isEarlyOut horizon) (r.state m_out).outbox hmem_out
          have hpos_out : 0 < (r.state m_out).outbox.countP (isEarlyOut horizon) :=
            List.countP_pos_iff.mpr ⟨o, hmem_out, ho_p⟩
          simp only [ho_p, ↓reduceIte] at h1; omega
        have hle_out := hcount_mono m m_out (by omega) hm_out
        obtain ⟨m_hor, hm_hor, h0'⟩ := ih (m_out + 1) (by omega) (by omega)
        exact ⟨m_hor, by omega, h0'⟩
  obtain ⟨m_hor, hm_hor, hzero⟩ :=
    hdrain ((r.state qr.m_quiet).outbox.countP (isEarlyOut horizon)) qr.m_quiet (Nat.le_refl _) (Nat.le_refl _)
  refine ⟨m_hor, hm_hor, fun m c hm hev => ?_⟩
  have h0m : (r.state m).outbox.countP (isEarlyOut horizon) = 0 := by
    have := hcount_mono m_hor m (by omega) hm; omega
  have hmem := (SysState.step_output.mp (System.Run.step_some hev)).1
  have hnot := (List.countP_eq_zero.mp h0m) (.store c) hmem
  cases h : IsHorizonCall horizon c
  · simp [isEarlyOut, h] at hnot
  · rfl

private def earlyStore (horizon : Int64) (w : Db.World (Q ⊕ Req) (A ⊕ Ans W)) : Nat :=
  w.pending.countP (fun c => !IsHorizonCall horizon c) +
  w.lost.countP (fun c => !IsHorizonCall horizon c)

private theorem countP_erase_le {α : Type} [DecidableEq α] (p : α → Bool) (x : α) :
    ∀ l : List α, (l.erase x).countP p ≤ l.countP p
  | [] => Nat.le_refl 0
  | y :: ys => by
    simp only [List.erase_cons]
    by_cases hyx : y = x
    · subst hyx; simp only [beq_self_eq_true, ↓reduceIte, List.countP_cons]; split <;> omega
    · simp only [beq_iff_eq, hyx, ↓reduceIte, List.countP_cons]
      have := countP_erase_le p x ys
      split <;> omega

private theorem countP_erase_add_append {α : Type} [DecidableEq α] (p : α → Bool) {x : α}
    {l₁ l₂ : List α} (hx : x ∈ l₁) :
    (l₁.erase x).countP p + (l₂ ++ [x]).countP p = l₁.countP p + l₂.countP p := by
  rw [List.countP_append]
  cases hp : p x with
  | false =>
    rw [countP_erase_eq_of_false p hp l₁]
    simp [hp]
  | true =>
    have h1 := countP_erase_mem p l₁ hx
    simp only [hp, ↓reduceIte] at h1
    have hpos : 0 < l₁.countP p := List.countP_pos_iff.mpr ⟨x, hx, hp⟩
    simp [hp]; omega

omit [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R] in
private theorem horizon_effect_weight {horizon : Int64} (hfits : Fits cfg horizon)
    (hadds : AddsReady q horizon app) {c : Db.Call (Q ⊕ Req)}
    (hhor : IsHorizonCall horizon c = true) {ctx : Handler.Ctx app.ids} {db db' : Db} {a : A ⊕ Ans W}
    (hF : q.Functional db) (hU : q.KeyUnique db) (hP : PeriodsFit q horizon db)
    (hrun : ((Worker.handler cfg q app).txnAt ctx c.request).run db = .ok (a, db')) :
    ∀ id, jobWeight q horizon db' id ≤ jobWeight q horizon db id := by
  intro id
  cases hreq : c.request with
  | inl qx =>
    rw [hreq] at hrun
    simp only [Worker.handler, beside] at hrun
    obtain ⟨_, h, -⟩ := Queue.run_map _ _ hrun
    exact jobWeight_of_adds (hadds ctx qx) horizon hF h id
  | inr rx =>
    unfold IsHorizonCall at hhor
    rw [hreq] at hrun hhor
    simp only [Worker.handler, beside, Queue.handler] at hrun
    obtain ⟨b, hb, -⟩ := Queue.run_map _ _ hrun
    cases rx with
    | due t lim =>
      simp only [Query.txn_map] at hb
      obtain ⟨ids, hids, -⟩ := Queue.run_map _ _ hb
      rw [Queue.listDue_txn] at hids
      obtain ⟨rows, hrows, -⟩ := Queue.run_map _ _ hids
      have ha := Txn.run_single hrows
      have hdb : db' = db := Op.apply_read _ rfl ha
      rw [hdb]; exact Nat.le_refl _
    | claim id₀ t =>
      simp only [decide_eq_true_eq] at hhor
      subst hhor
      obtain ⟨oj, hoj, -⟩ := Queue.run_map _ _ hb
      exact (jobWeight_claim_horizon hfits hF hU hoj id).1
    | finish t os =>
      simp only [decide_eq_true_eq] at hhor
      subst hhor
      obtain ⟨bs, hbs, -⟩ := Queue.run_map _ _ hb
      exact jobWeight_finishAll_horizon hfits hU hP hbs id

/-- General forward world-invariant transport from `m_base ≥ m_hor` onward across active worlds
(`givenUpIn = false`) at the top `earlyStore` level `E`. -/
private theorem horizon_world_inv {horizon k : Int64} (hready : StartReady q horizon start)
    (hadds : AddsReady q horizon app) {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)}
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {m_hor m_base E : Nat} (hm_hb : m_hor ≤ m_base)
    (hhor_out : ∀ m c, m_hor ≤ m → r.event m = some (.output (.store c)) → IsHorizonCall horizon c = true)
    (P : Nat → Db.World (Q ⊕ Req) (A ⊕ Ans W) → Prop)
    (hbase : ∀ w ∈ (store m_base).worlds, givenUpIn q cfg.jobs k w.db = false →
      earlyStore horizon w ≤ E ∧ (earlyStore horizon w = E → P m_base w))
    (heff_pend : ∀ m w c ctx a db', m_base ≤ m →
      (∃ w₀ ∈ (store m).worlds, w ∈ w₀.expand (Worker.handler cfg q app) ctxs w₀.fuel) →
      q.Functional w.db → q.KeyUnique w.db → AllDecodable q w.db → PeriodsFit q horizon w.db →
      givenUpIn q cfg.jobs k w.db = false → earlyStore horizon w = E → P m w →
      c ∈ w.pending → IsHorizonCall horizon c = true →
      ((Worker.handler cfg q app).txnAt ctx c.request).run w.db = .ok (a, db') →
      givenUpIn q cfg.jobs k db' = false →
      P m { w with db := db', pending := w.pending.erase c, done := w.done ++ [(c.id, a)] })
    (heff_lost : ∀ m w c ctx a db', m_base ≤ m →
      q.Functional w.db → q.KeyUnique w.db → AllDecodable q w.db → PeriodsFit q horizon w.db →
      givenUpIn q cfg.jobs k w.db = false → earlyStore horizon w = E → P m w →
      c ∈ w.lost → IsHorizonCall horizon c = true →
      ((Worker.handler cfg q app).txnAt ctx c.request).run w.db = .ok (a, db') →
      givenUpIn q cfg.jobs k db' = false →
      P m { w with db := db', lost := w.lost.erase c })
    (hans : ∀ m w rep w', m_base ≤ m →
      r.event m = some (.input (.store rep)) →
      givenUpIn q cfg.jobs k w.db = false → earlyStore horizon w = E → P m w →
      w' ∈ w.answer rep → earlyStore horizon w' = E → P (m + 1) w')
    (hsend : ∀ m w c, m_base ≤ m →
      r.event m = some (.output (.store c)) → IsHorizonCall horizon c = true →
      givenUpIn q cfg.jobs k w.db = false → earlyStore horizon w = E → P m w →
      P (m + 1) (w.send dbcfg c))
    (hstep_same : ∀ m w, m_base ≤ m →
      (∀ rep, r.event m ≠ some (.input (.store rep))) →
      (∀ c, r.event m ≠ some (.output (.store c))) →
      givenUpIn q cfg.jobs k w.db = false → earlyStore horizon w = E → P m w →
      P (m + 1) w) :
    ∀ m, m_base ≤ m → ∀ w ∈ (store m).worlds, ∀ w' ∈ w.expand (Worker.handler cfg q app) ctxs w.fuel,
      givenUpIn q cfg.jobs k w'.db = false →
      earlyStore horizon w' ≤ E ∧ (earlyStore horizon w' = E → P m w') := by
  have hgu_step : ∀ (w : Db.World (Q ⊕ Req) (A ⊕ Ans W)) (c : Db.Call (Q ⊕ Req))
      (ctx : Handler.Ctx app.ids) (a : A ⊕ Ans W) (db' : Db), q.Functional w.db →
      ((Worker.handler cfg q app).txnAt ctx c.request).run w.db = .ok (a, db') →
      givenUpIn q cfg.jobs k db' = false → givenUpIn q cfg.jobs k w.db = false := by
    intro w c ctx a db' hF hrun hgu'
    cases hgu : givenUpIn q cfg.jobs k w.db with
    | false => rfl
    | true =>
      have := (givenUp_preserves hadds cfg k ctx c.request w.db a db' ⟨hF, hgu⟩ hrun).2
      rw [hgu'] at this; cases this
  have hexpand_step : ∀ m, m_base ≤ m → ∀ fuel w,
      (∀ u ∈ w.expand (Worker.handler cfg q app) ctxs fuel,
        ∃ w₀ ∈ (store m).worlds, u ∈ w₀.expand (Worker.handler cfg q app) ctxs w₀.fuel) →
      (∀ u ∈ w.expand (Worker.handler cfg q app) ctxs fuel,
        q.Functional u.db ∧ q.KeyUnique u.db ∧ AllDecodable q u.db ∧ PeriodsFit q horizon u.db) →
      (givenUpIn q cfg.jobs k w.db = false → earlyStore horizon w ≤ E ∧ (earlyStore horizon w = E → P m w)) →
      ∀ w' ∈ w.expand (Worker.handler cfg q app) ctxs fuel,
        givenUpIn q cfg.jobs k w'.db = false →
        earlyStore horizon w' ≤ E ∧ (earlyStore horizon w' = E → P m w') := by
    intro m hm fuel
    induction fuel with
    | zero =>
      intro w _ _ hw w' hw' hgu'
      simp only [Db.World.expand, List.mem_singleton] at hw'
      subst hw'; exact hw hgu'
    | succ fuel ih =>
      intro w hsrc hinv hw w' hw' hgu'
      simp only [Db.World.expand, List.mem_cons, List.mem_flatMap] at hw'
      rcases hw' with rfl | ⟨w₁, hw₁_eff, hw'_ex⟩
      · exact hw hgu'
      · have hsrc₁ : ∀ u ∈ w₁.expand (Worker.handler cfg q app) ctxs fuel,
            ∃ w₀ ∈ (store m).worlds, u ∈ w₀.expand (Worker.handler cfg q app) ctxs w₀.fuel :=
          fun u hu => hsrc u (by
            simp only [Db.World.expand, List.mem_cons, List.mem_flatMap]
            exact .inr ⟨w₁, hw₁_eff, hu⟩)
        have hinv₁ : ∀ u ∈ w₁.expand (Worker.handler cfg q app) ctxs fuel,
            q.Functional u.db ∧ q.KeyUnique u.db ∧ AllDecodable q u.db ∧ PeriodsFit q horizon u.db :=
          fun u hu => hinv u (by
            simp only [Db.World.expand, List.mem_cons, List.mem_flatMap]
            exact .inr ⟨w₁, hw₁_eff, hu⟩)
        have hinv_w := hinv w (Db.expand_self w _)
        have hsrc_w := hsrc w (Db.expand_self w _)
        refine ih w₁ hsrc₁ hinv₁ (fun hgu₁ => ?_) w' hw'_ex hgu'
        rcases mem_world_effects_full hw₁_eff with
          ⟨c, hc, ctx, -, a, db', hrun, rfl⟩ | ⟨c, hc, ctx, -, a, db', hrun, rfl⟩
        · have hgu_w := hgu_step w c ctx a db' hinv_w.1 hrun hgu₁
          obtain ⟨hle_w, hp_w⟩ := hw hgu_w
          cases hhor : IsHorizonCall horizon c with
          | false =>
            have hdrop : (w.pending.erase c).countP (fun c => !IsHorizonCall horizon c) + 1 =
                w.pending.countP (fun c => !IsHorizonCall horizon c) := by
              have h1 := countP_erase_mem (fun c => !IsHorizonCall horizon c) w.pending hc
              have hpos : 0 < w.pending.countP (fun c => !IsHorizonCall horizon c) :=
                List.countP_pos_iff.mpr ⟨c, hc, by simp [hhor]⟩
              simp only [hhor, Bool.not_false, ↓reduceIte] at h1; omega
            have hlt : earlyStore horizon { w with db := db', pending := w.pending.erase c, done := w.done ++ [(c.id, a)] } <
                earlyStore horizon w := by simp only [earlyStore]; omega
            exact ⟨by omega, fun heq => by omega⟩
          | true =>
            have heq_es : earlyStore horizon { w with db := db', pending := w.pending.erase c, done := w.done ++ [(c.id, a)] } =
                earlyStore horizon w := by
              unfold earlyStore; dsimp only
              rw [countP_erase_eq_of_false (fun c => !IsHorizonCall horizon c) (by simp [hhor])]
            rw [heq_es]
            exact ⟨hle_w, fun heq => heff_pend m w c ctx a db' hm hsrc_w hinv_w.1 hinv_w.2.1 hinv_w.2.2.1 hinv_w.2.2.2
              hgu_w heq (hp_w heq) hc hhor hrun hgu₁⟩
        · have hgu_w := hgu_step w c ctx a db' hinv_w.1 hrun hgu₁
          obtain ⟨hle_w, hp_w⟩ := hw hgu_w
          cases hhor : IsHorizonCall horizon c with
          | false =>
            have hdrop : (w.lost.erase c).countP (fun c => !IsHorizonCall horizon c) + 1 =
                w.lost.countP (fun c => !IsHorizonCall horizon c) := by
              have h1 := countP_erase_mem (fun c => !IsHorizonCall horizon c) w.lost hc
              have hpos : 0 < w.lost.countP (fun c => !IsHorizonCall horizon c) :=
                List.countP_pos_iff.mpr ⟨c, hc, by simp [hhor]⟩
              simp only [hhor, Bool.not_false, ↓reduceIte] at h1; omega
            have hlt : earlyStore horizon { w with db := db', lost := w.lost.erase c } <
                earlyStore horizon w := by simp only [earlyStore]; omega
            exact ⟨by omega, fun heq => by omega⟩
          | true =>
            have heq_es : earlyStore horizon { w with db := db', lost := w.lost.erase c } =
                earlyStore horizon w := by
              unfold earlyStore; dsimp only
              rw [countP_erase_eq_of_false (fun c => !IsHorizonCall horizon c) (by simp [hhor])]
            rw [heq_es]
            exact ⟨hle_w, fun heq => heff_lost m w c ctx a db' hm hinv_w.1 hinv_w.2.1 hinv_w.2.2.1 hinv_w.2.2.2
              hgu_w heq (hp_w heq) hc hhor hrun hgu₁⟩
  have hworlds : ∀ m, m_base ≤ m → ∀ w ∈ (store m).worlds,
      givenUpIn q cfg.jobs k w.db = false →
      earlyStore horizon w ≤ E ∧ (earlyStore horizon w = E → P m w) := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => exact hbase
    | succ d ih =>
      have ih' := ih (by omega)
      rw [show m_base + (d + 1) = (m_base + d) + 1 by omega]
      let j := m_base + d
      intro w' hw' hgu'
      obtain ⟨dj, hseenj, hdj⟩ := Option.map_eq_some_iff.mp (hstore j)
      obtain ⟨dj1, hseenj1, hdj1⟩ := Option.map_eq_some_iff.mp (hstore (j + 1))
      have hws := world_step_store hseenj hseenj1
      cases hev : r.event j with
      | none =>
        rw [hev] at hws
        have hsame : store (j + 1) = store j := by rw [← hdj1, ← hdj, hws.1]
        rw [hsame] at hw'
        obtain ⟨hle, hp⟩ := ih' w' hw' hgu'
        exact ⟨hle, fun heq => hstep_same j w' (by omega) (by simp [hev]) (by simp [hev]) hgu' heq (hp heq)⟩
      | some ev =>
        rw [hev] at hws
        cases ev with
        | input x =>
          cases x with
          | store rep =>
            have hallow : (store j).allow (Worker.handler cfg q app) ctxs rep = some (store (j + 1)) := by
              rw [← hdj, ← hdj1]; exact hws.1
            obtain ⟨w, hw, w₁, hw₁, hw'_ans⟩ := mem_allow_worlds hallow hw'
            have hdb_eq : w'.db = w₁.db := by
              unfold Db.World.answer at hw'_ans
              cases hres : rep.result <;> simp only [hres] at hw'_ans
              · split at hw'_ans
                · simp only [List.mem_singleton] at hw'_ans; rw [hw'_ans]
                · cases hw'_ans
              · split at hw'_ans
                · simp only [List.mem_singleton] at hw'_ans; rw [hw'_ans]
                · split at hw'_ans
                  · simp only [List.mem_singleton] at hw'_ans; rw [hw'_ans]
                  · cases hw'_ans
              · split at hw'_ans
                · simp only [List.mem_singleton] at hw'_ans; rw [hw'_ans]
                · simp only [List.mem_singleton] at hw'_ans; rw [hw'_ans]
                · split at hw'_ans
                  · simp only [List.mem_singleton] at hw'_ans; rw [hw'_ans]
                  · cases hw'_ans
            have hgu₁ : givenUpIn q cfg.jobs k w₁.db = false := hdb_eq ▸ hgu'
            obtain ⟨hle₁, hp₁⟩ := hexpand_step j (by omega) w.fuel w (fun u hu => ⟨w, hw, hu⟩)
              (db_invs hready hadds hstore j w hw) (ih' w hw) w₁ hw₁ hgu₁
            have hes_le : earlyStore horizon w' ≤ earlyStore horizon w₁ := by
              unfold Db.World.answer at hw'_ans
              cases hres : rep.result <;> simp only [hres] at hw'_ans
              · split at hw'_ans
                · simp only [List.mem_singleton] at hw'_ans; rw [hw'_ans]; exact Nat.le_refl _
                · cases hw'_ans
              · split at hw'_ans
                · simp only [List.mem_singleton] at hw'_ans; rw [hw'_ans]; exact Nat.le_refl _
                · split at hw'_ans
                  · next c _ =>
                    simp only [List.mem_singleton] at hw'_ans; rw [hw'_ans]
                    simp only [earlyStore]
                    have := countP_erase_le (fun c => !IsHorizonCall horizon c) c w₁.pending; omega
                  · cases hw'_ans
              · split at hw'_ans
                · next c _ hfind =>
                  simp only [List.mem_singleton] at hw'_ans; rw [hw'_ans]
                  have hc_mem := List.mem_of_find?_eq_some hfind
                  simp only [earlyStore]
                  exact Nat.le_of_eq (countP_erase_add_append _ hc_mem)
                · simp only [List.mem_singleton] at hw'_ans; rw [hw'_ans]; exact Nat.le_refl _
                · split at hw'_ans
                  · simp only [List.mem_singleton] at hw'_ans; rw [hw'_ans]; exact Nat.le_refl _
                  · cases hw'_ans
            exact ⟨Nat.le_trans hes_le hle₁, fun heq =>
              hans j w₁ rep w' (by omega) hev hgu₁ (by omega) (hp₁ (by omega)) hw'_ans heq⟩
          | ran _ _ _ | tick _ _ | submit _ =>
            have hsame : store (j + 1) = store j := by rw [← hdj1, ← hdj, hws.1]
            rw [hsame] at hw'
            obtain ⟨hle, hp⟩ := ih' w' hw' hgu'
            exact ⟨hle, fun heq => hstep_same j w' (by omega) (by simp [hev]) (by simp [hev]) hgu' heq (hp heq)⟩
        | output o =>
          cases o with
          | store c =>
            have hobs : store (j + 1) = (store j).observe dbcfg c := by
              rw [← hdj1, ← hdj]; exact hws.1
            rw [hobs] at hw'
            simp only [Db.State.observe, List.mem_map] at hw'
            obtain ⟨w, hw, rfl⟩ := hw'
            have hhor := hhor_out j c (by omega) hev
            have hdb_eq : (w.send dbcfg c).db = w.db := by
              unfold Db.World.send; split <;> rfl
            have hes_eq : earlyStore horizon (w.send dbcfg c) = earlyStore horizon w := by
              unfold Db.World.send; split
              · simp [earlyStore, List.countP_append, hhor]
              · rfl
            have hgu_w : givenUpIn q cfg.jobs k w.db = false := hdb_eq ▸ hgu'
            obtain ⟨hle, hp⟩ := ih' w hw hgu_w
            rw [hes_eq]
            exact ⟨hle, fun heq => hsend j w c (by omega) hev hhor hgu_w heq (hp heq)⟩
          | run _ _ _ _ =>
            have hsame : store (j + 1) = store j := by rw [← hdj1, ← hdj, hws.1]
            rw [hsame] at hw'
            obtain ⟨hle, hp⟩ := ih' w' hw' hgu'
            exact ⟨hle, fun heq => hstep_same j w' (by omega) (by simp [hev]) (by simp [hev]) hgu' heq (hp heq)⟩
        | deliver _ | crash _ | start _ | restart | drop _ | duplicate _ | timeout _ _ | tick _ =>
          have hsame : store (j + 1) = store j := by rw [← hdj1, ← hdj, hws.1]
          rw [hsame] at hw'
          obtain ⟨hle, hp⟩ := ih' w' hw' hgu'
          exact ⟨hle, fun heq => hstep_same j w' (by omega) (by simp [hev]) (by simp [hev]) hgu' heq (hp heq)⟩
  intro m hm w hw w' hw' hgu'
  exact hexpand_step m hm w.fuel w (fun u hu => ⟨w, hw, hu⟩) (db_invs hready hadds hstore m w hw)
    (hworlds m hm w hw) w' hw' hgu'

private def activeWorlds (q : Queue W) (jobs : Jobs.Config) (k : Int64)
    (ws : List (Db.World (Q ⊕ Req) (A ⊕ Ans W))) : List (Db.World (Q ⊕ Req) (A ⊕ Ans W)) :=
  ws.filter fun w => !givenUpIn q jobs k w.db

private def topWorlds (q : Queue W) (jobs : Jobs.Config) (horizon k : Int64) (E : Nat)
    (ws : List (Db.World (Q ⊕ Req) (A ⊕ Ans W))) : List (Db.World (Q ⊕ Req) (A ⊕ Ans W)) :=
  (activeWorlds q jobs k ws).filter fun w => decide (earlyStore horizon w = E)

/-- Two distinct post-`m_base` claim calls at the top `earlyStore` level `E` (assuming `topWorlds E M ≠ []`
for all `M ≥ m_base`) that commit returning `some j₁` and `some j₂` must claim DISTINCT job ids! -/
private theorem post_base_claims_distinct_ids {horizon k : Int64} (hready : StartReady q horizon start)
    (hadds : AddsReady q horizon app) {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)}
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {n₀ salt₀ m_hor m_base E : Nat} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hsalt_pos : 0 < salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.event m = some (.input (.tick t salt)) → salt ≠ salt₀)
    (hm_n0 : n₀ ≤ m_base) (hm_hb : m_hor ≤ m_base)
    (hhor_out : ∀ m c, m_hor ≤ m → r.event m = some (.output (.store c)) → IsHorizonCall horizon c = true)
    (hle_E : ∀ w ∈ (store m_base).worlds, givenUpIn q cfg.jobs k w.db = false → earlyStore horizon w ≤ E)
    (htop_ne : ∀ M, m_base ≤ M → topWorlds q cfg.jobs horizon k E (store M).worlds ≠ [])
    {m_c1 m_ans1 m_c2 m_ans2 : Nat} {e₁ e₂ : Envelope (Worker.sig Q A W R)}
    {c₁ c₂ : Db.Call (Q ⊕ Req)} {j₁ j₂ : Job W}
    (hm_c1 : m_base ≤ m_c1) (hev_c1 : r.event m_c1 = some (.deliver e₁))
    (hsalt1 : ((r.state (m_c1 + 1)).state ()).salt = some salt₀)
    (hc1 : Effect.emit (Worker.Out.store c₁) ∈ (Worker.step cfg ((r.state m_c1).state ()) e₁.msg).2)
    (hm_ans1 : m_c1 < m_ans1)
    (hev_ans1 : r.event m_ans1 = some (.input (.store ⟨c₁.id, .committed (.inr (.claimed (some j₁)))⟩)))
    (hm_c2 : m_base ≤ m_c2) (hev_c2 : r.event m_c2 = some (.deliver e₂))
    (hsalt2 : ((r.state (m_c2 + 1)).state ()).salt = some salt₀)
    (hc2 : Effect.emit (Worker.Out.store c₂) ∈ (Worker.step cfg ((r.state m_c2).state ()) e₂.msg).2)
    (hm_ans2 : m_c2 < m_ans2)
    (hev_ans2 : r.event m_ans2 = some (.input (.store ⟨c₂.id, .committed (.inr (.claimed (some j₂)))⟩)))
    (hne_cid : c₁.id ≠ c₂.id) :
    j₁.id ≠ j₂.id := by
  intro heq_jid
  -- Helper: any post-`m_base` emitted call is `Gone` at `m_base`.
  have hgone_base : ∀ (m_c : Nat) (e : Envelope (Worker.sig Q A W R)) (c : Db.Call (Q ⊕ Req)),
      m_base ≤ m_c → r.event m_c = some (.deliver e) →
      ((r.state (m_c + 1)).state ()).salt = some salt₀ →
      Effect.emit (Worker.Out.store c) ∈ (Worker.step cfg ((r.state m_c).state ()) e.msg).2 →
      ∀ w ∈ (store m_base).worlds, Gone c.id w := by
    intro m_c e c hmc hevc hsc hcc w hw
    have hst := (worker_deliver_state hevc).2.1
    obtain ⟨-, hnum, -⟩ := (Worker.step_calls_numbered (cfg := cfg) (Q := Q) (A := A) (W := W)
      ((r.state m_c).state ()) e.msg).1
    obtain ⟨k0, hklo, hkhi, hcid⟩ := hnum c hcc
    rw [← hst, hsc] at hcid; simp only [Option.getD_some] at hcid
    rw [← hst] at hkhi
    have hklt : k0 < 2 ^ 64 := Nat.lt_trans hkhi (hsteady.2 (m_c + 1))
    have hmono := nextCall_mono hsteady hm_n0 hmc
    rw [hcid]
    exact (post_n0_fresh_inv hstore hsteady hsalt_pos hsalt_pre m_base hm_n0).2.1 w hw k0
      (Nat.le_trans hmono hklo) hklt
  -- WLOG `m_ans1 < m_ans2`.
  have hmain : ∀ (cid₁ cid₂ ma₁ ma₂ : Nat) (ja₁ ja₂ : Job W),
      cid₁ ≠ cid₂ → m_base < ma₁ → ma₁ < ma₂ →
      ja₁.id = ja₂.id →
      (∀ w ∈ (store m_base).worlds, Gone cid₁ w) →
      (∀ w ∈ (store m_base).worlds, Gone cid₂ w) →
      r.event ma₁ = some (.input (.store ⟨cid₁, .committed (.inr (.claimed (some ja₁)))⟩)) →
      r.event ma₂ = some (.input (.store ⟨cid₂, .committed (.inr (.claimed (some ja₂)))⟩)) →
      False := by
    intro cid₁ cid₂ ma₁ ma₂ ja₁ ja₂ hne hma1_gt hma12 heq_id hgone1 hgone2 hev1 hev2
    let jid := ja₁.id
    let doneCl (cid : Nat) (w : Db.World (Q ⊕ Req) (A ⊕ Ans W)) : Prop :=
      ∃ j : Job W, (cid, .inr (.claimed (some j))) ∈ w.done ∧ j.id = jid
    let P (m : Nat) (w : Db.World (Q ⊕ Req) (A ⊕ Ans W)) : Prop :=
      ((doneCl cid₁ w ∨ ma₁ < m) → jobWeight q horizon w.db jid = 0) ∧
      ((doneCl cid₂ w ∨ ma₂ < m) → jobWeight q horizon w.db jid = 0) ∧
      ¬(doneCl cid₁ w ∧ doneCl cid₂ w) ∧
      (ma₁ < m → ¬doneCl cid₂ w) ∧
      (ma₂ < m → False)
    have hclaim_exec : ∀ {c : Db.Call (Q ⊕ Req)} {ctx : Handler.Ctx app.ids} {db db' : Db} {j : Job W},
        q.Functional db → q.KeyUnique db → IsHorizonCall horizon c = true →
        ((Worker.handler cfg q app).txnAt ctx c.request).run db = .ok (.inr (.claimed (some j)), db') →
        jobWeight q horizon db j.id = 1 ∧ jobWeight q horizon db' j.id = 0 := by
      intro c ctx db db' j hF hU hhor hrun
      cases hreq : c.request with
      | inl _ => rw [hreq] at hrun; simp only [Worker.handler, beside] at hrun; obtain ⟨_, -, hbad⟩ := Queue.run_map _ _ hrun; cases hbad
      | inr rx =>
        unfold IsHorizonCall at hhor
        rw [hreq] at hrun hhor; simp only [Worker.handler, beside, Queue.handler] at hrun
        obtain ⟨b, hb, hbeq⟩ := Queue.run_map _ _ hrun
        injection hbeq with hb_eq; subst hb_eq
        cases rx with
        | due _ _ =>
          simp only [Query.txn_map] at hb; obtain ⟨_, -, hbad⟩ := Queue.run_map _ _ hb; cases hbad
        | finish _ _ =>
          obtain ⟨_, -, hbad⟩ := Queue.run_map _ _ hb; cases hbad
        | claim id₀ t =>
          simp only [decide_eq_true_eq] at hhor; subst hhor
          obtain ⟨oj, hoj, hoj_eq⟩ := Queue.run_map _ _ hb
          injection hoj_eq with hoj_eq'; subst hoj_eq'
          obtain ⟨hjid, hdue⟩ := claim_some_inv hoj
          subst hjid
          have hhas : hasIdIn q j.id db = true := by
            simp only [isDueIn, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hdue
            obtain ⟨jx, hjx, ⟨h1, -⟩, -⟩ := hdue
            exact List.any_eq_true.mpr ⟨jx, hjx, by simp [h1]⟩
          refine ⟨by simp [jobWeight, hhas, hdue], (jobWeight_claim_horizon hfits hF hU hoj j.id).2 rfl hdue⟩
    have hinv := horizon_world_inv hready hadds hstore hm_hb hhor_out P
      (fun w hw hgu => ⟨hle_E w hw hgu, fun _ => by
        have hg1 := hgone1 w hw
        have hg2 := hgone2 w hw
        have hnd1 : ¬doneCl cid₁ w := fun ⟨j, hj, _⟩ => hg1.2.2.1 _ hj rfl
        have hnd2 : ¬doneCl cid₂ w := fun ⟨j, hj, _⟩ => hg2.2.2.1 _ hj rfl
        exact ⟨fun h => h.elim (fun h => absurd h hnd1) (fun _ => by omega),
               fun h => h.elim (fun h => absurd h hnd2) (fun _ => by omega),
               fun h => hnd1 h.1, fun _ => by omega, fun _ => by omega⟩⟩)
      (fun m w c ctx a db' hm _ hF hU _ hP hgu _ ⟨hp1, hp2, hp3, hp4, hp5⟩ _ hhor hrun _ => by
        have hjw_le := horizon_effect_weight hfits hadds hhor hF hU hP hrun jid
        have hdone_iff (cid : Nat) : doneCl cid { w with db := db', pending := w.pending.erase c, done := w.done ++ [(c.id, a)] } ↔
            doneCl cid w ∨ (c.id = cid ∧ ∃ j : Job W, a = .inr (.claimed (some j)) ∧ j.id = jid) := by
          simp only [doneCl, List.mem_append, List.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨j, hj | ⟨h1, h2⟩, hid⟩
            · exact .inl ⟨j, hj, hid⟩
            · exact .inr ⟨h1.symm, j, h2.symm, hid⟩
          · rintro (⟨j, hj, hid⟩ | ⟨rfl, j, rfl, hid⟩)
            · exact ⟨j, .inl hj, hid⟩
            · exact ⟨j, .inr ⟨rfl, rfl⟩, hid⟩
        refine ⟨fun h => ?_, fun h => ?_, fun ⟨h1, h2⟩ => ?_, fun hlt h2 => ?_, hp5⟩
        · rcases h with h | h
          · rcases (hdone_iff cid₁).mp h with hd | ⟨_, j, rfl, hid⟩
            · have := hp1 (.inl hd); dsimp only; omega
            · rw [← hid]; exact (hclaim_exec hF hU hhor hrun).2
          · have := hp1 (.inr h); dsimp only; omega
        · rcases h with h | h
          · rcases (hdone_iff cid₂).mp h with hd | ⟨_, j, rfl, hid⟩
            · have := hp2 (.inl hd); dsimp only; omega
            · rw [← hid]; exact (hclaim_exec hF hU hhor hrun).2
          · have := hp2 (.inr h); dsimp only; omega
        · rcases (hdone_iff cid₁).mp h1 with hd1 | ⟨rfl, j, rfl, hid⟩
          · rcases (hdone_iff cid₂).mp h2 with hd2 | ⟨_, j, rfl, hid⟩
            · exact hp3 ⟨hd1, hd2⟩
            · have h1w := (hclaim_exec hF hU hhor hrun).1
              rw [hid] at h1w; have := hp1 (.inl hd1); omega
          · rcases (hdone_iff cid₂).mp h2 with hd2 | ⟨heq, _⟩
            · have h1w := (hclaim_exec hF hU hhor hrun).1
              rw [hid] at h1w; have := hp2 (.inl hd2); omega
            · exact hne heq
        · rcases (hdone_iff cid₂).mp h2 with hd2 | ⟨_, j, rfl, hid⟩
          · exact hp4 hlt hd2
          · have h1w := (hclaim_exec hF hU hhor hrun).1
            rw [hid] at h1w; have := hp1 (.inr hlt); omega)
      (fun m w c ctx a db' _ hF hU _ hP _ _ ⟨hp1, hp2, hp3, hp4, hp5⟩ _ hhor hrun _ => by
        have hjw_le := horizon_effect_weight hfits hadds hhor hF hU hP hrun jid
        exact ⟨fun h => by have := hp1 h; dsimp only; omega,
               fun h => by have := hp2 h; dsimp only; omega, hp3, hp4, hp5⟩)
      (fun m w rep w' _ hev_m _ _ ⟨hp1, hp2, hp3, hp4, hp5⟩ hw'_ans _ => by
        have hdb_done : w'.db = w.db ∧ (∀ p ∈ w'.done, p ∈ w.done) := by
          unfold Db.World.answer at hw'_ans
          cases hres : rep.result <;> simp only [hres] at hw'_ans
          · split at hw'_ans
            · simp only [List.mem_singleton] at hw'_ans; rw [hw'_ans]
              exact ⟨rfl, fun _ hm => mem_of_mem_erase_any hm⟩
            · cases hw'_ans
          · split at hw'_ans
            · simp only [List.mem_singleton] at hw'_ans; rw [hw'_ans]; exact ⟨rfl, fun _ hm => hm⟩
            · split at hw'_ans
              · simp only [List.mem_singleton] at hw'_ans; rw [hw'_ans]; exact ⟨rfl, fun _ hm => hm⟩
              · cases hw'_ans
          · split at hw'_ans
            · simp only [List.mem_singleton] at hw'_ans; rw [hw'_ans]; exact ⟨rfl, fun _ hm => hm⟩
            · simp only [List.mem_singleton] at hw'_ans; rw [hw'_ans]
              exact ⟨rfl, fun _ hm => mem_of_mem_erase_any hm⟩
            · split at hw'_ans
              · simp only [List.mem_singleton] at hw'_ans; rw [hw'_ans]; exact ⟨rfl, fun _ hm => hm⟩
              · cases hw'_ans
        have hd_sub (cid : Nat) : doneCl cid w' → doneCl cid w := fun ⟨j, hj, hid⟩ => ⟨j, hdb_done.2 _ hj, hid⟩
        have h_at_ma1 : m = ma₁ → doneCl cid₁ w := by
          intro hm_eq; subst hm_eq
          rw [hev1] at hev_m; injection hev_m with h1; injection h1 with h2; injection h2 with h3; subst h3
          unfold Db.World.answer at hw'_ans; simp only at hw'_ans
          split at hw'_ans
          · next hcont => exact ⟨ja₁, mem_of_contains_done hcont, rfl⟩
          · cases hw'_ans
        have h_at_ma2 : m = ma₂ → doneCl cid₂ w := by
          intro hm_eq; subst hm_eq
          rw [hev2] at hev_m; injection hev_m with h1; injection h1 with h2; injection h2 with h3; subst h3
          unfold Db.World.answer at hw'_ans; simp only at hw'_ans
          split at hw'_ans
          · next hcont => exact ⟨ja₂, mem_of_contains_done hcont, heq_id.symm⟩
          · cases hw'_ans
        dsimp only [P]; rw [hdb_done.1]
        refine ⟨fun h => ?_, fun h => ?_, fun ⟨h1, h2⟩ => hp3 ⟨hd_sub cid₁ h1, hd_sub cid₂ h2⟩,
          fun hlt h2 => ?_, fun hlt => ?_⟩
        · rcases h with h | h
          · exact hp1 (.inl (hd_sub cid₁ h))
          · by_cases hm1 : m = ma₁
            · exact hp1 (.inl (h_at_ma1 hm1))
            · exact hp1 (.inr (by omega))
        · rcases h with h | h
          · exact hp2 (.inl (hd_sub cid₂ h))
          · by_cases hm2 : m = ma₂
            · exact hp2 (.inl (h_at_ma2 hm2))
            · exact hp2 (.inr (by omega))
        · by_cases hm1 : m = ma₁
          · exact hp3 ⟨h_at_ma1 hm1, hd_sub cid₂ h2⟩
          · exact hp4 (by omega) (hd_sub cid₂ h2)
        · by_cases hm2 : m = ma₂
          · exact hp4 (by omega) (h_at_ma2 hm2)
          · exact hp5 (by omega))
      (fun m w c _ hev_m _ _ _ ⟨hp1, hp2, hp3, hp4, hp5⟩ => by
        have hne1 : m ≠ ma₁ := fun h => by subst h; rw [hev1] at hev_m; cases hev_m
        have hne2 : m ≠ ma₂ := fun h => by subst h; rw [hev2] at hev_m; cases hev_m
        have hsame : (w.send dbcfg c).db = w.db ∧ (w.send dbcfg c).done = w.done := by
          unfold Db.World.send; split <;> exact ⟨rfl, rfl⟩
        have hd_eq (cid : Nat) : doneCl cid (w.send dbcfg c) ↔ doneCl cid w := by simp [doneCl, hsame.2]
        dsimp only [P]; rw [hsame.1]
        exact ⟨fun h => hp1 (by rcases h with h | h; exact .inl ((hd_eq cid₁).mp h); exact .inr (by omega)),
               fun h => hp2 (by rcases h with h | h; exact .inl ((hd_eq cid₂).mp h); exact .inr (by omega)),
               fun ⟨h1, h2⟩ => hp3 ⟨(hd_eq cid₁).mp h1, (hd_eq cid₂).mp h2⟩,
               fun hlt h2 => hp4 (by omega) ((hd_eq cid₂).mp h2),
               fun hlt => hp5 (by omega)⟩)
      (fun m w _ hno_in _ _ _ ⟨hp1, hp2, hp3, hp4, hp5⟩ => by
        have hne1 : m ≠ ma₁ := fun h => by subst h; exact hno_in _ hev1
        have hne2 : m ≠ ma₂ := fun h => by subst h; exact hno_in _ hev2
        exact ⟨fun h => hp1 (by rcases h with h | h; exact .inl h; exact .inr (by omega)),
               fun h => hp2 (by rcases h with h | h; exact .inl h; exact .inr (by omega)),
               hp3, fun hlt h2 => hp4 (by omega) h2, fun hlt => hp5 (by omega)⟩)
    cases htw : topWorlds q cfg.jobs horizon k E (store (ma₂ + 1)).worlds with
    | nil => exact absurd htw (htop_ne (ma₂ + 1) (by omega))
    | cons w _ =>
      have hw_mem : w ∈ topWorlds q cfg.jobs horizon k E (store (ma₂ + 1)).worlds := by
        rw [htw]; exact List.mem_cons_self ..
      simp only [topWorlds, activeWorlds, List.mem_filter, Bool.not_eq_true', decide_eq_true_eq] at hw_mem
      have hp := (hinv (ma₂ + 1) (by omega) w hw_mem.1.1 w (Db.expand_self w _) hw_mem.1.2).2 hw_mem.2
      exact hp.2.2.2.2 (by omega)
  have hne_ans : m_ans1 ≠ m_ans2 := by
    intro heq; subst heq; rw [hev_ans1] at hev_ans2
    injection hev_ans2 with h1; injection h1 with h2; injection h2 with h3; injection h3 with h4
    exact hne_cid h4
  rcases Nat.lt_or_gt_of_ne hne_ans with hlt | hgt
  · exact hmain c₁.id c₂.id m_ans1 m_ans2 j₁ j₂ hne_cid (by omega) hlt heq_jid
      (hgone_base m_c1 e₁ c₁ hm_c1 hev_c1 hsalt1 hc1)
      (hgone_base m_c2 e₂ c₂ hm_c2 hev_c2 hsalt2 hc2)
      hev_ans1 hev_ans2
  · exact hmain c₂.id c₁.id m_ans2 m_ans1 j₂ j₁ hne_cid.symm (by omega) hgt heq_jid.symm
      (hgone_base m_c2 e₂ c₂ hm_c2 hev_c2 hsalt2 hc2)
      (hgone_base m_c1 e₁ c₁ hm_c1 hev_c1 hsalt1 hc1)
      hev_ans2 hev_ans1

private def isRunOut : Worker.Out Q W → Bool
  | .run _ _ _ _ => true
  | .store _ => false

private def isRanEnv : Envelope (Worker.sig Q A W R) → Bool
  | ⟨_, _, .ran _ _ _⟩ => true
  | _ => false

/-- Under `∀ M ≥ m_base, topWorlds E M ≠ []`, orphan `.ran` deliveries can happen only finitely many
times (by `Rpc.outside` token conservation + `post_base_claims_distinct_ids` + `worker_within_run`),
so `NoOrphanRanFrom r m₁` holds from some `m₁ ≥ m_base`. -/
private theorem no_orphan_ran_eventually {horizon k : Int64} (hready : StartReady q horizon start)
    (hadds : AddsReady q horizon app) {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)} (hfair : r.Fair)
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {n₀ salt₀ wait_ms n m_hor m_base E : Nat} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.event m = some (.input (.tick t salt)) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.event m = some (.input (.tick t salt)) → salt ≠ salt₀)
    (hcommits : StoreCommits r n₀ wait_ms)
    (qr : QuietRegime r store n₀ salt₀ n horizon)
    (hm_qh : qr.m_quiet ≤ m_hor) (hm_hb : m_hor ≤ m_base)
    (hhor_out : ∀ m c, m_hor ≤ m → r.event m = some (.output (.store c)) → IsHorizonCall horizon c = true)
    (hle_E : ∀ w ∈ (store m_base).worlds, givenUpIn q cfg.jobs k w.db = false → earlyStore horizon w ≤ E)
    (htop_ne : ∀ M, m_base ≤ M → topWorlds q cfg.jobs horizon k E (store M).worlds ≠ []) :
    ∃ m₁, m_base ≤ m₁ ∧ NoOrphanRanFrom r m₁ := by
  have hqr_n0 := qr.hm_n0
  have hqr_rq := qr.hm_rq
  let rpcLen (m : Nat) : Nat :=
    ((seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r m).map
      (·.2.pending.length)).getD 0
  let totalRans (m : Nat) : Nat :=
    (r.state m).outbox.countP isRunOut + rpcLen m + (r.state m).net.countP isRanEnv
  -- Step classification booleans
  let startClaim (j : Nat) : Option ((Nat × Int64) × Job W) :=
    match r.event j with
    | some (.deliver e) =>
      match e.msg with
      | .store rep =>
        match ((r.state j).state ()).claims.find? (·.1 == rep.id), rep.result with
        | some cl, .committed (.inr (.claimed (some jb))) => some (cl, jb)
        | _, _ => none
      | _ => none
    | _ => none
  let nonOrphId (j : Nat) : Option Int64 :=
    match r.event j with
    | some (.deliver e) =>
      match e.msg with
      | .ran id lease _ =>
        if ((r.state j).state ()).running.any (fun a => a.id == id && a.lease == lease) then some id else none
      | _ => none
    | _ => none
  let isOrphStep (j : Nat) : Bool :=
    match r.event j with
    | some (.deliver e) =>
      match e.msg with
      | .ran id lease _ =>
        !((r.state j).state ()).running.any (fun a => a.id == id && a.lease == lease)
      | _ => false
    | _ => false
  -- Step-level token conservation for `j ≥ m_base`
  have hstep_cons : ∀ j, m_base ≤ j →
      totalRans (j + 1) + (if isOrphStep j then 1 else 0) + (if (nonOrphId j).isSome then 1 else 0) =
      totalRans j + (if (startClaim j).isSome then 1 else 0) := by
    intro j hj
    obtain ⟨dj, hseenj, -⟩ := Option.map_eq_some_iff.mp (hstore j)
    obtain ⟨dj1, hseenj1, -⟩ := Option.map_eq_some_iff.mp (hstore (j + 1))
    have hrpc_j : rpcLen j = dj.2.pending.length := by simp [rpcLen, hseenj]
    have hrpc_j1 : rpcLen (j + 1) = dj1.2.pending.length := by simp [rpcLen, hseenj1]
    have hws := world_step_store hseenj hseenj1
    cases hev : r.event j with
    | none =>
      rw [hev] at hws
      have hst_eq := System.Run.step_none hev
      simp only [totalRans, hst_eq, hrpc_j, hrpc_j1, hws.2, isOrphStep, nonOrphId, startClaim, hev,
        Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    | some ev =>
      rw [hev] at hws
      have hst := System.Run.step_some hev
      cases ev with
      | crash i => cases i; exact absurd hev (hsteady.1 j (by omega)).1
      | restart => exact absurd hev (hsteady.1 j (by omega)).2.1
      | drop e => exact absurd hev ((hsteady.1 j (by omega)).2.2.1 e)
      | duplicate e => exact absurd hev ((hsteady.1 j (by omega)).2.2.2 e)
      | timeout i _ =>
        cases i; obtain ⟨-, htm, -⟩ := SysState.step_timeout.mp hst
        rw [worker_timers_nil j] at htm; cases htm
      | start i =>
        cases i; obtain ⟨hdown, -, -⟩ := SysState.step_start.mp hst
        rw [qr.hup j (by omega)] at hdown; cases hdown
      | tick _ =>
        have hst_t := SysState.step_tick.mp hst
        simp only [totalRans, hst_t, hrpc_j, hrpc_j1, hws.2, isOrphStep, nonOrphId, startClaim, hev,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      | input x =>
        have hsi := SysState.step_input.mp hst
        cases x with
        | ran id lease reply =>
          have hmem_p := hws.2.1
          have hlen_p : dj1.2.pending.length = dj.2.pending.length - 1 := by
            rw [hws.2.2, List.length_erase_of_mem hmem_p]
          have hpos_p := List.length_pos_of_mem hmem_p
          simp only [totalRans, hsi, hrpc_j, hrpc_j1, hlen_p, List.countP_append, List.countP_cons,
            List.countP_nil, isRanEnv, isOrphStep, nonOrphId, startClaim, hev,
            Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          omega
        | store _ | tick _ _ | submit _ =>
          have hp_eq : dj1.2.pending = dj.2.pending := by
            first | exact hws.2 | rw [hws.2]
          simp only [totalRans, hsi, hrpc_j, hrpc_j1, hp_eq, List.countP_append, List.countP_cons,
            List.countP_nil, isRanEnv, isOrphStep, nonOrphId, startClaim, hev,
            Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          omega
      | output o =>
        obtain ⟨hmem_o, hso⟩ := SysState.step_output.mp hst
        cases o with
        | run run lease dl w =>
          have hdrop := countP_erase_mem isRunOut (r.state j).outbox hmem_o
          have hpos_o : 0 < (r.state j).outbox.countP isRunOut :=
            List.countP_pos_iff.mpr ⟨.run run lease dl w, hmem_o, rfl⟩
          have hlen_p : dj1.2.pending.length = dj.2.pending.length + 1 := by rw [hws.2]; rfl
          simp only [isRunOut, ↓reduceIte] at hdrop
          simp only [totalRans, hso, hrpc_j, hrpc_j1, hlen_p, hdrop, isOrphStep, nonOrphId, startClaim, hev,
            Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          omega
        | store c =>
          have hsame_o := countP_erase_eq_of_false isRunOut (x := Worker.Out.store c) rfl (r.state j).outbox
          simp only [totalRans, hso, hrpc_j, hrpc_j1, hws.2, hsame_o, isOrphStep, nonOrphId, startClaim, hev,
            Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      | deliver e =>
        obtain ⟨hmem_e, -, hnet_e, hout_e⟩ := worker_deliver_state hev
        have hfl_no_run (s0 : Worker.State) : (Effect.emits (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).2).countP isRunOut = 0 := by
          refine List.countP_eq_zero.mpr fun o ho => ?_
          obtain ⟨c, hc⟩ := Worker.flush_effects s0 _ (mem_of_mem_emits ho)
          injection hc with hc'; subst hc'; simp [isRunOut]
        have hfr_no_run (s0 : Worker.State) : (Effect.emits (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).2).countP isRunOut = 0 := by
          refine List.countP_eq_zero.mpr fun o ho => ?_
          obtain ⟨c, hc⟩ := Worker.flushReady_effects s0 _ (mem_of_mem_emits ho)
          injection hc with hc'; subst hc'; simp [isRunOut]
        have hcn_no_run (s0 : Worker.State) : (Effect.emits (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).2).countP isRunOut = 0 := by
          refine List.countP_eq_zero.mpr fun o ho => ?_
          have hm := mem_of_mem_emits ho
          unfold Worker.claimNext at hm; split at hm
          · split at hm
            · cases hm
            · simp only [Worker.call, List.mem_singleton, Effect.emit.injEq] at hm
              subst hm; simp [isRunOut]
          · cases hm
        have hli_no_run (s0 : Worker.State) : (Effect.emits (Worker.list (Q := Q) (A := A) (W := W) cfg s0).2).countP isRunOut = 0 := by
          refine List.countP_eq_zero.mpr fun o ho => ?_
          obtain ⟨c, hc⟩ := Worker.list_effects s0 _ (mem_of_mem_emits ho)
          injection hc with hc'; subst hc'; simp [isRunOut]
        have emits_append (l₁ l₂ : List (Worker.Eff Q A W R)) :
            Effect.emits (l₁ ++ l₂) = Effect.emits l₁ ++ Effect.emits l₂ := by
          simp [Effect.emits, List.filterMap_append]
        cases hmsg : e.msg with
        | submit qx =>
          have hnet_same : ((r.state j).net.erase e).countP isRanEnv = (r.state j).net.countP isRanEnv :=
            countP_erase_eq_of_false isRanEnv (by cases e; simp only at hmsg; subst hmsg; rfl) _
          have hem0 : (Effect.emits (Worker.step cfg ((r.state j).state ()) e.msg).2).countP isRunOut = 0 := by
            rw [hmsg]; simp [Worker.step, Worker.call, Effect.emits, isRunOut]
          have hsc_n : startClaim j = none := by simp [startClaim, hev, hmsg]
          have hno_n : nonOrphId j = none := by simp [nonOrphId, hev, hmsg]
          have hor_f : isOrphStep j = false := by simp [isOrphStep, hev, hmsg]
          simp only [totalRans, hout_e, hnet_e, hrpc_j, hrpc_j1, hws.2, List.countP_append, hem0, hnet_same,
            hsc_n, hno_n, hor_f, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          omega
        | tick t salt =>
          have hnet_same : ((r.state j).net.erase e).countP isRanEnv = (r.state j).net.countP isRanEnv :=
            countP_erase_eq_of_false isRanEnv (by cases e; simp only at hmsg; subst hmsg; rfl) _
          have hem0 : (Effect.emits (Worker.step cfg ((r.state j).state ()) e.msg).2).countP isRunOut = 0 := by
            rw [hmsg]; simp only [Worker.step, Worker.tick, emits_append, List.countP_append, hfl_no_run, hli_no_run]
          have hsc_n : startClaim j = none := by simp [startClaim, hev, hmsg]
          have hno_n : nonOrphId j = none := by simp [nonOrphId, hev, hmsg]
          have hor_f : isOrphStep j = false := by simp [isOrphStep, hev, hmsg]
          simp only [totalRans, hout_e, hnet_e, hrpc_j, hrpc_j1, hws.2, List.countP_append, hem0, hnet_same,
            hsc_n, hno_n, hor_f, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          omega
        | ran id lease reply =>
          have hnet_drop : ((r.state j).net.erase e).countP isRanEnv + 1 = (r.state j).net.countP isRanEnv := by
            have h1 := countP_erase_mem isRanEnv (r.state j).net hmem_e
            have ht : isRanEnv e = true := by cases e; simp only at hmsg; subst hmsg; rfl
            have hpos : 0 < (r.state j).net.countP isRanEnv := List.countP_pos_iff.mpr ⟨e, hmem_e, ht⟩
            simp only [ht, ↓reduceIte] at h1; omega
          have hem0 : (Effect.emits (Worker.step (Q := Q) (A := A) (W := W) cfg ((r.state j).state ()) (.ran id lease reply)).2).countP isRunOut = 0 := by
            simp only [Worker.step, Worker.ran]; split <;> exact hfr_no_run _
          have hsc_n : startClaim j = none := by simp [startClaim, hev, hmsg]
          simp only [totalRans, hout_e, hnet_e, hrpc_j, hrpc_j1, hws.2, List.countP_append, hmsg, hem0,
            isOrphStep, nonOrphId, hsc_n, hev, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          cases ((r.state j).state ()).running.any (fun a => a.id == id && a.lease == lease) <;> simp <;> omega
        | store rep =>
          have hnet_same : ((r.state j).net.erase e).countP isRanEnv = (r.state j).net.countP isRanEnv :=
            countP_erase_eq_of_false isRanEnv (by cases e; simp only at hmsg; subst hmsg; rfl) _
          have hfn_no_run (s0 : Worker.State) : (Effect.emits (Worker.finished (Q := Q) cfg s0 rep).2).countP isRunOut = 0 := by
            unfold Worker.finished; split
            · split
              · rfl
              · exact hfr_no_run _
            · exact hfr_no_run _
          have hen_no_run (s0 : Worker.State) : (Effect.emits (Worker.enlisted (Q := Q) cfg s0 rep).2).countP isRunOut = 0 := by
            unfold Worker.enlisted; split
            · exact hcn_no_run _
            · rfl
          have hem_eq : (Effect.emits (Worker.step cfg ((r.state j).state ()) e.msg).2).countP isRunOut =
              if (startClaim j).isSome then 1 else 0 := by
            rw [hmsg]; simp only [Worker.step, Worker.stored, emits_append, List.countP_append,
              hen_no_run, hfn_no_run, Nat.add_zero, startClaim, hev, hmsg]
            unfold Worker.claimed
            cases hfind : ((r.state j).state ()).claims.find? (·.1 == rep.id) with
            | none => simp [Effect.emits]
            | some cl =>
              simp only [emits_append, List.countP_append, hcn_no_run, Nat.add_zero]
              unfold Worker.started
              cases rep.result with
              | failed _ | unknown => simp [Effect.emits]
              | committed av =>
                cases av with
                | inl _ => simp [Effect.emits]
                | inr ans =>
                  cases ans with
                  | due _ | finished => simp [Effect.emits]
                  | claimed oj =>
                    cases oj with
                    | none => simp [Effect.emits]
                    | some jb => simp [Effect.emits, Worker.attempt, isRunOut]
          have hno_n : nonOrphId j = none := by simp [nonOrphId, hev, hmsg]
          have hor_f : isOrphStep j = false := by simp [isOrphStep, hev, hmsg]
          simp only [totalRans, hout_e, hnet_e, hrpc_j, hrpc_j1, hws.2, List.countP_append, hem_eq, hnet_same,
            hno_n, hor_f, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          omega
  -- Cumulative counts on `[m_base, m_base + d)`
  let steps (d : Nat) : List Nat := (List.range d).map (· + m_base)
  let nOrph (d : Nat) : Nat := (steps d).countP isOrphStep
  let nNonOrph (d : Nat) : Nat := ((steps d).filterMap nonOrphId).length
  let nOldStart (d : Nat) : Nat :=
    ((steps d).filterMap fun j =>
      match startClaim j with
      | some (cl, _) => if cl ∈ ((r.state m_base).state ()).claims then some cl.1 else none
      | none => none).length
  let nNewStart (d : Nat) : Nat :=
    ((steps d).filterMap fun j =>
      match startClaim j with
      | some (cl, jb) => if cl ∈ ((r.state m_base).state ()).claims then none else some jb.id
      | none => none).length
  have hcons_sum : ∀ d, totalRans (m_base + d) + nOrph d + nNonOrph d =
      totalRans m_base + nOldStart d + nNewStart d := by
    intro d
    induction d with
    | zero => simp [nOrph, nNonOrph, nOldStart, nNewStart, steps]
    | succ d ih =>
      have hstep := hstep_cons (m_base + d) (by omega)
      have hsteps_succ : steps (d + 1) = steps d ++ [m_base + d] := by
        simp [steps, List.range_succ, List.map_append, Nat.add_comm]
      have ho_s : nOrph (d + 1) = nOrph d + (if isOrphStep (m_base + d) then 1 else 0) := by
        simp [nOrph, hsteps_succ, List.countP_append]
      have hno_s : nNonOrph (d + 1) = nNonOrph d + (if (nonOrphId (m_base + d)).isSome then 1 else 0) := by
        simp only [nNonOrph, hsteps_succ, List.filterMap_append, List.length_append, List.filterMap_cons, List.filterMap_nil]
        cases nonOrphId (m_base + d) <;> simp
      have hst_s : nOldStart (d + 1) + nNewStart (d + 1) =
          nOldStart d + nNewStart d + (if (startClaim (m_base + d)).isSome then 1 else 0) := by
        simp only [nOldStart, nNewStart, hsteps_succ, List.filterMap_append, List.length_append,
          List.filterMap_cons, List.filterMap_nil]
        cases startClaim (m_base + d) with
        | none => simp
        | some p =>
          cases p with
          | mk cl jb =>
            by_cases hmem : cl ∈ ((r.state m_base).state ()).claims <;> simp [hmem] <;> omega
      rw [show m_base + (d + 1) = (m_base + d) + 1 by omega]
      omega
  -- Helper: any start step `j ≥ m_base` gives its matched claim's emit `(m_c, e_c, c_c)` and committed reply `m_ans`.
  have hstart_info : ∀ j cl jb, m_base ≤ j → startClaim j = some (cl, jb) →
      cl ∈ ((r.state j).state ()).claims ∧ cl.2 = horizon ∧
      (∀ m, j < m → ∀ cl' ∈ ((r.state m).state ()).claims, cl'.1 ≠ cl.1) ∧
      ∃ m_c e_c c_c m_ans, qr.m_ready ≤ m_c ∧ m_c < m_ans ∧ m_ans < j ∧
        r.event m_c = some (.deliver e_c) ∧
        Effect.emit (Worker.Out.store c_c) ∈ (Worker.step cfg ((r.state m_c).state ()) e_c.msg).2 ∧
        c_c.id = cl.1 ∧
        r.event m_ans = some (.input (.store ⟨c_c.id, .committed (.inr (.claimed (some jb)))⟩)) := by
    intro j cl jb hj hsc
    dsimp only [startClaim] at hsc
    cases hev : r.event j with
    | none => simp only [hev] at hsc; cases hsc
    | some ev =>
      simp only [hev] at hsc
      cases ev with
      | deliver e =>
        cases hmsg : e.msg with
        | store rep =>
          simp only [hmsg] at hsc
          cases hfind : ((r.state j).state ()).claims.find? (·.1 == rep.id) with
          | none => simp only [hfind] at hsc; cases hsc
          | some cl0 =>
            simp only [hfind] at hsc
            cases hres : rep.result with
            | failed _ | unknown => simp only [hres] at hsc; cases hsc
            | committed av =>
              simp only [hres] at hsc
              cases av with
              | inl _ => cases hsc
              | inr ans =>
                cases ans with
                | due _ | finished => cases hsc
                | claimed oj =>
                  cases oj with
                  | none => cases hsc
                  | some jb0 =>
                    simp only [Option.some.injEq, Prod.mk.injEq] at hsc
                    obtain ⟨hcl0_eq, hjb0_eq⟩ := hsc
                    subst hcl0_eq; subst hjb0_eq
                    have hmem_cl := List.mem_of_find?_eq_some hfind
                    have hid_cl : cl0.1 = rep.id :=
                      beq_iff_eq.mp (List.find?_some (p := fun x : Nat × Int64 => x.1 == rep.id) hfind)
                    obtain ⟨hcl_t, m_c, e_c, c_c, hmc_r, hmc_lt, hev_c, hc_c, hright_c, hcid_c⟩ :=
                      qr.hclaims j (by omega) cl0 hmem_cl
                    obtain ⟨m_out, m_ans, a_c, hm_out, hm_ans, -, hev_ans, -, -, huniq_in, hnet_only⟩ :=
                      post_n0_reply_only_committed hfair hstore hsteady hsalt_pos hsalt_pre hcommits
                        (by omega) hev_c (qr.hsalt (m_c + 1) (by omega)) hc_c hright_c
                    have hmem_e := (worker_deliver_state hev).1
                    have ha_eq : a_c = .inr (.claimed (some jb0)) := by
                      have := hnet_only j e rep hmem_e hmsg (hid_cl.symm.trans hcid_c.symm)
                      rw [hres] at this; injection this with ha; exact ha.symm
                    subst ha_eq
                    have hsrc_e : e.src = none := net_src_none j e hmem_e
                    have he_eq : e = ⟨none, (), .store ⟨c_c.id, .committed (.inr (.claimed (some jb0)))⟩⟩ := by
                      cases e with | mk src dst msg =>
                        cases dst; dsimp only at hsrc_e hmsg; subst hsrc_e; subst hmsg
                        cases rep; dsimp only at hid_cl hres; subst hres
                        rw [hcid_c, hid_cl]
                    have hev_del_eq : r.event j = some (.deliver ⟨none, (), .store ⟨c_c.id, .committed (.inr (.claimed (some jb0)))⟩⟩) := by
                      rw [← he_eq]; exact hev
                    have hcleared := call_cleared_of_emit hstore hsteady hclock hsalt_pos hsalt_post hsalt_pre
                      (by omega) hev_c (qr.hsalt (m_c + 1) (by omega)) hc_c (by omega) hev_del_eq
                    have hmans_lt_j : m_ans < j := by
                      refine Classical.byContradiction fun hle => ?_
                      have hno_before : ∀ i, i ≤ m_ans → ∀ e' ∈ (r.state i).net, ∀ rep', e'.msg = .store rep' → rep'.id ≠ c_c.id := by
                        intro i
                        induction i with
                        | zero => intro _ e' hm; rw [r.init] at hm; cases hm
                        | succ i ih =>
                          intro hi e' hm rep' hme
                          rcases net_mem_prev hm with hprev | ⟨x, hevx, rfl⟩
                          · exact ih (by omega) e' hprev rep' hme
                          · dsimp only at hme; subst hme
                            intro hid; have := (huniq_in i rep' hevx hid).1; omega
                      exact hno_before j (by omega) e hmem_e rep hmsg (hid_cl.symm.trans hcid_c.symm)
                    exact ⟨hmem_cl, hcl_t,
                      fun m hm cl' hcl' => by rw [← hcid_c]; exact (hcleared m hm).1 cl' hcl',
                      m_c, e_c, c_c, m_ans, hmc_r, by omega, hmans_lt_j, hev_c, hc_c, hcid_c, hev_ans⟩
        | submit _ | tick _ _ | ran _ _ _ => simp only [hmsg] at hsc; cases hsc
      | _ => cases hsc
  -- Bound 1: `nOldStart d ≤ ((r.state m_base).state ()).claims.length`
  have hold_le : ∀ d, nOldStart d ≤ ((r.state m_base).state ()).claims.length := by
    intro d
    let fOld (j : Nat) : Option Nat :=
      match startClaim j with
      | some (cl, _) => if cl ∈ ((r.state m_base).state ()).claims then some cl.1 else none
      | none => none
    have hnd : ((steps d).filterMap fOld).Nodup := by
      have hpw_steps : (steps d).Pairwise (· < ·) := by
        simp only [steps]
        refine List.pairwise_map.mpr ?_
        have hlt_range : ∀ k, (List.range k).Pairwise (· < ·) := by
          intro k; induction k with
          | zero => simp
          | succ k ih =>
            rw [List.range_succ, List.pairwise_append]
            refine ⟨ih, by simp, fun a ha b hb => ?_⟩
            simp only [List.mem_range] at ha; simp only [List.mem_singleton] at hb; omega
        exact (hlt_range d).imp fun h => by omega
      have hpw_ne : ∀ {l : List Nat}, l.Pairwise (· < ·) → (∀ j ∈ l, m_base ≤ j) →
          (l.filterMap fOld).Nodup := by
        intro l hpw hge
        induction l with
        | nil => simp
        | cons j js ih =>
          obtain ⟨hj_lt, hjs_pw⟩ := List.pairwise_cons.mp hpw
          have ih' := ih hjs_pw fun x hx => hge x (List.mem_cons_of_mem _ hx)
          simp only [List.filterMap_cons]
          cases hf : fOld j with
          | none => exact ih'
          | some cid =>
            refine List.nodup_cons.mpr ⟨?_, ih'⟩
            intro hmem
            obtain ⟨j', hj', hfj'⟩ := List.mem_filterMap.mp hmem
            have hjj' := hj_lt j' hj'
            dsimp only [fOld] at hf hfj'
            cases hsc1 : startClaim j with
            | none => simp only [hsc1] at hf; cases hf
            | some p1 =>
              rcases p1 with ⟨cl1, jb1⟩
              simp only [hsc1] at hf; split at hf
              · cases hsc2 : startClaim j' with
                | none => simp only [hsc2] at hfj'; cases hfj'
                | some p2 =>
                  rcases p2 with ⟨cl2, jb2⟩
                  simp only [hsc2] at hfj'; split at hfj'
                  · injection hf with h1; injection hfj' with h2
                    have hinfo1 := hstart_info j cl1 jb1 (hge j List.mem_cons_self) hsc1
                    have hinfo2 := hstart_info j' cl2 jb2 (hge j' (List.mem_cons_of_mem _ hj')) hsc2
                    exact hinfo1.2.2.1 j' hjj' cl2 hinfo2.1 (h2.trans h1.symm)
                  · cases hfj'
              · cases hf
      exact hpw_ne hpw_steps fun j hj => by
        simp only [steps, List.mem_map] at hj; obtain ⟨_, _, rfl⟩ := hj; omega
    have hsub : ∀ cid ∈ (steps d).filterMap fOld, cid ∈ ((r.state m_base).state ()).claims.map (·.1) := by
      intro cid hmem
      obtain ⟨j, _, hfj⟩ := List.mem_filterMap.mp hmem
      dsimp only [fOld] at hfj
      cases hsc : startClaim j with
      | none => simp only [hsc] at hfj; cases hfj
      | some p =>
        rcases p with ⟨cl, jb⟩
        simp only [hsc] at hfj; split at hfj
        · next hin => injection hfj with h1; subst h1; exact List.mem_map.mpr ⟨cl, hin, rfl⟩
        · cases hfj
    have := nodup_length_le_of_subset hnd hsub
    simpa [nOldStart, fOld] using this
  -- Bound 2: `nNewStart d ≤ cfg.jobs.batch_max + nNonOrph d`
  have hnew_le : ∀ d, nNewStart d ≤ cfg.jobs.batch_max + nNonOrph d := by
    intro d
    let fNew (j : Nat) : Option Int64 :=
      match startClaim j with
      | some (cl, jb) => if cl ∈ ((r.state m_base).state ()).claims then none else some jb.id
      | none => none
    have hnd : ((steps d).filterMap fNew).Nodup := by
      have hpw_steps : (steps d).Pairwise (· < ·) := by
        simp only [steps]
        refine List.pairwise_map.mpr ?_
        have hlt_range : ∀ k, (List.range k).Pairwise (· < ·) := by
          intro k; induction k with
          | zero => simp
          | succ k ih =>
            rw [List.range_succ, List.pairwise_append]
            refine ⟨ih, by simp, fun a ha b hb => ?_⟩
            simp only [List.mem_range] at ha; simp only [List.mem_singleton] at hb; omega
        exact (hlt_range d).imp fun h => by omega
      have hpw_ne : ∀ {l : List Nat}, l.Pairwise (· < ·) → (∀ j ∈ l, m_base ≤ j) →
          (l.filterMap fNew).Nodup := by
        intro l hpw hge
        induction l with
        | nil => simp
        | cons j js ih =>
          obtain ⟨hj_lt, hjs_pw⟩ := List.pairwise_cons.mp hpw
          have ih' := ih hjs_pw fun x hx => hge x (List.mem_cons_of_mem _ hx)
          simp only [List.filterMap_cons]
          cases hf : fNew j with
          | none => exact ih'
          | some jid =>
            refine List.nodup_cons.mpr ⟨?_, ih'⟩
            intro hmem
            obtain ⟨j', hj', hfj'⟩ := List.mem_filterMap.mp hmem
            have hjj' := hj_lt j' hj'
            dsimp only [fNew] at hf hfj'
            cases hsc1 : startClaim j with
            | none => simp only [hsc1] at hf; cases hf
            | some p1 =>
              rcases p1 with ⟨cl1, jb1⟩
              simp only [hsc1] at hf; split at hf
              · cases hf
              · next hnot1 =>
                cases hsc2 : startClaim j' with
                | none => simp only [hsc2] at hfj'; cases hfj'
                | some p2 =>
                  rcases p2 with ⟨cl2, jb2⟩
                  simp only [hsc2] at hfj'; split at hfj'
                  · cases hfj'
                  · next hnot2 =>
                    injection hf with h1; injection hfj' with h2
                    obtain ⟨hcl1, -, hclr1, mc1, ec1, cc1, ma1, hmc1_r, hmc1_ma1, -, hevc1, hcc1, hcid1, heva1⟩ :=
                      hstart_info j cl1 jb1 (hge j List.mem_cons_self) hsc1
                    obtain ⟨hcl2, -, -, mc2, ec2, cc2, ma2, hmc2_r, hmc2_ma2, -, hevc2, hcc2, hcid2, heva2⟩ :=
                      hstart_info j' cl2 jb2 (hge j' (List.mem_cons_of_mem _ hj')) hsc2
                    have hmc1_ge := claim_emitted_after_absent hsteady qr (by omega) (hge j List.mem_cons_self)
                      hmc1_r hevc1 hcc1 hcid1 hnot1 hcl1
                    have hmc2_ge := claim_emitted_after_absent hsteady qr (by omega) (hge j' (List.mem_cons_of_mem _ hj'))
                      hmc2_r hevc2 hcc2 hcid2 hnot2 hcl2
                    have hne_cid : cc1.id ≠ cc2.id := by
                      rw [hcid1, hcid2]; exact fun heq => hclr1 j' hjj' cl2 hcl2 heq.symm
                    have hdist := post_base_claims_distinct_ids hready hadds hstore hfits hsteady
                      hsalt_pos hsalt_pre (by omega) hm_hb hhor_out hle_E htop_ne
                      hmc1_ge hevc1 (qr.hsalt (mc1 + 1) (by omega)) hcc1 hmc1_ma1 heva1
                      hmc2_ge hevc2 (qr.hsalt (mc2 + 1) (by omega)) hcc2 hmc2_ma2 heva2 hne_cid
                    exact hdist (h1.trans h2.symm)
      exact hpw_ne hpw_steps fun j hj => by
        simp only [steps, List.mem_map] at hj; obtain ⟨_, _, rfl⟩ := hj; omega
    have hsub : ∀ jid ∈ (steps d).filterMap fNew,
        jid ∈ ((r.state (m_base + d)).state ()).running.map (·.id) ++ (steps d).filterMap nonOrphId := by
      intro jid hmem
      obtain ⟨j, hj_mem, hfj⟩ := List.mem_filterMap.mp hmem
      have hj_bounds : m_base ≤ j ∧ j < m_base + d := by
        simp only [steps, List.mem_map, List.mem_range] at hj_mem
        obtain ⟨x, hx, rfl⟩ := hj_mem; omega
      dsimp only [fNew] at hfj
      cases hsc : startClaim j with
      | none => simp only [hsc] at hfj; cases hfj
      | some p =>
        cases p with
        | mk pcl pjb =>
        simp only [hsc] at hfj; split at hfj
        · cases hfj
        · injection hfj with hjid_eq; subst hjid_eq
          let p : (Nat × Int64) × Job W := (pcl, pjb)
          obtain ⟨hcl, hcl_t, -⟩ := hstart_info j p.1 p.2 hj_bounds.1 hsc
          let a : Worker.Attempt := ⟨p.2.id, p.2.lease, horizon⟩
          have ha_in : a ∈ ((r.state (j + 1)).state ()).running := by
            dsimp only [startClaim] at hsc
            cases hev : r.event j with
            | none => simp only [hev] at hsc; cases hsc
            | some ev =>
              simp only [hev] at hsc
              cases ev with
              | deliver e =>
                obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hev
                rw [hstate]
                cases hmsg : e.msg with
                | store rep =>
                  simp only [hmsg] at hsc; simp only [Worker.step, Worker.stored]
                  have hfl_ru (s0 : Worker.State) : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.running = s0.running := by
                    unfold Worker.flush; split <;> rfl
                  have hfr_ru (s0 : Worker.State) : (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.running = s0.running := by
                    unfold Worker.flushReady; split
                    · exact hfl_ru _
                    · rfl
                  have hfn_ru (s0 : Worker.State) : (Worker.finished (Q := Q) cfg s0 rep).1.running = s0.running := by
                    unfold Worker.finished; split
                    · split
                      · rfl
                      · exact hfr_ru _
                    · exact hfr_ru _
                  have hcn_ru (s0 : Worker.State) : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.running = s0.running := by
                    unfold Worker.claimNext; split
                    · split <;> rfl
                    · rfl
                  have hen_ru (s0 : Worker.State) : (Worker.enlisted (Q := Q) cfg s0 rep).1.running = s0.running := by
                    unfold Worker.enlisted; split
                    · rw [hcn_ru]; split <;> rfl
                    · rfl
                  rw [hfn_ru, hen_ru]
                  unfold Worker.claimed
                  cases hfind : ((r.state j).state ()).claims.find? (·.1 == rep.id) with
                  | none => simp only [hfind] at hsc; cases hsc
                  | some cl0 =>
                    simp only [hfind] at hsc; dsimp only; rw [hcn_ru]
                    cases hres : rep.result with
                    | failed _ | unknown => simp only [hres] at hsc; cases hsc
                    | committed av =>
                      simp only [hres] at hsc
                      cases av with
                      | inl _ => cases hsc
                      | inr ans =>
                        cases ans with
                        | due _ | finished => cases hsc
                        | claimed oj =>
                          cases oj with
                          | none => cases hsc
                          | some jb0 =>
                            simp only [Option.some.injEq] at hsc
                            have hcl0 : cl0 = p.1 := congrArg Prod.fst hsc
                            have hjb0 : jb0 = p.2 := congrArg Prod.snd hsc
                            subst hcl0; subst hjb0
                            dsimp only [p] at hcl_t
                            unfold Worker.started; simp [a, p, hcl_t.symm]
                | submit _ | tick _ _ | ran _ _ _ => simp only [hmsg] at hsc; cases hsc
              | _ => cases hsc
          by_cases ha_end : a ∈ ((r.state (m_base + d)).state ()).running
          · exact List.mem_append_left _ (List.mem_map.mpr ⟨a, ha_end, rfl⟩)
          · apply List.mem_append_right
            obtain ⟨i₀, hi₀_spec, hi₀_min⟩ := exists_min
              (P := fun i => j + 1 ≤ i ∧ a ∉ ((r.state i).state ()).running)
              ⟨m_base + d, by omega, ha_end⟩
            have hi₀_le : i₀ ≤ m_base + d := by
              refine Classical.byContradiction fun hgt => ?_
              exact hi₀_min (m_base + d) (by omega) ⟨by omega, ha_end⟩
            have hi₀_gt : j + 1 < i₀ := by
              refine Classical.byContradiction fun hle => ?_
              have : i₀ = j + 1 := by omega
              subst this; exact hi₀_spec.2 ha_in
            let i := i₀ - 1
            have hi_eq : i + 1 = i₀ := by omega
            have ha_in_i : a ∈ ((r.state i).state ()).running :=
              Classical.byContradiction fun hnot => hi₀_min i (by omega) ⟨by omega, hnot⟩
            have ha_out_i1 : a ∉ ((r.state (i + 1)).state ()).running := by rw [hi_eq]; exact hi₀_spec.2
            rcases steady_state_eq_or_deliver hsteady qr i (by omega) with hsame | ⟨e, hev_i⟩
            · rw [hsame] at ha_out_i1; exact absurd ha_in_i ha_out_i1
            · obtain ⟨hmem_ei, hstate_i, -, -⟩ := worker_deliver_state hev_i
              rw [hstate_i] at ha_out_i1
              have hfl_ru (s0 : Worker.State) : (Worker.flush (Q := Q) (A := A) (W := W) cfg s0).1.running = s0.running := by
                unfold Worker.flush; split <;> rfl
              have hfr_ru (s0 : Worker.State) : (Worker.flushReady (Q := Q) (A := A) (W := W) cfg s0).1.running = s0.running := by
                unfold Worker.flushReady; split
                · exact hfl_ru _
                · rfl
              cases hmsg_i : e.msg with
              | submit _ => rw [hmsg_i] at ha_out_i1; exact absurd ha_in_i ha_out_i1
              | tick t salt =>
                obtain ⟨ht, hs⟩ := qr.hticks_net i (by omega) e hmem_ei t salt hmsg_i
                subst t; subst salt
                rw [hmsg_i] at ha_out_i1; simp only [Worker.step, Worker.tick] at ha_out_i1
                have hli_ru (s0 : Worker.State) : (Worker.list (Q := Q) (A := A) (W := W) cfg s0).1.running = s0.running := by
                  unfold Worker.list; split <;> rfl
                rw [hli_ru, hfl_ru] at ha_out_i1
                have hmem_exp : a ∈ (Worker.expire cfg ((r.state i).state ()) horizon).running :=
                  List.mem_filter.mpr ⟨ha_in_i, horizon_leased_true hfits⟩
                split at ha_out_i1 <;> exact absurd hmem_exp ha_out_i1
              | store rep =>
                rw [hmsg_i] at ha_out_i1; simp only [Worker.step, Worker.stored] at ha_out_i1
                have hfn_ru (s0 : Worker.State) : (Worker.finished (Q := Q) cfg s0 rep).1.running = s0.running := by
                  unfold Worker.finished; split
                  · split
                    · rfl
                    · exact hfr_ru _
                  · exact hfr_ru _
                have hcn_ru (s0 : Worker.State) : (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s0).1.running = s0.running := by
                  unfold Worker.claimNext; split
                  · split <;> rfl
                  · rfl
                have hen_ru (s0 : Worker.State) : (Worker.enlisted (Q := Q) cfg s0 rep).1.running = s0.running := by
                  unfold Worker.enlisted; split
                  · rw [hcn_ru]; split <;> rfl
                  · rfl
                rw [hfn_ru, hen_ru] at ha_out_i1
                have hcl_mem : a ∈ (Worker.claimed (Q := Q) cfg ((r.state i).state ()) rep).1.running := by
                  unfold Worker.claimed; split
                  · rw [hcn_ru]; unfold Worker.started; split
                    · exact List.mem_append_left _ ha_in_i
                    · exact ha_in_i
                  · exact ha_in_i
                exact absurd hcl_mem ha_out_i1
              | ran id lease reply =>
                rw [hmsg_i] at ha_out_i1; simp only [Worker.step, Worker.ran] at ha_out_i1
                have hnot_filt : a ∉ (((r.state i).state ()).running.filter fun x => !(x.id = id ∧ x.lease = lease)) := by
                  split at ha_out_i1 <;> (rw [hfr_ru] at ha_out_i1; exact ha_out_i1)
                have hmatch : a.id = id ∧ a.lease = lease := by
                  refine Classical.byContradiction fun hne => ?_
                  exact hnot_filt (List.mem_filter.mpr ⟨ha_in_i, by simp [hne]⟩)
                have hi_in_steps : i ∈ steps d := by
                  simp only [steps, List.mem_map, List.mem_range]
                  exact ⟨i - m_base, by omega, by omega⟩
                have hno_i : nonOrphId i = some p.2.id := by
                  simp only [nonOrphId, hev_i, hmsg_i]
                  have hany : (((r.state i).state ()).running.any fun x => x.id == id && x.lease == lease) = true :=
                    List.any_eq_true.mpr ⟨a, ha_in_i, by simp [hmatch.1, hmatch.2]⟩
                  rw [hany]; simp [← hmatch.1, a]
                exact List.mem_filterMap.mpr ⟨i, hi_in_steps, hno_i⟩
    have hlen := nodup_length_le_of_subset hnd hsub
    have hwithin := worker_within_run (r := r) (m_base + d)
    simp only [List.length_append, List.length_map] at hlen
    simp only [Worker.Within, Worker.held] at hwithin
    change ((steps d).filterMap fNew).length ≤ cfg.jobs.batch_max + nNonOrph d
    dsimp only [nNonOrph]
    omega
  -- Total bound on `nOrph d` → `nOrph` stabilizes!
  have hmono : ∀ d, nOrph d ≤ nOrph (d + 1) := by
    intro d
    have hsteps_succ : steps (d + 1) = steps d ++ [m_base + d] := by
      simp [steps, List.range_succ, List.map_append, Nat.add_comm]
    simp only [nOrph, hsteps_succ, List.countP_append]; omega
  have hbound : ∀ d, nOrph d ≤ totalRans m_base + ((r.state m_base).state ()).claims.length + cfg.jobs.batch_max := by
    intro d
    have h1 := hcons_sum d
    have h2 := hold_le d
    have h3 := hnew_le d
    omega
  obtain ⟨d₁, hstab⟩ := bounded_mono_stabilizes hmono hbound
  refine ⟨m_base + d₁, by omega, fun j e id lease reply hj hev hmsg => ?_⟩
  let d := j - m_base
  have hj_eq : m_base + d = j := by omega
  have hsteps_succ : steps (d + 1) = steps d ++ [m_base + d] := by
    simp [steps, List.range_succ, List.map_append, Nat.add_comm]
  have hstab1 := hstab d (by omega)
  have hstab2 := hstab (d + 1) (by omega)
  have h0 : isOrphStep j = false := by
    have hdiff : nOrph (d + 1) = nOrph d + (if isOrphStep j then 1 else 0) := by
      simp only [nOrph, hsteps_succ, List.countP_append, List.countP_cons, List.countP_nil, hj_eq]
      split <;> omega
    cases hor : isOrphStep j with
    | false => rfl
    | true => rw [hor] at hdiff; simp at hdiff; omega
  simp only [isOrphStep, hev, hmsg, Bool.not_eq_false'] at h0
  obtain ⟨a, ha_mem, ha_eq⟩ := List.any_eq_true.mp h0
  simp only [Bool.and_eq_true, beq_iff_eq] at ha_eq
  exact ⟨a, ha_mem, ha_eq.1, ha_eq.2⟩

/-- Main 2-level induction on `(E = max earlyStore, W = max dbWeight)` proving `AtLeastOnce`. -/
private theorem main_progress {horizon k : Int64} (hready : StartReady q horizon start)
    (hadds : AddsReady q horizon app) {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)} (hfair : r.Fair)
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {n₀ salt₀ wait_ms n : Nat} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.event m = some (.input (.tick t salt)) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.event m = some (.input (.tick t salt)) → salt ≠ salt₀)
    (hcommits : StoreCommits r n₀ wait_ms) (hanswered : Answered r n₀)
    (hsettled : Settled cfg q app ctxs k store n₀)
    (hn : n₀ ≤ n) (hcomm : Committed q k (store n)) (hdue : DueBy q horizon k (store n)) :
    (∃ m, Attempted r k m) ∨ ∃ m, n ≤ m ∧ ∀ w ∈ (store m).worlds, givenUpIn q cfg.jobs k w.db := by
  by_cases hatt : ∃ m, Attempted r k m
  · exact .inl hatt
  right
  have hnoatt : ∀ m, ¬Attempted r k m := fun m h => hatt ⟨m, h⟩
  obtain ⟨qr⟩ := reach_quiet hfair hstore hfits hsteady hclock hsalt_pos hsalt_post hsalt_pre
    hcommits n
  obtain ⟨m_hor, hm_qh, hhor_out⟩ := clean_early_outbox hfair hsteady qr
  have hqr_n0 := qr.hm_n0
  have hqr_rq := qr.hm_rq
  have hqr_nq := qr.hm_nq
  let S₀ : List Int64 := k :: ((store n₀).worlds.flatMap fun v =>
    (v.expand (Worker.handler cfg q app) ctxs v.fuel).flatMap fun v' =>
      (q.jobs v'.db).map (·.id))
  have hk_S0 : k ∈ S₀ := List.mem_cons_self
  have hahead_S0 : ∀ m, n₀ ≤ m → ∀ w ∈ (store m).worlds,
      ∀ w' ∈ w.expand (Worker.handler cfg q app) ctxs w.fuel,
      ∀ j ∈ ahead q k w'.db, j.id ∈ S₀ := by
    intro m hm w hw w' hw' j hj
    obtain ⟨v, hv, v', hv', i, hi, hid⟩ := hsettled m hm w hw w' hw' j hj
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v, hv,
      List.mem_flatMap.mpr ⟨v', hv', List.mem_map.mpr ⟨i, hi, hid⟩⟩⟩)
  -- Helper: `Db.World.answer` preserves `db`.
  have hans_db : ∀ {w w' : Db.World (Q ⊕ Req) (A ⊕ Ans W)} {rep : Db.Reply (A ⊕ Ans W)},
      w' ∈ w.answer rep → w'.db = w.db := by
    intro w w' rep h
    unfold Db.World.answer at h
    cases hres : rep.result <;> simp only [hres] at h
    · split at h
      · simp only [List.mem_singleton] at h; rw [h]
      · cases h
    · split at h
      · simp only [List.mem_singleton] at h; rw [h]
      · split at h
        · simp only [List.mem_singleton] at h; rw [h]
        · cases h
    · split at h
      · simp only [List.mem_singleton] at h; rw [h]
      · simp only [List.mem_singleton] at h; rw [h]
      · split at h
        · simp only [List.mem_singleton] at h; rw [h]
        · cases h
  -- Helper: `Db.World.send` preserves `db`.
  have hsend_db : ∀ (w : Db.World (Q ⊕ Req) (A ⊕ Ans W)) (c : Db.Call (Q ⊕ Req)),
      (w.send dbcfg c).db = w.db := by
    intro w c; unfold Db.World.send; split <;> rfl
  -- Helper: `earlyStore` stays `≤ E` from `m_base ≥ m_hor` onward.
  have early_mono : ∀ E m_base, m_hor ≤ m_base →
      (∀ w ∈ (store m_base).worlds, givenUpIn q cfg.jobs k w.db = false → earlyStore horizon w ≤ E) →
      ∀ m, m_base ≤ m → ∀ w ∈ (store m).worlds, ∀ w' ∈ w.expand (Worker.handler cfg q app) ctxs w.fuel,
        givenUpIn q cfg.jobs k w'.db = false → earlyStore horizon w' ≤ E := by
    intro E m_base hm_hb hle_E m hm w hw w' hw' hgu'
    exact (horizon_world_inv hready hadds hstore hm_hb hhor_out (fun _ _ => True)
      (fun w hw hgu => ⟨hle_E w hw hgu, fun _ => trivial⟩)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ _ => trivial)
      m hm w hw w' hw' hgu').1
  -- Helper: `Db.World.answer` preserves `w.pending` membership and `w.done` membership as subsets.
  have hans_sub : ∀ {w w' : Db.World (Q ⊕ Req) (A ⊕ Ans W)} {rep : Db.Reply (A ⊕ Ans W)},
      w' ∈ w.answer rep → (∀ c ∈ w'.pending, c ∈ w.pending) ∧ (∀ p ∈ w'.done, p ∈ w.done) := by
    intro w w' rep h
    unfold Db.World.answer at h
    cases hres : rep.result <;> simp only [hres] at h
    · split at h
      · simp only [List.mem_singleton] at h; rw [h]
        exact ⟨fun _ hc => hc, fun _ hp => mem_of_mem_erase_any hp⟩
      · cases h
    · split at h
      · simp only [List.mem_singleton] at h; rw [h]; exact ⟨fun _ hc => hc, fun _ hp => hp⟩
      · split at h
        · simp only [List.mem_singleton] at h; rw [h]
          exact ⟨fun _ hc => mem_of_mem_erase_any hc, fun _ hp => hp⟩
        · cases h
    · split at h
      · simp only [List.mem_singleton] at h; rw [h]
        exact ⟨fun _ hc => mem_of_mem_erase_any hc, fun _ hp => hp⟩
      · simp only [List.mem_singleton] at h; rw [h]
        exact ⟨fun _ hc => hc, fun _ hp => mem_of_mem_erase_any hp⟩
      · split at h
        · simp only [List.mem_singleton] at h; rw [h]; exact ⟨fun _ hc => hc, fun _ hp => hp⟩
        · cases h
  -- Shared `B`-drop step: under `∀ M ≥ m_base, topWorlds E M ≠ []`, reaches `m_next ≥ m_base` where
  -- EVERY `w ∈ topWorlds E m_next` has `dbWeight q horizon S₀ w.db < B`!
  have step_W_drop : ∀ E B m_base, m_hor ≤ m_base →
      (∀ w ∈ (store m_base).worlds, givenUpIn q cfg.jobs k w.db = false → earlyStore horizon w ≤ E) →
      (∀ w ∈ topWorlds q cfg.jobs horizon k E (store m_base).worlds, dbWeight q horizon S₀ w.db ≤ B) →
      (∀ M, m_base ≤ M → topWorlds q cfg.jobs horizon k E (store M).worlds ≠ []) →
      ∃ m_next, m_base ≤ m_next ∧
        ∀ w ∈ topWorlds q cfg.jobs horizon k E (store m_next).worlds,
          dbWeight q horizon S₀ w.db < B := by
    intro E B m_base hm_hb hle_E hle_W hall
    -- Step 1: `dbWeight ≤ B` holds on all active top-worlds from `m_base` onward.
    have hW_stay : ∀ m, m_base ≤ m → ∀ w ∈ (store m).worlds,
        ∀ w' ∈ w.expand (Worker.handler cfg q app) ctxs w.fuel,
        givenUpIn q cfg.jobs k w'.db = false → earlyStore horizon w' = E →
        dbWeight q horizon S₀ w'.db ≤ B := by
      intro m hm w hw w' hw' hgu' hes'
      exact (horizon_world_inv hready hadds hstore hm_hb hhor_out
        (fun _ u => dbWeight q horizon S₀ u.db ≤ B)
        (fun u hu hgu => ⟨hle_E u hu hgu, fun heq =>
          hle_W u (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hu, by simp [hgu]⟩, by simp [heq]⟩)⟩)
        (fun _ u c ctx a db' _ _ hF hU _ hP _ _ hbw _ hhor hrun _ =>
          Nat.le_trans (dbWeight_le_of_le fun id _ => horizon_effect_weight hfits hadds hhor hF hU hP hrun id) hbw)
        (fun _ u c ctx a db' _ hF hU _ hP _ _ hbw _ hhor hrun _ =>
          Nat.le_trans (dbWeight_le_of_le fun id _ => horizon_effect_weight hfits hadds hhor hF hU hP hrun id) hbw)
        (fun _ u rep u' _ _ _ _ hbw hu' _ => by rw [hans_db hu']; exact hbw)
        (fun _ u c _ _ _ _ _ hbw => by rw [hsend_db]; exact hbw)
        (fun _ _ _ _ _ _ _ hbw => hbw)
        m hm w hw w' hw' hgu').2 hes'
    -- Step 2: obtain `NoOrphanRanFrom r m₁` and an earliest `ListingCycle` at `m₁ ≥ m_base`.
    obtain ⟨m₁, hm₁, hnoorph⟩ := no_orphan_ran_eventually hready hadds hfair hstore hfits hsteady
      hclock hsalt_pos hsalt_post hsalt_pre hcommits qr hm_qh hm_hb hhor_out hle_E hall
    obtain ⟨lc, hturn_mod⟩ := reach_earliest_listing hfair hstore hfits hsteady hclock hsalt_pos hsalt_post
      hsalt_pre hcommits hanswered qr hnoorph (by omega) (Nat.le_refl _)
    have hlc_due := lc.hm_due
    have hlc_out := lc.hm_out
    have hlc_ans := lc.hm_ans
    have hlc_del := lc.hm_del
    -- Step 3: at every `m` with `lc.m_out_due ≤ m ≤ lc.m_ans_due`, all `HighClaim`s are gone,
    -- so `KReady` holds in all expanded worlds!
    have hkr_at : ∀ m, lc.m_out_due ≤ m → m ≤ lc.m_ans_due →
        ∀ w ∈ (store m).worlds, ∀ w' ∈ w.expand (Worker.handler cfg q app) ctxs w.fuel,
          KReady q cfg.jobs horizon k w'.db := by
      intro m hm1 hm2
      have hhi := highClaims_gone_at_due (k := k) (m_ans_due := m) hfair hstore hfits hsteady hclock hsalt_pos hsalt_post
        hsalt_pre hcommits qr (by omega) lc.hev_due lc.he_msg lc.hc_due lc.hreq_due
        (by omega) (fun j rep hlt hevj => lc.hno_rep j rep (by omega) hevj) lc.hlisting_due
        lc.hlisted_due lc.hno_wait_claims
      exact kready_when_no_highClaim hready hadds hfair hstore hfits hsteady hclock hsalt_pos
        hsalt_post hsalt_pre hcommits hnoatt hcomm hdue (by omega) hhi
    -- Helper: preserving `jobWeight w.db j_id = 1 ∨ dbWeight w.db < B` across one horizon step.
    have hdisj_step : ∀ {db db' : Db} {j_id : Int64},
        j_id ∈ S₀ → dbWeight q horizon S₀ db ≤ B →
        (∀ id, jobWeight q horizon db' id ≤ jobWeight q horizon db id) →
        (jobWeight q horizon db j_id = 1 ∨ dbWeight q horizon S₀ db < B) →
        (jobWeight q horizon db' j_id = 1 ∨ dbWeight q horizon S₀ db' < B) := by
      intro db db' j_id hj_S0 hbw hle hdisj
      have hdb_le := dbWeight_le_of_le (S₀ := S₀) fun id _ => hle id
      rcases hdisj with hj1 | hlt
      · by_cases hj1' : jobWeight q horizon db' j_id = 1
        · exact .inl hj1'
        · have hj_lt : jobWeight q horizon db' j_id < jobWeight q horizon db j_id := by
            have := hle j_id; omega
          exact .inr (Nat.lt_of_lt_of_le (dbWeight_lt_of_lt (fun id _ => hle id) hj_S0 hj_lt) hbw)
      · exact .inr (Nat.lt_of_le_of_lt hdb_le hlt)
    -- Step 4: track `lc.c_due` from `lc.m_out_due` onward using `horizon_world_inv`.
    let P_due (m : Nat) (w : Db.World (Q ⊕ Req) (A ⊕ Ans W)) : Prop :=
      dbWeight q horizon S₀ w.db ≤ B ∧
      (∀ c ∈ w.pending, c.id = lc.c_due.id → c = lc.c_due) ∧
      (m ≤ lc.m_ans_due → ∀ a, (lc.c_due.id, a) ∈ w.done →
        ∃ j_id rest, a = .inr (.due (j_id :: rest)) ∧ j_id ∈ S₀ ∧
          (jobWeight q horizon w.db j_id = 1 ∨ dbWeight q horizon S₀ w.db < B)) ∧
      (lc.m_ans_due < m →
        ∃ j_id rest, lc.ids = j_id :: rest ∧ j_id ∈ S₀ ∧
          (jobWeight q horizon w.db j_id = 1 ∨ dbWeight q horizon S₀ w.db < B))
    have hdue_inv := horizon_world_inv hready hadds hstore (by omega : m_hor ≤ lc.m_out_due) hhor_out P_due
      (fun w hw hgu => ⟨early_mono E m_base hm_hb hle_E lc.m_out_due (by omega) w hw w (Db.expand_self w _) hgu,
        fun heq => by
          have hg := lc.hgone_out w hw
          refine ⟨hW_stay lc.m_out_due (by omega) w hw w (Db.expand_self w _) hgu heq,
            fun c hc hid => absurd hid (hg.1 c hc),
            fun _ a ha => absurd rfl (hg.2.2.1 (lc.c_due.id, a) ha),
            fun hlt => by omega⟩⟩)
      (fun m w c ctx a db' hm hsrc hF hU hD hP hgu _ ⟨hbw, hpc, hdone, hafter⟩ hc_mem hhor hrun _ => by
        have hjw_le := horizon_effect_weight hfits hadds hhor hF hU hP hrun
        have hbw' := Nat.le_trans (dbWeight_le_of_le fun id _ => hjw_le id) hbw
        refine ⟨hbw', fun c' hc' => hpc c' (List.mem_of_mem_erase hc'), fun hle_m a' ha' => ?_, fun hlt_m => ?_⟩
        · simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at ha'
          rcases ha' with ha' | ⟨hcid, rfl⟩
          · obtain ⟨j_id, rest, rfl, hj_S0, hdisj⟩ := hdone hle_m a' ha'
            exact ⟨j_id, rest, rfl, hj_S0, hdisj_step hj_S0 hbw hjw_le hdisj⟩
          · have hc_eq : c = lc.c_due := hpc c hc_mem hcid.symm
            subst hc_eq
            rw [lc.hreq_due] at hrun
            simp only [Worker.handler, beside, Queue.handler, Query.txn_map] at hrun
            obtain ⟨b, hb, rfl⟩ := Queue.run_map _ _ hrun
            obtain ⟨ids0, hids0, rfl⟩ := Queue.run_map _ _ hb
            -- `listDue` is read-only so `db' = w.db`
            have hdb_eq : db' = w.db := by
              rw [Queue.listDue_txn] at hids0
              obtain ⟨rows, hrows, -⟩ := Queue.run_map _ _ hids0
              exact Op.apply_read _ rfl (Txn.run_single hrows)
            obtain ⟨w₀, hw₀, hw_ex⟩ := hsrc
            have hkr_w := hkr_at m hm hle_m w₀ hw₀ w hw_ex
            rcases hkr_w with htrue | ⟨jk, hjk, hjk_id, hjk_p, hjk_d⟩
            · rw [hgu] at htrue; exact Bool.noConfusion htrue
            obtain ⟨j₀, hj₀, hhead, hp₀, hd₀, hmin₀⟩ :=
              listDue_head lc.hlim_pos hD hids0 ⟨jk, hjk, hjk_p, hjk_d⟩
            cases ids0 with
            | nil => cases hhead
            | cons j_id rest =>
              simp only [List.head?_cons, Option.some.injEq] at hhead
              subst hhead
              have hj_S0 : j₀.id ∈ S₀ := by
                by_cases hjk_eq : j₀.id = k
                · rw [hjk_eq]; exact hk_S0
                · apply hahead_S0 m (by omega) w₀ hw₀ w hw_ex j₀
                  simp only [ahead, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
                  refine ⟨hj₀, hp₀, List.any_eq_true.mpr ⟨jk, hjk, ?_⟩⟩
                  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq]
                  refine ⟨hjk_id, ?_⟩
                  rcases hmin₀ jk hjk hjk_p hjk_d with hlt_d | ⟨heq_d, hle_id⟩
                  · exact .inl hlt_d
                  · refine .inr ⟨heq_d, ?_⟩
                    rw [hjk_id] at hle_id
                    exact Int64.lt_iff_le_and_ne.mpr ⟨hle_id, hjk_eq⟩
              have hhas₀ : hasIdIn q j₀.id w.db = true := List.any_eq_true.mpr ⟨j₀, hj₀, by simp⟩
              have hdue₀ : isDueIn q horizon j₀.id w.db = true :=
                List.any_eq_true.mpr ⟨j₀, hj₀, by simp [hp₀, hd₀]⟩
              refine ⟨j₀.id, rest, rfl, hj_S0, .inl ?_⟩
              rw [hdb_eq]; simp [jobWeight, hhas₀, hdue₀]
        · obtain ⟨j_id, rest, hids_eq, hj_S0, hdisj⟩ := hafter hlt_m
          exact ⟨j_id, rest, hids_eq, hj_S0, hdisj_step hj_S0 hbw hjw_le hdisj⟩)
      (fun m w c ctx a db' _ hF hU _ hP _ _ ⟨hbw, hpc, hdone, hafter⟩ _ hhor hrun _ => by
        have hjw_le := horizon_effect_weight hfits hadds hhor hF hU hP hrun
        have hbw' := Nat.le_trans (dbWeight_le_of_le fun id _ => hjw_le id) hbw
        refine ⟨hbw', hpc, fun hle_m a' ha' => ?_, fun hlt_m => ?_⟩
        · obtain ⟨j_id, rest, rfl, hj_S0, hdisj⟩ := hdone hle_m a' ha'
          exact ⟨j_id, rest, rfl, hj_S0, hdisj_step hj_S0 hbw hjw_le hdisj⟩
        · obtain ⟨j_id, rest, hids_eq, hj_S0, hdisj⟩ := hafter hlt_m
          exact ⟨j_id, rest, hids_eq, hj_S0, hdisj_step hj_S0 hbw hjw_le hdisj⟩)
      (fun m w rep w' _ hev_m _ _ ⟨hbw, hpc, hdone, hafter⟩ hw'_ans _ => by
        obtain ⟨hp_sub, hd_sub⟩ := hans_sub hw'_ans
        have hdb := hans_db hw'_ans
        dsimp only [P_due]; rw [hdb]
        refine ⟨hbw, fun c hc => hpc c (hp_sub c hc),
          fun hle_m a' ha' => hdone (by omega) a' (hd_sub _ ha'),
          fun hlt_m => ?_⟩
        by_cases hmeq : m = lc.m_ans_due
        · subst hmeq
          rw [lc.hev_ans] at hev_m; injection hev_m with h1; injection h1 with h2; injection h2 with h3; subst h3
          unfold Db.World.answer at hw'_ans; simp only at hw'_ans
          split at hw'_ans
          · next hcont =>
            obtain ⟨j_id, rest, h_eq, hj_S0, hdisj⟩ := hdone (Nat.le_refl _) _ (mem_of_contains_done hcont)
            injection h_eq with h_eq'; injection h_eq' with hids_eq
            exact ⟨j_id, rest, hids_eq, hj_S0, hdisj⟩
          · cases hw'_ans
        · exact hafter (by omega))
      (fun m w c hm hev_m _ _ _ ⟨hbw, hpc, hdone, hafter⟩ => by
        have hne_ans : m ≠ lc.m_ans_due := fun h => by subst h; rw [lc.hev_ans] at hev_m; cases hev_m
        have hdone_eq : (w.send dbcfg c).done = w.done := by unfold Db.World.send; split <;> rfl
        have hpc' : ∀ c' ∈ (w.send dbcfg c).pending, c'.id = lc.c_due.id → c' = lc.c_due := by
          unfold Db.World.send; split
          · intro c' hc' hid
            simp only [List.mem_append, List.mem_singleton] at hc'
            rcases hc' with hc' | rfl
            · exact hpc c' hc' hid
            · by_cases hmeq : m = lc.m_out_due
              · subst hmeq
                rw [lc.hev_out] at hev_m; injection hev_m with h1; injection h1 with h2
                injection h2 with h3; exact h3.symm
              · exact absurd hid (lc.huniq_out m c' (by omega) hev_m)
          · exact hpc
        dsimp only [P_due]; rw [hsend_db, hdone_eq]
        exact ⟨hbw, hpc', fun hle_m => hdone (by omega), fun hlt_m => hafter (by omega)⟩)
      (fun m w _ hno_in _ _ _ ⟨hbw, hpc, hdone, hafter⟩ => by
        have hne_ans : m ≠ lc.m_ans_due := fun h => by subst h; exact hno_in _ lc.hev_ans
        exact ⟨hbw, hpc, fun hle_m => hdone (by omega), fun hlt_m => hafter (by omega)⟩)
    -- Extract `j_id` and `rest` from ANY witness `w ∈ topWorlds E (lc.m_ans_due + 1)`!
    have hex_jid : ∃ j_id rest, lc.ids = j_id :: rest ∧ j_id ∈ S₀ := by
      cases htw : topWorlds q cfg.jobs horizon k E (store (lc.m_ans_due + 1)).worlds with
      | nil => exact absurd htw (hall (lc.m_ans_due + 1) (by omega))
      | cons w _ =>
        have hw_mem : w ∈ topWorlds q cfg.jobs horizon k E (store (lc.m_ans_due + 1)).worlds := by
          rw [htw]; exact List.mem_cons_self ..
        simp only [topWorlds, activeWorlds, List.mem_filter, Bool.not_eq_true', decide_eq_true_eq] at hw_mem
        have hp := (hdue_inv (lc.m_ans_due + 1) (by omega) w hw_mem.1.1 w (Db.expand_self w _) hw_mem.1.2).2 hw_mem.2
        obtain ⟨j_id, rest, hids_eq, hj_S0, -⟩ := hp.2.2.2 (by omega)
        exact ⟨j_id, rest, hids_eq, hj_S0⟩
    obtain ⟨j_id, rest, hids_eq, hj_S0⟩ := hex_jid
    have hdisj_all : ∀ m, lc.m_ans_due + 1 ≤ m → ∀ w ∈ (store m).worlds,
        ∀ w' ∈ w.expand (Worker.handler cfg q app) ctxs w.fuel,
        givenUpIn q cfg.jobs k w'.db = false → earlyStore horizon w' = E →
        jobWeight q horizon w'.db j_id = 1 ∨ dbWeight q horizon S₀ w'.db < B := by
      intro m hm w hw w' hw' hgu' hes'
      have hp := (hdue_inv m (by omega) w hw w' hw' hgu').2 hes'
      obtain ⟨j_id', rest', hids_eq', -, hdisj⟩ := hp.2.2.2 (by omega)
      rw [hids_eq] at hids_eq'; injection hids_eq' with hj_eq; subst hj_eq
      exact hdisj
    -- Step 5: at `lc.m_del`, `Worker.enlisted` chooses `j_id :: ...` and emits `c_cl` claiming `j_id` at `horizon`!
    have hclaim_emit : ∃ c_cl : Db.Call (Q ⊕ Req),
        Effect.emit (Worker.Out.store c_cl) ∈ (Worker.step cfg ((r.state lc.m_del).state ()) lc.e_del.msg).2 ∧
        c_cl.request = .inr (.claim j_id horizon) := by
      let sd := (r.state lc.m_del).state ()
      have hsalt_sd : sd.salt = some salt₀ := qr.hsalt lc.m_del (by omega)
      have hnow_sd : sd.now_ms = horizon := qr.hnow lc.m_del (by omega)
      have hchosen : Worker.chosen cfg sd lc.ids = lc.ids.take (Worker.free cfg sd) := by
        refine Worker.chosen_earliest cfg sd lc.ids ?_
        rw [hsalt_sd]; simp only [Option.getD_some]; exact hturn_mod
      have htake_cons : ∃ rest', lc.ids.take (Worker.free cfg sd) = j_id :: rest' := by
        rw [hids_eq]
        cases hf : Worker.free cfg sd with
        | zero => have := lc.hfree_del; dsimp only [sd] at hf; omega
        | succ f' => exact ⟨rest.take f', rfl⟩
      obtain ⟨rest', htake⟩ := htake_cons
      let s_en : Worker.State := { sd with listing := none, listed := j_id :: rest', turn := sd.turn + 1 }
      let c_cl : Db.Call (Q ⊕ Req) := ⟨s_en.callId, .inr (.claim j_id horizon)⟩
      refine ⟨c_cl, ?_, rfl⟩
      rw [lc.hmsg_del]; simp only [Worker.step, Worker.stored, List.mem_append]
      left; right
      have hcl_eq : (Worker.claimed (Q := Q) (A := A) (W := W) cfg sd ⟨lc.c_due.id, .committed (.inr (.due lc.ids))⟩).1 = sd := by
        unfold Worker.claimed; rw [lc.hclaims_del]; rfl
      rw [hcl_eq]
      unfold Worker.enlisted
      rw [lc.hlisting_del]; simp only [Option.map_some, ↓reduceIte]
      rw [hchosen, htake]
      change Effect.emit (Worker.Out.store c_cl) ∈ (Worker.claimNext (Q := Q) (A := A) (W := W) cfg s_en).2
      unfold Worker.claimNext
      have hfree_ne : Worker.free cfg s_en ≠ 0 := by
        have := lc.hfree_del
        dsimp only [Worker.free, Worker.held, s_en, sd] at this ⊢; omega
      simp only [hfree_ne, ↓reduceIte, Worker.call]
      simp [c_cl, s_en, hnow_sd]
    obtain ⟨c_cl, hc_cl, hreq_cl⟩ := hclaim_emit
    have hright_cl : c_cl.request.isRight := by rw [hreq_cl]; rfl
    obtain ⟨m_out_cl, m_ans_cl, a_cl, hm_out_cl, hm_ans_cl, hev_out_cl, hev_ans_cl,
      hgone_out_cl, huniq_out_cl, -, -⟩ :=
      post_n0_reply_only_committed hfair hstore hsteady hsalt_pos hsalt_pre hcommits
        (by omega) lc.hev_del (qr.hsalt (lc.m_del + 1) (by omega)) hc_cl hright_cl
    -- Step 6: track `c_cl` from `m_out_cl` (`> lc.m_ans_due`) to `m_ans_cl + 1` via `horizon_world_inv`!
    let P_cl (m : Nat) (w : Db.World (Q ⊕ Req) (A ⊕ Ans W)) : Prop :=
      dbWeight q horizon S₀ w.db ≤ B ∧
      (∀ c ∈ w.pending, c.id = c_cl.id → c = c_cl) ∧
      (∀ a, (c_cl.id, a) ∈ w.done → dbWeight q horizon S₀ w.db < B) ∧
      (m_ans_cl < m → dbWeight q horizon S₀ w.db < B)
    have hcl_inv := horizon_world_inv hready hadds hstore (by omega : m_hor ≤ m_out_cl) hhor_out P_cl
      (fun w hw hgu => ⟨early_mono E m_base hm_hb hle_E m_out_cl (by omega) w hw w (Db.expand_self w _) hgu,
        fun heq => by
          have hg := hgone_out_cl w hw
          refine ⟨hW_stay m_out_cl (by omega) w hw w (Db.expand_self w _) hgu heq,
            fun c hc hid => absurd hid (hg.1 c hc),
            fun a ha => absurd rfl (hg.2.2.1 (c_cl.id, a) ha),
            fun hlt => by omega⟩⟩)
      (fun m w c ctx a db' hm hsrc hF hU _ hP hgu hes ⟨hbw, hpc, hdone, hafter⟩ hc_mem hhor hrun _ => by
        have hjw_le := horizon_effect_weight hfits hadds hhor hF hU hP hrun
        have hdb_le := dbWeight_le_of_le (S₀ := S₀) fun id _ => hjw_le id
        have hbw' := Nat.le_trans hdb_le hbw
        refine ⟨hbw', fun c' hc' => hpc c' (List.mem_of_mem_erase hc'), fun a' ha' => ?_,
          fun hlt_m => Nat.lt_of_le_of_lt hdb_le (hafter hlt_m)⟩
        simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at ha'
        rcases ha' with ha' | ⟨hcid, rfl⟩
        · exact Nat.lt_of_le_of_lt hdb_le (hdone a' ha')
        · have hc_eq : c = c_cl := hpc c hc_mem hcid.symm
          subst hc_eq
          obtain ⟨w₀, hw₀, hw_ex⟩ := hsrc
          have hdisj := hdisj_all m (by omega) w₀ hw₀ w hw_ex hgu hes
          rw [hreq_cl] at hrun
          simp only [Worker.handler, beside, Queue.handler] at hrun
          obtain ⟨b, hb, -⟩ := Queue.run_map _ _ hrun
          obtain ⟨oj, hoj, -⟩ := Queue.run_map _ _ hb
          cases hdue_j : isDueIn q horizon j_id w.db with
          | true =>
            have hj0 := (jobWeight_claim_horizon hfits hF hU hoj j_id).2 rfl hdue_j
            have hhas_j : hasIdIn q j_id w.db = true := by
              simp only [isDueIn, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hdue_j
              obtain ⟨jx, hjx, ⟨h1, -⟩, -⟩ := hdue_j
              exact List.any_eq_true.mpr ⟨jx, hjx, by simp [h1]⟩
            have hj1 : jobWeight q horizon w.db j_id = 1 := by simp [jobWeight, hhas_j, hdue_j]
            have hlt_j : jobWeight q horizon db' j_id < jobWeight q horizon w.db j_id := by omega
            exact Nat.lt_of_lt_of_le (dbWeight_lt_of_lt (fun id _ => hjw_le id) hj_S0 hlt_j) hbw
          | false =>
            have hne1 : jobWeight q horizon w.db j_id ≠ 1 := by
              unfold jobWeight; simp only [hdue_j, Bool.false_eq_true, ↓reduceIte]; split <;> omega
            rcases hdisj with hj1 | hlt_w
            · exact absurd hj1 hne1
            · exact Nat.lt_of_le_of_lt hdb_le hlt_w)
      (fun m w c ctx a db' _ hF hU _ hP _ _ ⟨hbw, hpc, hdone, hafter⟩ _ hhor hrun _ => by
        have hdb_le := dbWeight_le_of_le (S₀ := S₀) fun id _ =>
          horizon_effect_weight hfits hadds hhor hF hU hP hrun id
        exact ⟨Nat.le_trans hdb_le hbw, hpc, fun a' ha' => Nat.lt_of_le_of_lt hdb_le (hdone a' ha'),
          fun hlt_m => Nat.lt_of_le_of_lt hdb_le (hafter hlt_m)⟩)
      (fun m w rep w' _ hev_m _ _ ⟨hbw, hpc, hdone, hafter⟩ hw'_ans _ => by
        obtain ⟨hp_sub, hd_sub⟩ := hans_sub hw'_ans
        dsimp only [P_cl]; rw [hans_db hw'_ans]
        refine ⟨hbw, fun c hc => hpc c (hp_sub c hc), fun a' ha' => hdone a' (hd_sub _ ha'), fun hlt_m => ?_⟩
        by_cases hmeq : m = m_ans_cl
        · subst hmeq
          rw [hev_ans_cl] at hev_m; injection hev_m with h1; injection h1 with h2; injection h2 with h3; subst h3
          unfold Db.World.answer at hw'_ans; simp only at hw'_ans
          split at hw'_ans
          · next hcont => exact hdone a_cl (mem_of_contains_done hcont)
          · cases hw'_ans
        · exact hafter (by omega))
      (fun m w c hm hev_m _ _ _ ⟨hbw, hpc, hdone, hafter⟩ => by
        have hne_ans : m ≠ m_ans_cl := fun h => by subst h; rw [hev_ans_cl] at hev_m; cases hev_m
        have hdone_eq : (w.send dbcfg c).done = w.done := by unfold Db.World.send; split <;> rfl
        have hpc' : ∀ c' ∈ (w.send dbcfg c).pending, c'.id = c_cl.id → c' = c_cl := by
          unfold Db.World.send; split
          · intro c' hc' hid
            simp only [List.mem_append, List.mem_singleton] at hc'
            rcases hc' with hc' | rfl
            · exact hpc c' hc' hid
            · by_cases hmeq : m = m_out_cl
              · subst hmeq
                rw [hev_out_cl] at hev_m; injection hev_m with h1; injection h1 with h2
                injection h2 with h3; exact h3.symm
              · exact absurd hid (huniq_out_cl m c' (by omega) hev_m)
          · exact hpc
        dsimp only [P_cl]; rw [hsend_db, hdone_eq]
        exact ⟨hbw, hpc', hdone, fun hlt_m => hafter (by omega)⟩)
      (fun m w _ hno_in _ _ _ ⟨hbw, hpc, hdone, hafter⟩ => by
        have hne_ans : m ≠ m_ans_cl := fun h => by subst h; exact hno_in _ hev_ans_cl
        exact ⟨hbw, hpc, hdone, fun hlt_m => hafter (by omega)⟩)
    refine ⟨m_ans_cl + 1, by omega, fun w hw => ?_⟩
    simp only [topWorlds, activeWorlds, List.mem_filter, Bool.not_eq_true', decide_eq_true_eq] at hw
    have hp := (hcl_inv (m_ans_cl + 1) (by omega) w hw.1.1 w (Db.expand_self w _) hw.1.2).2 hw.2
    exact hp.2.2.2 (by omega)
  -- 2-level induction on `(E, W)` using `step_W_drop`!
  have hind : ∀ E W m_base, m_hor ≤ m_base →
      (∀ w ∈ (store m_base).worlds, givenUpIn q cfg.jobs k w.db = false → earlyStore horizon w ≤ E) →
      (∀ w ∈ topWorlds q cfg.jobs horizon k E (store m_base).worlds, dbWeight q horizon S₀ w.db ≤ W) →
      ∃ m, n ≤ m ∧ ∀ w ∈ (store m).worlds, givenUpIn q cfg.jobs k w.db := by
    intro E
    induction E with
    | zero =>
      intro W
      induction W with
      | zero =>
        intro m_base hm_hb hle_E hle_W
        by_cases hall : ∀ M, m_base ≤ M → topWorlds q cfg.jobs horizon k 0 (store M).worlds ≠ []
        · obtain ⟨m_next, hm_next, hlt⟩ := step_W_drop 0 0 m_base hm_hb hle_E hle_W hall
          cases htw : topWorlds q cfg.jobs horizon k 0 (store m_next).worlds with
          | nil => exact absurd htw (hall m_next hm_next)
          | cons w _ =>
            have := hlt w (htw ▸ List.mem_cons_self ..)
            omega
        · have hex : ∃ M, m_base ≤ M ∧ topWorlds q cfg.jobs horizon k 0 (store M).worlds = [] :=
            Classical.byContradiction fun h => hall fun M hM hnil => h ⟨M, hM, hnil⟩
          obtain ⟨M, hM, hnil⟩ := hex
          refine ⟨M, by omega, fun w hw => ?_⟩
          cases hgu : givenUpIn q cfg.jobs k w.db with
          | true => rfl
          | false =>
            have h0 := early_mono 0 m_base hm_hb hle_E M hM w hw w (Db.expand_self w _) hgu
            have hmem : w ∈ topWorlds q cfg.jobs horizon k 0 (store M).worlds :=
              List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hw, by simp [hgu]⟩, by simp [Nat.eq_zero_of_le_zero h0]⟩
            rw [hnil] at hmem; cases hmem
      | succ W ihW =>
        intro m_base hm_hb hle_E hle_W
        by_cases hall : ∀ M, m_base ≤ M → topWorlds q cfg.jobs horizon k 0 (store M).worlds ≠ []
        · obtain ⟨m_next, hm_next, hlt⟩ := step_W_drop 0 (W + 1) m_base hm_hb hle_E hle_W hall
          exact ihW m_next (by omega)
            (fun w hw hgu => early_mono 0 m_base hm_hb hle_E m_next hm_next w hw w (Db.expand_self w _) hgu)
            (fun w hw => Nat.le_of_lt_succ (hlt w hw))
        · have hex : ∃ M, m_base ≤ M ∧ topWorlds q cfg.jobs horizon k 0 (store M).worlds = [] :=
            Classical.byContradiction fun h => hall fun M hM hnil => h ⟨M, hM, hnil⟩
          obtain ⟨M, hM, hnil⟩ := hex
          refine ⟨M, by omega, fun w hw => ?_⟩
          cases hgu : givenUpIn q cfg.jobs k w.db with
          | true => rfl
          | false =>
            have h0 := early_mono 0 m_base hm_hb hle_E M hM w hw w (Db.expand_self w _) hgu
            have hmem : w ∈ topWorlds q cfg.jobs horizon k 0 (store M).worlds :=
              List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hw, by simp [hgu]⟩, by simp [Nat.eq_zero_of_le_zero h0]⟩
            rw [hnil] at hmem; cases hmem
    | succ E ihE =>
      intro W
      induction W with
      | zero =>
        intro m_base hm_hb hle_E hle_W
        by_cases hall : ∀ M, m_base ≤ M → topWorlds q cfg.jobs horizon k (E + 1) (store M).worlds ≠ []
        · obtain ⟨m_next, hm_next, hlt⟩ := step_W_drop (E + 1) 0 m_base hm_hb hle_E hle_W hall
          cases htw : topWorlds q cfg.jobs horizon k (E + 1) (store m_next).worlds with
          | nil => exact absurd htw (hall m_next hm_next)
          | cons w _ =>
            have := hlt w (htw ▸ List.mem_cons_self ..)
            omega
        · have hex : ∃ M, m_base ≤ M ∧ topWorlds q cfg.jobs horizon k (E + 1) (store M).worlds = [] :=
            Classical.byContradiction fun h => hall fun M hM hnil => h ⟨M, hM, hnil⟩
          obtain ⟨M, hM, hnil⟩ := hex
          refine ihE (listMax (fun w => dbWeight q horizon S₀ w.db) (topWorlds q cfg.jobs horizon k E (store M).worlds))
            M (by omega) ?_ (fun w hw => le_listMax (fun w => dbWeight q horizon S₀ w.db) hw)
          intro w hw hgu
          have hle := early_mono (E + 1) m_base hm_hb hle_E M hM w hw w (Db.expand_self w _) hgu
          have hne : earlyStore horizon w ≠ E + 1 := fun heq => by
            have hmem : w ∈ topWorlds q cfg.jobs horizon k (E + 1) (store M).worlds :=
              List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hw, by simp [hgu]⟩, by simp [heq]⟩
            rw [hnil] at hmem; cases hmem
          omega
      | succ W ihW =>
        intro m_base hm_hb hle_E hle_W
        by_cases hall : ∀ M, m_base ≤ M → topWorlds q cfg.jobs horizon k (E + 1) (store M).worlds ≠ []
        · obtain ⟨m_next, hm_next, hlt⟩ := step_W_drop (E + 1) (W + 1) m_base hm_hb hle_E hle_W hall
          exact ihW m_next (by omega)
            (fun w hw hgu => early_mono (E + 1) m_base hm_hb hle_E m_next hm_next w hw w (Db.expand_self w _) hgu)
            (fun w hw => Nat.le_of_lt_succ (hlt w hw))
        · have hex : ∃ M, m_base ≤ M ∧ topWorlds q cfg.jobs horizon k (E + 1) (store M).worlds = [] :=
            Classical.byContradiction fun h => hall fun M hM hnil => h ⟨M, hM, hnil⟩
          obtain ⟨M, hM, hnil⟩ := hex
          refine ihE (listMax (fun w => dbWeight q horizon S₀ w.db) (topWorlds q cfg.jobs horizon k E (store M).worlds))
            M (by omega) ?_ (fun w hw => le_listMax (fun w => dbWeight q horizon S₀ w.db) hw)
          intro w hw hgu
          have hle := early_mono (E + 1) m_base hm_hb hle_E M hM w hw w (Db.expand_self w _) hgu
          have hne : earlyStore horizon w ≠ E + 1 := fun heq => by
            have hmem : w ∈ topWorlds q cfg.jobs horizon k (E + 1) (store M).worlds :=
              List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hw, by simp [hgu]⟩, by simp [heq]⟩
            rw [hnil] at hmem; cases hmem
          omega
  let E₀ := listMax (earlyStore horizon) (store m_hor).worlds
  let W₀ := listMax (fun w => dbWeight q horizon S₀ w.db) (topWorlds q cfg.jobs horizon k E₀ (store m_hor).worlds)
  exact hind E₀ W₀ m_hor (Nat.le_refl _) (fun w hw _ => le_listMax (earlyStore horizon) hw)
    (fun w hw => le_listMax (fun w => dbWeight q horizon S₀ w.db) hw)

end MainProof

/-- **The contract of jobs.** In a fair run of the worker beside its world, with the store of the
application's transactions beside the worker's, whose store is `store` at each position, steady
from `n₀` on, with its clock, its store and its adapter as assumed, from a well-formed start
(`StartReady`) beside an application that adds only pending jobs whose periods fit `horizon`
(`AddsReady`): a job `k` in every database the store may hold at a position after `n₀`, due by
`horizon` there, is attempted at some position, or is given up in every database the store may
hold at a later position. -/
def AtLeastOnce {Q A W R D S E : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R]
    (cfg : Worker.Config R) (q : Queue W) (app : Handler Q A)
    (clients : Outside (Worker.sig Q A W R) D) (dbcfg : Db.Config) (start : Db)
    (svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E) (event : Q → Option E)
    (ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx app.ids)) (env : EnvModel (Worker.sig Q A W R)) : Prop :=
  ∀ (r : Run cfg env) (store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)), r.Fair →
    (∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n)) →
    ∀ (n₀ : Nat) (horizon : Int64) (k : Int64),
      StartReady q horizon start → AddsReady q horizon app →
      Fits cfg horizon → Steady r n₀ → Clock r n₀ horizon →
      StoreCommits r n₀ (min cfg.claim_ms cfg.jobs.lease_ms) → Answered r n₀ →
      Settled cfg q app ctxs k store n₀ →
      ∀ n, n₀ ≤ n → Committed q k (store n) → DueBy q horizon k (store n) →
        (∃ m, Attempted r k m) ∨ ∃ m, n ≤ m ∧ ∀ w ∈ (store m).worlds, givenUpIn q cfg.jobs k w.db

/-- **The worker satisfies the contract of jobs (`AtLeastOnce`).** -/
theorem worker_atLeastOnce {Q A W R D S E : Type}
    [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R]
    (cfg : Worker.Config R) (q : Queue W) (app : Handler Q A)
    (clients : Outside (Worker.sig Q A W R) D) (dbcfg : Db.Config) (start : Db)
    (svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E) (event : Q → Option E)
    (ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx app.ids)) (env : EnvModel (Worker.sig Q A W R)) :
    AtLeastOnce cfg q app clients dbcfg start svc event ctxs env := by
  intro r store hfair hstore n₀ horizon k hready hadds hfits hsteady hclock hcommits hanswered
    hsettled n hn hcomm hdue
  obtain ⟨salt₀, hsalt_pos, hsalt_post, hsalt_pre⟩ := hclock.2.2.2
  exact main_progress hready hadds hfair hstore hfits hsteady hclock hsalt_pos hsalt_post hsalt_pre
    hcommits hanswered hsettled hn hcomm hdue

/-! ## Composition with an application's decision -/

/-- **Composition.** An application that keeps "where `X` holds, job `k` is in the table" (`I`)
and whose decision `X` holds in every database the store may hold at a position after `n₀`, beside
the worker: job `k` is attempted, or given up. -/
theorem decided_attempted {Q A W R D S E : Type}
    [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R]
    {cfg : Worker.Config R} {q : Queue W} {app : Handler Q A}
    {clients : Outside (Worker.sig Q A W R) D} {dbcfg : Db.Config} {start : Db}
    {svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E} {event : Q → Option E}
    {ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx app.ids)} {env : EnvModel (Worker.sig Q A W R)}
    {I X : Db → Prop} {k : Int64} {horizon : Int64}
    (hready : StartReady q horizon start)
    (hadds : AddsReady q horizon app)
    (hI : Preserves (Worker.handler cfg q app) I) (hstart : I start)
    (hdecides : ∀ db, I db → X db → ∃ j ∈ q.jobs db, j.id = k)
    {r : Run cfg env} {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)} (hfair : r.Fair)
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {n₀ : Nat} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hcommits : StoreCommits r n₀ (min cfg.claim_ms cfg.jobs.lease_ms))
    (hanswered : Answered r n₀) (hsettled : Settled cfg q app ctxs k store n₀) {n : Nat} (hn : n₀ ≤ n)
    (hX : ∀ w ∈ (store n).worlds, X w.db) (hdue : DueBy q horizon k (store n)) :
    (∃ m, Attempted r k m) ∨ ∃ m, n ≤ m ∧ ∀ w ∈ (store m).worlds, givenUpIn q cfg.jobs k w.db := by
  obtain ⟨d, hseen, hd⟩ := Option.map_eq_some_iff.mp (hstore n)
  have hholds := holds_seen hI hstart hseen
  refine worker_atLeastOnce cfg q app clients dbcfg start svc event ctxs env
    r store hfair hstore n₀ horizon k hready hadds hfits hsteady hclock hcommits hanswered hsettled
    n hn (fun w hw => hdecides w.db ?_ (hX w hw)) hdue
  exact hholds w (hd ▸ hw) w (Db.expand_self w _)

end Lanes.Db.Jobs.Contract
