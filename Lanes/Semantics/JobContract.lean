/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.JobsSound
public import Lanes.Db.Worker
public import Lanes.Db.WorkerSound
public import Lanes.Semantics.Liveness

/-!
# The contract of jobs: a job committed is attempted at least once

A transaction performs no effect. It writes the effect as a job of a jobs table in its commit,
and the worker (`Lanes/Db/Worker.lean`) attempts it afterwards. The contract (`AtLeastOnce`):

- **At least once.** A job in every database the store may hold, pending or not, is attempted
  (an output `run` of one of its runs is handed to the adapter, `Attempted`), or a claim fails
  it with its attempts spent (`givenUpIn`). A job that is no longer pending was ended by the
  worker's transactions, since the application only adds pending jobs: an application's
  committed transaction that added the job is all it takes.
- **Recognisable by its id.** Every attempt of job `k` carries a run of `k` (`Job.run`), so its
  idempotency key names `k` (`Run.key`). A receiver that honours keys takes one effect of each
  run however often it is attempted (`Worker.once_each`).

It holds of a fair run (`System.Run.Fair`) of the worker beside its world (`Worker.world`: any
clients, the store's model with the application's transactions, the service's model), with
these assumptions:

- **Steady** from some position `n₀` on: the worker does not crash, the process does not
  restart, and no message is dropped. Before `n₀` any fault may happen.
- **Clock**: from `n₀` on, ticks keep coming, never earlier than the one before, and pass
  every time up to `horizon`, below which every time the worker computes fits an `Int64`
  (`Fits`).
- **Store**: from `n₀` on, the store answers each call of the worker, committed, before a tick
  reaches the call's time plus `claim_ms` or `lease_ms`, whichever is shorter
  (`StoreCommits`). The store's model alone may fail every call for ever.
- **Application**: its transactions only add jobs, each pending (`Queue.Adds`), and from `n₀`
  on none comes to be pending ahead of the job (`Settled`).
- **Retries are bounded** by `attempts_max`. An attempt counts at its claim, so a crash between
  a claim and its attempt, or a claim's answer lost or late, spends one. Faults before `n₀` may
  spend them all, and the job is given up.

The measure of the liveness part is lexicographic: the jobs pending ahead of the job in the
order a listing reads them (`ahead`), which no step after `n₀` adds to once the clock has passed
the job's due time; then the worker's places taken (`Worker.held`), which a tick past their
leases frees; then how far the claim of the job has got (listed, claimed, answered).

Not promised:

- **Exactly once.** An attempt whose answer is lost is made again under the same key. Only a
  receiver that honours keys makes the effects one.
- **Order.** Jobs are attempted in no order: claims race, and a retry backs off.
- **When.** Fairness says "eventually" and gives no bound.
- **The effect.** The service may refuse it. What it answered is the job's verdict.

An application joins the contract with what it decides (`decided_attempted`). It proves that
every transaction keeps "where its decision `X` holds, job `k` is in the table", with
`Preserves`. That holds of every database the store may hold along a run (`holds_seen`). So
`X` in every database the store may hold is the contract's premise for `k`. The premise asks
that the job be in the table, whatever its status, which is what a committed transaction can
say.

That the contract holds is not proved.
-/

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

/-- At position `m` an attempt at a run of job `k` is handed to the adapter. -/
def Attempted (r : Run cfg env) (k : Int64) (m : Nat) : Prop :=
  ∃ run lease deadline_ms w, r.event m = some (.output (.run run lease deadline_ms w)) ∧ run.job = k

/-- From position `n₀` on the worker does not crash, the process does not restart, and no
message is dropped. -/
def Steady (r : Run cfg env) (n₀ : Nat) : Prop :=
  ∀ m, n₀ ≤ m → r.event m ≠ some (.crash ()) ∧ r.event m ≠ some .restart ∧ ∀ e, r.event m ≠ some (.drop e)

/-- From position `n₀` on, ticks never go back and never pass `horizon`, and a tick at or after
every time up to `horizon` comes. -/
def Clock (r : Run cfg env) (n₀ : Nat) (horizon : Int64) : Prop :=
  (∀ m t salt, n₀ ≤ m → r.event m = some (.input (.tick t salt)) → t ≤ horizon) ∧
  (∀ m m' t t' salt salt', n₀ ≤ m → m < m' → r.event m = some (.input (.tick t salt)) →
    r.event m' = some (.input (.tick t' salt')) → t ≤ t') ∧
  ∀ n t, n₀ ≤ n → t ≤ horizon → ∃ m t' salt, n ≤ m ∧ t ≤ t' ∧ r.event m = some (.input (.tick t' salt))

/-- Every time the worker computes up to `horizon` fits an `Int64`. -/
def Fits (cfg : Worker.Config R) (horizon : Int64) : Prop :=
  0 ≤ horizon.toInt ∧ horizon.toInt + cfg.jobs.lease_ms + cfg.claim_ms + cfg.jobs.backoff_max_ms < 2 ^ 63

/-- From position `n₀` on, each call of the worker that the worker's step puts out is answered,
committed, under its id, before a tick reaches the worker's time at the step plus `wait_ms`. -/
def StoreCommits (r : Run cfg env) (n₀ : Nat) (wait_ms : Nat) : Prop :=
  ∀ n c, n₀ ≤ n → c.request.isRight → .store c ∈ (r.state (n + 1)).outbox → .store c ∉ (r.state n).outbox →
    ∃ m a, n < m ∧ r.event m = some (.input (.store ⟨c.id, .committed a⟩)) ∧
      ∀ i t salt, n < i → i < m → r.event i = some (.input (.tick t salt)) →
        t < ((r.state (n + 1)).state ()).now_ms + Int64.ofNat wait_ms

/-- From position `n₀` on, no job comes to be pending ahead of job `k` in a database the store
may hold unless some database it held at the position before had it. -/
def Settled (q : Queue W) (k : Int64) (store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)) (n₀ : Nat) :
    Prop :=
  ∀ m, n₀ ≤ m → ∀ w ∈ (store (m + 1)).worlds, ∀ j ∈ ahead q k w.db,
    ∃ v ∈ (store m).worlds, ∃ i ∈ q.jobs v.db, i.id = j.id

/-- Job `k` is in the table of every database the store may hold. -/
def Committed (q : Queue W) (k : Int64) (s : Db.State (Q ⊕ Req) (A ⊕ Ans W)) : Prop :=
  ∀ w ∈ s.worlds, ∃ j ∈ q.jobs w.db, j.id = k

/-- Job `k` is due early enough, in every database the store may hold, that a lease and a wait
fit before `horizon`. -/
def DueBy (q : Queue W) (cfg : Worker.Config R) (horizon : Int64) (k : Int64)
    (s : Db.State (Q ⊕ Req) (A ⊕ Ans W)) : Prop :=
  ∀ w ∈ s.worlds, ∀ j ∈ q.jobs w.db, j.id = k →
    j.due_ms.toInt + cfg.jobs.lease_ms + cfg.claim_ms ≤ horizon.toInt

/-- **The contract of jobs.** In a fair run of the worker beside `o`, whose store is `store`
at each position, steady from `n₀` on, with its clock and its store as assumed, beside an
application that adds only pending jobs: a job `k` in every database the store may hold at a
position after `n₀`, due early enough there, is attempted at some position, or is given up in
every database the store may hold at a later position. -/
def AtLeastOnce {D S : Type} (cfg : Worker.Config R) (q : Queue W) (app : Handler Q A)
    (o : Outside (Worker.sig Q A W R) ((D × Db.State (Q ⊕ Req) (A ⊕ Ans W)) × Rpc.State S))
    (env : EnvModel (Worker.sig Q A W R)) : Prop :=
  (∀ c x, (app.txnAt c x).All (q.Adds fun j => j.status = .pending)) →
  ∀ (r : Run cfg env) (store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)), r.Fair →
    (∀ n, (seen o r n).map (·.1.2) = some (store n)) →
    ∀ (n₀ : Nat) (horizon : Int64) (k : Int64), Fits cfg horizon →
      Steady r n₀ → Clock r n₀ horizon → StoreCommits r n₀ (min cfg.claim_ms cfg.jobs.lease_ms) →
      Settled q k store n₀ →
      ∀ n, n₀ ≤ n → Committed q k (store n) → DueBy q cfg horizon k (store n) →
        (∃ m, Attempted r k m) ∨ ∃ m, n ≤ m ∧ ∀ w ∈ (store m).worlds, givenUpIn q cfg.jobs k w.db

/-! ## Composition with an application's decision -/

variable {D S E : Type} {clients : Outside (Worker.sig Q A W R) D} {dbcfg : Db.Config} {q : Queue W}
  {app : Handler Q A} {start : Db} {svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E}
  {event : Q → Option E} {ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx app.ids)}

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

/-- **Composition.** An application that keeps "where `X` holds, job `k` is in the table" (`I`)
and whose decision `X` holds in every database the store may hold at a position after `n₀`, beside
a worker that meets the contract of jobs: job `k` is attempted, or given up. -/
theorem decided_attempted {I X : Db → Prop} {k : Int64}
    (hcontract : AtLeastOnce cfg q app (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) env)
    (hadds : ∀ c x, (app.txnAt c x).All (q.Adds fun j => j.status = .pending))
    (hI : Preserves (Worker.handler cfg q app) I) (hstart : I start)
    (hdecides : ∀ db, I db → X db → ∃ j ∈ q.jobs db, j.id = k)
    {r : Run cfg env} {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)} (hfair : r.Fair)
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n))
    {n₀ : Nat} {horizon : Int64} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hcommits : StoreCommits r n₀ (min cfg.claim_ms cfg.jobs.lease_ms))
    (hsettled : Settled q k store n₀) {n : Nat} (hn : n₀ ≤ n)
    (hX : ∀ w ∈ (store n).worlds, X w.db) (hdue : DueBy q cfg horizon k (store n)) :
    (∃ m, Attempted r k m) ∨ ∃ m, n ≤ m ∧ ∀ w ∈ (store m).worlds, givenUpIn q cfg.jobs k w.db := by
  obtain ⟨d, hseen, hd⟩ := Option.map_eq_some_iff.mp (hstore n)
  have hholds := holds_seen hI hstart hseen
  refine hcontract hadds r store hfair hstore n₀ horizon k hfits hsteady hclock hcommits hsettled n hn
    (fun w hw => hdecides w.db ?_ (hX w hw)) hdue
  exact hholds w (hd ▸ hw) w (Db.expand_self w _)

end Lanes.Db.Jobs.Contract
