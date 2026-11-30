/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes.Proofs
import Reminders.App

/-!
# What holds of the reminders

Every transaction of the reminders keeps the table (`Reminders.keeps`): a request may add a
reminder or cancel one, and never changes what a reminder says. So the worker's theorems hold
of them, in every run, under every environment model (lost, repeated and reordered messages,
crashes and restarts of the worker), with lost `COMMIT`s and failed calls:

- a reminder is delivered only once every database the store may hold has it, with its text: a
  request whose transaction did not commit delivers nothing (`Reminders.delivered_committed`);
- at a notification service that honours idempotency keys, no reminder takes effect twice,
  however often it is delivered (`Reminders.delivered_once`).

What a claim, an attempt and a lease are, that a listing lists every reminder due and a claim
takes one, and that the attempts of a reminder are bounded, is the jobs table's
(`Lanes/Db/JobsSound.lean`).
-/

namespace Reminders

open Lanes Lanes.Db Lanes.Db.Jobs

variable (config : Config)

theorem answer_once (notice : String) : queue.KeepsFixed Queue.Once (answer config notice).txn :=
  .of_reads (answer config notice).txn_reads

theorem act_once (id : Int64) : ∀ x, queue.KeepsFixed Queue.Once (act config id x)
  | .list => answer_once config _
  | .remind text due_ms => by
    simp only [act, remind]
    split
    · exact answer_once config _
    · refine .bind (.of_reads (TableOf.scan_reads _ _)) fun js => ?_
      split
      · exact answer_once config _
      · exact .bind (.map _ (Queue.enqueue_fixed _ _ _ _ _ rfl)) fun _ => answer_once config _
  | .cancel id => by
    simp only [act, cancel]
    refine .bind (.of_reads (TableOf.get_reads _ _)) fun r => ?_
    cases r with
    | none => exact answer_once config _
    | some j =>
      refine .bind (Queue.cancel_fixed Queue.once_stable _) fun b => ?_
      cases b <;> exact answer_once config _

/-- No transaction of the reminders makes one that runs again. -/
theorem once (c : Handler.Ctx 1) : ∀ x, queue.KeepsFixed Queue.Once ((handler config).txnAt c x)
  | ⟨_, a⟩ => .map _ (act_once config (c.id 0) a)

theorem answer_keeps (notice : String) : queue.Keeps (answer config notice).txn :=
  Queue.Keeps.of_reads (answer config notice).txn_reads

theorem act_keeps (id : Int64) : ∀ x, queue.Keeps (act config id x)
  | .list => answer_keeps config _
  | .remind text due_ms => by
    simp only [act, remind]
    split
    · exact answer_keeps config _
    · refine Queue.Keeps.bind (Queue.Keeps.of_reads (TableOf.scan_reads _ _)) fun js => ?_
      split
      · exact answer_keeps config _
      · exact Queue.Keeps.bind (Queue.Keeps.map _ (Queue.enqueue_keeps _ _ _ _ _)) fun _ => answer_keeps config _
  | .cancel id => by
    simp only [act, cancel]
    refine Queue.Keeps.bind (Queue.Keeps.of_reads (TableOf.get_reads _ _)) fun r => ?_
    cases r with
    | none => exact answer_keeps config _
    | some j =>
      refine Queue.Keeps.bind (Queue.cancel_keeps _) fun b => ?_
      cases b <;> exact answer_keeps config _

/-- Every transaction of the reminders keeps the table, at every context. -/
theorem keeps (c : Handler.Ctx 1) : ∀ x, queue.Keeps ((handler config).txnAt c x)
  | ⟨_, a⟩ => Queue.Keeps.map _ (act_keeps config (c.id 0) a)

/-- **Only what committed is delivered.** In every run of the worker under every environment
model, beside any clients, the store's model with the reminders' transactions, and any
notification service, every reminder delivered is, with its text, in every database the store
may hold, also once any call still outstanding or lost takes effect. -/
theorem delivered_committed {D S E : Type} (clients : Outside (Worker.sig Asked Answer String Nat) D)
    (dbcfg : Db.Config) (svc : Rpc.Server S (Idempotent.Keyed Jobs.Run String) Nat E) (attempt_ms : Nat)
    (ctxs : Db.Call (Asked ⊕ Req) → List (Handler.Ctx (handler config).ids))
    (env : EnvModel (Worker.sig Asked Answer String Nat)) {events : List (Event (Worker.sig Asked Answer String Nat))}
    {c : SysState (Worker.system (Q := Asked) (A := Answer) (W := String) (config.worker attempt_ms))}
    (hrun : (SysState.init (Worker.system (config.worker attempt_ms)) env).run env events = some c)
    {d : (D × Db.State (Asked ⊕ Req) (Answer ⊕ Ans String)) × Rpc.State S}
    (hd : (Worker.world clients dbcfg (store config) (Db.empty schema) svc (ctxs := ctxs)).after events = some d) :
    ∀ run lease dl text, Event.output (Worker.Out.run run lease dl text) ∈ events →
      Db.Holds (store config) ctxs (Worker.Holding queue run text) d.1.2 :=
  Worker.committed_only (cfg := config.worker attempt_ms) (app := handler config) (keeps config)
    (Queue.functional_empty _) env hrun hd

/-- **At most once.** At a notification service that honours idempotency keys, at most one
delivery of each reminder takes effect, in every run of the worker under every environment
model: a reminder runs once (`once`). -/
theorem delivered_once {D S E : Type} (clients : Outside (Worker.sig Asked Answer String Nat) D)
    (dbcfg : Db.Config) (inner : Rpc.Server S String Nat E) (refusal : Nat → Bool) (attempt_ms : Nat)
    (ctxs : Db.Call (Asked ⊕ Req) → List (Handler.Ctx (handler config).ids))
    (env : EnvModel (Worker.sig Asked Answer String Nat))
    {events : List (Event (Worker.sig Asked Answer String Nat))}
    {c : SysState (Worker.system (Q := Asked) (A := Answer) (W := String) (config.worker attempt_ms))}
    (hrun : (SysState.init (Worker.system (config.worker attempt_ms)) env).run env events = some c)
    {d : (D × Db.State (Asked ⊕ Req) (Answer ⊕ Ans String)) × Rpc.State (Idempotent.State Jobs.Run String Nat S)}
    (hd : (Worker.world clients dbcfg (store config) (Db.empty schema) (Idempotent.server inner refusal)
      (ctxs := ctxs)).after events = some d)
    (id : Int64) : (d.2.server.slots.filter fun slot => slot.key.any (·.job == id)).length ≤ 1 :=
  Worker.once_per_job (cfg := config.worker attempt_ms) (app := handler config) (read := .answer)
    (keeps config) (once config) (Queue.functional_empty _)
    (fun j hj => by simp [Queue.jobs, Queue.rows_empty] at hj) env hrun hd id

/-! ## The migrations -/

/-- The first migration makes the table with no reminder in it. -/
theorem first_keeps : first.Keeps (fun db => db.rows queue.name = [])
    (fun db => Distinct (queue.jobsBeforeRuns db)) := by
  intro db h j hj
  simp only [Queue.jobsBeforeRuns, Migration.rows_apply, first] at hj
  split at hj <;> simp [Db.rows_create, h] at hj

/-- Adding `runs` gives no two reminders one id. -/
theorem runs_keeps : runs.Keeps (fun db => Distinct (queue.jobsBeforeRuns db)) queue.Functional :=
  Queue.addRuns_keeps (fun js => Distinct js) _

end Reminders
