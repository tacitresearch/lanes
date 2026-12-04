/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Semantics.JobContract.Queue

/-! # The jobs contract: world, RPC, call-id, and committed-call invariants -/

@[expose] public section

namespace Lanes.Db.Jobs.Contract

variable {W : Type}
variable {Q A R : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R]
variable {cfg : Worker.Config R} {env : EnvModel (Worker.sig Q A W R)}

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

theorem store_worlds_ne_nil {r : Run cfg env}
    {store : Nat → Db.State (Q ⊕ Req) (A ⊕ Ans W)}
    (hstore : ∀ n, (seen (Worker.world clients dbcfg (Worker.handler cfg q app) start svc event ctxs) r n).map
      (·.1.2) = some (store n)) (n : Nat) :
    (store n).worlds ≠ [] := by
  obtain ⟨d, hseen, hd⟩ := Option.map_eq_some_iff.mp (hstore n)
  rw [← hd]
  obtain ⟨evs, hevs⟩ := seen_store_after hseen
  exact Db.worlds_ne_nil dbcfg (Worker.storePort (R := R)) hevs

theorem db_invs {horizon : Int64} (hready : StartReady q horizon start)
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

theorem world_step_store {r : Run cfg env} {m : Nat}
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

theorem worker_handle_eq (c : SysState (Worker.system (Q := Q) (A := A) (W := W) cfg))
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
  simp only [SysState.handle, SysState.settle, Worker.system, Worker.machine, hnostop,
    Bool.false_eq_true, ↓reduceIte]
  exact worker_performAll_emits _ heffs

/-- The worker has no timers in any reachable state. -/
theorem worker_timers_nil {r : Run cfg env} (m : Nat) :
    (r.state m).timers () = [] := by
  induction m with
  | zero =>
    rw [r.init]
    simp [SysState.init, SysState.startMachine, SysState.settle, SysState.performAll,
      SysState.blank, Worker.system, Worker.machine]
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
        simp [SysState.init, SysState.startMachine, SysState.settle, SysState.performAll,
          SysState.blank, Worker.system, Worker.machine]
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
        simp [SysState.startMachine, SysState.settle, SysState.performAll,
          Worker.system, Worker.machine, ih]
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
theorem worker_deliver_state {r : Run cfg env} {m : Nat} {e : Envelope (Worker.sig Q A W R)}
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
theorem worker_duplicate_state {r : Run cfg env} {m : Nat} {e : Envelope (Worker.sig Q A W R)}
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
theorem worker_crash_state {r : Run cfg env} {m : Nat}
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
theorem worker_start_state {r : Run cfg env} {m : Nat}
    (hev : r.event m = some (.start ())) :
    ((r.state (m + 1)).state ()) =
      { now_ms := ((r.state m).state ()).now_ms, nextCall := ((r.state m).state ()).nextCall, salt := ((r.state m).state ()).salt } ∧
    (r.state (m + 1)).net = (r.state m).net ∧
    (r.state (m + 1)).outbox = (r.state m).outbox := by
  have hst := System.Run.step_some hev
  obtain ⟨-, -, hc'⟩ := SysState.step_start.mp hst
  rw [hc']
  simp [SysState.startMachine, SysState.settle, SysState.performAll,
    Worker.system, Worker.machine, update]

/-- What `r.state (m + 1)` looks like on `.restart`. -/
theorem worker_restart_state {r : Run cfg env} {m : Nat}
    (hev : r.event m = some .restart) :
    ((r.state (m + 1)).state ()) = {} ∧
    (r.state (m + 1)).net = [] ∧
    (r.state (m + 1)).outbox = [] := by
  have hst := System.Run.step_some hev
  rw [(SysState.step_restart.mp hst).2]
  simp [SysState.init, SysState.startMachine, SysState.settle, SysState.performAll,
    SysState.blank, Worker.system, Worker.machine]

/-! ### No `.ran` for `k` without an attempt -/

/-- No outcome for `k` anywhere in the worker, network, outbox, or store. -/
def NoOutcomeForK (cfg : Worker.Config R) (q : Queue W) (app : Handler Q A)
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
theorem mem_world_effects_full {w w' : Db.World (Q ⊕ Req) (A ⊕ Ans W)}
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
theorem mem_allow_worlds {s s' : Db.State (Q ⊕ Req) (A ⊕ Ans W)} {rep : Db.Reply (A ⊕ Ans W)}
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

theorem world_answer_pending_lost {w w' : Db.World (Q ⊕ Req) (A ⊕ Ans W)}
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
theorem no_ran_of_no_attempt {horizon : Int64} (hready : StartReady q horizon start)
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
      by simp [SysState.init, SysState.startMachine, SysState.settle, SysState.performAll, SysState.blank, Worker.system, Worker.machine],
      by simp [SysState.init, SysState.startMachine, SysState.settle, SysState.performAll, SysState.blank, Worker.system, Worker.machine],
      by simp [SysState.init, SysState.startMachine, SysState.settle, SysState.performAll, SysState.blank, Worker.system, Worker.machine],
      by simp [SysState.init, SysState.startMachine, SysState.settle, SysState.performAll, SysState.blank, Worker.system, Worker.machine], ?_⟩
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
def CallTrack (c : Db.Call (Q ⊕ Req)) (P : (A ⊕ Ans W) → Db.World (Q ⊕ Req) (A ⊕ Ans W) → Prop)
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
theorem gone_expand {cid : Nat} :
    ∀ (fuel : Nat) (w : Db.World (Q ⊕ Req) (A ⊕ Ans W)),
      Gone cid w → ∀ w' ∈ w.expand (Worker.handler cfg q app) ctxs fuel, Gone cid w'
  | 0, w, hg, w', hw' => by simp only [World.expand, List.mem_singleton] at hw'; exact hw' ▸ hg
  | fuel + 1, w, hg, w', hw' => by
    simp only [World.expand, List.mem_cons, List.mem_flatMap] at hw'
    rcases hw' with rfl | ⟨v, hv, hw'⟩
    · exact hg
    · exact gone_expand fuel v (gone_effects hg hv) w' hw'

theorem gone_answer {cid : Nat} {w w' : Db.World (Q ⊕ Req) (A ⊕ Ans W)}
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
theorem gone_send {cid : Nat} {w : Db.World (Q ⊕ Req) (A ⊕ Ans W)}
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

theorem countP_eq_one_erase {α : Type} [DecidableEq α] {p : α → Bool} {l : List α} {x : α}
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

theorem filter_erase_singleton {α : Type} [DecidableEq α] {p : α → Bool} {l : List α} {x : α}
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
theorem callTrack_expand {c : Db.Call (Q ⊕ Req)}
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

theorem callTrack_answer_other {c : Db.Call (Q ⊕ Req)}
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
theorem callTrack_send_other {c c' : Db.Call (Q ⊕ Req)}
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
theorem committed_call_post {r : Run cfg env}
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

end Lanes.Db.Jobs.Contract
