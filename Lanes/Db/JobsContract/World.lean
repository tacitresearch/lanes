/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.JobsContract.Queue

/-! # The jobs contract: world, RPC, call-id, and committed-call invariants over `Process.withOutside` -/

@[expose] public section

namespace Lanes.Db.Jobs.Contract

open Lanes.Model

variable {W Q A R D S E : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R]

section WorldInvs

variable {cfg : Worker.Config R} {q : Queue W} {app : Handler Q A}
  {clients : Outside (Worker.AppIn Q A W R) (Worker.AppOut Q W) D} {dbcfg : Db.Config}
  {start : Db} {svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E} {event : Q → Option E}
  {ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx app.ids)} {fcfg : Process.FaultConfig}

private theorem le_induction {m : Nat} {P : ∀ n, m ≤ n → Prop} (base : P m (Nat.le_refl m))
    (succ : ∀ n hmn, P n hmn → P (n + 1) (Nat.le_succ_of_le hmn)) : ∀ n hmn, P n hmn := by
  intro n hmn
  induction hmn with
  | refl => exact base
  | step hmn ih => exact succ _ hmn ih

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

/-- What every transaction keeps, beside the worker, holds of every database the store may hold
at every position of a run. -/
theorem holds_run {I : Db → Prop} (hI : Preserves (Worker.handler cfg q app) I) (hstart : I start)
    (r : Run cfg q app clients dbcfg start svc event ctxs fcfg) (n : Nat) :
    Db.Holds (Worker.handler cfg q app) ctxs I (storeAt r n) := by
  induction n with
  | zero =>
    have h0 := r.init
    simp only [WorldSpec, Process.withOutside] at h0
    dsimp only [storeAt]; rw [h0]
    intro w hw w' hw'
    simp only [Worker.world, Outside.combine, Db.outside, List.mem_singleton] at hw
    subst hw
    exact World.expand_inv hI _ _ hstart w' hw'
  | succ m ih =>
    dsimp only [storeAt] at ih ⊢
    cases hev : r.label m with
    | none => rw [r.step_none hev]; exact ih
    | some ev =>
      have hsee := (r.step_some hev).2
      cases ev with
      | input x =>
        exact Worker.holds_allow hI hsee ih
      | output out =>
        simp only [Outside.seeEvent, Option.some.injEq] at hsee
        rw [← hsee]
        exact Worker.holds_observe hI out ih
      | deliver _ | crash | restart =>
        simp only [Outside.seeEvent, Option.some.injEq] at hsee
        rw [← hsee]; exact ih

theorem store_worlds_ne_nil (r : Run cfg q app clients dbcfg start svc event ctxs fcfg) (n : Nat) :
    (storeAt r n).worlds ≠ [] := by
  obtain ⟨s₀, ls, h₀, hmtr⟩ := r.reachable n
  simp only [WorldSpec, Process.withOutside] at h₀
  subst h₀
  have ha := Process.withOutside_trace_after hmtr
  have hdb := (Outside.after_both _ _ _ (Outside.after_both _ _ _ ha).1).2
  exact Db.worlds_ne_nil dbcfg (Worker.storePort (R := R)) hdb

theorem db_invs {horizon : Int64} (hready : StartReady q horizon start)
    (hadds : AddsReady q horizon app)
    (r : Run cfg q app clients dbcfg start svc event ctxs fcfg) (n : Nat) :
    ∀ w ∈ (storeAt r n).worlds, ∀ w' ∈ w.expand (Worker.handler cfg q app) ctxs w.fuel,
      q.Functional w'.db ∧ q.KeyUnique w'.db ∧ AllDecodable q w'.db ∧ PeriodsFit q horizon w'.db := by
  have hF := holds_run (I := q.Functional) (fun c x db a db' hI hrun =>
    (Queue.keeps_beside (fun c x => Queue.keeps_of_adds (hadds c x)) cfg.jobs c x db a db' hI hrun).1)
    hready.1 r n
  have hU := holds_run (keyUnique_preserves hadds cfg) hready.2.1 r n
  have hD := holds_run (allDecodable_preserves hadds cfg) hready.2.2.1 r n
  have hP := holds_run (periodsFit_preserves hadds cfg) hready.2.2.2.2 r n
  exact fun w hw w' hw' => ⟨hF w hw w' hw', hU w hw w' hw', hD w hw w' hw', hP w hw w' hw'⟩

theorem world_step_store {r : Run cfg q app clients dbcfg start svc event ctxs fcfg} {m : Nat} :
    match r.label m with
    | none => storeAt r (m + 1) = storeAt r m ∧ rpcAt r (m + 1) = rpcAt r m
    | some (.input (.inl (.store rep))) =>
      (storeAt r m).allow (Worker.handler cfg q app) ctxs (dbReply rep) = some (storeAt r (m + 1)) ∧
        rpcAt r (m + 1) = rpcAt r m
    | some (.input (.inr (.inr rep))) =>
      (storeAt r m).allow (Worker.handler cfg q app) ctxs
        { id := 2 * rep.id + 1, result := rep.result.map .inl } = some (storeAt r (m + 1)) ∧
        rpcAt r (m + 1) = rpcAt r m
    | some (.input (.inl (.ran id lease _))) =>
      storeAt r (m + 1) = storeAt r m ∧ Worker.attemptNumber id lease ∈ (rpcAt r m).pending ∧
        (rpcAt r (m + 1)).pending = (rpcAt r m).pending.erase (Worker.attemptNumber id lease)
    | some (.input (.inl (.tick _ _))) =>
      storeAt r (m + 1) = storeAt r m ∧ rpcAt r (m + 1) = rpcAt r m
    | some (.input (.inr (.inl _))) =>
      storeAt r (m + 1) = storeAt r m ∧ (rpcAt r (m + 1)).pending = (rpcAt r m).pending
    | some (.output (.inl (.store c))) =>
      storeAt r (m + 1) = (storeAt r m).observe dbcfg (dbCall c) ∧ rpcAt r (m + 1) = rpcAt r m
    | some (.output (.inr c)) =>
      storeAt r (m + 1) = (storeAt r m).observe dbcfg { id := 2 * c.id + 1, request := .inl c.request } ∧
        rpcAt r (m + 1) = rpcAt r m
    | some (.output (.inl (.run run lease _ _))) =>
      storeAt r (m + 1) = storeAt r m ∧
        (rpcAt r (m + 1)).pending = Worker.attemptNumber run.job lease :: (rpcAt r m).pending
    | some (.deliver _) | some .crash | some .restart =>
      storeAt r (m + 1) = storeAt r m ∧ rpcAt r (m + 1) = rpcAt r m := by
  dsimp only [storeAt, rpcAt]
  cases hev : r.label m with
  | none => rw [r.step_none hev]; exact ⟨rfl, rfl⟩
  | some ev =>
    have hs := (r.step_some hev).2
    cases ev with
    | input x =>
      cases x with
      | inl wx =>
        cases wx with
        | store rep =>
          simp only [Outside.seeEvent, Worker.world, Outside.combine, Worker.isStored, Worker.isClient,
            Db.outside, Worker.storePort, ↓reduceIte, Bool.false_eq_true, Option.map_eq_some_iff,
            Option.bind_some] at hs
          obtain ⟨_, ⟨s'', hs'', rfl⟩, hst⟩ := hs
          rw [← hst]; exact ⟨hs'', rfl⟩
        | ran id lease reply =>
          simp only [Outside.seeEvent, Worker.world, Outside.combine, Worker.isStored,
            Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff, Rpc.Port.outside,
            Rpc.Port.inEvent, Rpc.Server.toOutside, Worker.runPort] at hs
          obtain ⟨rs', hrs', hst⟩ := hs
          split at hrs'
          · next hmem =>
            cases reply with
            | unknown =>
              simp only [Option.some.injEq] at hrs'; subst hrs'
              rw [← hst]; exact ⟨rfl, hmem, rfl⟩
            | answer a =>
              cases h : svc.answer (r.state m).snd.snd.server (Worker.attemptNumber id lease) a <;>
                simp only [h, Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hrs'
              subst hrs'; rw [← hst]; exact ⟨rfl, hmem, rfl⟩
          · cases hrs'
        | tick t salt =>
          simp only [Outside.seeEvent, Worker.world, Outside.combine, Worker.isStored, Worker.isClient,
            ↓reduceIte, Option.map_eq_some_iff] at hs
          obtain ⟨_, ⟨_, -, rfl⟩, hst⟩ := hs
          rw [← hst]; exact ⟨rfl, rfl⟩
      | inr ax =>
        cases ax with
        | inr rep =>
          simp only [Outside.seeEvent, Worker.world, Outside.combine, Worker.isStored, Worker.isClient,
            Db.outside, Worker.storePort, ↓reduceIte, Bool.false_eq_true, Option.map_eq_some_iff,
            Option.bind_some] at hs
          obtain ⟨_, ⟨s'', hs'', rfl⟩, hst⟩ := hs
          rw [← hst]; exact ⟨hs'', rfl⟩
        | inl qx =>
          simp only [Outside.seeEvent, Worker.world, Outside.combine, Worker.isStored, Worker.isClient] at hs
          cases heq : event qx with
          | none =>
            simp only [heq, Option.isNone_none, ↓reduceIte, Option.map_eq_some_iff] at hs
            obtain ⟨_, ⟨_, -, rfl⟩, hst⟩ := hs
            rw [← hst]; exact ⟨rfl, rfl⟩
          | some e =>
            simp only [heq, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
              Option.map_eq_some_iff, Rpc.Port.outside, Rpc.Port.inEvent, Rpc.Server.toOutside,
              Worker.runPort] at hs
            obtain ⟨rs', hrs', hst⟩ := hs
            cases h : svc.event (r.state m).snd.snd.server e <;>
              simp only [h, Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hrs'
            subst hrs'; rw [← hst]; exact ⟨rfl, rfl⟩
    | output out =>
      cases out with
      | inl wout =>
        cases wout with
        | store c =>
          simp only [Outside.seeEvent, Worker.world, Outside.combine, Db.outside, Worker.storePort,
            Rpc.Port.outside, Rpc.Server.toOutside, Worker.runPort, Option.some.injEq] at hs
          rw [← hs]; exact ⟨rfl, rfl⟩
        | run run lease dl w =>
          simp only [Outside.seeEvent, Worker.world, Outside.combine, Db.outside, Worker.storePort,
            Rpc.Port.outside, Rpc.Server.toOutside, Worker.runPort, Option.some.injEq] at hs
          rw [← hs]; exact ⟨rfl, rfl⟩
      | inr c =>
        simp only [Outside.seeEvent, Worker.world, Outside.combine, Db.outside, Worker.storePort,
          Rpc.Port.outside, Rpc.Server.toOutside, Worker.runPort, Option.some.injEq] at hs
        rw [← hs]; exact ⟨rfl, rfl⟩
    | deliver _ | crash | restart =>
      simp only [Outside.seeEvent, Option.some.injEq] at hs
      rw [← hs]; exact ⟨rfl, rfl⟩

/-- Helper: removing an element from `inbox` in `stepWorld (.deliver x)` yields a sublist of `inbox`. -/
theorem deliver_rest_mem {α : Type} [DecidableEq α] {fcfg : Process.FaultConfig} {l rest : List α} {x : α}
    (h : (if fcfg.mayReorder then if x ∈ l then some (l.erase x) else none
          else match l with | y :: r => if y == x then some r else none | [] => none) = some rest) :
    x ∈ l ∧ ∀ z ∈ rest, z ∈ l := by
  split at h
  · split at h
    · next hmem =>
      simp only [Option.some.injEq] at h; subst h
      refine ⟨hmem, fun z hz => ?_⟩
      clear hmem
      induction l with
      | nil => cases hz
      | cons a l ih =>
        simp only [List.erase_cons] at hz
        split at hz
        · exact List.mem_cons_of_mem _ hz
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih hz)
    · cases h
  · cases hl : l with
    | nil => simp [hl] at h
    | cons hd tl =>
      simp only [hl] at h
      split at h
      · next heq =>
        simp only [beq_iff_eq] at heq; subst heq
        simp only [Option.some.injEq] at h; subst h
        exact ⟨List.mem_cons_self, fun _ hz => List.mem_cons_of_mem _ hz⟩
      · cases h

/-- What `r.state (m + 1)` looks like on `.deliver (.inl msg)` (a worker message). -/
theorem worker_deliver_state {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {m : Nat} {msg : Worker.In W R} (hev : r.label m = some (.deliver (.inl msg))) :
    Sum.inl msg ∈ (r.state m).1.inbox ∧
    ws r (m + 1) = (Worker.step cfg (ws r m) msg).1 ∧
    (∀ z ∈ (r.state (m + 1)).1.inbox, z ∈ (r.state m).1.inbox) ∧
    (r.state (m + 1)).1.outbox = (r.state m).1.outbox ++ (Worker.step cfg (ws r m) msg).2.map .inl := by
  have hst := (r.step_some hev).1
  simp only [Process.stepWorld] at hst
  split at hst
  · cases hst
  · obtain ⟨rest, hrest, hstep⟩ := Option.map_eq_some_iff.mp hst
    obtain ⟨hmem, hsub⟩ := deliver_rest_mem hrest
    simp only [ws]; rw [← hstep]
    exact ⟨hmem, rfl, hsub, rfl⟩

/-- What `r.state (m + 1)` looks like on `.deliver (.inr msg)` (an application message). -/
theorem app_deliver_state {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {m : Nat} {msg : Q ⊕ Db.Reply A} (hev : r.label m = some (.deliver (.inr msg))) :
    Sum.inr msg ∈ (r.state m).1.inbox ∧
    ws r (m + 1) = ws r m ∧
    (∀ z ∈ (r.state (m + 1)).1.inbox, z ∈ (r.state m).1.inbox) ∧
    (∀ out, Sum.inl out ∈ (r.state (m + 1)).1.outbox ↔ Sum.inl out ∈ (r.state m).1.outbox) := by
  have hst := (r.step_some hev).1
  simp only [Process.stepWorld] at hst
  split at hst
  · cases hst
  · obtain ⟨rest, hrest, hstep⟩ := Option.map_eq_some_iff.mp hst
    obtain ⟨hmem, hsub⟩ := deliver_rest_mem hrest
    simp only [ws]; rw [← hstep]
    refine ⟨hmem, rfl, hsub, fun out => ?_⟩
    cases msg <;> simp [Worker.withApp, Process.par, Worker.appProcess]

/-- What `r.state (m + 1)` looks like on `.crash`. -/
theorem worker_crash_state {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {m : Nat} (hev : r.label m = some .crash) :
    ws r (m + 1) = ws r m ∧
    (∀ x ∈ (r.state (m + 1)).1.inbox, x ∈ (r.state m).1.inbox) ∧
    (∀ y ∈ (r.state (m + 1)).1.outbox, y ∈ (r.state m).1.outbox) := by
  have hst := (r.step_some hev).1
  simp only [Process.stepWorld] at hst
  split at hst
  · simp only [Option.some.injEq] at hst
    simp only [ws]; rw [← hst]
    refine ⟨rfl, fun x hx => ?_, fun y hy => ?_⟩
    · cases hli : fcfg.loseInboxOnCrash
      · simp only [hli, Bool.false_eq_true, ↓reduceIte] at hx; exact hx
      · simp [hli] at hx
    · cases hlo : fcfg.loseOutboxOnCrash
      · simp only [hlo, Bool.false_eq_true, ↓reduceIte] at hy; exact hy
      · simp [hlo] at hy
  · cases hst

/-- What `r.state (m + 1)` looks like on `.restart`. -/
theorem worker_restart_state {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {m : Nat} (hev : r.label m = some .restart) :
    ws r (m + 1) = { now_ms := (ws r m).now_ms, nextCall := (ws r m).nextCall, salt := (ws r m).salt } ∧
    (r.state (m + 1)).1.inbox = (r.state m).1.inbox ∧
    (r.state (m + 1)).1.outbox = (r.state m).1.outbox := by
  have hst := (r.step_some hev).1
  simp only [Process.stepWorld] at hst
  split at hst
  · simp only [Option.some.injEq] at hst
    simp only [ws]; rw [← hst]
    simp [Worker.withApp, Process.par, Worker.process, Worker.appProcess]
  · cases hst

/-- What `r.state (m + 1)` looks like on `.input x`. -/
theorem worker_input_state {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {m : Nat} {x : Worker.AppIn Q A W R} (hev : r.label m = some (.input x)) :
    ws r (m + 1) = ws r m ∧
    (r.state (m + 1)).1.inbox = (r.state m).1.inbox ++ [x] ∧
    (r.state (m + 1)).1.outbox = (r.state m).1.outbox := by
  have hst := (r.step_some hev).1
  simp only [Process.stepWorld] at hst
  split at hst
  · simp only [Option.some.injEq] at hst; simp only [ws]; rw [← hst]; exact ⟨rfl, rfl, rfl⟩
  · cases hst

/-- What `r.state (m + 1)` looks like on `.output y`. -/
theorem worker_output_state {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {m : Nat} {y : Worker.AppOut Q W} (hev : r.label m = some (.output y)) :
    ws r (m + 1) = ws r m ∧
    (r.state (m + 1)).1.inbox = (r.state m).1.inbox ∧
    (r.state m).1.outbox = y :: (r.state (m + 1)).1.outbox := by
  have hst := (r.step_some hev).1
  simp only [Process.stepWorld] at hst
  cases ho : (r.state m).1.outbox with
  | nil => simp [ho] at hst
  | cons hd tl =>
    simp only [ho] at hst
    split at hst
    · next heq =>
      simp only [beq_iff_eq] at heq; subst heq
      simp only [Option.some.injEq] at hst; simp only [ws]; rw [← hst]
      exact ⟨rfl, rfl, rfl⟩
    · cases hst

/-! ### No `.ran` for `k` without an attempt -/

/-- No outcome for `k` anywhere in the worker, inbox, outbox, RPC adapter, or store. -/
def NoOutcomeForK (cfg : Worker.Config R) (q : Queue W) (app : Handler Q A)
    (ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx app.ids)) (k : Int64)
    (s : Process.World (Worker.State × Nat) (Worker.AppIn Q A W R) (Worker.AppOut Q W) ×
      ((D × Db.State (Q ⊕ Req) (A ⊕ Ans W)) × Rpc.State S)) : Prop :=
  (∀ call ∈ s.2.2.pending, (Worker.attemptOf call).1 ≠ k) ∧
  (∀ lease reply, Sum.inl (Worker.In.ran k lease reply) ∉ s.1.inbox) ∧
  (∀ o ∈ s.1.state.1.answers, o.id ≠ k) ∧
  (∀ o ∈ s.1.state.1.sent, o.id ≠ k) ∧
  (∀ sc, Sum.inl (Worker.Out.store sc) ∈ s.1.outbox →
    ∀ now os, sc.request = .finish now os → ∀ o ∈ os, o.id ≠ k) ∧
  (∀ w ∈ s.2.1.2.worlds, ∀ w' ∈ w.expand (Worker.handler cfg q app) ctxs w.fuel,
    StatusForK q cfg.jobs k w'.db ∧
    (∀ sc ∈ w'.pending ++ w'.lost, ∀ now os, sc.request = .inr (.finish now os) → ∀ o ∈ os, o.id ≠ k))

omit [DecidableEq W] [DecidableEq R] in
private theorem flush_no_k {s : Worker.State} {k : Int64}
    (ha : ∀ o ∈ s.answers, o.id ≠ k) (hs : ∀ o ∈ s.sent, o.id ≠ k) :
    (∀ o ∈ (Worker.flush (W := W) cfg s).1.answers, o.id ≠ k) ∧
    (∀ o ∈ (Worker.flush (W := W) cfg s).1.sent, o.id ≠ k) ∧
    (∀ sc, Worker.Out.store sc ∈ (Worker.flush (W := W) cfg s).2 →
      ∀ now os, sc.request = .finish now os → ∀ o ∈ os, o.id ≠ k) := by
  unfold Worker.flush
  split
  · exact ⟨ha, hs, by simp⟩
  · refine ⟨fun o ho => ha o (List.mem_of_mem_drop ho),
      fun o ho => ha o (List.mem_of_mem_take ho), fun sc hsc now os hreq o ho => ?_⟩
    simp only [Worker.call, List.mem_singleton, Worker.Out.store.injEq] at hsc
    subst hsc
    simp only [Req.finish.injEq] at hreq
    exact ha o (List.mem_of_mem_take (hreq.2 ▸ ho))

omit [DecidableEq W] [DecidableEq R] in
private theorem flushReady_no_k {s : Worker.State} {k : Int64}
    (ha : ∀ o ∈ s.answers, o.id ≠ k) (hs : ∀ o ∈ s.sent, o.id ≠ k) :
    (∀ o ∈ (Worker.flushReady (W := W) cfg s).1.answers, o.id ≠ k) ∧
    (∀ o ∈ (Worker.flushReady (W := W) cfg s).1.sent, o.id ≠ k) ∧
    (∀ sc, Worker.Out.store sc ∈ (Worker.flushReady (W := W) cfg s).2 →
      ∀ now os, sc.request = .finish now os → ∀ o ∈ os, o.id ≠ k) := by
  unfold Worker.flushReady
  split
  · exact flush_no_k ha hs
  · exact ⟨ha, hs, by simp⟩

omit [DecidableEq W] [DecidableEq R] in
private theorem claimNext_no_k {s : Worker.State} {k : Int64}
    (ha : ∀ o ∈ s.answers, o.id ≠ k) (hs : ∀ o ∈ s.sent, o.id ≠ k) :
    (∀ o ∈ (Worker.claimNext (W := W) cfg s).1.answers, o.id ≠ k) ∧
    (∀ o ∈ (Worker.claimNext (W := W) cfg s).1.sent, o.id ≠ k) ∧
    (∀ sc, Worker.Out.store sc ∈ (Worker.claimNext (W := W) cfg s).2 →
      ∀ now os, sc.request = .finish now os → ∀ o ∈ os, o.id ≠ k) := by
  unfold Worker.claimNext
  split
  · split
    · exact ⟨ha, hs, by simp⟩
    · refine ⟨ha, hs, fun sc hsc now os hreq => ?_⟩
      simp [Worker.call] at hsc; subst hsc; cases hreq
  · exact ⟨ha, hs, by simp⟩

omit [DecidableEq W] [DecidableEq R] in
private theorem list_no_k {s : Worker.State} {k : Int64}
    (ha : ∀ o ∈ s.answers, o.id ≠ k) (hs : ∀ o ∈ s.sent, o.id ≠ k) :
    (∀ o ∈ (Worker.list (W := W) cfg s).1.answers, o.id ≠ k) ∧
    (∀ o ∈ (Worker.list (W := W) cfg s).1.sent, o.id ≠ k) ∧
    (∀ sc, Worker.Out.store sc ∈ (Worker.list (W := W) cfg s).2 →
      ∀ now os, sc.request = .finish now os → ∀ o ∈ os, o.id ≠ k) := by
  unfold Worker.list
  split
  · exact ⟨ha, hs, by simp⟩
  · refine ⟨ha, hs, fun sc hsc now' os hreq => ?_⟩
    dsimp only [Worker.call] at hsc
    simp only [List.mem_singleton, Worker.Out.store.injEq] at hsc
    subst hsc; cases hreq

omit [DecidableEq W] [DecidableEq R] in
private theorem step_no_k {s : Worker.State} {msg : Worker.In W R} {k : Int64}
    (hmsg : ∀ lease reply, msg ≠ .ran k lease reply)
    (ha : ∀ o ∈ s.answers, o.id ≠ k) (hs : ∀ o ∈ s.sent, o.id ≠ k) :
    (∀ o ∈ (Worker.step cfg s msg).1.answers, o.id ≠ k) ∧
    (∀ o ∈ (Worker.step cfg s msg).1.sent, o.id ≠ k) ∧
    (∀ sc, Worker.Out.store sc ∈ (Worker.step cfg s msg).2 →
      ∀ now os, sc.request = .finish now os → ∀ o ∈ os, o.id ≠ k) := by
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
    obtain ⟨ha1, hs1, hf1⟩ := flush_no_k (W := W) (cfg := cfg) h0.1 h0.2
    obtain ⟨ha2, hs2, hl2⟩ := list_no_k (W := W) (cfg := cfg) ha1 hs1
    refine ⟨ha2, hs2, fun sc hsc now' os hreq => ?_⟩
    rcases List.mem_append.mp hsc with h | h
    · exact hf1 sc h now' os hreq
    · exact hl2 sc h now' os hreq
  | store rep =>
    simp only [Worker.step, Worker.stored]
    have hcl : (∀ o ∈ (Worker.claimed cfg s rep).1.answers, o.id ≠ k) ∧
        (∀ o ∈ (Worker.claimed cfg s rep).1.sent, o.id ≠ k) ∧
        (∀ sc, Worker.Out.store sc ∈ (Worker.claimed cfg s rep).2 →
          ∀ now os, sc.request = .finish now os → ∀ o ∈ os, o.id ≠ k) := by
      unfold Worker.claimed
      split
      · next c _ =>
        have hst : (∀ o ∈ (Worker.started cfg { s with claims := s.claims.erase c } c.2 rep.result).1.answers, o.id ≠ k) ∧
            (∀ o ∈ (Worker.started cfg { s with claims := s.claims.erase c } c.2 rep.result).1.sent, o.id ≠ k) ∧
            (∀ sc, Worker.Out.store sc ∈ (Worker.started cfg { s with claims := s.claims.erase c } c.2 rep.result).2 →
              ∀ now os, sc.request = .finish now os → ∀ o ∈ os, o.id ≠ k) := by
          unfold Worker.started
          split
          · exact ⟨ha, hs, by simp [Worker.attempt]⟩
          · exact ⟨ha, hs, by simp⟩
        obtain ⟨ha1, hs1, hc1⟩ := claimNext_no_k (W := W) (cfg := cfg) hst.1 hst.2.1
        refine ⟨ha1, hs1, fun sc hsc now os hreq => ?_⟩
        rcases List.mem_append.mp hsc with h | h
        · exact hst.2.2 sc h now os hreq
        · exact hc1 sc h now os hreq
      · exact ⟨ha, hs, by simp⟩
    have hen : (∀ o ∈ (Worker.enlisted cfg (Worker.claimed cfg s rep).1 rep).1.answers, o.id ≠ k) ∧
        (∀ o ∈ (Worker.enlisted cfg (Worker.claimed cfg s rep).1 rep).1.sent, o.id ≠ k) ∧
        (∀ sc, Worker.Out.store sc ∈ (Worker.enlisted cfg (Worker.claimed cfg s rep).1 rep).2 →
          ∀ now os, sc.request = .finish now os → ∀ o ∈ os, o.id ≠ k) := by
      unfold Worker.enlisted
      split
      · cases rep.result with
        | committed a =>
          cases a with
          | due _ => exact claimNext_no_k hcl.1 hcl.2.1
          | claimed _ | finished _ => exact claimNext_no_k hcl.1 hcl.2.1
        | failed _ | unknown => exact claimNext_no_k hcl.1 hcl.2.1
      · exact ⟨hcl.1, hcl.2.1, by simp⟩
    have hfn : (∀ o ∈ (Worker.finished cfg (Worker.enlisted cfg (Worker.claimed cfg s rep).1 rep).1 rep).1.answers, o.id ≠ k) ∧
        (∀ o ∈ (Worker.finished cfg (Worker.enlisted cfg (Worker.claimed cfg s rep).1 rep).1 rep).1.sent, o.id ≠ k) ∧
        (∀ sc, Worker.Out.store sc ∈ (Worker.finished cfg (Worker.enlisted cfg (Worker.claimed cfg s rep).1 rep).1 rep).2 →
          ∀ now os, sc.request = .finish now os → ∀ o ∈ os, o.id ≠ k) := by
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
    (hadds : AddsReady q horizon app)
    (r : Run cfg q app clients dbcfg start svc event ctxs fcfg)
    {k : Int64} (hno : ∀ m, ¬Attempted r k m) (n : Nat) :
    NoOutcomeForK cfg q app ctxs k (r.state n) := by
  induction n with
  | zero =>
    have h0 := r.init
    simp only [WorldSpec, Process.withOutside] at h0
    rw [h0]
    refine ⟨by simp [Worker.world, Outside.combine, Rpc.Port.outside, Rpc.Server.toOutside],
      by simp [Process.World.init],
      by simp [Process.World.init, Worker.withApp, Process.par, Worker.process],
      by simp [Process.World.init, Worker.withApp, Process.par, Worker.process],
      by simp [Process.World.init], ?_⟩
    intro w hw w' hw'
    simp only [Worker.world, Outside.combine, Db.outside, List.mem_singleton] at hw
    subst hw
    exact world_no_k_expand hadds k _ _ (fun j hj _ => .inl (hready.2.2.2.1 j hj)) (by simp) w' hw'
  | succ m ih =>
    obtain ⟨hrpc, hnet, hans, hsent, hout, hwld⟩ := ih
    have hwstep := world_step_store (r := r) (m := m)
    dsimp only [storeAt, rpcAt] at hwstep
    cases hev : r.label m with
    | none => rw [r.step_none hev]; exact ⟨hrpc, hnet, hans, hsent, hout, hwld⟩
    | some ev =>
      rw [hev] at hwstep
      cases ev with
      | input x =>
        obtain ⟨hws', hin', hout'⟩ := worker_input_state hev
        dsimp only [ws] at hws'
        cases x with
        | inl wx =>
          cases wx with
          | store rep =>
            refine ⟨fun c hc => hrpc c (hwstep.2 ▸ hc), fun lease reply hm => ?_,
              hws' ▸ hans, hws' ▸ hsent, hout' ▸ hout, ?_⟩
            · rw [hin'] at hm
              rcases List.mem_append.mp hm with hm | hm
              · exact hnet lease reply hm
              · simp at hm
            · intro w hw w' hw'
              obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hwstep.1 hw
              have ⟨hSu, hfinu⟩ := hwld v hv u hu
              have hSw : StatusForK q cfg.jobs k w.db := (World.answer_db u (dbReply rep) w hwu).symm ▸ hSu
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
              fun l' r' hm => ?_, hws' ▸ hans, hws' ▸ hsent, hout' ▸ hout, fun w hw => hwld w (hwstep.1 ▸ hw)⟩
            rw [hin'] at hm
            rcases List.mem_append.mp hm with hm | hm
            · exact hnet l' r' hm
            · simp only [List.mem_singleton, Sum.inl.injEq, Worker.In.ran.injEq] at hm
              exact hne hm.1.symm
          | tick t salt =>
            refine ⟨fun c hc => hrpc c (hwstep.2 ▸ hc), fun l' r' hm => ?_,
              hws' ▸ hans, hws' ▸ hsent, hout' ▸ hout, fun w hw => hwld w (hwstep.1 ▸ hw)⟩
            rw [hin'] at hm
            rcases List.mem_append.mp hm with hm | hm
            · exact hnet l' r' hm
            · simp at hm
        | inr ax =>
          cases ax with
          | inr rep =>
            refine ⟨fun c hc => hrpc c (hwstep.2 ▸ hc), fun l' r' hm => ?_,
              hws' ▸ hans, hws' ▸ hsent, hout' ▸ hout, ?_⟩
            · rw [hin'] at hm
              rcases List.mem_append.mp hm with hm | hm
              · exact hnet l' r' hm
              · simp at hm
            · intro w hw w' hw'
              obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hwstep.1 hw
              have ⟨hSu, hfinu⟩ := hwld v hv u hu
              have hSw : StatusForK q cfg.jobs k w.db := (World.answer_db u _ w hwu).symm ▸ hSu
              have hfinw : ∀ sc ∈ w.pending ++ w.lost, ∀ now os, sc.request = .inr (.finish now os) → ∀ o ∈ os, o.id ≠ k :=
                fun sc hsc => hfinu sc (world_answer_pending_lost hwu sc hsc)
              exact world_no_k_expand hadds k _ w hSw hfinw w' hw'
          | inl qx =>
            refine ⟨fun c hc => hrpc c (hwstep.2 ▸ hc), fun l' r' hm => ?_,
              hws' ▸ hans, hws' ▸ hsent, hout' ▸ hout, fun w hw => hwld w (hwstep.1 ▸ hw)⟩
            rw [hin'] at hm
            rcases List.mem_append.mp hm with hm | hm
            · exact hnet l' r' hm
            · simp at hm
      | output out =>
        obtain ⟨hws', hin', hout'⟩ := worker_output_state hev
        dsimp only [ws] at hws'
        have hsub_out : ∀ sc, Sum.inl (Worker.Out.store sc) ∈ (r.state (m + 1)).1.outbox →
            ∀ now os, sc.request = .finish now os → ∀ o ∈ os, o.id ≠ k :=
          fun sc hsc => hout sc (hout' ▸ List.mem_cons_of_mem _ hsc)
        cases out with
        | inl wout =>
          cases wout with
          | store sc =>
            refine ⟨fun c hc => hrpc c (hwstep.2 ▸ hc), hin' ▸ hnet, hws' ▸ hans, hws' ▸ hsent, hsub_out, ?_⟩
            intro w hw w' hw'
            rw [hwstep.1] at hw
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
            obtain ⟨hSv, hfinv⟩ := hwld v hv v (Db.expand_self v _)
            have hdb : (v.send dbcfg (dbCall sc)).db = v.db := by unfold World.send; split <;> rfl
            have hfin' : ∀ sc' ∈ (v.send dbcfg (dbCall sc)).pending ++ (v.send dbcfg (dbCall sc)).lost,
                ∀ now os, sc'.request = .inr (.finish now os) → ∀ o ∈ os, o.id ≠ k := by
              intro sc' hsc'
              unfold World.send at hsc'
              split at hsc'
              · rcases List.mem_append.mp hsc' with h | h
                · rcases List.mem_append.mp h with h | h
                  · exact hfinv sc' (List.mem_append_left _ h)
                  · simp only [List.mem_singleton] at h; rw [h]
                    intro now os hreq
                    exact hout sc (hout' ▸ List.mem_cons_self) now os (Sum.inr.inj hreq)
                · exact hfinv sc' (List.mem_append_right _ h)
              · exact hfinv sc' hsc'
            exact world_no_k_expand hadds k _ _ (hdb ▸ hSv) hfin' w' hw'
          | run run lease dl w =>
            have hne : run.job ≠ k := fun h => hno m ⟨run, lease, dl, w, hev, h⟩
            refine ⟨fun c hc => ?_, hin' ▸ hnet, hws' ▸ hans, hws' ▸ hsent, hsub_out,
              fun w hw => hwld w (hwstep.1 ▸ hw)⟩
            rw [hwstep.2] at hc
            rcases List.mem_cons.mp hc with rfl | hc
            · rw [Worker.attemptOf_attemptNumber]; exact hne
            · exact hrpc c hc
        | inr sc =>
          refine ⟨fun c hc => hrpc c (hwstep.2 ▸ hc), hin' ▸ hnet, hws' ▸ hans, hws' ▸ hsent, hsub_out, ?_⟩
          intro w hw w' hw'
          rw [hwstep.1] at hw
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
          obtain ⟨hSv, hfinv⟩ := hwld v hv v (Db.expand_self v _)
          have hdb : (v.send dbcfg { id := 2 * sc.id + 1, request := .inl sc.request }).db = v.db := by
            unfold World.send; split <;> rfl
          have hfin' : ∀ sc' ∈ (v.send dbcfg { id := 2 * sc.id + 1, request := .inl sc.request }).pending ++
              (v.send dbcfg { id := 2 * sc.id + 1, request := .inl sc.request }).lost,
              ∀ now os, sc'.request = .inr (.finish now os) → ∀ o ∈ os, o.id ≠ k := by
            intro sc' hsc'
            unfold World.send at hsc'
            split at hsc'
            · rcases List.mem_append.mp hsc' with h | h
              · rcases List.mem_append.mp h with h | h
                · exact hfinv sc' (List.mem_append_left _ h)
                · simp only [List.mem_singleton] at h; rw [h]; intro _ _ hreq; cases hreq
              · exact hfinv sc' (List.mem_append_right _ h)
            · exact hfinv sc' hsc'
          exact world_no_k_expand hadds k _ _ (hdb ▸ hSv) hfin' w' hw'
      | deliver x =>
        cases x with
        | inl msg =>
          obtain ⟨hmem, hws', hin', hout'⟩ := worker_deliver_state hev
          dsimp only [ws] at hws'
          have hno_ran : ∀ lease reply, msg ≠ .ran k lease reply := fun lease reply heq =>
            hnet lease reply (heq ▸ hmem)
          obtain ⟨ha', hs'', hsc'⟩ := step_no_k (cfg := cfg) hno_ran hans hsent
          refine ⟨fun c hc => hrpc c (hwstep.2 ▸ hc),
            fun lease reply hm => hnet lease reply (hin' _ hm),
            hws' ▸ ha', hws' ▸ hs'', fun sc hsc => ?_,
            fun w hw => hwld w (hwstep.1 ▸ hw)⟩
          rw [hout'] at hsc
          rcases List.mem_append.mp hsc with h | h
          · exact hout sc h
          · obtain ⟨out, ho, heq⟩ := List.mem_map.mp h
            exact hsc' sc (Sum.inl.inj heq ▸ ho)
        | inr msg =>
          obtain ⟨_, hws', hin', hout'⟩ := app_deliver_state hev
          dsimp only [ws] at hws'
          exact ⟨fun c hc => hrpc c (hwstep.2 ▸ hc),
            fun lease reply hm => hnet lease reply (hin' _ hm),
            hws' ▸ hans, hws' ▸ hsent, fun sc hsc => hout sc ((hout' _).mp hsc),
            fun w hw => hwld w (hwstep.1 ▸ hw)⟩
      | crash =>
        obtain ⟨hws', hin', hout'⟩ := worker_crash_state hev
        dsimp only [ws] at hws'
        exact ⟨fun c hc => hrpc c (hwstep.2 ▸ hc),
          fun lease reply hm => hnet lease reply (hin' _ hm),
          hws' ▸ hans, hws' ▸ hsent, fun sc hsc => hout sc (hout' _ hsc),
          fun w hw => hwld w (hwstep.1 ▸ hw)⟩
      | restart =>
        obtain ⟨hws', hin', hout'⟩ := worker_restart_state hev
        dsimp only [ws] at hws'
        exact ⟨fun c hc => hrpc c (hwstep.2 ▸ hc), hin' ▸ hnet,
          by simp [hws'], by simp [hws'], hout' ▸ hout,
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


/-- **Parametric committed-call trace.** If a uniquely-numbered worker store call `c` is observed at
`m_out` when `Gone (2 * c.id)` holds in every world, never sent again, and answered `.committed a`
at `m_ans`, then any world postcondition `P (.inr a)` established when `dbCall c` executes and
preserved by subsequent store steps holds in every world at `m_ans + 1`, and `Gone (2 * c.id)`
holds at every step after `m_ans`. -/
theorem committed_call_post {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {c : Db.Call Req} {m_out m_ans : Nat} {a : Ans W}
    (hlt : m_out < m_ans)
    (hout : r.label m_out = some (.output (.inl (.store c))))
    (hgone : ∀ w ∈ (storeAt r m_out).worlds, Gone (2 * c.id) w)
    (huniq : ∀ m c', m_out < m → r.label m = some (.output (.inl (.store c'))) → c'.id ≠ c.id)
    (hans : r.label m_ans = some (.input (.inl (.store ⟨c.id, .committed a⟩))))
    {P : (A ⊕ Ans W) → Db.World (Q ⊕ Req) (A ⊕ Ans W) → Prop}
    (hrunP : ∀ (w : Db.World (Q ⊕ Req) (A ⊕ Ans W)) x a' db',
      ((Worker.handler cfg q app).txnAt x (dbCall c).request).run w.db = .ok (a', db') →
      dbCall c ∈ w.pending →
      P a' { w with db := db', pending := w.pending.erase (dbCall c), done := w.done ++ [(2 * c.id, a')] })
    (heffP : ∀ a' w w', P a' w → w' ∈ w.effects (Worker.handler cfg q app) ctxs → P a' w')
    (hansP : ∀ a' w rep w', P a' w → w' ∈ w.answer rep → P a' w')
    (hsendP : ∀ a' c' w, P a' w → P a' (w.send dbcfg c')) :
    (∀ w ∈ (storeAt r (m_ans + 1)).worlds, P (.inr a) w) ∧
    (∀ m, m_ans < m → ∀ w ∈ (storeAt r m).worlds,
      ∀ w' ∈ w.expand (Worker.handler cfg q app) ctxs w.fuel, Gone (2 * c.id) w') := by
  have htrack : ∀ m, m_out < m → m ≤ m_ans →
      ∀ w ∈ (storeAt r m).worlds, CallTrack (dbCall c) P w := by
    intro m hm hle
    induction m, hm using le_induction with
    | base =>
      have hw := world_step_store (r := r) (m := m_out)
      rw [hout] at hw
      intro w hwm
      rw [hw.1] at hwm
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hwm
      obtain ⟨hp, hl, hdn, hr⟩ := hgone v hv
      unfold World.send
      split
      · exact .inl ⟨by rw [List.countP_append, List.countP_eq_zero.mpr (fun x hx => by simpa using hp x hx)]; simp,
          List.mem_append_right _ List.mem_cons_self, hl, hdn, hr⟩
      · exact .inr (.inr ⟨hp, hdn⟩)
    | succ m hm ih =>
      have hprev := ih (Nat.le_of_succ_le hle)
      have hw := world_step_store (r := r) (m := m)
      intro w hwm
      cases hev : r.label m with
      | none => rw [hev] at hw; exact hprev w (hw.1 ▸ hwm)
      | some ev =>
        rw [hev] at hw
        cases ev with
        | input x =>
          cases x with
          | inl wx =>
            cases wx with
            | store rep =>
              obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hw.1 hwm
              have htu := callTrack_expand hrunP heffP _ v (hprev v hv) u hu
              by_cases hrid : 2 * rep.id = 2 * c.id
              · rcases rep with ⟨rid, rres⟩
                simp only [dbReply] at hwu
                have hrid' : 2 * rid = 2 * c.id := hrid
                cases rres with
                | committed a' =>
                  have ⟨_, hgw⟩ := (callTrack_answer_other hansP htu hwu).1 hrid' (.inr a') rfl
                  exact .inr (.inr ⟨hgw.1, hgw.2.2.1⟩)
                | failed _ =>
                  simp only [Db.Result.map, World.answer, hrid'] at hwu
                  rcases htu with ⟨h1c, hc, hl, hdn, hr⟩ | ⟨hp, hl, hr, _, _, _⟩ | ⟨hp, hdn⟩
                  · split at hwu
                    · exact absurd (List.contains_iff_mem.mp ‹_›) hr
                    · split at hwu
                      · next x hfind =>
                        simp only [List.mem_singleton] at hwu; subst hwu
                        have hxmem := List.mem_of_find?_eq_some hfind
                        have hxid : x.id = 2 * c.id := by simpa using List.find?_some hfind
                        have hxeq : x = dbCall c := by
                          by_cases heq : x = dbCall c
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
                        have hxid : x.id = 2 * c.id := by simpa using List.find?_some hfind
                        exact absurd hxid (hp x (List.mem_of_find?_eq_some hfind))
                      · cases hwu
                  · split at hwu
                    · simp only [List.mem_singleton] at hwu; subst hwu
                      exact .inr (.inr ⟨hp, hdn⟩)
                    · split at hwu
                      · next x hfind =>
                        have hxid : x.id = 2 * c.id := by simpa using List.find?_some hfind
                        exact absurd hxid (hp x (List.mem_of_find?_eq_some hfind))
                      · cases hwu
                | unknown =>
                  simp only [Db.Result.map, World.answer, hrid'] at hwu
                  rcases htu with ⟨h1c, hc, hl, hdn, hr⟩ | ⟨hp, hl, hr, a', hfa, _⟩ | ⟨hp, hdn⟩
                  · split at hwu
                    · next x hfind =>
                      simp only [List.mem_singleton] at hwu; subst hwu
                      have hxmem := List.mem_of_find?_eq_some hfind
                      have hxid : x.id = 2 * c.id := by simpa using List.find?_some hfind
                      have hxeq : x = dbCall c := by
                        by_cases heq : x = dbCall c
                        · exact heq
                        · exfalso
                          have := countP_eq_one_erase h1c hc (by simp) x ((List.mem_erase_of_ne heq).mpr hxmem)
                          simp [hxid] at this
                      subst hxeq
                      exact .inr (.inr ⟨fun y hy => by simpa using countP_eq_one_erase h1c hc (by simp) y hy, hdn⟩)
                    · next p _ hfind =>
                      have hpid : p.1 = 2 * c.id := by simpa using List.find?_some hfind
                      exact absurd hpid (hdn p (List.mem_of_find?_eq_some hfind))
                    · split at hwu
                      · exact absurd (List.contains_iff_mem.mp ‹_›) hr
                      · cases hwu
                  · split at hwu
                    · next x hfind =>
                      have hxid : x.id = 2 * c.id := by simpa using List.find?_some hfind
                      exact absurd hxid (hp x (List.mem_of_find?_eq_some hfind))
                    · next p _ hfind =>
                      simp only [List.mem_singleton] at hwu; subst hwu
                      have hpmem := List.mem_of_find?_eq_some hfind
                      have hpid : p.1 = 2 * c.id := by simpa using List.find?_some hfind
                      have hpmem' : p ∈ u.done.filter (·.1 == 2 * c.id) :=
                        List.mem_filter.mpr ⟨hpmem, by simpa using hpid⟩
                      rw [hfa, List.mem_singleton] at hpmem'
                      subst hpmem'
                      exact .inr (.inr ⟨hp, fun q hq => by simpa using filter_erase_singleton hfa q hq⟩)
                    · split at hwu
                      · exact absurd (List.contains_iff_mem.mp ‹_›) hr
                      · cases hwu
                  · split at hwu
                    · next x hfind =>
                      have hxid : x.id = 2 * c.id := by simpa using List.find?_some hfind
                      exact absurd hxid (hp x (List.mem_of_find?_eq_some hfind))
                    · next p _ hfind =>
                      have hpid : p.1 = 2 * c.id := by simpa using List.find?_some hfind
                      exact absurd hpid (hdn p (List.mem_of_find?_eq_some hfind))
                    · split at hwu
                      · simp only [List.mem_singleton] at hwu; subst hwu
                        exact .inr (.inr ⟨hp, hdn⟩)
                      · cases hwu
              · exact (callTrack_answer_other hansP htu hwu).2 hrid
            | ran _ _ _ | tick _ _ => exact hprev w (hw.1 ▸ hwm)
          | inr ax =>
            cases ax with
            | inr rep =>
              obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hw.1 hwm
              have htu := callTrack_expand hrunP heffP _ v (hprev v hv) u hu
              have hne : (2 * rep.id + 1 : Nat) ≠ 2 * c.id := by omega
              exact (callTrack_answer_other hansP htu hwu).2 hne
            | inl _ => exact hprev w (hw.1 ▸ hwm)
        | output out =>
          cases out with
          | inl wout =>
            cases wout with
            | store c' =>
              rw [hw.1] at hwm
              obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hwm
              have hne : 2 * c'.id ≠ 2 * c.id := by
                have := huniq m c' hm hev; omega
              exact callTrack_send_other (hsendP · (dbCall c')) hne (hprev v hv)
            | run _ _ _ _ => exact hprev w (hw.1 ▸ hwm)
          | inr c' =>
            rw [hw.1] at hwm
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hwm
            have hne : (2 * c'.id + 1 : Nat) ≠ 2 * c.id := by omega
            exact callTrack_send_other (hsendP · _) hne (hprev v hv)
        | deliver _ | crash | restart => exact hprev w (hw.1 ▸ hwm)
  have hstep_ans : ∀ w ∈ (storeAt r (m_ans + 1)).worlds, P (.inr a) w ∧ Gone (2 * c.id) w := by
    have hw := world_step_store (r := r) (m := m_ans)
    rw [hans] at hw
    intro w hwm
    obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hw.1 hwm
    have htu := callTrack_expand hrunP heffP _ v (htrack m_ans hlt (Nat.le_refl _) v hv) u hu
    exact (callTrack_answer_other hansP htu hwu).1 rfl (.inr a) rfl
  refine ⟨fun w hw => (hstep_ans w hw).1, fun m hm => ?_⟩
  induction m, hm using le_induction with
  | base =>
    intro w hw w' hw'
    exact gone_expand _ w (hstep_ans w hw).2 w' hw'
  | succ m hm ih =>
    have hw := world_step_store (r := r) (m := m)
    intro w hwm w' hw'
    cases hev : r.label m with
    | none => rw [hev] at hw; exact ih w (hw.1 ▸ hwm) w' hw'
    | some ev =>
      rw [hev] at hw
      cases ev with
      | input x =>
        cases x with
        | inl wx =>
          cases wx with
          | store rep =>
            obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hw.1 hwm
            exact gone_expand _ w (gone_answer (ih v hv u hu) hwu) w' hw'
          | ran _ _ _ | tick _ _ => exact ih w (hw.1 ▸ hwm) w' hw'
        | inr ax =>
          cases ax with
          | inr rep =>
            obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hw.1 hwm
            exact gone_expand _ w (gone_answer (ih v hv u hu) hwu) w' hw'
          | inl _ => exact ih w (hw.1 ▸ hwm) w' hw'
      | output out =>
        cases out with
        | inl wout =>
          cases wout with
          | store c' =>
            rw [hw.1] at hwm
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hwm
            have hne : 2 * c'.id ≠ 2 * c.id := by
              have := huniq m c' (Nat.lt_trans hlt hm) hev; omega
            exact gone_expand _ _ (gone_send hne (ih v hv v (Db.expand_self v _))) w' hw'
          | run _ _ _ _ => exact ih w (hw.1 ▸ hwm) w' hw'
        | inr c' =>
          rw [hw.1] at hwm
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hwm
          have hne : (2 * c'.id + 1 : Nat) ≠ 2 * c.id := by omega
          exact gone_expand _ _ (gone_send hne (ih v hv v (Db.expand_self v _))) w' hw'
      | deliver _ | crash | restart => exact ih w (hw.1 ▸ hwm) w' hw'

end WorldInvs

end Lanes.Db.Jobs.Contract
