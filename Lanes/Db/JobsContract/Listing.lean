/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.JobsContract.Steady

/-! # The jobs contract: listing progress and ahead-count decrease -/

@[expose] public section

namespace Lanes.Db.Jobs.Contract

open Lanes.Model

section ListingProgress

variable {Q A W R : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R]
variable {D S E : Type} {cfg : Worker.Config R} {q : Queue W} {app : Handler Q A}
variable {clients : Outside (Worker.AppIn Q A W R) (Worker.AppOut Q W) D}
variable {dbcfg : Db.Config} {start : Db}
variable {svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E} {event : Q → Option E}
variable {ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx app.ids)}
variable {fcfg : Process.FaultConfig}

theorem exists_min {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ k < n, ¬P k := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases hlt : ∃ k < n, P k
    · obtain ⟨k, hk, hpk⟩ := hlt
      exact ih k hk hpk
    · exact ⟨n, hn, fun k hk hpk => hlt ⟨k, hk, hpk⟩⟩

theorem inbox_mem_prev {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {m : Nat} {x : Worker.AppIn Q A W R}
    (hmem : x ∈ (r.state (m + 1)).1.inbox) :
    x ∈ (r.state m).1.inbox ∨ r.label m = some (.input x) := by
  cases hev : r.label m with
  | none => left; rw [r.step_none hev] at hmem; exact hmem
  | some ev =>
    cases ev with
    | input y =>
      rw [(worker_input_state hev).2.1] at hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | rfl
      · exact .inl hmem
      · exact .inr rfl
    | deliver y =>
      left
      cases y with
      | inl _ => exact (worker_deliver_state hev).2.2.1 _ hmem
      | inr _ => exact (app_deliver_state hev).2.2.1 _ hmem
    | output _ => left; rw [(worker_output_state hev).2.1] at hmem; exact hmem
    | crash => left; exact (worker_crash_state hev).2.1 _ hmem
    | restart => left; rw [(worker_restart_state hev).2.1] at hmem; exact hmem

theorem steady_state_eq_or_deliver {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {n₀ salt₀ n : Nat} {horizon : Int64} (hsteady : Steady r n₀)
    (qr : QuietRegime r n₀ salt₀ n horizon)
    (j : Nat) (hj : qr.m_ready ≤ j) :
    ws r (j + 1) = ws r j ∨ ∃ msg, r.label j = some (.deliver (.inl msg)) := by
  have hj_n0 : n₀ ≤ j := Nat.le_trans qr.hm_n0 hj
  cases hev : r.label j with
  | none => left; dsimp only [ws]; rw [r.step_none hev]
  | some ev =>
    cases ev with
    | deliver x =>
      cases x with
      | inl msg => exact .inr ⟨msg, rfl⟩
      | inr _ => left; exact (app_deliver_state hev).2.1
    | crash => exact absurd hev (hsteady.1 j hj_n0)
    | restart =>
      have hdown := restart_down hev; rw [qr.hup j hj] at hdown; cases hdown
    | input _ => left; exact (worker_input_state hev).1
    | output _ => left; exact (worker_output_state hev).1

theorem worker_within_run {r : Run cfg q app clients dbcfg start svc event ctxs fcfg} :
    ∀ m, Worker.Within cfg (ws r m) := by
  intro m
  induction m with
  | zero =>
    have h0 := r.init
    simp only [WorldSpec, Process.withOutside] at h0
    dsimp only [ws]; rw [h0]
    exact Nat.zero_le _
  | succ m ih =>
    cases hev : r.label m with
    | none => dsimp only [ws]; rw [r.step_none hev]; exact ih
    | some ev =>
      cases ev with
      | deliver x =>
        cases x with
        | inr _ => rw [(app_deliver_state hev).2.1]; exact ih
        | inl msg =>
          rw [(worker_deliver_state hev).2.1]
          cases msg with
          | tick t s => exact Worker.tick_within cfg _ t s ih
          | store rep => exact Worker.stored_within cfg _ rep ih
          | ran id lease rep => exact Worker.ran_within cfg _ id lease rep ih
      | crash => rw [(worker_crash_state hev).1]; exact ih
      | restart => rw [(worker_restart_state hev).1]; exact Nat.zero_le _
      | input _ => rw [(worker_input_state hev).1]; exact ih
      | output _ => rw [(worker_output_state hev).1]; exact ih

private theorem finish_none_sent_nil {r : Run cfg q app clients dbcfg start svc event ctxs fcfg} :
    ∀ m, (ws r m).finish = none → (ws r m).sent = [] := by
  have hfl (s : Worker.State) (h : s.finish = none → s.sent = []) :
      (Worker.flush (W := W) cfg s).1.finish = none → (Worker.flush (W := W) cfg s).1.sent = [] := by
    unfold Worker.flush; split
    · exact h
    · intro hnone; cases hnone
  have hfr (s : Worker.State) (h : s.finish = none → s.sent = []) :
      (Worker.flushReady (W := W) cfg s).1.finish = none → (Worker.flushReady (W := W) cfg s).1.sent = [] := by
    unfold Worker.flushReady; split
    · exact hfl s h
    · exact h
  have hstep (s : Worker.State) (msg : Worker.In W R) (h : s.finish = none → s.sent = []) :
      (Worker.step cfg s msg).1.finish = none → (Worker.step cfg s msg).1.sent = [] := by
    cases msg with
    | tick t salt =>
      simp only [Worker.step, Worker.tick]
      have hli (s0 : Worker.State) :
          (Worker.list (W := W) cfg s0).1.finish = s0.finish ∧
          (Worker.list (W := W) cfg s0).1.sent = s0.sent := by
        unfold Worker.list; split <;> exact ⟨rfl, rfl⟩
      rw [(hli _).1, (hli _).2]
      refine hfl _ ?_
      split
      · exact h
      · intro _; rfl
    | ran id lease reply =>
      simp only [Worker.step, Worker.ran]
      split <;> exact hfr _ h
    | store rep =>
      simp only [Worker.step, Worker.stored]
      have hcn (s0 : Worker.State) :
          (Worker.claimNext (W := W) cfg s0).1.finish = s0.finish ∧
          (Worker.claimNext (W := W) cfg s0).1.sent = s0.sent := by
        unfold Worker.claimNext; split
        · split <;> exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
      have hcl : (Worker.claimed cfg s rep).1.finish = s.finish ∧
          (Worker.claimed cfg s rep).1.sent = s.sent := by
        unfold Worker.claimed; split
        · next cl0 _ =>
          have hst (s0 : Worker.State) (t0 : Int64) :
              (Worker.started (W := W) cfg s0 t0 rep.result).1.finish = s0.finish ∧
              (Worker.started (W := W) cfg s0 t0 rep.result).1.sent = s0.sent := by
            unfold Worker.started; split <;> exact ⟨rfl, rfl⟩
          exact ⟨(hcn _).1.trans (hst { s with claims := s.claims.erase cl0 } cl0.2).1,
            (hcn _).2.trans (hst { s with claims := s.claims.erase cl0 } cl0.2).2⟩
        · exact ⟨rfl, rfl⟩
      let s_cl := (Worker.claimed cfg s rep).1
      have hen : (Worker.enlisted cfg s_cl rep).1.finish = s.finish ∧
          (Worker.enlisted cfg s_cl rep).1.sent = s.sent := by
        unfold Worker.enlisted; split
        · have hm : (match rep.result with
              | .committed (.due ids) => { s_cl with listing := none, listed := Worker.chosen cfg s_cl ids, turn := s_cl.turn + 1 }
              | _ => { s_cl with listing := none }).finish = s.finish ∧
            (match rep.result with
              | .committed (.due ids) => { s_cl with listing := none, listed := Worker.chosen cfg s_cl ids, turn := s_cl.turn + 1 }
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
  | zero =>
    intro _; have h0 := r.init; simp only [WorldSpec, Process.withOutside] at h0
    dsimp only [ws]; rw [h0]; rfl
  | succ m ih =>
    cases hev : r.label m with
    | none => dsimp only [ws]; rw [r.step_none hev]; exact ih
    | some ev =>
      cases ev with
      | deliver x =>
        cases x with
        | inl _ => rw [(worker_deliver_state hev).2.1]; exact hstep _ _ ih
        | inr _ => rw [(app_deliver_state hev).2.1]; exact ih
      | crash => rw [(worker_crash_state hev).1]; exact ih
      | restart => rw [(worker_restart_state hev).1]; intro _; rfl
      | input _ => rw [(worker_input_state hev).1]; exact ih
      | output _ => rw [(worker_output_state hev).1]; exact ih

private theorem unsent_eq_of_none (s0 : Worker.State) (hfn : s0.finish = none) (hsent : s0.sent = []) :
    Worker.unsent s0 = s0 := by
  cases s0; simp only at hfn hsent; subst hfn hsent; simp [Worker.unsent]

/-- Every post-`n₀` worker store call (with `salt = some salt₀`) has a unique store reply input
in the entire run — necessarily `.committed a` — and every store reply in `inbox` with its `id`
carries that same `.committed a` result. -/
theorem post_n0_reply_only_committed {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    (hfair : Fair r)
    {n₀ salt₀ wait_ms : Nat} (hsteady : Steady r n₀) (hsalt_pos : 0 < salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.label m = some (.input (.inl (.tick t salt))) → salt ≠ salt₀)
    (hcommits : StoreCommits r n₀ wait_ms)
    {m_c : Nat} {msg_c : Worker.In W R} {c : Db.Call Req}
    (hm : n₀ ≤ m_c) (hev : r.label m_c = some (.deliver (.inl msg_c)))
    (hsalt : (ws r (m_c + 1)).salt = some salt₀)
    (hc : Worker.Out.store c ∈ (Worker.step cfg (ws r m_c) msg_c).2) :
    ∃ m_out m_ans a, m_c < m_out ∧ m_out < m_ans ∧
      r.label m_out = some (.output (.inl (.store c))) ∧
      r.label m_ans = some (.input (.inl (.store ⟨c.id, .committed a⟩))) ∧
      (∀ w ∈ (storeAt r m_out).worlds, Gone (2 * c.id) w) ∧
      (∀ j c', m_out < j → r.label j = some (.output (.inl (.store c'))) → c'.id ≠ c.id) ∧
      (∀ j rep, r.label j = some (.input (.inl (.store rep))) → rep.id = c.id →
        j = m_ans ∧ rep.result = .committed a) ∧
      (∀ m rep, Sum.inl (Worker.In.store rep) ∈ (r.state m).1.inbox → rep.id = c.id →
        rep.result = .committed a) := by
  obtain ⟨m_out, m_ans, a, hm_out, hm_ans, hev_out, hev_ans, hgone_out, huniq, hno_rep, -, -⟩ :=
    fresh_call_post_n0 hfair hsteady hsalt_pos hsalt_pre hcommits hm hev hsalt hc
  have hpost := committed_call_post hm_ans hev_out hgone_out huniq hev_ans
    (P := fun _ _ => True)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
  have huniq_in : ∀ j rep, r.label j = some (.input (.inl (.store rep))) → rep.id = c.id →
      j = m_ans ∧ rep.result = .committed a := by
    intro j rep hevj hid
    by_cases hlt : j < m_ans
    · exact absurd hid (hno_rep j rep hlt hevj)
    · by_cases heq : j = m_ans
      · subst heq; rw [hev_ans] at hevj; cases hevj; exact ⟨rfl, rfl⟩
      · have hgt : m_ans + 1 ≤ j := by omega
        have hws := world_step_store (r := r) (m := j)
        rw [hevj] at hws
        have hgone_j : ∀ w ∈ (storeAt r j).worlds, Gone (2 * rep.id) w := by
          intro w hw; rw [hid]; exact hpost.2 j hgt w hw w (Db.expand_self w _)
        exact absurd (allow_not_gone hws.1 hgone_j) id
  have hnet_only : ∀ m rep, Sum.inl (Worker.In.store rep) ∈ (r.state m).1.inbox → rep.id = c.id →
      rep.result = .committed a := by
    intro m
    induction m with
    | zero =>
      intro rep hmem
      have h0 := r.init; simp only [WorldSpec, Process.withOutside] at h0
      rw [h0] at hmem; cases hmem
    | succ m ih =>
      intro rep hmem hid
      rcases inbox_mem_prev hmem with hprev | hevx
      · exact ih rep hprev hid
      · exact (huniq_in m rep hevx hid).2
  exact ⟨m_out, m_ans, a, hm_out, hm_ans, hev_out, hev_ans, hgone_out, huniq, huniq_in, hnet_only⟩

theorem call_cleared_of_emit {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {n₀ salt₀ : Nat} {horizon : Int64} (hsteady : Steady r n₀) (hclock : Clock r n₀ horizon)
    (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.label m = some (.input (.inl (.tick t salt))) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.label m = some (.input (.inl (.tick t salt))) → salt ≠ salt₀)
    {m_c m_del : Nat} {msg_c : Worker.In W R} {c : Db.Call Req} {a : Ans W}
    (hm_c : n₀ ≤ m_c) (hev_c : r.label m_c = some (.deliver (.inl msg_c)))
    (hsalt : (ws r (m_c + 1)).salt = some salt₀)
    (hc : Worker.Out.store c ∈ (Worker.step cfg (ws r m_c) msg_c).2)
    (hm_lt : m_c < m_del)
    (hdel : r.label m_del = some (.deliver (.inl (.store ⟨c.id, .committed a⟩)))) :
    ∀ m, m_del < m →
      (∀ cl ∈ (ws r m).claims, cl.1 ≠ c.id) ∧
      (ws r m).listing.map (·.1) ≠ some c.id ∧
      (ws r m).finish.map (·.1) ≠ some c.id := by
  have hstate := (worker_deliver_state hev_c).2.1
  obtain ⟨-, hnum, -⟩ := (Worker.step_calls_numbered cfg (ws r m_c) msg_c).1
  obtain ⟨k, -, hk_lt, hcid⟩ := hnum c hc
  rw [← hstate, hsalt] at hcid
  simp only [Option.getD_some] at hcid
  have hk_lt' : k < (ws r (m_c + 1)).nextCall := by rw [hstate]; exact hk_lt
  rw [hcid] at hdel ⊢
  exact call_cleared_after_delivery hsteady hclock hsalt_pos hsalt_post hsalt_pre
    hm_c hm_lt hk_lt' hdel

/-- No orphan `.ran` delivery from `m₀` onward: every delivered `.ran id lease reply` at `m ≥ m₀`
matches an attempt currently in `running`. -/
def NoOrphanRanFrom (r : Run cfg q app clients dbcfg start svc event ctxs fcfg) (m₀ : Nat) : Prop :=
  ∀ m id lease reply, m₀ ≤ m → r.label m = some (.deliver (.inl (.ran id lease reply))) →
    ∃ a ∈ (ws r m).running, a.id = id ∧ a.lease = lease

/-- Every attempt in `running` at `m ≥ qr.m_quiet` is eventually removed (either expired on a
horizon tick or answered by a `.ran` delivery). -/
private theorem running_eventually_removed {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    (hfair : Fair r)
    {n₀ salt₀ n : Nat} {horizon : Int64} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.label m = some (.input (.inl (.tick t salt))) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.label m = some (.input (.inl (.tick t salt))) → salt ≠ salt₀)
    (hanswered : Answered r n₀)
    (qr : QuietRegime r n₀ salt₀ n horizon)
    {m : Nat} (hm : qr.m_quiet ≤ m) {a : Worker.Attempt}
    (ha : a ∈ (ws r m).running) :
    ∃ m', m ≤ m' ∧ a ∉ (ws r m').running := by
  have hqr_n0 := qr.hm_n0
  have hqr_rq := qr.hm_rq
  by_cases hleased : Worker.leased cfg horizon a.since_ms = false
  · obtain ⟨m_in, hm_in, hev_in⟩ := qr.hticks_inf m (by omega)
    obtain ⟨m_del, hm_del, hev_del⟩ := input_delivered hfair hsteady (by omega) hev_in
    refine ⟨m_del + 1, by omega, ?_⟩
    obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hev_del
    rw [hstate]; simp only [Worker.step, Worker.tick]
    have hli_ru (s0 : Worker.State) : (Worker.list (W := W) cfg s0).1.running = s0.running := by
      unfold Worker.list; split <;> rfl
    have hfl_ru (s0 : Worker.State) : (Worker.flush (W := W) cfg s0).1.running = s0.running := by
      unfold Worker.flush; split <;> rfl
    rw [hli_ru, hfl_ru]
    split <;> (intro hmem; have hfilt := (List.mem_filter.mp hmem).2; rw [hleased] at hfilt; cases hfilt)
  · have hex_j : ∃ j, j ≤ m ∧ ∀ k, j ≤ k → k ≤ m → a ∈ (ws r k).running :=
      ⟨m, Nat.le_refl _, fun k h1 h2 => (show k = m by omega) ▸ ha⟩
    obtain ⟨j₀, hj₀_spec, hj₀_min⟩ := exists_min hex_j
    have hj₀_pos : 0 < j₀ := by
      refine Classical.byContradiction fun h0 => ?_
      have hmem0 := hj₀_spec.2 0 (by omega) (by omega)
      have hi := r.init; simp only [WorldSpec, Process.withOutside] at hi
      dsimp only [ws] at hmem0; rw [hi] at hmem0; cases hmem0
    let m_s := j₀ - 1
    have hms_eq : m_s + 1 = j₀ := by omega
    have ha_not_ms : a ∉ (ws r m_s).running := by
      intro hmem
      refine hj₀_min m_s (by omega) ⟨by omega, fun k h1 h2 => ?_⟩
      by_cases hkeq : k = m_s
      · rw [hkeq]; exact hmem
      · exact hj₀_spec.2 k (by omega) h2
    have ha_in_ms1 : a ∈ (ws r (m_s + 1)).running := by
      rw [hms_eq]; exact hj₀_spec.2 j₀ (Nat.le_refl _) hj₀_spec.1
    have hms_n0 : n₀ ≤ m_s := by
      refine Classical.byContradiction fun hlt => ?_
      have horg := (origin_inv hsteady hclock hsalt_pos hsalt_post hsalt_pre (m_s + 1)).2.2.2 a ha_in_ms1
      rcases horg with hold | ⟨m', _, _, _, hm'0, hm'lt, _⟩
      · have hst := salt_time_inv hclock hsalt_post (m_s + 1)
        cases hs : (ws r (m_s + 1)).salt with
        | none =>
          have hnil := (hst.1 hs).2.2.2.2
          rw [hnil] at ha_in_ms1; cases ha_in_ms1
        | some sv =>
          have hle_h := Int64.le_iff_toInt_le.mp (hst.2 sv hs).1
          exact hleased (old_not_leased hfits (by omega))
      · omega
    have hemit : ∃ msg run w, r.label m_s = some (.deliver (.inl msg)) ∧
        Worker.Out.run run a.lease cfg.attempt_ms w ∈ (Worker.step cfg (ws r m_s) msg).2 ∧
        run.job = a.id := by
      cases hev : r.label m_s with
      | none => dsimp only [ws] at ha_in_ms1; rw [r.step_none hev] at ha_in_ms1; exact absurd ha_in_ms1 ha_not_ms
      | some ev =>
        cases ev with
        | crash => exact absurd hev (hsteady.1 m_s hms_n0)
        | restart => rw [(worker_restart_state hev).1] at ha_in_ms1; cases ha_in_ms1
        | input _ => rw [(worker_input_state hev).1] at ha_in_ms1; exact absurd ha_in_ms1 ha_not_ms
        | output _ => rw [(worker_output_state hev).1] at ha_in_ms1; exact absurd ha_in_ms1 ha_not_ms
        | deliver x =>
          cases x with
          | inr _ => rw [(app_deliver_state hev).2.1] at ha_in_ms1; exact absurd ha_in_ms1 ha_not_ms
          | inl msg =>
            obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hev
            rw [hstate] at ha_in_ms1
            have hfl_ru (s0 : Worker.State) : (Worker.flush (W := W) cfg s0).1.running = s0.running := by
              unfold Worker.flush; split <;> rfl
            have hfr_ru (s0 : Worker.State) : (Worker.flushReady (W := W) cfg s0).1.running = s0.running := by
              unfold Worker.flushReady; split
              · exact hfl_ru _
              · rfl
            cases msg with
            | tick t salt =>
              simp only [Worker.step, Worker.tick] at ha_in_ms1
              have hli_ru (s0 : Worker.State) : (Worker.list (W := W) cfg s0).1.running = s0.running := by
                unfold Worker.list; split <;> rfl
              rw [hli_ru, hfl_ru] at ha_in_ms1
              split at ha_in_ms1 <;> exact absurd (List.mem_filter.mp ha_in_ms1).1 ha_not_ms
            | ran id lease reply =>
              simp only [Worker.step, Worker.ran] at ha_in_ms1
              split at ha_in_ms1 <;> (rw [hfr_ru] at ha_in_ms1; exact absurd (List.mem_filter.mp ha_in_ms1).1 ha_not_ms)
            | store rep =>
              simp only [Worker.step, Worker.stored] at ha_in_ms1
              have hfn_ru (s0 : Worker.State) : (Worker.finished cfg s0 rep).1.running = s0.running := by
                unfold Worker.finished; split
                · split
                  · rfl
                  · exact hfr_ru _
                · exact hfr_ru _
              have hcn_ru (s0 : Worker.State) : (Worker.claimNext (W := W) cfg s0).1.running = s0.running := by
                unfold Worker.claimNext; split
                · split <;> rfl
                · rfl
              have hen_ru (s0 : Worker.State) : (Worker.enlisted cfg s0 rep).1.running = s0.running := by
                unfold Worker.enlisted; split
                · rw [hcn_ru]; split <;> rfl
                · rfl
              rw [hfn_ru, hen_ru] at ha_in_ms1
              unfold Worker.claimed at ha_in_ms1
              cases hfind : (ws r m_s).claims.find? (·.1 == rep.id) with
              | none => rw [hfind] at ha_in_ms1; exact absurd ha_in_ms1 ha_not_ms
              | some cl0 =>
                rw [hfind] at ha_in_ms1; dsimp only at ha_in_ms1; rw [hcn_ru] at ha_in_ms1
                unfold Worker.started at ha_in_ms1
                cases hres : rep.result with
                | failed _ | unknown => rw [hres] at ha_in_ms1; exact absurd ha_in_ms1 ha_not_ms
                | committed ans =>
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
                      · refine ⟨.store rep, j.run, j.work, rfl, ?_, rfl⟩
                        simp only [Worker.step, Worker.stored, List.mem_append]
                        left; left; unfold Worker.claimed; rw [hfind]
                        apply List.mem_append_left
                        unfold Worker.started; rw [hres]; simp [Worker.attempt]
    obtain ⟨msg, run, w, hev_s, hc_run, hrun_job⟩ := hemit
    have hout_mem : Sum.inl (Worker.Out.run run a.lease cfg.attempt_ms w) ∈ (r.state (m_s + 1)).1.outbox := by
      rw [(worker_deliver_state hev_s).2.2.2]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hc_run, rfl⟩)
    obtain ⟨m_out, hm_out, hev_out⟩ := output_taken_steady hfair hsteady (by omega) hout_mem
    obtain ⟨m_in, reply, hm_in, hev_in⟩ := hanswered m_out run a.lease cfg.attempt_ms w (by omega) hev_out
    rw [hrun_job] at hev_in
    obtain ⟨m_del, hm_del, hev_del⟩ := input_delivered hfair hsteady (by omega) hev_in
    have ha_out : a ∉ (ws r (m_del + 1)).running := by
      obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hev_del
      rw [hstate]; simp only [Worker.step, Worker.ran]
      have hfl_ru (s0 : Worker.State) : (Worker.flush (W := W) cfg s0).1.running = s0.running := by
        unfold Worker.flush; split <;> rfl
      have hfr_ru (s0 : Worker.State) : (Worker.flushReady (W := W) cfg s0).1.running = s0.running := by
        unfold Worker.flushReady; split
        · exact hfl_ru _
        · rfl
      split <;> (rw [hfr_ru]; intro hm'; have hf := (List.mem_filter.mp hm').2; simp at hf)
    have hge : m ≤ m_del + 1 := by
      refine Classical.byContradiction fun hlt => ?_
      have hmem := hj₀_spec.2 (m_del + 1) (by omega) (by omega)
      exact ha_out hmem
    exact ⟨m_del + 1, hge, ha_out⟩

/-- A listing tick fires at `m_due` (in the quiet regime): the worker emits `.due horizon lim`
with `0 < lim`, sets `listing := some (c_due.id, horizon)` and `listed := []`, has no waiting
claims at `m_due`, and has `0 < free` after the tick. -/
def ListFires (r : Run cfg q app clients dbcfg start svc event ctxs fcfg)
    (salt₀ : Nat) (horizon : Int64) (m_due : Nat) : Prop :=
  ∃ c_due lim,
    r.label m_due = some (.deliver (.inl (.tick horizon salt₀))) ∧
    Worker.Out.store (W := W) c_due ∈ (Worker.step (W := W) cfg (ws r m_due) (.tick horizon salt₀)).2 ∧
    c_due.request = .due horizon lim ∧
    0 < lim ∧
    (ws r (m_due + 1)).listing = some (c_due.id, horizon) ∧
    (ws r (m_due + 1)).listed = [] ∧
    ((ws r m_due).claims.any fun cl => Worker.waiting cfg (some cl) horizon) = false ∧
    0 < Worker.free cfg (ws r (m_due + 1))

/-- At any step `j ≥ qr.m_quiet`, if `listing` changes, either the new `listing` is `none` (via
`enlisted`) or `ListFires` holds at `j`. -/
private theorem listing_change_cases {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {n₀ salt₀ n : Nat} {horizon : Int64} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (qr : QuietRegime r n₀ salt₀ n horizon)
    {j : Nat} (hj : qr.m_quiet ≤ j)
    (hne : (ws r (j + 1)).listing ≠ (ws r j).listing) :
    (ws r (j + 1)).listing = none ∨ ListFires r salt₀ horizon j := by
  have hj_r : qr.m_ready ≤ j := Nat.le_trans qr.hm_rq hj
  rcases steady_state_eq_or_deliver hsteady qr j hj_r with hsame | ⟨msg, hev⟩
  · exact absurd (congrArg Worker.State.listing hsame) hne
  · obtain ⟨hmem_e, hstate, -, -⟩ := worker_deliver_state hev
    have hfl_li (s0 : Worker.State) : (Worker.flush (W := W) cfg s0).1.listing = s0.listing := by
      unfold Worker.flush; split <;> rfl
    have hfr_li (s0 : Worker.State) : (Worker.flushReady (W := W) cfg s0).1.listing = s0.listing := by
      unfold Worker.flushReady; split
      · exact hfl_li _
      · rfl
    cases msg with
    | ran id lease reply =>
      rw [hstate] at hne; simp only [Worker.step, Worker.ran] at hne
      split at hne <;> (rw [hfr_li] at hne; exact absurd rfl hne)
    | store rep =>
      left
      rw [hstate] at hne ⊢
      simp only [Worker.step, Worker.stored] at hne ⊢
      have hfn_li (s0 : Worker.State) : (Worker.finished cfg s0 rep).1.listing = s0.listing := by
        unfold Worker.finished; split
        · split
          · rfl
          · exact hfr_li _
        · exact hfr_li _
      have hcn_li (s0 : Worker.State) : (Worker.claimNext (W := W) cfg s0).1.listing = s0.listing := by
        unfold Worker.claimNext; split
        · split <;> rfl
        · rfl
      have hcl_li : (Worker.claimed cfg (ws r j) rep).1.listing = (ws r j).listing := by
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
      obtain ⟨ht, hs⟩ := qr.hticks_net j hj_r t salt hmem_e; subst t; subst salt
      let s := ws r j
      let s1 : Worker.State := { Worker.expire cfg s horizon with now_ms := horizon, salt := some salt₀ }
      let s2 : Worker.State := if Worker.waiting cfg s1.finish horizon then s1 else Worker.unsent s1
      let s3 : Worker.State := (Worker.flush (W := W) cfg s2).1
      have hs2_f : s2.listing = s.listing ∧ s2.now_ms = horizon ∧ s2.claims = s1.claims := by
        dsimp only [s2]; split <;> exact ⟨rfl, rfl, rfl⟩
      have hs3_f : s3.listing = s.listing ∧ s3.now_ms = horizon ∧ s3.claims = s1.claims := by
        have hfl_c (s0 : Worker.State) : (Worker.flush (W := W) cfg s0).1.claims = s0.claims := by
          unfold Worker.flush; split <;> rfl
        have hfl_n (s0 : Worker.State) : (Worker.flush (W := W) cfg s0).1.now_ms = s0.now_ms := by
          unfold Worker.flush; split
          · rfl
          · simp [Worker.call]
        exact ⟨(hfl_li s2).trans hs2_f.1, (hfl_n s2).trans hs2_f.2.1, (hfl_c s2).trans hs2_f.2.2⟩
      have hst_eq : ws r (j + 1) = (Worker.list (W := W) cfg s3).1 := by rw [hstate]; rfl
      rw [hst_eq] at hne
      unfold Worker.list at hne
      split at hne
      · exact absurd hs3_f.1 hne
      · next hcond =>
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, decide_eq_true_eq] at hcond
        have hfree_pos : 0 < Worker.free cfg s3 := Nat.pos_of_ne_zero hcond.2
        have hlim_pos : 0 < cfg.spread.val * Worker.free cfg s3 := Nat.mul_pos cfg.spread.property hfree_pos
        let c_due : Db.Call Req := ⟨s3.callId, .due horizon (cfg.spread.val * Worker.free cfg s3)⟩
        have hli_eq : (Worker.list (W := W) cfg s3).1 =
            { (Worker.call (W := W) s3 (.due s3.now_ms (cfg.spread.val * Worker.free cfg s3))).1 with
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
            rw [hcl_eq]; unfold Worker.leased; simp only [decide_eq_true_eq]
            rw [Int64.lt_iff_toInt_lt]
            have h1 : horizon.toInt + cfg.jobs.lease_ms < 2 ^ 63 := by have := hfits.2.2.2.2.2.2; omega
            have h2 : -(2 ^ 63 : Int) ≤ horizon.toInt + cfg.jobs.lease_ms := by have := hfits.1; omega
            have h3 : cfg.jobs.lease_ms < 2 ^ 63 := by have := hfits.1; have := hfits.2.2.2.2.2.2; omega
            have h4 : (horizon + Int64.ofNat cfg.jobs.lease_ms).toInt = horizon.toInt + cfg.jobs.lease_ms := by
              rw [Int64.toInt_add, Int64.toInt_ofNat_of_lt h3]
              exact Int.bmod_eq_of_le (by omega) (by omega)
            rw [h4]; have := hfits.2.2.2.1; omega
          have hcl3 : cl ∈ s3.claims := by rw [hs3_f.2.2]; exact List.mem_filter.mpr ⟨hcl, hleased_h⟩
          have h12 := hcond.1.2; rw [hs3_f.2.1] at h12
          exact (List.any_eq_false.mp h12) cl hcl3
        refine ⟨c_due, cfg.spread.val * Worker.free cfg s3, hev, ?_, rfl, hlim_pos, ?_, ?_, hno_wait_s, ?_⟩
        · simp only [Worker.step, Worker.tick, List.mem_append]; right
          change Worker.Out.store c_due ∈ (Worker.list (W := W) cfg s3).2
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
        · rw [hst_eq, hli_eq]; simp only [Worker.free, Worker.held, Worker.call]; exact hfree_pos

private theorem listing_none_of_enlist_match {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {j : Nat} {rep : Db.Reply (Ans W)}
    (hev : r.label j = some (.deliver (.inl (.store rep))))
    (hmatch : (ws r j).listing.map (·.1) = some rep.id) :
    (ws r (j + 1)).listing = none := by
  obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hev
  rw [hstate]; simp only [Worker.step, Worker.stored]
  have hfl_li (s0 : Worker.State) : (Worker.flush (W := W) cfg s0).1.listing = s0.listing := by
    unfold Worker.flush; split <;> rfl
  have hfr_li (s0 : Worker.State) : (Worker.flushReady (W := W) cfg s0).1.listing = s0.listing := by
    unfold Worker.flushReady; split
    · exact hfl_li _
    · rfl
  have hfn_li (s0 : Worker.State) : (Worker.finished cfg s0 rep).1.listing = s0.listing := by
    unfold Worker.finished; split
    · split
      · rfl
      · exact hfr_li _
    · exact hfr_li _
  have hcn_li (s0 : Worker.State) : (Worker.claimNext (W := W) cfg s0).1.listing = s0.listing := by
    unfold Worker.claimNext; split
    · split <;> rfl
    · rfl
  have hcl_li : (Worker.claimed cfg (ws r j) rep).1.listing = (ws r j).listing := by
    unfold Worker.claimed; split
    · rw [hcn_li]; unfold Worker.started; split <;> rfl
    · rfl
  rw [hfn_li]; unfold Worker.enlisted; rw [hcl_li, hmatch]; simp only [↓reduceIte]; rw [hcn_li]; split <;> rfl

/-- Potential for draining a full worker (`free = 0`) when `enlisted` never fires. -/
def drainPot (s : Worker.State) : Nat :=
  5 * s.listed.length + 4 * s.claims.length + 3 * s.running.length + 2 * s.answers.length + s.sent.length

/-- Starting from any `m ≥ qr.m_quiet`, the worker eventually reaches a state with `0 < free`. -/
private theorem drain_to_free {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    (hfair : Fair r)
    {n₀ salt₀ wait_ms n : Nat} {horizon : Int64} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.label m = some (.input (.inl (.tick t salt))) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.label m = some (.input (.inl (.tick t salt))) → salt ≠ salt₀)
    (hcommits : StoreCommits r n₀ wait_ms) (hanswered : Answered r n₀)
    (qr : QuietRegime r n₀ salt₀ n horizon)
    {m : Nat} (hm : qr.m_quiet ≤ m) :
    ∃ m_free, m ≤ m_free ∧ 0 < Worker.free cfg (ws r m_free) := by
  have hqr_n0 := qr.hm_n0
  have hqr_rq := qr.hm_rq
  refine Classical.byContradiction fun hno_free => ?_
  have hzero : ∀ j, m ≤ j → Worker.free cfg (ws r j) = 0 := by
    intro j hj; have h := mt (fun hpos => ⟨j, hj, hpos⟩) hno_free; omega
  have hex_no_enlist : ∃ m', m ≤ m' ∧
      ∀ j, m' ≤ j → ∀ rep, r.label j = some (.deliver (.inl (.store rep))) →
        (ws r j).listing.map (·.1) ≠ some rep.id := by
    by_cases hex : ∃ m', m ≤ m' ∧ (ws r m').listing = none
    · obtain ⟨m', hm', hnone⟩ := hex
      have hstays : ∀ j, m' ≤ j → (ws r j).listing = none := by
        intro j hj
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
        induction d with
        | zero => exact hnone
        | succ d ih =>
          rw [show m' + (d + 1) = (m' + d) + 1 by omega]
          by_cases heq : (ws r ((m' + d) + 1)).listing = (ws r (m' + d)).listing
          · exact heq.trans (ih (by omega))
          · rcases listing_change_cases hfits hsteady qr (by omega) heq with h0 | hlf
            · exact h0
            · obtain ⟨-, -, -, -, -, -, -, -, -, hpos⟩ := hlf
              have := hzero ((m' + d) + 1) (by omega); omega
      exact ⟨m', hm', fun j hj _ _ => by rw [hstays j hj]; simp⟩
    · exact ⟨m, Nat.le_refl _, fun j hj rep hev hmatch =>
        hex ⟨j + 1, by omega, listing_none_of_enlist_match hev hmatch⟩⟩
  obtain ⟨m', hm', hno_enlist⟩ := hex_no_enlist
  have hfl_pot (s0 : Worker.State) (hfn : s0.finish = none → s0.sent = []) :
      drainPot (Worker.flush (W := W) cfg s0).1 ≤ drainPot s0 := by
    unfold Worker.flush; split
    · exact Nat.le_refl _
    · next hcond =>
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff] at hcond
      have hs0 := hfn (Option.isNone_iff_eq_none.mp hcond.1.2)
      simp only [drainPot, Worker.call, hs0, List.length_nil, List.length_take, List.length_drop]; omega
  have hfr_pot (s0 : Worker.State) (hfn : s0.finish = none → s0.sent = []) :
      drainPot (Worker.flushReady (W := W) cfg s0).1 ≤ drainPot s0 := by
    unfold Worker.flushReady; split
    · exact hfl_pot s0 hfn
    · exact Nat.le_refl _
  have hcn_pot (s0 : Worker.State) :
      drainPot (Worker.claimNext (W := W) cfg s0).1 ≤ drainPot s0 := by
    cases hls : s0.listed with
    | nil => unfold Worker.claimNext; rw [hls]; exact Nat.le_refl _
    | cons id rest =>
      unfold Worker.claimNext; rw [hls]; dsimp only; split
      · simp only [drainPot]; rw [hls]; simp only [List.length_nil, List.length_cons]; omega
      · simp only [drainPot, Worker.call]; rw [hls]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hfin_not_again : ∀ j rep fn, qr.m_quiet ≤ j →
      Sum.inl (Worker.In.store rep) ∈ (r.state j).1.inbox →
      (ws r j).finish = some fn → rep.id = fn.1 → Worker.again rep.result = false := by
    intro j rep fn hj hmem hfn hid
    obtain ⟨-, -, m_f, msg_f, c_f, hmf_r, -, hev_f, hc_f, hcid_f⟩ := qr.hfinish j hj fn hfn
    obtain ⟨-, -, a_f, -, -, -, -, -, -, -, hnet_only⟩ :=
      post_n0_reply_only_committed hfair hsteady hsalt_pos hsalt_pre hcommits
        (by omega) hev_f (qr.hsalt (m_f + 1) (by omega)) hc_f
    rw [hnet_only j rep hmem (hid.trans hcid_f.symm)]; rfl
  have hpot_step : ∀ j, m' ≤ j → drainPot (ws r (j + 1)) ≤ drainPot (ws r j) := by
    intro j hj
    have hj_q : qr.m_quiet ≤ j := by omega
    have hj_r : qr.m_ready ≤ j := by omega
    rcases steady_state_eq_or_deliver hsteady qr j hj_r with hsame | ⟨msg, hev⟩
    · rw [hsame]; exact Nat.le_refl _
    · obtain ⟨hmem_e, hstate, -, -⟩ := worker_deliver_state hev
      rw [hstate]
      let s := ws r j
      have hfn_s : s.finish = none → s.sent = [] := finish_none_sent_nil j
      cases msg with
      | tick t salt =>
        obtain ⟨ht, hs⟩ := qr.hticks_net j hj_r t salt hmem_e; subst t; subst salt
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
            cases fn with | mk fid ft =>
              have hfn_t : ft = horizon := (qr.hfinish j hj_q (fid, ft) (hs1_fn.1.symm.trans hfi)).1
              subst hfn_t; simp [horizon_waiting_true hfits]
        have hfl_le : drainPot (Worker.flush (W := W) cfg s2).1 ≤ drainPot s2 :=
          hfl_pot s2 (by rw [hs2_eq]; exact hfn_s)
        have hli_le : drainPot (Worker.list (W := W) cfg (Worker.flush (W := W) cfg s2).1).1 ≤
            drainPot (Worker.flush (W := W) cfg s2).1 := by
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
        have hcl_fields : (Worker.claimed cfg s rep).1.listing = s.listing ∧
            (Worker.claimed cfg s rep).1.finish = s.finish ∧
            (Worker.claimed cfg s rep).1.sent = s.sent := by
          have hcn_f (s0 : Worker.State) : (Worker.claimNext (W := W) cfg s0).1.listing = s0.listing ∧
              (Worker.claimNext (W := W) cfg s0).1.finish = s0.finish ∧
              (Worker.claimNext (W := W) cfg s0).1.sent = s0.sent := by
            unfold Worker.claimNext; split
            · split <;> exact ⟨rfl, rfl, rfl⟩
            · exact ⟨rfl, rfl, rfl⟩
          unfold Worker.claimed; split
          · next cl0 _ =>
            have hst_f (s0 : Worker.State) (t0 : Int64) :
                (Worker.started (W := W) cfg s0 t0 rep.result).1.listing = s0.listing ∧
                (Worker.started (W := W) cfg s0 t0 rep.result).1.finish = s0.finish ∧
                (Worker.started (W := W) cfg s0 t0 rep.result).1.sent = s0.sent := by
              unfold Worker.started; split <;> exact ⟨rfl, rfl, rfl⟩
            let hf := hst_f { s with claims := s.claims.erase cl0 } cl0.2
            exact ⟨(hcn_f _).1.trans hf.1, (hcn_f _).2.1.trans hf.2.1, (hcn_f _).2.2.trans hf.2.2⟩
          · exact ⟨rfl, rfl, rfl⟩
        have hen_eq : (Worker.enlisted cfg (Worker.claimed cfg s rep).1 rep).1 =
            (Worker.claimed cfg s rep).1 := by
          unfold Worker.enlisted; rw [hcl_fields.1]
          have hne_li : s.listing.map (·.1) ≠ some rep.id := hno_enlist j hj rep hev
          simp only [hne_li, ↓reduceIte]
        rw [hen_eq]
        have hfn_le : drainPot (Worker.finished cfg (Worker.claimed cfg s rep).1 rep).1 ≤
            drainPot (Worker.claimed cfg s rep).1 := by
          unfold Worker.finished; split
          · next hmatch =>
            rw [hcl_fields.2.1] at hmatch
            cases hfi : s.finish with
            | none => rw [hfi] at hmatch; cases hmatch
            | some fn =>
              rw [hfi] at hmatch; simp only [Option.map_some, Option.some.injEq] at hmatch
              rw [hfin_not_again j rep fn hj_q hmem_e hfi hmatch.symm]
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine Nat.le_trans (hfr_pot _ (fun _ => rfl)) ?_
              simp only [drainPot, List.length_nil]; omega
          · exact hfr_pot _ (by rw [hcl_fields.2.1, hcl_fields.2.2]; exact hfn_s)
        have hcl_le : drainPot (Worker.claimed cfg s rep).1 ≤ drainPot s := by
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
  have hpot_mono : ∀ j₁ j₂, m' ≤ j₁ → j₁ ≤ j₂ → drainPot (ws r j₂) ≤ drainPot (ws r j₁) := by
    intro j₁ j₂ hj1 hj2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj2
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      rw [show j₁ + (d + 1) = (j₁ + d) + 1 by omega]
      exact Nat.le_trans (hpot_step (j₁ + d) (by omega)) (ih (by omega))
  have hcontra : ∀ v j, m' ≤ j → drainPot (ws r j) ≤ v → False := by
    intro v
    induction v with
    | zero =>
      intro j hj hle
      have hfree0 := hzero j (by omega)
      have hbm : 0 < cfg.jobs.batch_max := hfits.2.1
      simp only [Worker.free, Worker.held, drainPot] at hfree0 hle; omega
    | succ v ih =>
      intro j hj hle
      have hcase_claims : ∀ k, m' ≤ k → drainPot (ws r k) ≤ v + 1 → (ws r k).claims ≠ [] → False := by
        intro k hk hlek hne
        cases hcl_eq : (ws r k).claims with
        | nil => exact hne hcl_eq
        | cons cl _ =>
          have hcl_mem : cl ∈ (ws r k).claims := by rw [hcl_eq]; exact List.mem_cons_self
          obtain ⟨-, m_c, msg_c, c_c, hmc_r, -, hev_c, hc_c, hcid_c⟩ := qr.hclaims k (by omega) cl hcl_mem
          obtain ⟨m_out, m_ans, a_c, hm_out, hm_ans, -, hev_ans, -, -, -, -⟩ :=
            post_n0_reply_only_committed hfair hsteady hsalt_pos hsalt_pre hcommits
              (by omega) hev_c (qr.hsalt (m_c + 1) (by omega)) hc_c
          obtain ⟨m_del, hm_del, hev_del⟩ := input_delivered hfair hsteady (by omega) hev_ans
          have hcleared := call_cleared_of_emit hsteady hclock hsalt_pos hsalt_post hsalt_pre
            (by omega) hev_c (qr.hsalt (m_c + 1) (by omega)) hc_c (by omega) hev_del
          have hdel_ge : k ≤ m_del + 1 := by
            refine Classical.byContradiction fun hlt => ?_
            exact (hcleared k (by omega)).1 cl hcl_mem hcid_c.symm
          have hex_out : ∃ i, k ≤ i ∧ cl ∉ (ws r i).claims :=
            ⟨m_del + 1, hdel_ge, fun hmem => (hcleared (m_del + 1) (Nat.le_refl _)).1 cl hmem hcid_c.symm⟩
          obtain ⟨i₀, hi₀_spec, hi₀_min⟩ := exists_min hex_out
          have hi₀_gt : k < i₀ := by
            refine Classical.byContradiction fun hle' => ?_
            have := hi₀_spec.1; have : i₀ = k := by omega
            subst this; exact hi₀_spec.2 hcl_mem
          let i := i₀ - 1
          have hi_eq : i + 1 = i₀ := by omega
          have hcl_in_i : cl ∈ (ws r i).claims :=
            Classical.byContradiction fun hnot => hi₀_min i (by omega) ⟨by omega, hnot⟩
          have hcl_out_i1 : cl ∉ (ws r (i + 1)).claims := by rw [hi_eq]; exact hi₀_spec.2
          have hlt_pot : drainPot (ws r (i + 1)) < drainPot (ws r i) := by
            have hi_q : qr.m_quiet ≤ i := by omega
            have hi_r : qr.m_ready ≤ i := by omega
            rcases steady_state_eq_or_deliver hsteady qr i hi_r with hsame | ⟨msg_i, hev_i⟩
            · rw [hsame] at hcl_out_i1; exact absurd hcl_in_i hcl_out_i1
            · obtain ⟨hmem_e, hstate_i, -, -⟩ := worker_deliver_state hev_i
              rw [hstate_i] at hcl_out_i1 ⊢
              let si := ws r i
              have hfn_si : si.finish = none → si.sent = [] := finish_none_sent_nil i
              cases msg_i with
              | ran id lease reply =>
                simp only [Worker.step, Worker.ran] at hcl_out_i1
                have hfl_cl (s0 : Worker.State) : (Worker.flush (W := W) cfg s0).1.claims = s0.claims := by
                  unfold Worker.flush; split <;> rfl
                have hfr_cl (s0 : Worker.State) : (Worker.flushReady (W := W) cfg s0).1.claims = s0.claims := by
                  unfold Worker.flushReady; split
                  · exact hfl_cl _
                  · rfl
                split at hcl_out_i1 <;> (rw [hfr_cl] at hcl_out_i1; exact absurd hcl_in_i hcl_out_i1)
              | tick t salt =>
                obtain ⟨ht, hs⟩ := qr.hticks_net i hi_r t salt hmem_e; subst t; subst salt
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
                    cases fn with | mk fid ft =>
                      have hft : ft = horizon := (qr.hfinish i hi_q (fid, ft) hfi).1
                      subst hft; simp [horizon_waiting_true hfits]
                have hcl_not_s1 : cl ∉ s1.claims := by
                  have hli_cl (s0 : Worker.State) : (Worker.list (W := W) cfg s0).1.claims = s0.claims := by
                    unfold Worker.list; split <;> rfl
                  have hfl_cl (s0 : Worker.State) : (Worker.flush (W := W) cfg s0).1.claims = s0.claims := by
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
                have hli_le : drainPot (Worker.list (W := W) cfg (Worker.flush (W := W) cfg s2).1).1 ≤
                    drainPot (Worker.flush (W := W) cfg s2).1 := by
                  unfold Worker.list; split
                  · exact Nat.le_refl _
                  · simp only [drainPot, Worker.call, List.length_nil]; omega
                have hfl_le : drainPot (Worker.flush (W := W) cfg s2).1 ≤ drainPot s2 :=
                  hfl_pot s2 (by rw [hs2_eq]; exact hfn_si)
                have hs1_lt : drainPot s1 < drainPot si := by
                  simp only [drainPot, s1, Worker.expire] at hlt_cl ⊢; omega
                exact Nat.lt_of_le_of_lt (Nat.le_trans hli_le hfl_le) (by rw [hs2_eq]; exact hs1_lt)
              | store rep =>
                simp only [Worker.step, Worker.stored] at hcl_out_i1 ⊢
                have hfl_cl (s0 : Worker.State) : (Worker.flush (W := W) cfg s0).1.claims = s0.claims := by
                  unfold Worker.flush; split <;> rfl
                have hfr_cl (s0 : Worker.State) : (Worker.flushReady (W := W) cfg s0).1.claims = s0.claims := by
                  unfold Worker.flushReady; split
                  · exact hfl_cl _
                  · rfl
                have hfn_cl (s0 : Worker.State) : (Worker.finished cfg s0 rep).1.claims = s0.claims := by
                  unfold Worker.finished; split
                  · split
                    · rfl
                    · exact hfr_cl _
                  · exact hfr_cl _
                have hcl_fields : (Worker.claimed cfg si rep).1.listing = si.listing ∧
                    (Worker.claimed cfg si rep).1.finish = si.finish ∧
                    (Worker.claimed cfg si rep).1.sent = si.sent := by
                  have hcn_f (s0 : Worker.State) : (Worker.claimNext (W := W) cfg s0).1.listing = s0.listing ∧
                      (Worker.claimNext (W := W) cfg s0).1.finish = s0.finish ∧
                      (Worker.claimNext (W := W) cfg s0).1.sent = s0.sent := by
                    unfold Worker.claimNext; split
                    · split <;> exact ⟨rfl, rfl, rfl⟩
                    · exact ⟨rfl, rfl, rfl⟩
                  unfold Worker.claimed; split
                  · next cl0 _ =>
                    have hst_f (s0 : Worker.State) (t0 : Int64) :
                        (Worker.started (W := W) cfg s0 t0 rep.result).1.listing = s0.listing ∧
                        (Worker.started (W := W) cfg s0 t0 rep.result).1.finish = s0.finish ∧
                        (Worker.started (W := W) cfg s0 t0 rep.result).1.sent = s0.sent := by
                      unfold Worker.started; split <;> exact ⟨rfl, rfl, rfl⟩
                    let hf := hst_f { si with claims := si.claims.erase cl0 } cl0.2
                    exact ⟨(hcn_f _).1.trans hf.1, (hcn_f _).2.1.trans hf.2.1, (hcn_f _).2.2.trans hf.2.2⟩
                  · exact ⟨rfl, rfl, rfl⟩
                have hen_eq : (Worker.enlisted cfg (Worker.claimed cfg si rep).1 rep).1 =
                    (Worker.claimed cfg si rep).1 := by
                  unfold Worker.enlisted; rw [hcl_fields.1]
                  have hne_li : si.listing.map (·.1) ≠ some rep.id := hno_enlist i (by omega) rep hev_i
                  simp only [hne_li, ↓reduceIte]
                rw [hen_eq] at hcl_out_i1 ⊢
                rw [hfn_cl] at hcl_out_i1
                have hfn_le : drainPot (Worker.finished cfg (Worker.claimed cfg si rep).1 rep).1 ≤
                    drainPot (Worker.claimed cfg si rep).1 := by
                  unfold Worker.finished; split
                  · next hmatch =>
                    rw [hcl_fields.2.1] at hmatch
                    cases hfi : si.finish with
                    | none => rw [hfi] at hmatch; cases hmatch
                    | some fn =>
                      rw [hfi] at hmatch; simp only [Option.map_some, Option.some.injEq] at hmatch
                      rw [hfin_not_again i rep fn hi_q hmem_e hfi hmatch.symm]
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      refine Nat.le_trans (hfr_pot _ (fun _ => rfl)) ?_
                      simp only [drainPot, List.length_nil]; omega
                  · exact hfr_pot _ (by rw [hcl_fields.2.1, hcl_fields.2.2]; exact hfn_si)
                unfold Worker.claimed at hcl_out_i1 ⊢
                cases hfind : (ws r i).claims.find? (·.1 == rep.id) with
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
      have hcase_running : ∀ k, m' ≤ k → drainPot (ws r k) ≤ v + 1 → (ws r k).running ≠ [] → False := by
        intro k hk hlek hne
        cases hru_eq : (ws r k).running with
        | nil => exact hne hru_eq
        | cons a _ =>
          have ha_mem : a ∈ (ws r k).running := by rw [hru_eq]; exact List.mem_cons_self
          obtain ⟨m_out, hm_out, ha_out⟩ :=
            running_eventually_removed hfair hfits hsteady hclock hsalt_pos hsalt_post hsalt_pre
              hanswered qr (by omega) ha_mem
          obtain ⟨i₀, hi₀_spec, hi₀_min⟩ := exists_min (P := fun i => k ≤ i ∧ a ∉ (ws r i).running) ⟨m_out, hm_out, ha_out⟩
          have hi₀_gt : k < i₀ := by
            refine Classical.byContradiction fun hle' => ?_
            have := hi₀_spec.1; have : i₀ = k := by omega
            subst this; exact hi₀_spec.2 ha_mem
          let i := i₀ - 1
          have hi_eq : i + 1 = i₀ := by omega
          have ha_in_i : a ∈ (ws r i).running :=
            Classical.byContradiction fun hnot => hi₀_min i (by omega) ⟨by omega, hnot⟩
          have ha_out_i1 : a ∉ (ws r (i + 1)).running := by rw [hi_eq]; exact hi₀_spec.2
          have hlt_pot : drainPot (ws r (i + 1)) < drainPot (ws r i) := by
            have hi_q : qr.m_quiet ≤ i := by omega
            have hi_r : qr.m_ready ≤ i := by omega
            rcases steady_state_eq_or_deliver hsteady qr i hi_r with hsame | ⟨msg_i, hev_i⟩
            · rw [hsame] at ha_out_i1; exact absurd ha_in_i ha_out_i1
            · obtain ⟨hmem_e, hstate_i, -, -⟩ := worker_deliver_state hev_i
              rw [hstate_i] at ha_out_i1 ⊢
              let si := ws r i
              have hfn_si : si.finish = none → si.sent = [] := finish_none_sent_nil i
              cases msg_i with
              | store rep =>
                simp only [Worker.step, Worker.stored] at ha_out_i1
                have hfl_ru (s0 : Worker.State) : (Worker.flush (W := W) cfg s0).1.running = s0.running := by
                  unfold Worker.flush; split <;> rfl
                have hfr_ru (s0 : Worker.State) : (Worker.flushReady (W := W) cfg s0).1.running = s0.running := by
                  unfold Worker.flushReady; split
                  · exact hfl_ru _
                  · rfl
                have hfn_ru (s0 : Worker.State) : (Worker.finished cfg s0 rep).1.running = s0.running := by
                  unfold Worker.finished; split
                  · split
                    · rfl
                    · exact hfr_ru _
                  · exact hfr_ru _
                have hcn_ru (s0 : Worker.State) : (Worker.claimNext (W := W) cfg s0).1.running = s0.running := by
                  unfold Worker.claimNext; split
                  · split <;> rfl
                  · rfl
                have hen_ru (s0 : Worker.State) : (Worker.enlisted cfg s0 rep).1.running = s0.running := by
                  unfold Worker.enlisted; split
                  · rw [hcn_ru]; split <;> rfl
                  · rfl
                rw [hfn_ru, hen_ru] at ha_out_i1
                have hcl_sub : a ∈ (Worker.claimed cfg si rep).1.running := by
                  unfold Worker.claimed; split
                  · rw [hcn_ru]; unfold Worker.started; split
                    · exact List.mem_append_left _ ha_in_i
                    · exact ha_in_i
                  · exact ha_in_i
                exact absurd hcl_sub ha_out_i1
              | tick t salt =>
                obtain ⟨ht, hs⟩ := qr.hticks_net i hi_r t salt hmem_e; subst t; subst salt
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
                    cases fn with | mk fid ft =>
                      have hft : ft = horizon := (qr.hfinish i hi_q (fid, ft) hfi).1
                      subst hft; simp [horizon_waiting_true hfits]
                have ha_not_s1 : a ∉ s1.running := by
                  have hli_ru (s0 : Worker.State) : (Worker.list (W := W) cfg s0).1.running = s0.running := by
                    unfold Worker.list; split <;> rfl
                  have hfl_ru (s0 : Worker.State) : (Worker.flush (W := W) cfg s0).1.running = s0.running := by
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
                have hli_le : drainPot (Worker.list (W := W) cfg (Worker.flush (W := W) cfg s2).1).1 ≤
                    drainPot (Worker.flush (W := W) cfg s2).1 := by
                  unfold Worker.list; split
                  · exact Nat.le_refl _
                  · simp only [drainPot, Worker.call, List.length_nil]; omega
                have hfl_le : drainPot (Worker.flush (W := W) cfg s2).1 ≤ drainPot s2 :=
                  hfl_pot s2 (by rw [hs2_eq]; exact hfn_si)
                have hs1_lt : drainPot s1 < drainPot si := by
                  simp only [drainPot, s1, Worker.expire] at hlt_ru ⊢; omega
                exact Nat.lt_of_le_of_lt (Nat.le_trans hli_le hfl_le) (by rw [hs2_eq]; exact hs1_lt)
              | ran id lease reply =>
                simp only [Worker.step, Worker.ran] at ha_out_i1 ⊢
                have hfl_ru (s0 : Worker.State) : (Worker.flush (W := W) cfg s0).1.running = s0.running := by
                  unfold Worker.flush; split <;> rfl
                have hfr_ru (s0 : Worker.State) : (Worker.flushReady (W := W) cfg s0).1.running = s0.running := by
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
      have hcase_finish : ∀ k fn, m' ≤ k → drainPot (ws r k) ≤ v + 1 → (ws r k).finish = some fn → False := by
        intro k fn hk hlek hfn
        obtain ⟨-, -, m_f, msg_f, c_f, hmf_r, -, hev_f, hc_f, hcid_f⟩ := qr.hfinish k (by omega) fn hfn
        obtain ⟨m_out, m_ans, a_f, hm_out, hm_ans, -, hev_ans, -, -, -, -⟩ :=
          post_n0_reply_only_committed hfair hsteady hsalt_pos hsalt_pre hcommits
            (by omega) hev_f (qr.hsalt (m_f + 1) (by omega)) hc_f
        obtain ⟨m_del, hm_del, hev_del⟩ := input_delivered hfair hsteady (by omega) hev_ans
        have hcleared := call_cleared_of_emit hsteady hclock hsalt_pos hsalt_post hsalt_pre
          (by omega) hev_f (qr.hsalt (m_f + 1) (by omega)) hc_f (by omega) hev_del
        have hdel_ge : k ≤ m_del + 1 := by
          refine Classical.byContradiction fun hlt => ?_
          have hne := (hcleared k (by omega)).2.2
          rw [hfn, hcid_f] at hne; exact hne rfl
        obtain ⟨i₀, hi₀_spec, hi₀_min⟩ := exists_min
          (P := fun i => k ≤ i ∧ (ws r i).finish ≠ some fn)
          ⟨m_del + 1, hdel_ge, fun h => by
            have hne := (hcleared (m_del + 1) (Nat.le_refl _)).2.2
            rw [h, hcid_f] at hne; exact hne rfl⟩
        have hi₀_gt : k < i₀ := by
          refine Classical.byContradiction fun hle' => ?_
          have := hi₀_spec.1; have : i₀ = k := by omega
          subst this; exact hi₀_spec.2 hfn
        let i := i₀ - 1
        have hi_eq : i + 1 = i₀ := by omega
        have hfn_i : (ws r i).finish = some fn :=
          Classical.byContradiction fun hnot => hi₀_min i (by omega) ⟨by omega, hnot⟩
        have hfn_i1 : (ws r (i + 1)).finish ≠ some fn := by rw [hi_eq]; exact hi₀_spec.2
        have hlt_pot : drainPot (ws r (i + 1)) < drainPot (ws r i) := by
          have hi_q : qr.m_quiet ≤ i := by omega
          have hi_r : qr.m_ready ≤ i := by omega
          have hsent_ne : (ws r i).sent ≠ [] := (qr.hfinish i hi_q fn hfn_i).2.1
          rcases steady_state_eq_or_deliver hsteady qr i hi_r with hsame | ⟨msg_i, hev_i⟩
          · rw [hsame] at hfn_i1; exact absurd hfn_i hfn_i1
          · obtain ⟨hmem_e, hstate_i, -, -⟩ := worker_deliver_state hev_i
            rw [hstate_i] at hfn_i1 ⊢
            let si := ws r i
            have hfl_fn (s0 : Worker.State) (hf : s0.finish = some fn) :
                (Worker.flush (W := W) cfg s0).1.finish = some fn := by unfold Worker.flush; simp [hf]
            have hfr_fn (s0 : Worker.State) (hf : s0.finish = some fn) :
                (Worker.flushReady (W := W) cfg s0).1.finish = some fn := by
              unfold Worker.flushReady; split
              · exact hfl_fn s0 hf
              · exact hf
            cases msg_i with
            | ran id lease reply =>
              simp only [Worker.step, Worker.ran] at hfn_i1
              split at hfn_i1 <;> (refine absurd (hfr_fn _ ?_) hfn_i1; exact hfn_i)
            | tick t salt =>
              obtain ⟨ht, hs⟩ := qr.hticks_net i hi_r t salt hmem_e; subst t; subst salt
              simp only [Worker.step, Worker.tick] at hfn_i1
              have hli_fn (s0 : Worker.State) : (Worker.list (W := W) cfg s0).1.finish = s0.finish := by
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
              simp only [Worker.step, Worker.stored] at hfn_i1 ⊢
              have hcl_fields : (Worker.claimed cfg si rep).1.listing = si.listing ∧
                  (Worker.claimed cfg si rep).1.finish = si.finish ∧
                  (Worker.claimed cfg si rep).1.sent = si.sent := by
                have hcn_f (s0 : Worker.State) : (Worker.claimNext (W := W) cfg s0).1.listing = s0.listing ∧
                    (Worker.claimNext (W := W) cfg s0).1.finish = s0.finish ∧
                    (Worker.claimNext (W := W) cfg s0).1.sent = s0.sent := by
                  unfold Worker.claimNext; split
                  · split <;> exact ⟨rfl, rfl, rfl⟩
                  · exact ⟨rfl, rfl, rfl⟩
                unfold Worker.claimed; split
                · next cl0 _ =>
                  have hst_f (s0 : Worker.State) (t0 : Int64) :
                      (Worker.started (W := W) cfg s0 t0 rep.result).1.listing = s0.listing ∧
                      (Worker.started (W := W) cfg s0 t0 rep.result).1.finish = s0.finish ∧
                      (Worker.started (W := W) cfg s0 t0 rep.result).1.sent = s0.sent := by
                    unfold Worker.started; split <;> exact ⟨rfl, rfl, rfl⟩
                  let hf := hst_f { si with claims := si.claims.erase cl0 } cl0.2
                  exact ⟨(hcn_f _).1.trans hf.1, (hcn_f _).2.1.trans hf.2.1, (hcn_f _).2.2.trans hf.2.2⟩
                · exact ⟨rfl, rfl, rfl⟩
              have hen_eq : (Worker.enlisted cfg (Worker.claimed cfg si rep).1 rep).1 =
                  (Worker.claimed cfg si rep).1 := by
                unfold Worker.enlisted; rw [hcl_fields.1]
                have hne_li : si.listing.map (·.1) ≠ some rep.id := hno_enlist i (by omega) rep hev_i
                simp only [hne_li, ↓reduceIte]
              rw [hen_eq] at hfn_i1 ⊢
              have hcl_le : drainPot (Worker.claimed cfg si rep).1 ≤ drainPot si := by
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
                rw [hfin_not_again i rep fn hi_q hmem_e hfn_i hmatch.symm]
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hpos_sent : 0 < (Worker.claimed cfg si rep).1.sent.length := by
                  rw [hcl_fields.2.2]; exact List.length_pos_iff.mpr hsent_ne
                refine Nat.lt_of_le_of_lt (hfr_pot _ (fun _ => rfl)) ?_
                refine Nat.lt_of_lt_of_le ?_ hcl_le
                simp only [drainPot, List.length_nil]; omega
              · exact absurd (hfr_fn _ (hcl_fields.2.1.trans hfn_i)) hfn_i1
        have hpot_i := hpot_mono k i hk (by omega)
        exact ih (i + 1) (by omega) (by omega)
      by_cases hcl : (ws r j).claims ≠ []
      · exact hcase_claims j hj hle hcl
      · by_cases hru : (ws r j).running ≠ []
        · exact hcase_running j hj hle hru
        · cases hfi : (ws r j).finish with
          | some fn => exact hcase_finish j fn hj hle hfi
          | none =>
            obtain ⟨m_in, hm_in, hev_in⟩ := qr.hticks_inf j (by omega)
            obtain ⟨m_tk, hm_tk, hev_tk⟩ := input_delivered hfair hsteady (by omega) hev_in
            have hpot_tk : drainPot (ws r m_tk) ≤ v + 1 :=
              Nat.le_trans (hpot_mono j m_tk hj (by omega)) hle
            by_cases hcl_tk : (ws r m_tk).claims ≠ []
            · exact hcase_claims m_tk (by omega) hpot_tk hcl_tk
            · by_cases hru_tk : (ws r m_tk).running ≠ []
              · exact hcase_running m_tk (by omega) hpot_tk hru_tk
              · cases hfi_tk : (ws r m_tk).finish with
                | some fn => exact hcase_finish m_tk fn (by omega) hpot_tk hfi_tk
                | none =>
                  have hcl0 : (ws r m_tk).claims = [] := Classical.not_not.mp hcl_tk
                  have hru0 : (ws r m_tk).running = [] := Classical.not_not.mp hru_tk
                  have hsent0 : (ws r m_tk).sent = [] := finish_none_sent_nil m_tk hfi_tk
                  have hans_pos : 0 < (ws r m_tk).answers.length := by
                    have hfree0 := hzero m_tk (by omega)
                    have hbm := hfits.2.1
                    simp only [Worker.free, Worker.held, hcl0, hru0, hsent0, List.length_nil] at hfree0
                    omega
                  have hlt_tk : drainPot (ws r (m_tk + 1)) < drainPot (ws r m_tk) := by
                    obtain ⟨-, hstate_tk, -, -⟩ := worker_deliver_state hev_tk
                    rw [hstate_tk]; simp only [Worker.step, Worker.tick]
                    let s := ws r m_tk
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
                    have hli_le : drainPot (Worker.list (W := W) cfg (Worker.flush (W := W) cfg s2).1).1 ≤
                        drainPot (Worker.flush (W := W) cfg s2).1 := by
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
                    dsimp only [s]; rw [hcl0, hru0, hsent0]; simp only [List.length_nil]; omega
                  exact ih (m_tk + 1) (by omega) (by omega)
  exact hcontra (drainPot (ws r m')) m' (Nat.le_refl _) (Nat.le_refl _)

/-- Under `NoOrphanRanFrom r m₁`, from any `m ≥ max qr.m_quiet m₁`, `ListFires` eventually occurs. -/
private theorem reach_list_fires {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    (hfair : Fair r)
    {n₀ salt₀ wait_ms n m₁ : Nat} {horizon : Int64} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.label m = some (.input (.inl (.tick t salt))) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.label m = some (.input (.inl (.tick t salt))) → salt ≠ salt₀)
    (hcommits : StoreCommits r n₀ wait_ms) (hanswered : Answered r n₀)
    (qr : QuietRegime r n₀ salt₀ n horizon)
    (hnoorph : NoOrphanRanFrom r m₁)
    {m : Nat} (hm_q : qr.m_quiet ≤ m) (hm_1 : m₁ ≤ m) :
    ∃ m_due, m ≤ m_due ∧ ListFires r salt₀ horizon m_due := by
  have hqr_n0 := qr.hm_n0
  have hqr_rq := qr.hm_rq
  refine Classical.byContradiction fun hno_lf => ?_
  have hnlf : ∀ j, m ≤ j → ¬ListFires r salt₀ horizon j := fun j hj hlf => hno_lf ⟨j, hj, hlf⟩
  have hex_ma : ∃ m_a, m ≤ m_a ∧
      (∀ j, m_a ≤ j → Worker.waiting cfg (ws r j).listing horizon = false) ∧
      (∀ j, m_a ≤ j → ∀ rep, r.label j = some (.deliver (.inl (.store rep))) →
        (ws r j).listing.map (·.1) ≠ some rep.id) := by
    by_cases hex : ∃ m_a, m ≤ m_a ∧ (ws r m_a).listing = none
    · obtain ⟨m_a, hm_a, hnone⟩ := hex
      have hstays : ∀ j, m_a ≤ j → (ws r j).listing = none := by
        intro j hj
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
        induction d with
        | zero => exact hnone
        | succ d ih =>
          rw [show m_a + (d + 1) = (m_a + d) + 1 by omega]
          by_cases heq : (ws r ((m_a + d) + 1)).listing = (ws r (m_a + d)).listing
          · exact heq.trans (ih (by omega))
          · rcases listing_change_cases hfits hsteady qr (by omega) heq with h0 | hlf
            · exact h0
            · exact absurd hlf (hnlf (m_a + d) (by omega))
      exact ⟨m_a, hm_a, fun j hj => by rw [hstays j hj]; rfl, fun j hj _ _ => by rw [hstays j hj]; simp⟩
    · have hconst : ∀ j, m ≤ j → (ws r j).listing = (ws r m).listing := by
        intro j hj
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
        induction d with
        | zero => rfl
        | succ d ih =>
          rw [show m + (d + 1) = (m + d) + 1 by omega]
          by_cases heq : (ws r ((m + d) + 1)).listing = (ws r (m + d)).listing
          · exact heq.trans (ih (by omega))
          · rcases listing_change_cases hfits hsteady qr (by omega) heq with h0 | hlf
            · exact absurd ⟨(m + d) + 1, by omega, h0⟩ hex
            · exact absurd hlf (hnlf (m + d) (by omega))
      have hnot_wait : Worker.waiting cfg (ws r m).listing horizon = false := by
        cases hli : (ws r m).listing with
        | none => rfl
        | some li =>
          cases hw : Worker.waiting cfg (some li) horizon with
          | false => rfl
          | true =>
            exfalso
            obtain ⟨-, m_l, msg_l, c_l, hml_r, -, hev_l, hc_l, hcid_l⟩ := qr.hlisting m hm_q li hli hw
            obtain ⟨m_out, m_ans, a_l, hm_out, hm_ans, -, hev_ans, -, -, -, -⟩ :=
              post_n0_reply_only_committed hfair hsteady hsalt_pos hsalt_pre hcommits
                (by omega) hev_l (qr.hsalt (m_l + 1) (by omega)) hc_l
            obtain ⟨m_del, hm_del, hev_del⟩ := input_delivered hfair hsteady (by omega) hev_ans
            have hcleared := call_cleared_of_emit hsteady hclock hsalt_pos hsalt_post hsalt_pre
              (by omega) hev_l (qr.hsalt (m_l + 1) (by omega)) hc_l (by omega) hev_del
            have hdel_ge : m ≤ m_del + 1 := by
              refine Classical.byContradiction fun hlt => ?_
              have hne := (hcleared m (by omega)).2.1
              rw [hli, hcid_l] at hne; exact hne rfl
            have hsame := hconst (m_del + 1) hdel_ge
            have hne := (hcleared (m_del + 1) (Nat.le_refl _)).2.1
            rw [hsame, hli, hcid_l] at hne; exact hne rfl
      exact ⟨m, Nat.le_refl _, fun j hj => by rw [hconst j hj]; exact hnot_wait,
        fun j hj rep hev hmatch => hex ⟨j + 1, by omega, listing_none_of_enlist_match hev hmatch⟩⟩
  obtain ⟨m_a, hm_a, hwait_false, hno_enlist⟩ := hex_ma
  let psi (s : Worker.State) : Nat := 2 * s.listed.length + s.claims.length
  have hpsi_step : ∀ j, m_a ≤ j → psi (ws r (j + 1)) ≤ psi (ws r j) := by
    intro j hj
    rcases steady_state_eq_or_deliver hsteady qr j (by omega) with hsame | ⟨msg, hev⟩
    · rw [hsame]; exact Nat.le_refl _
    · obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hev
      rw [hstate]
      let s := ws r j
      have hfl_p (s0 : Worker.State) : psi (Worker.flush (W := W) cfg s0).1 = psi s0 := by
        unfold Worker.flush; split <;> rfl
      have hfr_p (s0 : Worker.State) : psi (Worker.flushReady (W := W) cfg s0).1 = psi s0 := by
        unfold Worker.flushReady; split
        · exact hfl_p _
        · rfl
      cases msg with
      | ran _ _ _ => simp only [Worker.step, Worker.ran]; split <;> (rw [hfr_p]; exact Nat.le_refl _)
      | tick t salt =>
        simp only [Worker.step, Worker.tick]
        have hli_p (s0 : Worker.State) : psi (Worker.list (W := W) cfg s0).1 ≤ psi s0 := by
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
        have hfn_p (s0 : Worker.State) : psi (Worker.finished cfg s0 rep).1 = psi s0 := by
          unfold Worker.finished; split
          · split
            · rfl
            · exact hfr_p _
          · exact hfr_p _
        have hcl_li : (Worker.claimed cfg s rep).1.listing = s.listing := by
          have hcn_li (s0 : Worker.State) : (Worker.claimNext (W := W) cfg s0).1.listing = s0.listing := by
            unfold Worker.claimNext; split
            · split <;> rfl
            · rfl
          unfold Worker.claimed; split
          · rw [hcn_li]; unfold Worker.started; split <;> rfl
          · rfl
        have hen_eq : (Worker.enlisted cfg (Worker.claimed cfg s rep).1 rep).1 =
            (Worker.claimed cfg s rep).1 := by
          unfold Worker.enlisted; rw [hcl_li]
          have hne_li : s.listing.map (·.1) ≠ some rep.id := hno_enlist j hj rep hev
          simp only [hne_li, ↓reduceIte]
        rw [hfn_p, hen_eq]
        have hcn_p (s0 : Worker.State) : psi (Worker.claimNext (W := W) cfg s0).1 ≤ psi s0 := by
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
  have hpsi_mono : ∀ j₁ j₂, m_a ≤ j₁ → j₁ ≤ j₂ → psi (ws r j₂) ≤ psi (ws r j₁) := by
    intro j₁ j₂ hj1 hj2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj2
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      rw [show j₁ + (d + 1) = (j₁ + d) + 1 by omega]
      exact Nat.le_trans (hpsi_step (j₁ + d) (by omega)) (ih (by omega))
  have hex_mb : ∃ m_b, m_a ≤ m_b ∧ (ws r m_b).claims = [] := by
    have haux : ∀ v k, m_a ≤ k → psi (ws r k) ≤ v → ∃ m_b, k ≤ m_b ∧ (ws r m_b).claims = [] := by
      intro v
      induction v with
      | zero =>
        intro k _ hle
        exact ⟨k, Nat.le_refl _, List.eq_nil_of_length_eq_zero (by simp only [psi] at hle; omega)⟩
      | succ v ih =>
        intro k hk hle
        cases hcl_eq : (ws r k).claims with
        | nil => exact ⟨k, Nat.le_refl _, hcl_eq⟩
        | cons cl _ =>
          have hcl_mem : cl ∈ (ws r k).claims := by rw [hcl_eq]; exact List.mem_cons_self
          obtain ⟨-, m_c, msg_c, c_c, hmc_r, -, hev_c, hc_c, hcid_c⟩ := qr.hclaims k (by omega) cl hcl_mem
          obtain ⟨m_out, m_ans, a_c, hm_out, hm_ans, -, hev_ans, -, -, -, -⟩ :=
            post_n0_reply_only_committed hfair hsteady hsalt_pos hsalt_pre hcommits
              (by omega) hev_c (qr.hsalt (m_c + 1) (by omega)) hc_c
          obtain ⟨m_del, hm_del, hev_del⟩ := input_delivered hfair hsteady (by omega) hev_ans
          have hcleared := call_cleared_of_emit hsteady hclock hsalt_pos hsalt_post hsalt_pre
            (by omega) hev_c (qr.hsalt (m_c + 1) (by omega)) hc_c (by omega) hev_del
          have hdel_ge : k ≤ m_del + 1 := by
            refine Classical.byContradiction fun hlt => ?_
            exact (hcleared k (by omega)).1 cl hcl_mem hcid_c.symm
          obtain ⟨i₀, hi₀_spec, hi₀_min⟩ := exists_min
            (P := fun i => k ≤ i ∧ cl ∉ (ws r i).claims)
            ⟨m_del + 1, hdel_ge, fun hmem => (hcleared (m_del + 1) (Nat.le_refl _)).1 cl hmem hcid_c.symm⟩
          have hi₀_gt : k < i₀ := by
            refine Classical.byContradiction fun hle' => ?_
            have := hi₀_spec.1; have : i₀ = k := by omega
            subst this; exact hi₀_spec.2 hcl_mem
          let i := i₀ - 1
          have hi_eq : i + 1 = i₀ := by omega
          have hcl_in_i : cl ∈ (ws r i).claims :=
            Classical.byContradiction fun hnot => hi₀_min i (by omega) ⟨by omega, hnot⟩
          have hcl_out_i1 : cl ∉ (ws r (i + 1)).claims := by rw [hi_eq]; exact hi₀_spec.2
          have hlt_psi : psi (ws r (i + 1)) < psi (ws r i) := by
            rcases steady_state_eq_or_deliver hsteady qr i (by omega) with hsame | ⟨msg_i, hev_i⟩
            · rw [hsame] at hcl_out_i1; exact absurd hcl_in_i hcl_out_i1
            · obtain ⟨-, hstate_i, -, -⟩ := worker_deliver_state hev_i
              rw [hstate_i] at hcl_out_i1 ⊢
              let si := ws r i
              have hfl_cl (s0 : Worker.State) : (Worker.flush (W := W) cfg s0).1.claims = s0.claims := by
                unfold Worker.flush; split <;> rfl
              have hfr_cl (s0 : Worker.State) : (Worker.flushReady (W := W) cfg s0).1.claims = s0.claims := by
                unfold Worker.flushReady; split
                · exact hfl_cl _
                · rfl
              have hfl_p (s0 : Worker.State) : psi (Worker.flush (W := W) cfg s0).1 = psi s0 := by
                unfold Worker.flush; split <;> rfl
              have hfr_p (s0 : Worker.State) : psi (Worker.flushReady (W := W) cfg s0).1 = psi s0 := by
                unfold Worker.flushReady; split
                · exact hfl_p _
                · rfl
              cases msg_i with
              | ran _ _ _ =>
                simp only [Worker.step, Worker.ran] at hcl_out_i1
                split at hcl_out_i1 <;> (rw [hfr_cl] at hcl_out_i1; exact absurd hcl_in_i hcl_out_i1)
              | tick t salt =>
                simp only [Worker.step, Worker.tick] at hcl_out_i1 ⊢
                have hli_cl (s0 : Worker.State) : (Worker.list (W := W) cfg s0).1.claims = s0.claims := by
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
                have hli_p (s0 : Worker.State) : psi (Worker.list (W := W) cfg s0).1 ≤ psi s0 := by
                  unfold Worker.list; split
                  · exact Nat.le_refl _
                  · simp only [psi, Worker.call, List.length_nil]; omega
                refine Nat.lt_of_le_of_lt (hli_p _) ?_
                rw [hfl_p]
                split
                · simp only [psi, Worker.expire] at hlt_cl ⊢; dsimp only [si] at hlt_cl; omega
                · simp only [psi, Worker.unsent, Worker.expire] at hlt_cl ⊢; dsimp only [si] at hlt_cl; omega
              | store rep =>
                simp only [Worker.step, Worker.stored] at hcl_out_i1 ⊢
                have hfn_cl (s0 : Worker.State) : (Worker.finished cfg s0 rep).1.claims = s0.claims := by
                  unfold Worker.finished; split
                  · split
                    · rfl
                    · exact hfr_cl _
                  · exact hfr_cl _
                have hfn_p (s0 : Worker.State) : psi (Worker.finished cfg s0 rep).1 = psi s0 := by
                  unfold Worker.finished; split
                  · split
                    · rfl
                    · exact hfr_p _
                  · exact hfr_p _
                have hcl_li : (Worker.claimed cfg si rep).1.listing = si.listing := by
                  have hcn_li (s0 : Worker.State) : (Worker.claimNext (W := W) cfg s0).1.listing = s0.listing := by
                    unfold Worker.claimNext; split
                    · split <;> rfl
                    · rfl
                  unfold Worker.claimed; split
                  · rw [hcn_li]; unfold Worker.started; split <;> rfl
                  · rfl
                have hen_eq : (Worker.enlisted cfg (Worker.claimed cfg si rep).1 rep).1 =
                    (Worker.claimed cfg si rep).1 := by
                  unfold Worker.enlisted; rw [hcl_li]
                  have hne_li : si.listing.map (·.1) ≠ some rep.id := hno_enlist i (by omega) rep hev_i
                  simp only [hne_li, ↓reduceIte]
                dsimp only [si] at hen_eq
                rw [hfn_cl, hen_eq] at hcl_out_i1
                rw [hfn_p, hen_eq]
                have hcn_p (s0 : Worker.State) : psi (Worker.claimNext (W := W) cfg s0).1 ≤ psi s0 := by
                  cases hls : s0.listed with
                  | nil => unfold Worker.claimNext; rw [hls]; exact Nat.le_refl _
                  | cons id rest =>
                    unfold Worker.claimNext; rw [hls]; dsimp only; split
                    · simp only [psi]; rw [hls]; simp only [List.length_nil, List.length_cons]; omega
                    · simp only [psi, Worker.call]; rw [hls]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
                unfold Worker.claimed at hcl_out_i1 ⊢
                cases hfind : (ws r i).claims.find? (·.1 == rep.id) with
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
    exact haux (psi (ws r m_a)) m_a (Nat.le_refl _) (Nat.le_refl _)
  obtain ⟨m_b, hm_b, hclaims_nil_mb⟩ := hex_mb
  have hclaims_nil : ∀ j, m_b ≤ j → (ws r j).claims = [] := by
    intro j hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    induction d with
    | zero => exact hclaims_nil_mb
    | succ d ih =>
      have ih' := ih (by omega)
      rw [show m_b + (d + 1) = (m_b + d) + 1 by omega]
      rcases steady_state_eq_or_deliver hsteady qr (m_b + d) (by omega) with hsame | ⟨msg, hev⟩
      · rw [hsame]; exact ih'
      · obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hev
        rw [hstate]
        have hfl_cl (s0 : Worker.State) : (Worker.flush (W := W) cfg s0).1.claims = s0.claims := by
          unfold Worker.flush; split <;> rfl
        have hfr_cl (s0 : Worker.State) : (Worker.flushReady (W := W) cfg s0).1.claims = s0.claims := by
          unfold Worker.flushReady; split
          · exact hfl_cl _
          · rfl
        cases msg with
        | ran _ _ _ => simp only [Worker.step, Worker.ran]; split <;> (rw [hfr_cl]; exact ih')
        | tick t salt =>
          simp only [Worker.step, Worker.tick]
          have hli_cl (s0 : Worker.State) : (Worker.list (W := W) cfg s0).1.claims = s0.claims := by
            unfold Worker.list; split <;> rfl
          rw [hli_cl, hfl_cl]
          split <;> simp [Worker.unsent, Worker.expire, ih']
        | store rep =>
          simp only [Worker.step, Worker.stored]
          have hfn_cl (s0 : Worker.State) : (Worker.finished cfg s0 rep).1.claims = s0.claims := by
            unfold Worker.finished; split
            · split
              · rfl
              · exact hfr_cl _
            · exact hfr_cl _
          have hcl_eq : (Worker.claimed cfg (ws r (m_b + d)) rep).1 = ws r (m_b + d) := by
            unfold Worker.claimed; rw [ih']; rfl
          have hen_eq : (Worker.enlisted cfg (ws r (m_b + d)) rep).1 = ws r (m_b + d) := by
            unfold Worker.enlisted
            have hne_li := hno_enlist (m_b + d) (by omega) rep hev
            simp only [hne_li, ↓reduceIte]
          rw [hfn_cl, hcl_eq, hen_eq]; exact ih'
  obtain ⟨m_c, hm_c, hfree_mc⟩ :=
    drain_to_free hfair hfits hsteady hclock hsalt_pos hsalt_post hsalt_pre hcommits hanswered qr (by omega : qr.m_quiet ≤ m_b)
  have hheld_mono : ∀ j, m_c ≤ j → Worker.held (ws r (j + 1)) ≤ Worker.held (ws r j) := by
    intro j hj
    rcases steady_state_eq_or_deliver hsteady qr j (by omega) with hsame | ⟨msg, hev⟩
    · rw [hsame]; exact Nat.le_refl _
    · obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hev
      rw [hstate]
      let s := ws r j
      cases msg with
      | tick t salt =>
        simp only [Worker.step, Worker.tick]
        rw [Worker.list_held]
        refine Nat.le_trans (Worker.flush_held cfg _) ?_
        have hr := List.length_filter_le (fun a : Worker.Attempt => Worker.leased cfg t a.since_ms) s.running
        have hc := List.length_filter_le (fun c : Nat × Int64 => Worker.leased cfg t c.2) s.claims
        split
        · simp only [Worker.held, Worker.expire]; dsimp only [s] at hr hc; omega
        · rw [Worker.unsent_held]; simp only [Worker.held, Worker.expire]; dsimp only [s] at hr hc; omega
      | store rep =>
        simp only [Worker.step, Worker.stored]
        have hcl_eq : (Worker.claimed cfg s rep).1 = s := by
          unfold Worker.claimed; rw [hclaims_nil j (by omega)]; rfl
        have hen_eq : (Worker.enlisted cfg s rep).1 = s := by
          unfold Worker.enlisted
          have hne_li : s.listing.map (·.1) ≠ some rep.id := hno_enlist j (by omega) rep hev
          simp only [hne_li, ↓reduceIte]
        rw [hcl_eq, hen_eq]
        exact Worker.finished_held cfg s rep
      | ran id lease reply =>
        simp only [Worker.step, Worker.ran]
        obtain ⟨a, ha_mem, ha_id, ha_le⟩ := hnoorph j id lease reply (by omega) hev
        have hlt_ru : (s.running.filter fun x => !(x.id = id ∧ x.lease = lease)).length < s.running.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨a, ha_mem, by simp [ha_id, ha_le]⟩
        split
        · refine Nat.le_trans (Worker.flushReady_held cfg _) ?_
          simp only [Worker.held]; dsimp only [s] at hlt_ru; omega
        · refine Nat.le_trans (Worker.flushReady_held cfg _) ?_
          simp only [Worker.held, List.length_append, List.length_singleton]; dsimp only [s] at hlt_ru; omega
  have hfree_pos : ∀ j, m_c ≤ j → 0 < Worker.free cfg (ws r j) := by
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
  obtain ⟨m_tk, hm_tk, hev_tk⟩ := input_delivered hfair hsteady (by omega) hev_in
  have hlf_tk : ListFires r salt₀ horizon m_tk := by
    obtain ⟨-, hstate_tk, -, -⟩ := worker_deliver_state hev_tk
    let s := ws r m_tk
    let s1 : Worker.State := { Worker.expire cfg s horizon with now_ms := horizon, salt := some salt₀ }
    let s2 : Worker.State := if Worker.waiting cfg s1.finish horizon then s1 else Worker.unsent s1
    let s3 : Worker.State := (Worker.flush (W := W) cfg s2).1
    have hcl_s : s.claims = [] := hclaims_nil m_tk (by omega)
    have hwait_s : Worker.waiting cfg s.listing horizon = false := hwait_false m_tk (by omega)
    have hfree_s : 0 < Worker.free cfg s := hfree_pos m_tk (by omega)
    have hs3_f : s3.listing = s.listing ∧ s3.now_ms = horizon ∧ s3.claims = [] ∧ 0 < Worker.free cfg s3 := by
      have hfl_li (s0 : Worker.State) : (Worker.flush (W := W) cfg s0).1.listing = s0.listing := by
        unfold Worker.flush; split <;> rfl
      have hfl_cl (s0 : Worker.State) : (Worker.flush (W := W) cfg s0).1.claims = s0.claims := by
        unfold Worker.flush; split <;> rfl
      have hfl_n (s0 : Worker.State) : (Worker.flush (W := W) cfg s0).1.now_ms = s0.now_ms := by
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
      have hs3_held : Worker.held s3 ≤ Worker.held s := Nat.le_trans (Worker.flush_held cfg s2) hs2_held
      refine ⟨(hfl_li s2).trans hs2_f.1, (hfl_n s2).trans hs2_f.2.1, (hfl_cl s2).trans hs2_f.2.2, ?_⟩
      simp only [Worker.free] at hfree_s ⊢; omega
    have hcond : (Worker.waiting cfg s3.listing s3.now_ms ||
        s3.claims.any (fun c => Worker.waiting cfg (some c) s3.now_ms) ||
        decide (Worker.free cfg s3 = 0)) = false := by
      rw [hs3_f.1, hs3_f.2.1, hs3_f.2.2.1, hwait_s]
      have hne0 : Worker.free cfg s3 ≠ 0 := Nat.ne_of_gt hs3_f.2.2.2
      simp [hne0]
    let c_due : Db.Call Req := ⟨s3.callId, .due horizon (cfg.spread.val * Worker.free cfg s3)⟩
    have hno_wait_claims : ((ws r m_tk).claims.any fun cl => Worker.waiting cfg (some cl) horizon) = false := by
      have : (ws r m_tk).claims = [] := hcl_s; rw [this]; rfl
    refine ⟨c_due, cfg.spread.val * Worker.free cfg s3, hev_tk, ?_, rfl,
      Nat.mul_pos cfg.spread.property hs3_f.2.2.2, ?_, ?_, hno_wait_claims, ?_⟩
    · simp only [Worker.step, Worker.tick, List.mem_append]; right
      change Worker.Out.store c_due ∈ (Worker.list (W := W) cfg s3).2
      unfold Worker.list; rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte, Worker.call, hs3_f.2.1, List.mem_singleton]; rfl
    · rw [hstate_tk]
      change (Worker.list (W := W) cfg s3).1.listing = some (c_due.id, horizon)
      unfold Worker.list; rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte, hs3_f.2.1]; rfl
    · rw [hstate_tk]
      change (Worker.list (W := W) cfg s3).1.listed = []
      unfold Worker.list; rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [hstate_tk]
      change 0 < Worker.free cfg (Worker.list (W := W) cfg s3).1
      unfold Worker.list; rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte, Worker.free, Worker.held, Worker.call]
      exact hs3_f.2.2.2
  exact hnlf m_tk (by omega) hlf_tk

/-- Bundle describing one complete listing cycle: fired at `m_due`, observed at `m_out_due`,
committed at `m_ans_due` with `.due ids`, and delivered at `m_del`. -/
structure ListingCycle (r : Run cfg q app clients dbcfg start svc event ctxs fcfg)
    (salt₀ : Nat) (horizon : Int64) (m_start : Nat) where
  m_due : Nat
  m_out_due : Nat
  m_ans_due : Nat
  m_del : Nat
  c_due : Db.Call Req
  lim : Nat
  ids : List Int64
  hm_due : m_start ≤ m_due
  hm_out : m_due < m_out_due
  hm_ans : m_out_due < m_ans_due
  hm_del : m_ans_due < m_del
  hev_due : r.label m_due = some (.deliver (.inl (.tick horizon salt₀)))
  hc_due : Worker.Out.store (W := W) c_due ∈ (Worker.step (W := W) cfg (ws r m_due) (.tick horizon salt₀)).2
  hreq_due : c_due.request = .due horizon lim
  hlim_pos : 0 < lim
  hev_out : r.label m_out_due = some (.output (.inl (.store c_due)))
  hev_ans : r.label m_ans_due = some (.input (.inl (.store ⟨c_due.id, .committed (.due ids)⟩)))
  hgone_out : ∀ w ∈ (storeAt r m_out_due).worlds, Gone (2 * c_due.id) w
  huniq_out : ∀ j c', m_out_due < j → r.label j = some (.output (.inl (.store c'))) → c'.id ≠ c_due.id
  hno_rep : ∀ j rep, j < m_ans_due → r.label j = some (.input (.inl (.store rep))) → rep.id ≠ c_due.id
  hlisting_due : (ws r (m_due + 1)).listing = some (c_due.id, horizon)
  hlisted_due : (ws r (m_due + 1)).listed = []
  hno_wait_claims : ((ws r m_due).claims.any fun cl => Worker.waiting cfg (some cl) horizon) = false
  hev_del : r.label m_del = some (.deliver (.inl (.store ⟨c_due.id, .committed (.due ids)⟩)))
  hlisting_del : (ws r m_del).listing = some (c_due.id, horizon)
  hlisted_del : (ws r m_del).listed = []
  hclaims_del : (ws r m_del).claims = []
  hfree_del : 0 < Worker.free cfg (ws r m_del)
  hturn_del : (ws r m_del).turn = (ws r m_due).turn
  hlisting_after : (ws r (m_del + 1)).listing = none
  hturn_after : (ws r (m_del + 1)).turn = (ws r m_due).turn + 1

/-- Complete a `ListFires` event at `m_due ≥ max qr.m_quiet m₁` into a full `ListingCycle`. -/
private theorem complete_listing_cycle {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    (hfair : Fair r)
    {n₀ salt₀ wait_ms n m₁ m_start m_due : Nat} {horizon : Int64}
    (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hsalt_pos : 0 < salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.label m = some (.input (.inl (.tick t salt))) → salt ≠ salt₀)
    (hcommits : StoreCommits r n₀ wait_ms)
    (qr : QuietRegime r n₀ salt₀ n horizon)
    (hnoorph : NoOrphanRanFrom r m₁)
    (hm_start : m_start ≤ m_due) (hm_q : qr.m_quiet ≤ m_due) (hm_1 : m₁ ≤ m_due)
    (hlf : ListFires r salt₀ horizon m_due) :
    ∃ lc : ListingCycle r salt₀ horizon m_start, lc.m_due = m_due := by
  obtain ⟨c_due, lim, hev_due, hc_due, hreq_due, hlim_pos,
    hlisting_due, hlisted_due, hno_wait_claims, hfree_due⟩ := hlf
  have hqr_n0 := qr.hm_n0
  have hqr_rq := qr.hm_rq
  have hdue_n0 : n₀ ≤ m_due := by omega
  have hdue_r : qr.m_ready ≤ m_due := by omega
  obtain ⟨m_out_due, m_ans_due, a_due, hm_out, hm_ans, hev_out, hev_ans,
    hgone_out, huniq_out, huniq_in, hnet_only⟩ :=
    post_n0_reply_only_committed hfair hsteady hsalt_pos hsalt_pre hcommits
      hdue_n0 hev_due (qr.hsalt (m_due + 1) (by omega)) hc_due
  have ha_due : ∃ ids, a_due = .due ids := by
    have hpost := committed_call_post hm_ans hev_out hgone_out huniq_out hev_ans
      (P := fun a _ => ∃ ids, a = .inr (.due ids))
      (fun w ctx a db' hrun _ => by
        simp only [hreq_due, Worker.handler, beside, Queue.handler, Query.txn_map] at hrun
        obtain ⟨b, hb, rfl⟩ := Queue.run_map _ _ hrun
        obtain ⟨ids, _, rfl⟩ := Queue.run_map _ _ hb
        exact ⟨ids, rfl⟩)
      (fun _ _ _ hp _ => hp) (fun _ _ _ _ hp _ => hp) (fun _ _ _ hp => hp)
    cases hw : (storeAt r (m_ans_due + 1)).worlds with
    | nil => exact absurd hw (store_worlds_ne_nil r (m_ans_due + 1))
    | cons w _ =>
      obtain ⟨ids, hEq⟩ := hpost.1 w (hw ▸ List.mem_cons_self)
      exact ⟨ids, Sum.inr.inj hEq⟩
  obtain ⟨ids, rfl⟩ := ha_due
  have hno_rep : ∀ j rep, j < m_ans_due → r.label j = some (.input (.inl (.store rep))) → rep.id ≠ c_due.id :=
    fun j rep hlt hevj hid => by have := (huniq_in j rep hevj hid).1; omega
  obtain ⟨m_del0, hm_del0, hev_del0⟩ := input_delivered hfair hsteady (by omega) hev_ans
  have hex_del : ∃ j, m_due + 1 ≤ j ∧ ∃ rep, r.label j = some (.deliver (.inl (.store rep))) ∧ rep.id = c_due.id :=
    ⟨m_del0, by omega, ⟨c_due.id, .committed (.due ids)⟩, hev_del0, rfl⟩
  obtain ⟨m_del, hm_del_spec, hm_del_min⟩ := exists_min hex_del
  obtain ⟨rep_del, hev_del_raw, hrep_id⟩ := hm_del_spec.2
  have hnet_no_before : ∀ j, j ≤ m_ans_due → ∀ rep, Sum.inl (Worker.In.store rep) ∈ (r.state j).1.inbox → rep.id ≠ c_due.id := by
    intro j
    induction j with
    | zero =>
      intro _ rep hm
      have h0 := r.init; simp only [WorldSpec, Process.withOutside] at h0
      rw [h0] at hm; cases hm
    | succ j ih =>
      intro hj rep hmem
      rcases inbox_mem_prev hmem with hprev | hevx
      · exact ih (by omega) rep hprev
      · exact hno_rep j rep (by omega) hevx
  have hm_ans_lt_del : m_ans_due < m_del := by
    refine Classical.byContradiction fun hle => ?_
    exact hnet_no_before m_del (by omega) rep_del (worker_deliver_state hev_del_raw).1 hrep_id
  have hrep_eq : rep_del = ⟨c_due.id, .committed (.due ids)⟩ := by
    have hres_eq := hnet_only m_del rep_del (worker_deliver_state hev_del_raw).1 hrep_id
    cases rep_del; dsimp only at hrep_id hres_eq; subst hrep_id; rw [hres_eq]
  have hev_del : r.label m_del = some (.deliver (.inl (.store ⟨c_due.id, .committed (.due ids)⟩))) := by
    rw [← hrep_eq]; exact hev_del_raw
  have hclaims_due : (ws r m_due).claims = [] := by
    cases hc : (ws r m_due).claims with
    | nil => rfl
    | cons cl _ =>
      have hmem : cl ∈ (ws r m_due).claims := by rw [hc]; exact List.mem_cons_self
      have hcl_t := (qr.hclaims m_due hm_q cl hmem).1
      have hw_cl : Worker.waiting cfg (some cl) horizon = true := by
        cases cl with | mk cid ct => dsimp only at hcl_t; subst hcl_t; exact horizon_waiting_true hfits
      have hany : ((ws r m_due).claims.any fun cl => Worker.waiting cfg (some cl) horizon) = true :=
        List.any_eq_true.mpr ⟨cl, hmem, hw_cl⟩
      rw [hno_wait_claims] at hany; cases hany
  have hclaims_due1 : (ws r (m_due + 1)).claims = [] ∧ (ws r (m_due + 1)).turn = (ws r m_due).turn := by
    obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hev_due
    rw [hstate]; simp only [Worker.step, Worker.tick]
    have hli_f (s0 : Worker.State) : (Worker.list (W := W) cfg s0).1.claims = s0.claims ∧
        (Worker.list (W := W) cfg s0).1.turn = s0.turn := by unfold Worker.list; split <;> exact ⟨rfl, rfl⟩
    have hfl_f (s0 : Worker.State) : (Worker.flush (W := W) cfg s0).1.claims = s0.claims ∧
        (Worker.flush (W := W) cfg s0).1.turn = s0.turn := by unfold Worker.flush; split <;> exact ⟨rfl, rfl⟩
    rw [(hli_f _).1, (hli_f _).2, (hfl_f _).1, (hfl_f _).2]
    split <;> simp [Worker.unsent, Worker.expire, hclaims_due]
  have hstay : ∀ j, m_due + 1 ≤ j → j ≤ m_del →
      (ws r j).listing = some (c_due.id, horizon) ∧
      (ws r j).listed = [] ∧
      (ws r j).claims = [] ∧
      (ws r j).turn = (ws r m_due).turn ∧
      0 < Worker.free cfg (ws r j) := by
    intro j hj1 hj2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj1
    induction d with
    | zero => exact ⟨hlisting_due, hlisted_due, hclaims_due1.1, hclaims_due1.2, hfree_due⟩
    | succ d ih =>
      have ih' := ih (by omega) (by omega)
      rw [show (m_due + 1) + (d + 1) = ((m_due + 1) + d) + 1 by omega]
      let k := (m_due + 1) + d
      have hk_lt_del : k < m_del := by omega
      rcases steady_state_eq_or_deliver hsteady qr k (by omega) with hsame | ⟨msg_k, hev_k⟩
      · rw [hsame]; exact ih'
      · obtain ⟨hmem_e, hstate_k, -, -⟩ := worker_deliver_state hev_k
        rw [hstate_k]
        let sk := ws r k
        have hfl_f (s0 : Worker.State) : (Worker.flush (W := W) cfg s0).1.listing = s0.listing ∧
            (Worker.flush (W := W) cfg s0).1.listed = s0.listed ∧
            (Worker.flush (W := W) cfg s0).1.claims = s0.claims ∧
            (Worker.flush (W := W) cfg s0).1.turn = s0.turn := by
          unfold Worker.flush; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
        have hfr_f (s0 : Worker.State) : (Worker.flushReady (W := W) cfg s0).1.listing = s0.listing ∧
            (Worker.flushReady (W := W) cfg s0).1.listed = s0.listed ∧
            (Worker.flushReady (W := W) cfg s0).1.claims = s0.claims ∧
            (Worker.flushReady (W := W) cfg s0).1.turn = s0.turn := by
          unfold Worker.flushReady; split
          · exact hfl_f s0
          · exact ⟨rfl, rfl, rfl, rfl⟩
        cases msg_k with
        | tick t salt =>
          obtain ⟨ht, hs⟩ := qr.hticks_net k (by omega) t salt hmem_e; subst t; subst salt
          simp only [Worker.step, Worker.tick]
          let s1 : Worker.State := { Worker.expire cfg sk horizon with now_ms := horizon, salt := some salt₀ }
          let s2 : Worker.State := if Worker.waiting cfg s1.finish horizon then s1 else Worker.unsent s1
          have hs2_f : s2.listing = some (c_due.id, horizon) ∧ s2.listed = [] ∧ s2.claims = [] ∧
              s2.turn = (ws r m_due).turn ∧ s2.now_ms = horizon := by
            have hcl1 : s1.claims = [] := by simp [s1, Worker.expire, sk, k, ih'.2.2.1]
            dsimp only [s2]; split <;> exact ⟨ih'.1, ih'.2.1, hcl1, ih'.2.2.2.1, rfl⟩
          have hfl_n : (Worker.flush (W := W) cfg s2).1.now_ms = horizon := by
            unfold Worker.flush; split
            · exact hs2_f.2.2.2.2
            · simp [Worker.call, hs2_f.2.2.2.2]
          have hli_s2 : (Worker.flush (W := W) cfg s2).1.listing = some (c_due.id, horizon) :=
            (hfl_f s2).1.trans hs2_f.1
          have hlist_noop : (Worker.list (W := W) cfg (Worker.flush (W := W) cfg s2).1).1 =
              (Worker.flush (W := W) cfg s2).1 := by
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
          have hfree_fl : 0 < Worker.free cfg (Worker.flush (W := W) cfg s2).1 := by
            have h1 := Nat.le_trans (Worker.flush_held (W := W) (cfg := cfg) s2) hs2_held
            have h2 := ih'.2.2.2.2
            simp only [Worker.free] at h2 ⊢; dsimp only [sk, k] at h1; omega
          exact ⟨hli_s2, (hfl_f s2).2.1.trans hs2_f.2.1, (hfl_f s2).2.2.1.trans hs2_f.2.2.1,
            (hfl_f s2).2.2.2.trans hs2_f.2.2.2.1, hfree_fl⟩
        | ran id lease reply =>
          simp only [Worker.step, Worker.ran]
          obtain ⟨a, ha_mem, ha_id, ha_le⟩ := hnoorph k id lease reply (by omega) hev_k
          have hlt_ru : (sk.running.filter fun x => !(x.id = id ∧ x.lease = lease)).length < sk.running.length :=
            List.length_filter_lt_length_iff_exists.mpr ⟨a, ha_mem, by simp [ha_id, ha_le]⟩
          split
          · refine ⟨(hfr_f _).1.trans ih'.1, (hfr_f _).2.1.trans ih'.2.1,
              (hfr_f _).2.2.1.trans ih'.2.2.1, (hfr_f _).2.2.2.trans ih'.2.2.2.1, ?_⟩
            have h1 := Worker.flushReady_held (W := W) (cfg := cfg)
              { sk with running := sk.running.filter fun x => !(x.id = id ∧ x.lease = lease) }
            have h2 := ih'.2.2.2.2
            simp only [Worker.free, Worker.held] at h1 h2 ⊢; dsimp only [sk, k] at hlt_ru h1 ⊢; omega
          · refine ⟨(hfr_f _).1.trans ih'.1, (hfr_f _).2.1.trans ih'.2.1,
              (hfr_f _).2.2.1.trans ih'.2.2.1, (hfr_f _).2.2.2.trans ih'.2.2.2.1, ?_⟩
            simp only [Worker.free]
            refine Nat.lt_of_lt_of_le ?_ (Nat.sub_le_sub_left (Worker.flushReady_held (W := W) (cfg := cfg) _) _)
            have h2 := ih'.2.2.2.2
            simp only [Worker.free, Worker.held, List.length_append, List.length_cons, List.length_nil] at h2 ⊢
            dsimp only [sk, k] at hlt_ru ⊢; omega
        | store rep =>
          have hne_id : rep.id ≠ c_due.id := fun hid =>
            hm_del_min k hk_lt_del ⟨by omega, rep, hev_k, hid⟩
          simp only [Worker.step, Worker.stored]
          have hcl_eq : (Worker.claimed cfg sk rep).1 = sk := by
            unfold Worker.claimed; rw [ih'.2.2.1]; rfl
          have hen_eq : (Worker.enlisted cfg sk rep).1 = sk := by
            unfold Worker.enlisted; rw [ih'.1]
            have hne_opt : some c_due.id ≠ some rep.id := fun h => hne_id (Option.some.inj h).symm
            simp [hne_opt]
          rw [hcl_eq, hen_eq]
          have hfn_f : (Worker.finished cfg sk rep).1.listing = sk.listing ∧
              (Worker.finished cfg sk rep).1.listed = sk.listed ∧
              (Worker.finished cfg sk rep).1.claims = sk.claims ∧
              (Worker.finished cfg sk rep).1.turn = sk.turn := by
            unfold Worker.finished; split
            · split
              · exact ⟨rfl, rfl, rfl, rfl⟩
              · exact hfr_f _
            · exact hfr_f _
          have hfree' : 0 < Worker.free cfg (Worker.finished cfg sk rep).1 := by
            have h1 := Worker.finished_held (cfg := cfg) sk rep
            have h2 := ih'.2.2.2.2
            simp only [Worker.free] at h2 ⊢; dsimp only [sk, k] at h1 ⊢; omega
          exact ⟨hfn_f.1.trans ih'.1, hfn_f.2.1.trans ih'.2.1, hfn_f.2.2.1.trans ih'.2.2.1,
            hfn_f.2.2.2.trans ih'.2.2.2.1, hfree'⟩
  have hdel_st := hstay m_del hm_del_spec.1 (Nat.le_refl _)
  have hafter : (ws r (m_del + 1)).listing = none ∧ (ws r (m_del + 1)).turn = (ws r m_due).turn + 1 := by
    obtain ⟨-, hstate_del, -, -⟩ := worker_deliver_state hev_del
    rw [hstate_del]; simp only [Worker.step, Worker.stored]
    let sd := ws r m_del
    have hcl_eq : (Worker.claimed (W := W) cfg sd ⟨c_due.id, .committed (.due ids)⟩).1 = sd := by
      unfold Worker.claimed; rw [hdel_st.2.2.1]; rfl
    rw [hcl_eq]
    have hfl_lt (s0 : Worker.State) : (Worker.flush (W := W) cfg s0).1.listing = s0.listing ∧
        (Worker.flush (W := W) cfg s0).1.turn = s0.turn := by unfold Worker.flush; split <;> exact ⟨rfl, rfl⟩
    have hfr_lt (s0 : Worker.State) : (Worker.flushReady (W := W) cfg s0).1.listing = s0.listing ∧
        (Worker.flushReady (W := W) cfg s0).1.turn = s0.turn := by
      unfold Worker.flushReady; split
      · exact hfl_lt _
      · exact ⟨rfl, rfl⟩
    have hfn_lt (s0 : Worker.State) :
        (Worker.finished (W := W) cfg s0 ⟨c_due.id, .committed (.due ids)⟩).1.listing = s0.listing ∧
        (Worker.finished (W := W) cfg s0 ⟨c_due.id, .committed (.due ids)⟩).1.turn = s0.turn := by
      unfold Worker.finished; split
      · split
        · exact ⟨rfl, rfl⟩
        · exact hfr_lt _
      · exact hfr_lt _
    have hcn_lt (s0 : Worker.State) : (Worker.claimNext (W := W) cfg s0).1.listing = s0.listing ∧
        (Worker.claimNext (W := W) cfg s0).1.turn = s0.turn := by
      unfold Worker.claimNext; split
      · split <;> exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    rw [(hfn_lt _).1, (hfn_lt _).2]
    unfold Worker.enlisted; rw [hdel_st.1]; simp only [Option.map_some, ↓reduceIte]
    rw [(hcn_lt _).1, (hcn_lt _).2, hdel_st.2.2.2.1]
    exact ⟨rfl, rfl⟩
  exact ⟨{
    m_due, m_out_due, m_ans_due, m_del, c_due, lim, ids
    hm_due := hm_start
    hm_out, hm_ans
    hm_del := hm_ans_lt_del
    hev_due, hc_due, hreq_due, hlim_pos, hev_out, hev_ans
    hgone_out, huniq_out, hno_rep, hlisting_due, hlisted_due, hno_wait_claims
    hev_del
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
private theorem reach_next_listing_from_none {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    (hfair : Fair r)
    {n₀ salt₀ wait_ms n m₁ m : Nat} {horizon : Int64}
    (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.label m = some (.input (.inl (.tick t salt))) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.label m = some (.input (.inl (.tick t salt))) → salt ≠ salt₀)
    (hcommits : StoreCommits r n₀ wait_ms) (hanswered : Answered r n₀)
    (qr : QuietRegime r n₀ salt₀ n horizon)
    (hnoorph : NoOrphanRanFrom r m₁)
    (hm_q : qr.m_quiet ≤ m) (hm_1 : m₁ ≤ m)
    (hnone : (ws r m).listing = none) :
    ∃ lc : ListingCycle r salt₀ horizon m,
      (ws r lc.m_del).turn = (ws r m).turn ∧
      (ws r (lc.m_del + 1)).turn = (ws r m).turn + 1 := by
  have hqr_rq := qr.hm_rq
  obtain ⟨m_due, hspec, hmin⟩ := exists_min (reach_list_fires hfair hfits hsteady hclock
    hsalt_pos hsalt_post hsalt_pre hcommits hanswered qr hnoorph hm_q hm_1)
  have hconst : ∀ j, m ≤ j → j ≤ m_due → (ws r j).listing = none ∧ (ws r j).turn = (ws r m).turn := by
    intro j hj1 hj2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj1
    induction d with
    | zero => exact ⟨hnone, rfl⟩
    | succ d ih =>
      have ih' := ih (by omega) (by omega)
      rw [show m + (d + 1) = (m + d) + 1 by omega]
      have hnlf : ¬ListFires r salt₀ horizon (m + d) := fun hlf =>
        hmin (m + d) (by omega) ⟨by omega, hlf⟩
      have hli_none : (ws r ((m + d) + 1)).listing = none := by
        by_cases heq : (ws r ((m + d) + 1)).listing = (ws r (m + d)).listing
        · exact heq.trans ih'.1
        · rcases listing_change_cases hfits hsteady qr (by omega) heq with h0 | hlf
          · exact h0
          · exact absurd hlf hnlf
      have hturn_eq : (ws r ((m + d) + 1)).turn = (ws r (m + d)).turn := by
        rcases steady_state_eq_or_deliver hsteady qr (m + d) (by omega) with hsame | ⟨msg, hev⟩
        · rw [hsame]
        · rw [(worker_deliver_state hev).2.1]
          have hfl_t (s0 : Worker.State) : (Worker.flush (W := W) cfg s0).1.turn = s0.turn := by
            unfold Worker.flush; split <;> rfl
          have hfr_t (s0 : Worker.State) : (Worker.flushReady (W := W) cfg s0).1.turn = s0.turn := by
            unfold Worker.flushReady; split
            · exact hfl_t _
            · rfl
          cases msg with
          | ran _ _ _ => simp only [Worker.step, Worker.ran]; split <;> rw [hfr_t]
          | tick t salt =>
            simp only [Worker.step, Worker.tick]
            have hli_t (s0 : Worker.State) : (Worker.list (W := W) cfg s0).1.turn = s0.turn := by
              unfold Worker.list; split <;> rfl
            rw [hli_t, hfl_t]; split <;> rfl
          | store rep =>
            simp only [Worker.step, Worker.stored]
            have hfn_t (s0 : Worker.State) : (Worker.finished cfg s0 rep).1.turn = s0.turn := by
              unfold Worker.finished; split
              · split
                · rfl
                · exact hfr_t _
              · exact hfr_t _
            have hcn_f (s0 : Worker.State) : (Worker.claimNext (W := W) cfg s0).1.listing = s0.listing ∧
                (Worker.claimNext (W := W) cfg s0).1.turn = s0.turn := by
              unfold Worker.claimNext; split
              · split <;> exact ⟨rfl, rfl⟩
              · exact ⟨rfl, rfl⟩
            have hcl_f : (Worker.claimed cfg (ws r (m + d)) rep).1.listing = none ∧
                (Worker.claimed cfg (ws r (m + d)) rep).1.turn = (ws r (m + d)).turn := by
              unfold Worker.claimed; split
              · next cl0 _ =>
                have hst_f (s0 : Worker.State) (t0 : Int64) :
                    (Worker.started (W := W) cfg s0 t0 rep.result).1.listing = s0.listing ∧
                    (Worker.started (W := W) cfg s0 t0 rep.result).1.turn = s0.turn := by
                  unfold Worker.started; split <;> exact ⟨rfl, rfl⟩
                let hf := hst_f { ws r (m + d) with claims := (ws r (m + d)).claims.erase cl0 } cl0.2
                exact ⟨(hcn_f _).1.trans (hf.1.trans ih'.1), (hcn_f _).2.trans hf.2⟩
              · exact ⟨ih'.1, rfl⟩
            rw [hfn_t]; unfold Worker.enlisted; rw [hcl_f.1]; simp only [Option.map_none, reduceCtorEq, ↓reduceIte]
            exact hcl_f.2
      exact ⟨hli_none, hturn_eq.trans ih'.2⟩
  obtain ⟨lc, hlc_due⟩ := complete_listing_cycle hfair hfits hsteady hsalt_pos hsalt_pre hcommits qr hnoorph
    hspec.1 (by omega) (by omega) hspec.2
  have hturn_due : (ws r lc.m_due).turn = (ws r m).turn := by
    rw [hlc_due]; exact (hconst m_due hspec.1 (Nat.le_refl _)).2
  exact ⟨lc, lc.hturn_del.trans hturn_due, by rw [lc.hturn_after, hturn_due]⟩

/-- From any `m ≥ max qr.m_quiet m₁` under `NoOrphanRanFrom r m₁`, reaches a `ListingCycle` whose
delivery has `(salt₀ + turn) % cfg.spread.val = 0`, so `Worker.chosen` picks the earliest jobs! -/
theorem reach_earliest_listing {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    (hfair : Fair r)
    {n₀ salt₀ wait_ms n m₁ m : Nat} {horizon : Int64}
    (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.label m = some (.input (.inl (.tick t salt))) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.label m = some (.input (.inl (.tick t salt))) → salt ≠ salt₀)
    (hcommits : StoreCommits r n₀ wait_ms) (hanswered : Answered r n₀)
    (qr : QuietRegime r n₀ salt₀ n horizon)
    (hnoorph : NoOrphanRanFrom r m₁)
    (hm_q : qr.m_quiet ≤ m) (hm_1 : m₁ ≤ m) :
    ∃ lc : ListingCycle r salt₀ horizon m,
      (salt₀ + (ws r lc.m_del).turn) % cfg.spread.val = 0 := by
  obtain ⟨m_due0, hm_due0, hlf0⟩ :=
    reach_list_fires hfair hfits hsteady hclock hsalt_pos hsalt_post hsalt_pre hcommits hanswered qr hnoorph hm_q hm_1
  obtain ⟨lc0, _⟩ := complete_listing_cycle hfair hfits hsteady hsalt_pos hsalt_pre hcommits qr hnoorph
    hm_due0 (by omega) (by omega) hlf0
  have hiter : ∀ d m0, m ≤ m0 → (ws r m0).listing = none →
      ∃ lc : ListingCycle r salt₀ horizon m0, (ws r lc.m_del).turn = (ws r m0).turn + d := by
    intro d
    induction d with
    | zero =>
      intro m0 hm0 hnone
      obtain ⟨lc, ht_del, _⟩ := reach_next_listing_from_none hfair hfits hsteady hclock
        hsalt_pos hsalt_post hsalt_pre hcommits hanswered qr hnoorph (by omega) (by omega) hnone
      exact ⟨lc, by omega⟩
    | succ d ih =>
      intro m0 hm0 hnone
      obtain ⟨lc1, -, ht_after⟩ := reach_next_listing_from_none hfair hfits hsteady hclock
        hsalt_pos hsalt_post hsalt_pre hcommits hanswered qr hnoorph (by omega) (by omega) hnone
      obtain ⟨lc2, ht2⟩ := ih (lc1.m_del + 1) (by have := lc1.hm_due; have := lc1.hm_out; have := lc1.hm_ans; have := lc1.hm_del; omega) lc1.hlisting_after
      refine ⟨{ lc2 with hm_due := by have := lc1.hm_due; have := lc1.hm_out; have := lc1.hm_ans; have := lc1.hm_del; have := lc2.hm_due; omega }, ?_⟩
      rw [ht2, ht_after]; omega
  let m0 := lc0.m_del + 1
  have hm0 : m ≤ m0 := by have := lc0.hm_due; have := lc0.hm_out; have := lc0.hm_ans; have := lc0.hm_del; omega
  let rem := (salt₀ + (ws r m0).turn) % cfg.spread.val
  let d := (cfg.spread.val - rem) % cfg.spread.val
  obtain ⟨lc, hturn⟩ := hiter d m0 hm0 lc0.hlisting_after
  refine ⟨{ lc with hm_due := Nat.le_trans hm0 lc.hm_due }, ?_⟩
  rw [hturn]
  have hsp : 0 < cfg.spread.val := cfg.spread.property
  have hrem_lt : rem < cfg.spread.val := Nat.mod_lt _ hsp
  have hmod : (salt₀ + ((ws r m0).turn + d)) % cfg.spread.val = (rem + d) % cfg.spread.val := by
    rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_mod]
  rw [hmod]; dsimp only [d]
  by_cases hrem0 : rem = 0
  · simp [hrem0]
  · rw [Nat.mod_eq_of_lt (by omega : cfg.spread.val - rem < cfg.spread.val)]
    rw [show rem + (cfg.spread.val - rem) = cfg.spread.val by omega, Nat.mod_self]

end ListingProgress

end Lanes.Db.Jobs.Contract
