/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.JobsContract.Freshness

/-! # The jobs contract: reaching the steady horizon regime -/

@[expose] public section

namespace Lanes.Db.Jobs.Contract

open Lanes.Model

section SteadyReady

variable {Q A W R : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R]
variable {D S E : Type} {cfg : Worker.Config R} {q : Queue W} {app : Handler Q A}
variable {clients : Outside (Worker.AppIn Q A W R) (Worker.AppOut Q W) D}
variable {dbcfg : Db.Config} {start : Db}
variable {svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E} {event : Q → Option E}
variable {ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx app.ids)}
variable {fcfg : Process.FaultConfig}

private theorem horizon_tick_after {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {n₀ salt₀ : Nat} {horizon : Int64}
    (hclock : Clock r n₀ horizon)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.label m = some (.input (.inl (.tick t salt))) → salt = salt₀) :
    ∃ m_t1, n₀ ≤ m_t1 ∧
      r.label m_t1 = some (.input (.inl (.tick horizon salt₀))) ∧
      (∀ m t salt, m_t1 ≤ m → r.label m = some (.input (.inl (.tick t salt))) → t = horizon ∧ salt = salt₀) ∧
      (∀ m, m_t1 ≤ m → ∃ m', m ≤ m' ∧ r.label m' = some (.input (.inl (.tick horizon salt₀)))) := by
  obtain ⟨m_t1, t1, s1, hm_t1, hge1, hev1⟩ := hclock.2.2.1 n₀ horizon (Nat.le_refl _) (Int64.le_refl _)
  have hle1 := (hclock.1 m_t1 t1 s1 hev1).1
  have ht1 : t1 = horizon := Int64.le_antisymm hle1 hge1
  have hs1 : s1 = salt₀ := hsalt_post m_t1 t1 s1 hm_t1 hev1
  subst t1; subst s1
  have hall : ∀ m t salt, m_t1 ≤ m → r.label m = some (.input (.inl (.tick t salt))) → t = horizon ∧ salt = salt₀ := by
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

theorem countP_erase_mem {α : Type} {inst : BEq α} [LawfulBEq α] (p : α → Bool) :
    ∀ (l : List α) {x : α}, x ∈ l → (@List.erase α inst l x).countP p = l.countP p - (if p x then 1 else 0)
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

def badTick (horizon : Int64) (salt₀ : Nat) (x : Worker.AppIn Q A W R) : Bool :=
  match x with
  | .inl (.tick t salt) => decide (t ≠ horizon ∨ salt ≠ salt₀)
  | _ => false

private theorem clean_bad_ticks {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {n₀ salt₀ m_t1 : Nat} {horizon : Int64}
    (hfair : Fair r) (hsteady : Steady r n₀) (hm_t1 : n₀ ≤ m_t1)
    (hall : ∀ m t salt, m_t1 ≤ m → r.label m = some (.input (.inl (.tick t salt))) → t = horizon ∧ salt = salt₀) :
    ∃ m_clean, m_t1 + 1 ≤ m_clean ∧
      ∀ m, m_clean ≤ m → ∀ t salt, Sum.inl (Worker.In.tick t salt) ∈ (r.state m).1.inbox →
        t = horizon ∧ salt = salt₀ := by
  have hstep_le : ∀ m, m_t1 + 1 ≤ m →
      ((r.state (m + 1)).1.inbox.countP (badTick horizon salt₀)) ≤
        ((r.state m).1.inbox.countP (badTick horizon salt₀)) := by
    intro m hm
    have hm0 : n₀ ≤ m := by omega
    cases hev : r.label m with
    | none => rw [r.step_none hev]; exact Nat.le_refl _
    | some ev =>
      cases ev with
      | input x =>
        rw [(worker_input_state hev).2.1, List.countP_append, List.countP_singleton]
        have hbad : badTick horizon salt₀ x = false := by
          cases x with
          | inl wi =>
            cases wi with
            | tick t salt =>
              obtain ⟨rfl, rfl⟩ := hall m t salt (by omega) hev
              simp [badTick]
            | store _ | ran _ _ _ => rfl
          | inr _ => rfl
        simp [hbad]
      | deliver x =>
        rcases deliver_inbox_eq hev with he | ⟨tl, hbox, htl⟩
        · rw [he]; exact List.Sublist.countP_le (@List.erase_sublist _ instBEqOfDecidableEq _ _)
        · rw [htl, hbox, List.countP_cons]; split <;> omega
      | output _ => rw [(worker_output_state hev).2.1]; exact Nat.le_refl _
      | crash => exact absurd hev (hsteady.1 m hm0)
      | restart => rw [(worker_restart_state hev).2.1]; exact Nat.le_refl _
  have hmono : ∀ m₁ m₂, m_t1 + 1 ≤ m₁ → m₁ ≤ m₂ →
      ((r.state m₂).1.inbox.countP (badTick horizon salt₀)) ≤
        ((r.state m₁).1.inbox.countP (badTick horizon salt₀)) := by
    intro m₁ m₂ hm₁ hle
    induction m₂, hle using le_induction with
    | base => exact Nat.le_refl _
    | succ m hle ih => exact Nat.le_trans (hstep_le m (by omega)) ih
  suffices hzero : ∀ k m, m_t1 + 1 ≤ m → ((r.state m).1.inbox.countP (badTick horizon salt₀)) ≤ k →
      ∃ m_clean, m ≤ m_clean ∧ ((r.state m_clean).1.inbox.countP (badTick horizon salt₀)) = 0 by
    obtain ⟨m_clean, hm_cl, hz⟩ := hzero _ (m_t1 + 1) (Nat.le_refl _) (Nat.le_refl _)
    refine ⟨m_clean, hm_cl, fun m hm t salt hmem => ?_⟩
    have hzm : ((r.state m).1.inbox.countP (badTick horizon salt₀)) = 0 :=
      Nat.eq_zero_of_le_zero (hz ▸ hmono m_clean m hm_cl hm)
    have hbf : badTick (Q := Q) (A := A) (W := W) (R := R) horizon salt₀ (.inl (.tick t salt)) = false := by
      cases hb : badTick (Q := Q) (A := A) (W := W) (R := R) horizon salt₀ (.inl (.tick t salt))
      · rfl
      · exfalso
        have hpos : 0 < ((r.state m).1.inbox.countP (badTick horizon salt₀)) :=
          List.countP_pos_iff.mpr ⟨.inl (.tick t salt), hmem, hb⟩
        omega
    simp only [badTick, decide_eq_false_iff_not, not_or, Classical.not_not] at hbf
    exact hbf
  intro k
  induction k with
  | zero => intro m _ hle; exact ⟨m, Nat.le_refl _, Nat.eq_zero_of_le_zero hle⟩
  | succ k ih =>
    intro m hm hle
    by_cases hz : ((r.state m).1.inbox.countP (badTick horizon salt₀)) = 0
    · exact ⟨m, Nat.le_refl _, hz⟩
    · have hpos : 0 < ((r.state m).1.inbox.countP (badTick horizon salt₀)) := Nat.pos_of_ne_zero hz
      obtain ⟨x, hx, hbad⟩ := List.countP_pos_iff.mp hpos
      obtain ⟨m', hm', hdel⟩ := handled_steady hfair hsteady (by omega) hx
      have hlt : ((r.state (m' + 1)).1.inbox.countP (badTick horizon salt₀)) ≤ k := by
        have hle' := hmono m m' hm hm'
        cases x with
        | inl wi =>
          have hmem' := (worker_deliver_state hdel).1
          have hpos' : 0 < ((r.state m').1.inbox.countP (badTick horizon salt₀)) :=
            List.countP_pos_iff.mpr ⟨.inl wi, hmem', hbad⟩
          rcases deliver_inbox_eq hdel with he | ⟨tl, hbox, htl⟩
          · rw [he, countP_erase_mem (inst := instBEqOfDecidableEq) _ _ hmem', hbad]
            simp only [↓reduceIte]; omega
          · rw [htl]; rw [hbox] at hle' hpos'
            simp only [List.countP_cons, hbad, ↓reduceIte] at hle' hpos'
            omega
        | inr _ => simp [badTick] at hbad
      obtain ⟨m_clean, hmc, hzc⟩ := ih (m' + 1) (by omega) hlt
      exact ⟨m_clean, by omega, hzc⟩

theorem salt_time_inv {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {n₀ salt₀ : Nat} {horizon : Int64}
    (hclock : Clock r n₀ horizon)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.label m = some (.input (.inl (.tick t salt))) → salt = salt₀) :
    ∀ m,
      let s := ws r m
      (s.salt = none → s.listed = [] ∧ s.listing = none ∧ s.claims = [] ∧ s.finish = none ∧ s.running = []) ∧
      (∀ sv, s.salt = some sv →
        s.now_ms ≤ horizon ∧ (sv ≠ salt₀ → s.now_ms.toInt + cfg.jobs.lease_ms + cfg.claim_ms ≤ horizon.toInt)) := by
  intro m
  induction m with
  | zero =>
    have h0 := r.init
    simp only [WorldSpec, Process.withOutside] at h0
    dsimp only [ws]; rw [h0]
    simp [Process.World.init, Worker.withApp, Process.par, Worker.process]
  | succ m ih =>
    obtain ⟨hnone, hsome⟩ := ih
    have hnet_t := (state_time_inv hclock hsalt_post m).1
    cases hev : r.label m with
    | none =>
      have hst := r.step_none hev
      dsimp only [ws]; rw [hst]; exact ⟨hnone, hsome⟩
    | some ev =>
      cases ev with
      | input _ => rw [(worker_input_state hev).1]; exact ⟨hnone, hsome⟩
      | output _ => rw [(worker_output_state hev).1]; exact ⟨hnone, hsome⟩
      | crash => rw [(worker_crash_state hev).1]; exact ⟨hnone, hsome⟩
      | restart => rw [(worker_restart_state hev).1]; exact ⟨fun _ => by simp, hsome⟩
      | deliver x =>
        cases x with
        | inr _ => rw [(app_deliver_state hev).2.1]; exact ⟨hnone, hsome⟩
        | inl msg =>
          obtain ⟨hmem, hws', -, -⟩ := worker_deliver_state hev
          dsimp only; rw [hws']
          cases msg with
          | tick t salt =>
            have ht := hnet_t t salt hmem
            refine ⟨fun h => (by rw [step_salt_eq] at h; cases h), fun sv hsv => ?_⟩
            rw [step_salt_eq] at hsv; cases hsv
            rw [step_now_eq]; exact ht
          | store rep =>
            refine ⟨fun h => ?_, fun sv hsv => ?_⟩
            · rw [step_salt_eq] at h
              obtain ⟨hli, hlg, hcl, hfn, hru⟩ := hnone h
              have hcl_eq : (Worker.claimed cfg (ws r m) rep).1 = ws r m := by
                unfold Worker.claimed; rw [hcl]; rfl
              have hen_eq : (Worker.enlisted cfg (ws r m) rep).1 = ws r m := by
                unfold Worker.enlisted; rw [hlg]; simp
              have hfl_eq : (Worker.flush (W := W) cfg (ws r m)).1 = ws r m := by
                unfold Worker.flush; simp [h]
              have hfr_eq : (Worker.flushReady (W := W) cfg (ws r m)).1 = ws r m := by
                unfold Worker.flushReady; split
                · exact hfl_eq
                · rfl
              have hfn_eq : (Worker.finished cfg (ws r m) rep).1 = ws r m := by
                unfold Worker.finished; rw [hfn]; simp [hfr_eq]
              simp only [Worker.step, Worker.stored, hcl_eq, hen_eq, hfn_eq]
              exact ⟨hli, hlg, hcl, hfn, hru⟩
            · rw [step_salt_eq] at hsv; rw [step_now_eq]; exact hsome sv hsv
          | ran id lease reply =>
            refine ⟨fun h => ?_, fun sv hsv => ?_⟩
            · rw [step_salt_eq] at h
              obtain ⟨hli, hlg, hcl, hfn, hru⟩ := hnone h
              have hfl_id (s0 : Worker.State) (hs0 : s0.salt = none) :
                  (Worker.flush (W := W) cfg s0).1 = s0 := by
                unfold Worker.flush; simp [hs0]
              have hfr_id {s0 : Worker.State} (hs0 : s0.salt = none) :
                  (Worker.flushReady (W := W) cfg s0).1 = s0 := by
                unfold Worker.flushReady; split
                · exact hfl_id s0 hs0
                · rfl
              simp only [Worker.step, Worker.ran]
              split
              · rw [hfr_id]; · simp [hli, hlg, hcl, hfn, hru]
                · exact h
              · rw [hfr_id]; · simp [hli, hlg, hcl, hfn, hru]
                · exact h
            · rw [step_salt_eq] at hsv; rw [step_now_eq]; exact hsome sv hsv

def PostCallOrigin (r : Run cfg q app clients dbcfg start svc event ctxs fcfg)
    (n₀ salt₀ m : Nat) (id : Nat) (since_ms : Int64) : Prop :=
  ∃ m_c msg c k, n₀ ≤ m_c ∧ m_c < m ∧ r.label m_c = some (.deliver (.inl msg)) ∧
    (ws r (m_c + 1)).salt = some salt₀ ∧
    Worker.Out.store c ∈ (Worker.step cfg (ws r m_c) msg).2 ∧
    c.id = id ∧ since_ms = (ws r (m_c + 1)).now_ms ∧
    id = Worker.callNumber salt₀ k ∧ k < (ws r m).nextCall

private theorem postCallOrigin_mono {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {n₀ salt₀ m : Nat} {id : Nat} {since_ms : Int64}
    (h : PostCallOrigin r n₀ salt₀ m id since_ms) :
    PostCallOrigin r n₀ salt₀ (m + 1) id since_ms := by
  obtain ⟨m_c, msg, c, k, hm_c0, hm_clt, hev, hsalt, hc, hcid, hnow, hcn, hklt⟩ := h
  have hle := nextCall_step_le (r := r) m
  exact ⟨m_c, msg, c, k, hm_c0, Nat.lt_succ_of_lt hm_clt, hev, hsalt, hc, hcid, hnow, hcn,
    Nat.lt_of_lt_of_le hklt hle⟩

def OldCallEntry (cfg : Worker.Config R) (horizon : Int64) (salt₀ : Nat) (id : Nat) (since_ms : Int64) : Prop :=
  since_ms.toInt + cfg.jobs.lease_ms + cfg.claim_ms ≤ horizon.toInt ∧
  ∀ k, k < 2 ^ 64 → id ≠ Worker.callNumber salt₀ k

theorem origin_inv {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {n₀ salt₀ : Nat} {horizon : Int64} (hsteady : Steady r n₀) (hclock : Clock r n₀ horizon)
    (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.label m = some (.input (.inl (.tick t salt))) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.label m = some (.input (.inl (.tick t salt))) → salt ≠ salt₀) :
    ∀ m,
      let s := ws r m
      (∀ cl ∈ s.claims, OldCallEntry cfg horizon salt₀ cl.1 cl.2 ∨ PostCallOrigin r n₀ salt₀ m cl.1 cl.2) ∧
      (∀ li, s.listing = some li → OldCallEntry cfg horizon salt₀ li.1 li.2 ∨ PostCallOrigin r n₀ salt₀ m li.1 li.2) ∧
      (∀ fn, s.finish = some fn →
        OldCallEntry cfg horizon salt₀ fn.1 fn.2 ∨ (s.sent ≠ [] ∧ PostCallOrigin r n₀ salt₀ m fn.1 fn.2)) ∧
      (∀ a ∈ s.running,
        a.since_ms.toInt + cfg.jobs.lease_ms + cfg.claim_ms ≤ horizon.toInt ∨
        ∃ m_s msg run w, n₀ ≤ m_s ∧ m_s < m ∧ r.label m_s = some (.deliver (.inl msg)) ∧
          Worker.Out.run run a.lease cfg.attempt_ms w ∈ (Worker.step cfg (ws r m_s) msg).2 ∧
          run.job = a.id) := by
  have hmk_entry : ∀ (m : Nat) (msg : Worker.In W R) (s0 : Worker.State) (c : Db.Call Req),
      r.label m = some (.deliver (.inl msg)) →
      s0.salt = (ws r (m + 1)).salt →
      s0.now_ms = (ws r (m + 1)).now_ms →
      s0.nextCall < (ws r (m + 1)).nextCall →
      s0.salt.isSome →
      Worker.Out.store c ∈ (Worker.step cfg (ws r m) msg).2 →
      c.id = s0.callId →
      OldCallEntry cfg horizon salt₀ s0.callId s0.now_ms ∨ PostCallOrigin r n₀ salt₀ (m + 1) s0.callId s0.now_ms := by
    intro m msg s0 c hev hsalt hnow hlt hsome hc hcid
    have hst_m1 := salt_time_inv hclock hsalt_post (m + 1)
    cases hs : s0.salt with
    | none => simp [hs] at hsome
    | some sv =>
      have hsalt1 : (ws r (m + 1)).salt = some sv := by rw [← hsalt, hs]
      by_cases hsv : sv = salt₀
      · subst hsv
        have hm0 : n₀ ≤ m := by
          refine Classical.byContradiction fun hlt0 => ?_
          have hne := (pre_n0_no_salt0 hsteady hsalt_pos hsalt_pre (m + 1) (by omega)).1
          exact hne hsalt1
        right
        refine ⟨m, msg, c, s0.nextCall, hm0, Nat.lt_succ_self m, hev, hsalt1, hc, hcid, hnow, ?_, hlt⟩
        simp [Worker.State.callId, hs]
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
    have h0 := r.init
    simp only [WorldSpec, Process.withOutside] at h0
    dsimp only [ws]; rw [h0]
    simp [Process.World.init, Worker.withApp, Process.par, Worker.process]
  | succ m ih =>
    obtain ⟨ih_cl, ih_li, ih_fn, ih_ru⟩ := ih
    have hstep_old_post : ∀ {id : Nat} {t : Int64},
        (OldCallEntry cfg horizon salt₀ id t ∨ PostCallOrigin r n₀ salt₀ m id t) →
        (OldCallEntry cfg horizon salt₀ id t ∨ PostCallOrigin r n₀ salt₀ (m + 1) id t) := by
      intro id t h
      rcases h with h | h
      · exact .inl h
      · exact .inr (postCallOrigin_mono h)
    have hstep_ru : ∀ {a : Worker.Attempt},
        (a.since_ms.toInt + cfg.jobs.lease_ms + cfg.claim_ms ≤ horizon.toInt ∨
          ∃ m_s msg run w, n₀ ≤ m_s ∧ m_s < m ∧ r.label m_s = some (.deliver (.inl msg)) ∧
            Worker.Out.run run a.lease cfg.attempt_ms w ∈ (Worker.step cfg (ws r m_s) msg).2 ∧
            run.job = a.id) →
        (a.since_ms.toInt + cfg.jobs.lease_ms + cfg.claim_ms ≤ horizon.toInt ∨
          ∃ m_s msg run w, n₀ ≤ m_s ∧ m_s < m + 1 ∧ r.label m_s = some (.deliver (.inl msg)) ∧
            Worker.Out.run run a.lease cfg.attempt_ms w ∈ (Worker.step cfg (ws r m_s) msg).2 ∧
            run.job = a.id) := by
      intro a h
      rcases h with h | ⟨m_s, msg, run, w, h1, h2, h3, h4, h5⟩
      · exact .inl h
      · exact .inr ⟨m_s, msg, run, w, h1, Nat.lt_succ_of_lt h2, h3, h4, h5⟩
    have hsame : ws r (m + 1) = ws r m →
        (∀ cl ∈ (ws r (m + 1)).claims, OldCallEntry cfg horizon salt₀ cl.1 cl.2 ∨ PostCallOrigin r n₀ salt₀ (m + 1) cl.1 cl.2) ∧
        (∀ li, (ws r (m + 1)).listing = some li → OldCallEntry cfg horizon salt₀ li.1 li.2 ∨ PostCallOrigin r n₀ salt₀ (m + 1) li.1 li.2) ∧
        (∀ fn, (ws r (m + 1)).finish = some fn →
          OldCallEntry cfg horizon salt₀ fn.1 fn.2 ∨ ((ws r (m + 1)).sent ≠ [] ∧ PostCallOrigin r n₀ salt₀ (m + 1) fn.1 fn.2)) ∧
        (∀ a ∈ (ws r (m + 1)).running,
          a.since_ms.toInt + cfg.jobs.lease_ms + cfg.claim_ms ≤ horizon.toInt ∨
          ∃ m_s msg run w, n₀ ≤ m_s ∧ m_s < m + 1 ∧ r.label m_s = some (.deliver (.inl msg)) ∧
            Worker.Out.run run a.lease cfg.attempt_ms w ∈ (Worker.step cfg (ws r m_s) msg).2 ∧
            run.job = a.id) := by
      intro h; rw [h]
      refine ⟨fun cl hc => hstep_old_post (ih_cl cl hc), fun li hl => hstep_old_post (ih_li li hl),
        fun fn hf => ?_, fun a ha => hstep_ru (ih_ru a ha)⟩
      rcases ih_fn fn hf with hf | ⟨hsent, hp⟩
      · exact .inl hf
      · exact .inr ⟨hsent, postCallOrigin_mono hp⟩
    cases hev : r.label m with
    | none => exact hsame (by dsimp only [ws]; rw [r.step_none hev])
    | some ev =>
      cases ev with
      | input _ => exact hsame (worker_input_state hev).1
      | output _ => exact hsame (worker_output_state hev).1
      | crash => exact hsame (worker_crash_state hev).1
      | restart => dsimp only; rw [(worker_restart_state hev).1]; simp
      | deliver x =>
        cases x with
        | inr _ => exact hsame (app_deliver_state hev).2.1
        | inl msg =>
          obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hev
          let s := ws r m
          have hflush_fields (s0 : Worker.State) :
              (Worker.flush (W := W) cfg s0).1.claims = s0.claims ∧
              (Worker.flush (W := W) cfg s0).1.listing = s0.listing ∧
              (Worker.flush (W := W) cfg s0).1.running = s0.running ∧
              (Worker.flush (W := W) cfg s0).1.now_ms = s0.now_ms ∧
              (Worker.flush (W := W) cfg s0).1.salt = s0.salt ∧
              s0.nextCall ≤ (Worker.flush (W := W) cfg s0).1.nextCall := by
            unfold Worker.flush; split
            · exact ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
            · simp [Worker.call]
          have hfr_fields (s0 : Worker.State) :
              (Worker.flushReady (W := W) cfg s0).1.claims = s0.claims ∧
              (Worker.flushReady (W := W) cfg s0).1.listing = s0.listing ∧
              (Worker.flushReady (W := W) cfg s0).1.running = s0.running ∧
              (Worker.flushReady (W := W) cfg s0).1.now_ms = s0.now_ms ∧
              (Worker.flushReady (W := W) cfg s0).1.salt = s0.salt ∧
              s0.nextCall ≤ (Worker.flushReady (W := W) cfg s0).1.nextCall := by
            unfold Worker.flushReady; split
            · exact hflush_fields s0
            · exact ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
          have hlist_fields (s0 : Worker.State) :
              (Worker.list (W := W) cfg s0).1.claims = s0.claims ∧
              (Worker.list (W := W) cfg s0).1.finish = s0.finish ∧
              (Worker.list (W := W) cfg s0).1.sent = s0.sent ∧
              (Worker.list (W := W) cfg s0).1.running = s0.running ∧
              (Worker.list (W := W) cfg s0).1.now_ms = s0.now_ms ∧
              (Worker.list (W := W) cfg s0).1.salt = s0.salt ∧
              s0.nextCall ≤ (Worker.list (W := W) cfg s0).1.nextCall := by
            unfold Worker.list; split
            · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
            · simp [Worker.call]
          have hflush_fn : ∀ (s0 : Worker.State)
              (hsub : ∀ eff ∈ (Worker.flush (W := W) cfg s0).2, eff ∈ (Worker.step cfg s msg).2)
              (hsalt0 : s0.salt = (ws r (m + 1)).salt)
              (hnow0 : s0.now_ms = (ws r (m + 1)).now_ms)
              (hnc : (Worker.flush (W := W) cfg s0).1.nextCall ≤ (ws r (m + 1)).nextCall)
              (hprev : ∀ fn, s0.finish = some fn →
                OldCallEntry cfg horizon salt₀ fn.1 fn.2 ∨ (s0.sent ≠ [] ∧ PostCallOrigin r n₀ salt₀ (m + 1) fn.1 fn.2))
              (fn : Nat × Int64),
              (Worker.flush (W := W) cfg s0).1.finish = some fn →
              OldCallEntry cfg horizon salt₀ fn.1 fn.2 ∨
                ((Worker.flush (W := W) cfg s0).1.sent ≠ [] ∧ PostCallOrigin r n₀ salt₀ (m + 1) fn.1 fn.2) := by
            intro s0 hsub hsalt0 hnow0 hnc hprev fn hfn
            unfold Worker.flush at hfn hsub hnc ⊢
            split at hfn
            · next hcond => simp only [hcond, ↓reduceIte]; exact hprev fn hfn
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
              have hlt : s0.nextCall < (ws r (m + 1)).nextCall := by
                simp only [Worker.call] at hnc; omega
              have hmem_eff : Worker.Out.store ⟨s0.callId, .finish s0.now_ms (s0.answers.take cfg.finish_max.val)⟩ ∈
                  (Worker.step cfg s msg).2 := hsub _ (by simp [Worker.call])
              rcases hmk_entry m msg s0 _ hev hsalt0 hnow0 hlt hsome hmem_eff rfl with hold | hpost
              · exact .inl hold
              · exact .inr ⟨hsent_ne, hpost⟩
          have hfr_fn : ∀ (s0 : Worker.State)
              (hsub : ∀ eff ∈ (Worker.flushReady (W := W) cfg s0).2, eff ∈ (Worker.step cfg s msg).2)
              (hsalt0 : s0.salt = (ws r (m + 1)).salt)
              (hnow0 : s0.now_ms = (ws r (m + 1)).now_ms)
              (hnc : (Worker.flushReady (W := W) cfg s0).1.nextCall ≤ (ws r (m + 1)).nextCall)
              (hprev : ∀ fn, s0.finish = some fn →
                OldCallEntry cfg horizon salt₀ fn.1 fn.2 ∨ (s0.sent ≠ [] ∧ PostCallOrigin r n₀ salt₀ (m + 1) fn.1 fn.2))
              (fn : Nat × Int64),
              (Worker.flushReady (W := W) cfg s0).1.finish = some fn →
              OldCallEntry cfg horizon salt₀ fn.1 fn.2 ∨
                ((Worker.flushReady (W := W) cfg s0).1.sent ≠ [] ∧ PostCallOrigin r n₀ salt₀ (m + 1) fn.1 fn.2) := by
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
              (hsub : ∀ eff ∈ (Worker.claimNext (W := W) cfg s0).2, eff ∈ (Worker.step cfg s msg).2)
              (hsalt0 : s0.salt = (ws r (m + 1)).salt)
              (hnow0 : s0.now_ms = (ws r (m + 1)).now_ms)
              (hnc : (Worker.claimNext (W := W) cfg s0).1.nextCall ≤ (ws r (m + 1)).nextCall)
              (hsome : s0.listed ≠ [] → s0.salt.isSome)
              (hprev : ∀ cl ∈ s0.claims, OldCallEntry cfg horizon salt₀ cl.1 cl.2 ∨ PostCallOrigin r n₀ salt₀ (m + 1) cl.1 cl.2)
              (cl : Nat × Int64),
              cl ∈ (Worker.claimNext (W := W) cfg s0).1.claims →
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
                · have hlt : s0.nextCall < (ws r (m + 1)).nextCall := by
                    simp only [Worker.call] at hnc; omega
                  have hmem_eff : Worker.Out.store ⟨s0.callId, .claim id s0.now_ms⟩ ∈
                      (Worker.step cfg s msg).2 := hsub _ (by simp [Worker.call])
                  exact hmk_entry m msg s0 _ hev hsalt0 hnow0 hlt (hsome (by rw [hli]; exact List.cons_ne_nil _ _))
                    hmem_eff rfl
            · exact hprev cl hcl
          cases msg with
          | tick now_ms salt =>
            let s1 : Worker.State := { Worker.expire cfg s now_ms with now_ms := now_ms, salt := some salt }
            let s2 : Worker.State := if Worker.waiting cfg s1.finish now_ms then s1 else Worker.unsent s1
            have hfl_f := hflush_fields s2
            have hli_f := hlist_fields (Worker.flush (W := W) cfg s2).1
            have hs2_salt : s2.salt = some salt := by dsimp only [s2]; split <;> rfl
            have hs2_now : s2.now_ms = now_ms := by dsimp only [s2]; split <;> rfl
            have hstate_tick : ws r (m + 1) =
                (Worker.list (W := W) cfg (Worker.flush (W := W) cfg s2).1).1 := by
              rw [hstate]; rfl
            have hs_salt1 : (ws r (m + 1)).salt = some salt := by
              rw [hstate_tick, hli_f.2.2.2.2.2.1, hfl_f.2.2.2.2.1, hs2_salt]
            have hs_now1 : (ws r (m + 1)).now_ms = now_ms := by
              rw [hstate_tick, hli_f.2.2.2.2.1, hfl_f.2.2.2.1, hs2_now]
            have hnc_fl : (Worker.flush (W := W) cfg s2).1.nextCall ≤ (ws r (m + 1)).nextCall := by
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
              have hsub_li : ∀ eff ∈ (Worker.list (W := W) cfg (Worker.flush (W := W) cfg s2).1).2,
                  eff ∈ (Worker.step cfg s (.tick now_ms salt)).2 := by
                intro eff heff; simp only [Worker.step, Worker.tick, List.mem_append]; exact .inr heff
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
                let sfl := (Worker.flush (W := W) cfg s2).1
                have hsfl_salt : sfl.salt = (ws r (m + 1)).salt := by
                  rw [hs_salt1, hfl_f.2.2.2.2.1, hs2_salt]
                have hsfl_now : sfl.now_ms = (ws r (m + 1)).now_ms := by
                  rw [hs_now1, hfl_f.2.2.2.1, hs2_now]
                have hlt : sfl.nextCall < (ws r (m + 1)).nextCall := by
                  dsimp only [sfl]; rw [hstate_tick]; unfold Worker.list
                  split
                  · next hc => exact absurd hc hcond
                  · simp [Worker.call]
                have hsome : sfl.salt.isSome := by rw [hfl_f.2.2.2.2.1, hs2_salt]; rfl
                have hmem_eff : Worker.Out.store ⟨sfl.callId, .due sfl.now_ms (cfg.spread.val * Worker.free cfg sfl)⟩ ∈
                    (Worker.step cfg s (.tick now_ms salt)).2 := hsub_li _ (by simp [Worker.call, sfl])
                exact hmk_entry m (.tick now_ms salt) sfl _ hev hsfl_salt hsfl_now hlt hsome hmem_eff rfl
            · intro fn hfn
              rw [hstate_tick, hli_f.2.1] at hfn
              rw [hstate_tick, hli_f.2.2.1]
              refine hflush_fn s2 (fun eff heff => by simp only [Worker.step, Worker.tick, List.mem_append]; exact .inl heff)
                (by rw [hs_salt1, hs2_salt]) (by rw [hs_now1, hs2_now]) hnc_fl ?_ fn hfn
              intro fn0 hfn0
              dsimp only [s2] at hfn0 ⊢
              split at hfn0
              · next hw =>
                simp only [hw, ↓reduceIte]
                rcases ih_fn fn0 hfn0 with h | ⟨hsent, hp⟩
                · exact .inl h
                · exact .inr ⟨hsent, postCallOrigin_mono hp⟩
              · cases hfn0
            · intro a ha
              rw [hstate_tick, hli_f.2.2.2.1, hfl_f.2.2.1] at ha
              have ha1 : a ∈ s.running := by
                have : s2.running = (Worker.expire cfg s now_ms).running := by dsimp only [s2]; split <;> rfl
                rw [this] at ha; exact (List.mem_filter.mp ha).1
              exact hstep_ru (ih_ru a ha1)
          | store rep =>
            have hs_now1 : (ws r (m + 1)).now_ms = s.now_ms := by rw [hstate, step_now_eq]
            have hs_salt1 : (ws r (m + 1)).salt = s.salt := by rw [hstate, step_salt_eq]
            let s_cl := (Worker.claimed cfg s rep).1
            let s_en := (Worker.enlisted cfg s_cl rep).1
            have hstate_st : ws r (m + 1) = (Worker.finished cfg s_en rep).1 := by rw [hstate]; rfl
            have hcn_f (s0 : Worker.State) :
                (Worker.claimNext (W := W) cfg s0).1.listing = s0.listing ∧
                (Worker.claimNext (W := W) cfg s0).1.finish = s0.finish ∧
                (Worker.claimNext (W := W) cfg s0).1.sent = s0.sent ∧
                (Worker.claimNext (W := W) cfg s0).1.running = s0.running ∧
                (Worker.claimNext (W := W) cfg s0).1.now_ms = s0.now_ms ∧
                (Worker.claimNext (W := W) cfg s0).1.salt = s0.salt ∧
                s0.nextCall ≤ (Worker.claimNext (W := W) cfg s0).1.nextCall := by
              unfold Worker.claimNext; split
              · split <;> simp [Worker.call]
              · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
            have hst_f (s0 : Worker.State) (t0 : Int64) :
                (Worker.started (W := W) cfg s0 t0 rep.result).1.claims = s0.claims ∧
                (Worker.started (W := W) cfg s0 t0 rep.result).1.listing = s0.listing ∧
                (Worker.started (W := W) cfg s0 t0 rep.result).1.finish = s0.finish ∧
                (Worker.started (W := W) cfg s0 t0 rep.result).1.sent = s0.sent ∧
                (Worker.started (W := W) cfg s0 t0 rep.result).1.now_ms = s0.now_ms ∧
                (Worker.started (W := W) cfg s0 t0 rep.result).1.salt = s0.salt ∧
                (Worker.started (W := W) cfg s0 t0 rep.result).1.nextCall = s0.nextCall := by
              unfold Worker.started; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            have hfn_f (s0 : Worker.State) :
                (Worker.finished cfg s0 rep).1.claims = s0.claims ∧
                (Worker.finished cfg s0 rep).1.listing = s0.listing ∧
                (Worker.finished cfg s0 rep).1.running = s0.running ∧
                s0.nextCall ≤ (Worker.finished cfg s0 rep).1.nextCall := by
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
                let s_st := (Worker.started (W := W) cfg { s with claims := s.claims.erase cl0 } cl0.2 rep.result).1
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
                  | .committed (.due ids) =>
                    { s_cl with listing := none, listed := Worker.chosen cfg s_cl ids, turn := s_cl.turn + 1 }
                  | _ => { s_cl with listing := none }
                have hmid : s_mid.finish = s_cl.finish ∧ s_mid.sent = s_cl.sent ∧ s_mid.running = s_cl.running ∧
                    s_mid.now_ms = s_cl.now_ms ∧ s_mid.salt = s_cl.salt ∧ s_mid.nextCall = s_cl.nextCall := by
                  dsimp only [s_mid]; cases rep.result with
                  | committed a => cases a <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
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
                let s_st := (Worker.started (W := W) cfg { s with claims := s.claims.erase cl0 } cl0.2 rep.result).1
                have hsub_cn : ∀ eff ∈ (Worker.claimNext (W := W) cfg s_st).2,
                    eff ∈ (Worker.step cfg s (.store rep)).2 := by
                  intro eff heff
                  simp only [Worker.step, Worker.stored, List.mem_append]
                  left; left; unfold Worker.claimed; rw [hfind]
                  exact List.mem_append_right _ heff
                have hnc_cn : (Worker.claimNext (W := W) cfg s_st).1.nextCall ≤ (ws r (m + 1)).nextCall := by
                  have h1 : (Worker.claimNext (W := W) cfg s_st).1 = s_cl := by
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
            · intro cl hcl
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
                  | .committed (.due ids) =>
                    { s_cl with listing := none, listed := Worker.chosen cfg s_cl ids, turn := s_cl.turn + 1 }
                  | _ => { s_cl with listing := none }
                have hmid_f : s_mid.salt = s_cl.salt ∧ s_mid.now_ms = s_cl.now_ms ∧ s_mid.claims = s_cl.claims := by
                  dsimp only [s_mid]; cases rep.result with
                  | committed a => cases a <;> exact ⟨rfl, rfl, rfl⟩
                  | failed _ | unknown => exact ⟨rfl, rfl, rfl⟩
                have hsub_cn : ∀ eff ∈ (Worker.claimNext (W := W) cfg s_mid).2,
                    eff ∈ (Worker.step cfg s (.store rep)).2 := by
                  intro eff heff
                  simp only [Worker.step, Worker.stored, List.mem_append]
                  left; right; unfold Worker.enlisted; dsimp only [s_cl] at hli; simp only [hli, ↓reduceIte]; exact heff
                have hnc_cn : (Worker.claimNext (W := W) cfg s_mid).1.nextCall ≤ (ws r (m + 1)).nextCall := by
                  have h1 : (Worker.claimNext (W := W) cfg s_mid).1 = s_en := by
                    dsimp only [s_en]; unfold Worker.enlisted; split
                    · rfl
                    · next hn => exact absurd hli hn
                  rw [h1, hstate_st]; exact (hfn_f _).2.2.2
                refine hcn_claims s_mid hsub_cn (by rw [hs_salt1, hmid_f.1, hcl_f.2.2.2.2.1])
                  (by rw [hs_now1, hmid_f.2.1, hcl_f.2.2.2.1]) hnc_cn
                  (fun _ => by rw [hmid_f.1, hcl_f.2.2.2.2.1]; exact hsome_s)
                  (fun cl1 hcl1 => hcl_ok cl1 (hmid_f.2.2 ▸ hcl1)) cl hcl
              · exact hcl_ok cl hcl
            · intro li hli
              rw [hstate_st, (hfn_f _).2.1] at hli
              dsimp only [s_en] at hli
              unfold Worker.enlisted at hli
              split at hli
              · rw [(hcn_f _).1] at hli
                cases hres : rep.result with
                | committed a => cases a <;> simp [hres] at hli
                | failed _ | unknown => simp [hres] at hli
              · rw [hcl_f.1] at hli; exact hstep_old_post (ih_li li hli)
            · intro fn hfn
              rw [hstate_st] at hfn ⊢
              unfold Worker.finished at hfn ⊢
              split at hfn
              · next hm_fn =>
                simp only [hm_fn, ↓reduceIte]
                split at hfn
                · cases hfn
                · next hag =>
                  simp only [hag, Bool.false_eq_true, ↓reduceIte]
                  have hsub_fr : ∀ eff ∈ (Worker.flushReady (W := W) cfg { s_en with finish := none, sent := [] }).2,
                      eff ∈ (Worker.step cfg s (.store rep)).2 := by
                    intro eff heff
                    simp only [Worker.step, Worker.stored, List.mem_append]
                    right; unfold Worker.finished; dsimp only [s_en, s_cl] at hm_fn
                    simp only [hm_fn, ↓reduceIte, hag, Bool.false_eq_true]
                    exact heff
                  have hnc_fr : (Worker.flushReady (W := W) cfg { s_en with finish := none, sent := [] }).1.nextCall ≤
                      (ws r (m + 1)).nextCall := by
                    rw [hstate_st]; unfold Worker.finished; simp [hm_fn, hag]
                  exact hfr_fn _ hsub_fr (by rw [hs_salt1, hen_f.2.2.2.2.1, hcl_f.2.2.2.2.1])
                    (by rw [hs_now1, hen_f.2.2.2.1, hcl_f.2.2.2.1]) hnc_fr (fun _ h => by cases h) fn hfn
              · next hm_fn =>
                simp only [hm_fn, ↓reduceIte]
                have hsub_fr : ∀ eff ∈ (Worker.flushReady (W := W) cfg s_en).2,
                    eff ∈ (Worker.step cfg s (.store rep)).2 := by
                  intro eff heff
                  simp only [Worker.step, Worker.stored, List.mem_append]
                  right; unfold Worker.finished; dsimp only [s_en, s_cl] at hm_fn
                  simp only [hm_fn, ↓reduceIte]; exact heff
                have hnc_fr : (Worker.flushReady (W := W) cfg s_en).1.nextCall ≤ (ws r (m + 1)).nextCall := by
                  rw [hstate_st]; unfold Worker.finished; simp [hm_fn]
                refine hfr_fn _ hsub_fr (by rw [hs_salt1, hen_f.2.2.2.2.1, hcl_f.2.2.2.2.1])
                  (by rw [hs_now1, hen_f.2.2.2.1, hcl_f.2.2.2.1]) hnc_fr ?_ fn hfn
                intro fn0 hfn0
                rw [hen_f.1, hcl_f.2.1] at hfn0
                rw [hen_f.2.1, hcl_f.2.2.1]
                rcases ih_fn fn0 hfn0 with h | ⟨hsent, hp⟩
                · exact .inl h
                · exact .inr ⟨hsent, postCallOrigin_mono hp⟩
            · intro a ha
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
                    · right
                      refine ⟨m, .store rep, j.run, j.work, hm0, Nat.lt_succ_self m, hev, ?_, rfl⟩
                      simp only [Worker.step, Worker.stored, List.mem_append]
                      left; left; unfold Worker.claimed; rw [hfind]
                      apply List.mem_append_left
                      unfold Worker.started; rw [hres]; simp [Worker.attempt]
                    · left
                      have hcl0_mem := List.mem_of_find?_eq_some hfind
                      rcases ih_cl cl0 hcl0_mem with hold | ⟨m_c, _, _, _, hm_c0, hm_clt, _⟩
                      · exact hold.1
                      · omega
                · exact hstep_ru (ih_ru a ha)
              · exact hstep_ru (ih_ru a ha)
          | ran id lease reply =>
            have hs_now1 : (ws r (m + 1)).now_ms = s.now_ms := by rw [hstate, step_now_eq]
            have hs_salt1 : (ws r (m + 1)).salt = s.salt := by rw [hstate, step_salt_eq]
            let mkVerdict : Rpc.Reply R → Verdict
              | .answer r => cfg.classify r
              | .unknown => .retry "no answer by the deadline"
            let verdict : Verdict := mkVerdict reply
            let s_r : Worker.State := { s with running := s.running.filter fun a => !(a.id = id ∧ a.lease = lease) }
            let s_arg : Worker.State :=
              if Worker.free cfg s_r = 0 then s_r
              else { s_r with answers := s_r.answers ++ [⟨id, lease, verdict⟩] }
            have hstate_ran : ws r (m + 1) = (Worker.flushReady (W := W) cfg s_arg).1 := by
              rw [hstate]; simp only [Worker.step, Worker.ran]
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
              have hsub_fr : ∀ eff ∈ (Worker.flushReady (W := W) cfg s_arg).2,
                  eff ∈ (Worker.step cfg s (.ran id lease reply)).2 := by
                intro eff heff; simp only [Worker.step, Worker.ran]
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
              · exact .inr ⟨hsent, postCallOrigin_mono hp⟩
            · intro a ha
              rw [hstate_ran, (hfr_fields _).2.2.1, harg_f.2.2.2.2.1] at ha
              exact hstep_ru (ih_ru a (List.mem_filter.mp ha).1)

private theorem claims_count_post_n0 {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {n₀ salt₀ : Nat} {horizon : Int64} (hsteady : Steady r n₀) (hclock : Clock r n₀ horizon)
    (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.label m = some (.input (.inl (.tick t salt))) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.label m = some (.input (.inl (.tick t salt))) → salt ≠ salt₀) :
    ∀ m, n₀ ≤ m → ∀ k, k < 2 ^ 64 →
      ((ws r m).claims.countP (·.1 == Worker.callNumber salt₀ k)) ≤ 1 ∧
      ((ws r m).nextCall ≤ k → ((ws r m).claims.countP (·.1 == Worker.callNumber salt₀ k)) = 0) := by
  have hcn_step (s0 : Worker.State) (hlt64 : s0.nextCall < 2 ^ 64)
      (hih : ∀ k, k < 2 ^ 64 →
        (s0.claims.countP (·.1 == Worker.callNumber salt₀ k)) ≤ 1 ∧
        (s0.nextCall ≤ k → (s0.claims.countP (·.1 == Worker.callNumber salt₀ k)) = 0)) :
      ∀ k, k < 2 ^ 64 →
        ((Worker.claimNext (W := W) cfg s0).1.claims.countP (·.1 == Worker.callNumber salt₀ k)) ≤ 1 ∧
        ((Worker.claimNext (W := W) cfg s0).1.nextCall ≤ k →
          ((Worker.claimNext (W := W) cfg s0).1.claims.countP (·.1 == Worker.callNumber salt₀ k)) = 0) := by
    intro k hk
    unfold Worker.claimNext; split
    · split
      · exact hih k hk
      · simp only [Worker.call, List.countP_append, List.countP_singleton]
        have hne_call : ∀ hle : s0.nextCall + 1 ≤ k, (s0.callId == Worker.callNumber salt₀ k) = false := by
          intro hle; refine beq_false_of_ne ?_; unfold Worker.State.callId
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
    have hor := (origin_inv hsteady hclock hsalt_pos hsalt_post hsalt_pre n₀).1
    have hzero : ((ws r n₀).claims.countP (·.1 == Worker.callNumber salt₀ k)) = 0 := by
      rw [List.countP_eq_zero]
      intro cl hcl
      simp only [beq_iff_eq]
      rcases hor cl hcl with hold | ⟨m_c, _, _, _, hm_c0, hm_clt, _⟩
      · exact hold.2 k hk
      · omega
    exact ⟨by omega, fun _ => hzero⟩
  | succ m hm ih =>
    intro k hk
    cases hev : r.label m with
    | none => dsimp only [ws]; rw [r.step_none hev]; exact ih k hk
    | some ev =>
      cases ev with
      | input _ => rw [(worker_input_state hev).1]; exact ih k hk
      | output _ => rw [(worker_output_state hev).1]; exact ih k hk
      | crash => exact absurd hev (hsteady.1 m hm)
      | restart => rw [(worker_restart_state hev).1]; simp
      | deliver x =>
        cases x with
        | inr _ => rw [(app_deliver_state hev).2.1]; exact ih k hk
        | inl msg =>
          obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hev
          have hnc_le := nextCall_step_le (r := r) m
          have hlt64_m : (ws r m).nextCall < 2 ^ 64 := hsteady.2 m
          have hlt64_m1 : (ws r (m + 1)).nextCall < 2 ^ 64 := hsteady.2 (m + 1)
          rw [hstate]
          cases msg with
          | tick now_ms salt =>
            have hfl_c (s0 : Worker.State) : (Worker.flush (W := W) cfg s0).1.claims = s0.claims := by
              unfold Worker.flush; split <;> simp [Worker.call]
            have hli_c (s0 : Worker.State) : (Worker.list (W := W) cfg s0).1.claims = s0.claims := by
              unfold Worker.list; split <;> simp [Worker.call]
            have hcl_eq : (Worker.step (W := W) cfg (ws r m) (.tick now_ms salt)).1.claims =
                (ws r m).claims.filter (Worker.leased cfg now_ms ·.2) := by
              simp only [Worker.step, Worker.tick, hli_c, hfl_c]; split <;> rfl
            rw [hcl_eq]
            have hsub : ((ws r m).claims.filter (Worker.leased cfg now_ms ·.2)).Sublist (ws r m).claims :=
              List.filter_sublist
            have hle_c := List.Sublist.countP_le (p := fun cl : Nat × Int64 => cl.1 == Worker.callNumber salt₀ k) hsub
            refine ⟨Nat.le_trans hle_c (ih k hk).1, fun hle => ?_⟩
            rw [← hstate] at hle
            exact Nat.eq_zero_of_le_zero (Nat.le_trans hle_c (Nat.le_of_eq ((ih k hk).2 (Nat.le_trans hnc_le hle))))
          | ran id lease reply =>
            have hfr_c (s0 : Worker.State) : (Worker.flushReady (W := W) cfg s0).1.claims = s0.claims := by
              unfold Worker.flushReady; split
              · unfold Worker.flush; split <;> simp [Worker.call]
              · rfl
            have hcl_eq : (Worker.step (W := W) cfg (ws r m) (.ran id lease reply)).1.claims = (ws r m).claims := by
              simp only [Worker.step, Worker.ran]; split <;> rw [hfr_c]
            rw [hcl_eq]
            refine ⟨(ih k hk).1, fun hle => ?_⟩
            rw [← hstate] at hle
            exact (ih k hk).2 (Nat.le_trans hnc_le hle)
          | store rep =>
            have hfr_c (s0 : Worker.State) : (Worker.flushReady (W := W) cfg s0).1.claims = s0.claims := by
              unfold Worker.flushReady; split
              · unfold Worker.flush; split <;> simp [Worker.call]
              · rfl
            have hfn_c (s0 : Worker.State) : (Worker.finished cfg s0 rep).1.claims = s0.claims := by
              unfold Worker.finished; split
              · split
                · rfl
                · exact hfr_c _
              · exact hfr_c _
            have hfn_nc (s0 : Worker.State) : s0.nextCall ≤ (Worker.finished cfg s0 rep).1.nextCall := by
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
                ((Worker.claimed cfg (ws r m) rep).1.claims.countP (·.1 == Worker.callNumber salt₀ k')) ≤ 1 ∧
                ((Worker.claimed cfg (ws r m) rep).1.nextCall ≤ k' →
                  ((Worker.claimed cfg (ws r m) rep).1.claims.countP (·.1 == Worker.callNumber salt₀ k')) = 0) := by
              unfold Worker.claimed; split
              · next cl0 _ =>
                let s_st := (Worker.started (W := W) cfg { ws r m with claims := (ws r m).claims.erase cl0 } cl0.2 rep.result).1
                have hst_c : s_st.claims = (ws r m).claims.erase cl0 := by dsimp only [s_st]; unfold Worker.started; split <;> rfl
                have hst_nc : s_st.nextCall = (ws r m).nextCall := by dsimp only [s_st]; unfold Worker.started; split <;> rfl
                refine hcn_step s_st (hst_nc ▸ hlt64_m) fun k' hk' => ?_
                rw [hst_c, hst_nc]
                have hle_e := List.Sublist.countP_le (p := fun cl : Nat × Int64 => cl.1 == Worker.callNumber salt₀ k')
                  (List.erase_sublist (l := (ws r m).claims) (a := cl0))
                exact ⟨Nat.le_trans hle_e (ih k' hk').1, fun hle => Nat.eq_zero_of_le_zero (Nat.le_trans hle_e (Nat.le_of_eq ((ih k' hk').2 hle)))⟩
              · exact ih
            have hcl_lt64 : (Worker.claimed cfg (ws r m) rep).1.nextCall < 2 ^ 64 := by
              have hcn_nc (s0 : Worker.State) : s0.nextCall ≤ (Worker.claimNext (W := W) cfg s0).1.nextCall := by
                unfold Worker.claimNext; split
                · split <;> simp [Worker.call]
                · exact Nat.le_refl _
              have hen_nc : (Worker.claimed cfg (ws r m) rep).1.nextCall ≤
                  (Worker.enlisted cfg (Worker.claimed cfg (ws r m) rep).1 rep).1.nextCall := by
                unfold Worker.enlisted; split
                · refine Nat.le_trans ?_ (hcn_nc _)
                  cases rep.result with
                  | committed a => cases a <;> exact Nat.le_refl _
                  | failed _ | unknown => exact Nat.le_refl _
                · exact Nat.le_refl _
              have htot := Nat.le_trans hen_nc (hfn_nc _)
              rw [hstate] at hlt64_m1
              exact Nat.lt_of_le_of_lt htot hlt64_m1
            let s_cl := (Worker.claimed cfg (ws r m) rep).1
            have hstep2 : ∀ k', k' < 2 ^ 64 →
                ((Worker.enlisted cfg s_cl rep).1.claims.countP (·.1 == Worker.callNumber salt₀ k')) ≤ 1 ∧
                ((Worker.enlisted cfg s_cl rep).1.nextCall ≤ k' →
                  ((Worker.enlisted cfg s_cl rep).1.claims.countP (·.1 == Worker.callNumber salt₀ k')) = 0) := by
              unfold Worker.enlisted; split
              · let s_mid : Worker.State := match rep.result with
                  | .committed (.due ids) =>
                    { s_cl with listing := none, listed := Worker.chosen cfg s_cl ids, turn := s_cl.turn + 1 }
                  | _ => { s_cl with listing := none }
                have hmid_f : s_mid.claims = s_cl.claims ∧ s_mid.nextCall = s_cl.nextCall := by
                  dsimp only [s_mid]; cases rep.result with
                  | committed a => cases a <;> exact ⟨rfl, rfl⟩
                  | failed _ | unknown => exact ⟨rfl, rfl⟩
                exact hcn_step s_mid (hmid_f.2 ▸ hcl_lt64) fun k' hk' => by
                  rw [hmid_f.1, hmid_f.2]; exact hstep1 k' hk'
              · exact hstep1
            simp only [Worker.step, Worker.stored]
            rw [hfn_c]
            exact ⟨(hstep2 k hk).1, fun hle => (hstep2 k hk).2 (Nat.le_trans (hfn_nc _) hle)⟩

theorem call_cleared_after_delivery {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {n₀ salt₀ : Nat} {horizon : Int64} (hsteady : Steady r n₀) (hclock : Clock r n₀ horizon)
    (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.label m = some (.input (.inl (.tick t salt))) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.label m = some (.input (.inl (.tick t salt))) → salt ≠ salt₀)
    {m_c m_del k : Nat} {a : Ans W}
    (hm_c : n₀ ≤ m_c) (hm_lt : m_c < m_del)
    (hk_lt : k < (ws r (m_c + 1)).nextCall)
    (hdel : r.label m_del = some (.deliver (.inl (.store ⟨Worker.callNumber salt₀ k, .committed a⟩)))) :
    ∀ m, m_del < m →
      (∀ cl ∈ (ws r m).claims, cl.1 ≠ Worker.callNumber salt₀ k) ∧
      (ws r m).listing.map (·.1) ≠ some (Worker.callNumber salt₀ k) ∧
      (ws r m).finish.map (·.1) ≠ some (Worker.callNumber salt₀ k) := by
  have hk_lt64 : k < 2 ^ 64 := Nat.lt_trans hk_lt (hsteady.2 (m_c + 1))
  have hk_lt_at : ∀ m, m_c + 1 ≤ m → k < (ws r m).nextCall := fun m hm =>
    Nat.lt_of_lt_of_le hk_lt (nextCall_mono (r := r) hm)
  have hno_new_cn (s0 : Worker.State) (hlt : k < s0.nextCall) (hlt64 : s0.nextCall < 2 ^ 64)
      (hprev : ∀ cl ∈ s0.claims, cl.1 ≠ Worker.callNumber salt₀ k) :
      ∀ cl ∈ (Worker.claimNext (W := W) cfg s0).1.claims, cl.1 ≠ Worker.callNumber salt₀ k := by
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
      (Worker.flush (W := W) cfg s0).1.finish.map (·.1) ≠ some (Worker.callNumber salt₀ k) := by
    unfold Worker.flush; split
    · exact hprev
    · simp only [Option.map_some, ne_eq, Option.some.injEq]
      unfold Worker.State.callId
      by_cases hs : s0.salt.getD 0 = salt₀
      · rw [hs]; exact Ne.symm (callNumber_ne_of_lt hlt hlt64)
      · exact callNumber_ne_of_salt_ne hs hlt64 hk_lt64
  have hno_new_fr (s0 : Worker.State) (hlt : k < s0.nextCall) (hlt64 : s0.nextCall < 2 ^ 64)
      (hprev : s0.finish.map (·.1) ≠ some (Worker.callNumber salt₀ k)) :
      (Worker.flushReady (W := W) cfg s0).1.finish.map (·.1) ≠ some (Worker.callNumber salt₀ k) := by
    unfold Worker.flushReady; split
    · exact hno_new_fl s0 hlt hlt64 hprev
    · exact hprev
  have hno_new_li (s0 : Worker.State) (hlt : k < s0.nextCall) (hlt64 : s0.nextCall < 2 ^ 64)
      (hprev : s0.listing.map (·.1) ≠ some (Worker.callNumber salt₀ k)) :
      (Worker.list (W := W) cfg s0).1.listing.map (·.1) ≠ some (Worker.callNumber salt₀ k) := by
    unfold Worker.list; split
    · exact hprev
    · simp only [Option.map_some, ne_eq, Option.some.injEq]
      unfold Worker.State.callId
      by_cases hs : s0.salt.getD 0 = salt₀
      · rw [hs]; exact Ne.symm (callNumber_ne_of_lt hlt hlt64)
      · exact callNumber_ne_of_salt_ne hs hlt64 hk_lt64
  have hbase :
      (∀ cl ∈ (ws r (m_del + 1)).claims, cl.1 ≠ Worker.callNumber salt₀ k) ∧
      (ws r (m_del + 1)).listing.map (·.1) ≠ some (Worker.callNumber salt₀ k) ∧
      (ws r (m_del + 1)).finish.map (·.1) ≠ some (Worker.callNumber salt₀ k) := by
    obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hdel
    rw [hstate]
    let s := ws r m_del
    let rep : Db.Reply (Ans W) := ⟨Worker.callNumber salt₀ k, .committed a⟩
    have hlt_s : k < s.nextCall := hk_lt_at m_del (by omega)
    have hlt64_s : s.nextCall < 2 ^ 64 := hsteady.2 m_del
    have hlt64_1 : (Worker.step cfg s (.store rep)).1.nextCall < 2 ^ 64 := by
      rw [← hstate]; exact hsteady.2 (m_del + 1)
    have hcnt := (claims_count_post_n0 hsteady hclock hsalt_pos hsalt_post hsalt_pre m_del (by omega) k hk_lt64).1
    have hcl_abs : ∀ cl ∈ (Worker.claimed cfg s rep).1.claims, cl.1 ≠ Worker.callNumber salt₀ k := by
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
        let s_st := (Worker.started (W := W) cfg { s with claims := s.claims.erase cl0 } cl0.2 rep.result).1
        have hst_c : s_st.claims = s.claims.erase cl0 := by dsimp only [s_st]; unfold Worker.started; split <;> rfl
        have hst_nc : s_st.nextCall = s.nextCall := by dsimp only [s_st]; unfold Worker.started; split <;> rfl
        exact hno_new_cn s_st (hst_nc ▸ hlt_s) (hst_nc ▸ hlt64_s) (hst_c ▸ her_abs)
      · next hnone =>
        intro cl hcl heq
        have := List.find?_eq_none.mp hnone cl hcl
        simp [rep, heq] at this
    let s_cl := (Worker.claimed cfg s rep).1
    let s_en := (Worker.enlisted cfg s_cl rep).1
    have hcn_nc (s0 : Worker.State) : s0.nextCall ≤ (Worker.claimNext (W := W) cfg s0).1.nextCall := by
      unfold Worker.claimNext; split
      · split <;> simp [Worker.call]
      · exact Nat.le_refl _
    have hfn_nc (s0 : Worker.State) : s0.nextCall ≤ (Worker.finished cfg s0 rep).1.nextCall := by
      unfold Worker.finished; split
      · split
        · exact Nat.le_refl _
        · unfold Worker.flushReady; split
          · unfold Worker.flush; split <;> simp [Worker.call]
          · exact Nat.le_refl _
      · unfold Worker.flushReady; split
        · unfold Worker.flush; split <;> simp [Worker.call]
        · exact Nat.le_refl _
    have hfn_c (s0 : Worker.State) : (Worker.finished cfg s0 rep).1.claims = s0.claims := by
      unfold Worker.finished; split
      · split
        · rfl
        · unfold Worker.flushReady; split
          · unfold Worker.flush; split <;> simp [Worker.call]
          · rfl
      · unfold Worker.flushReady; split
        · unfold Worker.flush; split <;> simp [Worker.call]
        · rfl
    have hfn_li (s0 : Worker.State) : (Worker.finished cfg s0 rep).1.listing = s0.listing := by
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
        | committed a => cases a <;> exact Nat.le_refl _
        | failed _ | unknown => exact Nat.le_refl _
      · exact Nat.le_refl _
    have hs_en_lt64 : s_en.nextCall < 2 ^ 64 := Nat.lt_of_le_of_lt (hfn_nc _) hlt64_1
    have hs_cl_lt64 : s_cl.nextCall < 2 ^ 64 := Nat.lt_of_le_of_lt hen_nc hs_en_lt64
    have hen_cl_abs : ∀ cl ∈ s_en.claims, cl.1 ≠ Worker.callNumber salt₀ k := by
      dsimp only [s_en]; unfold Worker.enlisted; split
      · let s_mid : Worker.State := match rep.result with
          | .committed (.due ids) =>
            { s_cl with listing := none, listed := Worker.chosen cfg s_cl ids, turn := s_cl.turn + 1 }
          | _ => { s_cl with listing := none }
        have hmid : s_mid.claims = s_cl.claims ∧ s_mid.nextCall = s_cl.nextCall := by
          dsimp only [s_mid]; cases rep.result with
          | committed a => cases a <;> exact ⟨rfl, rfl⟩
          | failed _ | unknown => exact ⟨rfl, rfl⟩
        exact hno_new_cn s_mid (hmid.2 ▸ Nat.lt_of_lt_of_le hlt_s hcl_nc) (hmid.2 ▸ hs_cl_lt64) (hmid.1 ▸ hcl_abs)
      · exact hcl_abs
    have hen_li_abs : s_en.listing.map (·.1) ≠ some (Worker.callNumber salt₀ k) := by
      dsimp only [s_en]; unfold Worker.enlisted; split
      · have hcn_li (s0 : Worker.State) : (Worker.claimNext (W := W) cfg s0).1.listing = s0.listing := by
          unfold Worker.claimNext; split
          · split <;> rfl
          · rfl
        rw [hcn_li]
        cases rep.result with
        | committed a => cases a <;> simp
        | failed _ | unknown => simp
      · next hne => exact hne
    have hfn_abs : (Worker.finished cfg s_en rep).1.finish.map (·.1) ≠ some (Worker.callNumber salt₀ k) := by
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
    have hlt_m : k < (ws r m).nextCall := hk_lt_at m (by omega)
    have hlt64_m : (ws r m).nextCall < 2 ^ 64 := hsteady.2 m
    have hlt64_m1 : (ws r (m + 1)).nextCall < 2 ^ 64 := hsteady.2 (m + 1)
    cases hev : r.label m with
    | none => dsimp only [ws]; rw [r.step_none hev]; exact ih
    | some ev =>
      cases ev with
      | input _ => rw [(worker_input_state hev).1]; exact ih
      | output _ => rw [(worker_output_state hev).1]; exact ih
      | crash => exact absurd hev (hsteady.1 m hm0)
      | restart => rw [(worker_restart_state hev).1]; simp
      | deliver x =>
        cases x with
        | inr _ => rw [(app_deliver_state hev).2.1]; exact ih
        | inl msg =>
          obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hev
          rw [hstate]
          let s := ws r m
          cases msg with
          | tick now_ms salt =>
            let s1 : Worker.State := { Worker.expire cfg s now_ms with now_ms := now_ms, salt := some salt }
            let s2 : Worker.State := if Worker.waiting cfg s1.finish now_ms then s1 else Worker.unsent s1
            have hfl_c (s0 : Worker.State) : (Worker.flush (W := W) cfg s0).1.claims = s0.claims := by
              unfold Worker.flush; split <;> simp [Worker.call]
            have hfl_li (s0 : Worker.State) : (Worker.flush (W := W) cfg s0).1.listing = s0.listing := by
              unfold Worker.flush; split <;> simp [Worker.call]
            have hfl_nc (s0 : Worker.State) : s0.nextCall ≤ (Worker.flush (W := W) cfg s0).1.nextCall := by
              unfold Worker.flush; split <;> simp [Worker.call]
            have hli_c (s0 : Worker.State) : (Worker.list (W := W) cfg s0).1.claims = s0.claims := by
              unfold Worker.list; split <;> simp [Worker.call]
            have hli_fn (s0 : Worker.State) : (Worker.list (W := W) cfg s0).1.finish = s0.finish := by
              unfold Worker.list; split <;> simp [Worker.call]
            have hli_nc (s0 : Worker.State) : s0.nextCall ≤ (Worker.list (W := W) cfg s0).1.nextCall := by
              unfold Worker.list; split <;> simp [Worker.call]
            have hs2_nc : s2.nextCall = s.nextCall := by dsimp only [s2]; split <;> rfl
            have hs2_li : s2.listing = s.listing := by dsimp only [s2]; split <;> rfl
            have hs2_fn : s2.finish.map (·.1) ≠ some (Worker.callNumber salt₀ k) := by
              dsimp only [s2]; split
              · exact ih.2.2
              · simp [Worker.unsent]
            have hfl_lt64 : (Worker.flush (W := W) cfg s2).1.nextCall < 2 ^ 64 := by
              rw [hstate] at hlt64_m1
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
            have hfr_c (s0 : Worker.State) : (Worker.flushReady (W := W) cfg s0).1.claims = s0.claims := by
              unfold Worker.flushReady; split
              · unfold Worker.flush; split <;> simp [Worker.call]
              · rfl
            have hfr_li (s0 : Worker.State) : (Worker.flushReady (W := W) cfg s0).1.listing = s0.listing := by
              unfold Worker.flushReady; split
              · unfold Worker.flush; split <;> simp [Worker.call]
              · rfl
            simp only [Worker.step, Worker.ran]
            split
            · exact ⟨by rw [hfr_c]; exact ih.1, by rw [hfr_li]; exact ih.2.1, hno_new_fr _ hlt_m hlt64_m ih.2.2⟩
            · exact ⟨by rw [hfr_c]; exact ih.1, by rw [hfr_li]; exact ih.2.1, hno_new_fr _ hlt_m hlt64_m ih.2.2⟩
          | store rep =>
            let s_cl := (Worker.claimed cfg s rep).1
            let s_en := (Worker.enlisted cfg s_cl rep).1
            have hcn_nc (s0 : Worker.State) : s0.nextCall ≤ (Worker.claimNext (W := W) cfg s0).1.nextCall := by
              unfold Worker.claimNext; split
              · split <;> simp [Worker.call]
              · exact Nat.le_refl _
            have hfn_nc (s0 : Worker.State) : s0.nextCall ≤ (Worker.finished cfg s0 rep).1.nextCall := by
              unfold Worker.finished; split
              · split
                · exact Nat.le_refl _
                · unfold Worker.flushReady; split
                  · unfold Worker.flush; split <;> simp [Worker.call]
                  · exact Nat.le_refl _
              · unfold Worker.flushReady; split
                · unfold Worker.flush; split <;> simp [Worker.call]
                · exact Nat.le_refl _
            have hfn_c (s0 : Worker.State) : (Worker.finished cfg s0 rep).1.claims = s0.claims := by
              unfold Worker.finished; split
              · split
                · rfl
                · unfold Worker.flushReady; split
                  · unfold Worker.flush; split <;> simp [Worker.call]
                  · rfl
              · unfold Worker.flushReady; split
                · unfold Worker.flush; split <;> simp [Worker.call]
                · rfl
            have hfn_li (s0 : Worker.State) : (Worker.finished cfg s0 rep).1.listing = s0.listing := by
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
                | committed a => cases a <;> exact Nat.le_refl _
                | failed _ | unknown => exact Nat.le_refl _
              · exact Nat.le_refl _
            have hs_en_lt64 : s_en.nextCall < 2 ^ 64 := by
              rw [hstate] at hlt64_m1; exact Nat.lt_of_le_of_lt (hfn_nc _) hlt64_m1
            have hs_cl_lt64 : s_cl.nextCall < 2 ^ 64 := Nat.lt_of_le_of_lt hen_nc hs_en_lt64
            have hcl_abs : ∀ cl ∈ s_cl.claims, cl.1 ≠ Worker.callNumber salt₀ k := by
              dsimp only [s_cl]; unfold Worker.claimed; split
              · next cl0 _ =>
                let s_st := (Worker.started (W := W) cfg { s with claims := s.claims.erase cl0 } cl0.2 rep.result).1
                have hst_c : s_st.claims = s.claims.erase cl0 := by dsimp only [s_st]; unfold Worker.started; split <;> rfl
                have hst_nc : s_st.nextCall = s.nextCall := by dsimp only [s_st]; unfold Worker.started; split <;> rfl
                exact hno_new_cn s_st (hst_nc ▸ hlt_m) (hst_nc ▸ hlt64_m) (hst_c ▸ fun cl h => ih.1 cl (List.mem_of_mem_erase h))
              · exact ih.1
            have hcl_li : s_cl.listing = s.listing := by
              dsimp only [s_cl]; unfold Worker.claimed; split
              · have hcn_li (s0 : Worker.State) : (Worker.claimNext (W := W) cfg s0).1.listing = s0.listing := by
                  unfold Worker.claimNext; split
                  · split <;> rfl
                  · rfl
                rw [hcn_li]; unfold Worker.started; split <;> rfl
              · rfl
            have hcl_fn : s_cl.finish = s.finish := by
              dsimp only [s_cl]; unfold Worker.claimed; split
              · have hcn_fn (s0 : Worker.State) : (Worker.claimNext (W := W) cfg s0).1.finish = s0.finish := by
                  unfold Worker.claimNext; split
                  · split <;> rfl
                  · rfl
                rw [hcn_fn]; unfold Worker.started; split <;> rfl
              · rfl
            have hen_cl_abs : ∀ cl ∈ s_en.claims, cl.1 ≠ Worker.callNumber salt₀ k := by
              dsimp only [s_en]; unfold Worker.enlisted; split
              · let s_mid : Worker.State := match rep.result with
                  | .committed (.due ids) =>
                    { s_cl with listing := none, listed := Worker.chosen cfg s_cl ids, turn := s_cl.turn + 1 }
                  | _ => { s_cl with listing := none }
                have hmid : s_mid.claims = s_cl.claims ∧ s_mid.nextCall = s_cl.nextCall := by
                  dsimp only [s_mid]; cases rep.result with
                  | committed a => cases a <;> exact ⟨rfl, rfl⟩
                  | failed _ | unknown => exact ⟨rfl, rfl⟩
                exact hno_new_cn s_mid (hmid.2 ▸ Nat.lt_of_lt_of_le hlt_m hcl_nc) (hmid.2 ▸ hs_cl_lt64) (hmid.1 ▸ hcl_abs)
              · exact hcl_abs
            have hen_li_abs : s_en.listing.map (·.1) ≠ some (Worker.callNumber salt₀ k) := by
              dsimp only [s_en]; unfold Worker.enlisted; split
              · have hcn_li (s0 : Worker.State) : (Worker.claimNext (W := W) cfg s0).1.listing = s0.listing := by
                  unfold Worker.claimNext; split
                  · split <;> rfl
                  · rfl
                rw [hcn_li]
                cases rep.result with
                | committed a => cases a <;> simp
                | failed _ | unknown => simp
              · rw [hcl_li]; exact ih.2.1
            have hen_fn_abs : s_en.finish.map (·.1) ≠ some (Worker.callNumber salt₀ k) := by
              have : s_en.finish = s_cl.finish := by
                dsimp only [s_en]; unfold Worker.enlisted; split
                · have hcn_fn (s0 : Worker.State) : (Worker.claimNext (W := W) cfg s0).1.finish = s0.finish := by
                    unfold Worker.claimNext; split
                    · split <;> rfl
                    · rfl
                  rw [hcn_fn]
                  cases rep.result with
                  | committed a => cases a <;> rfl
                  | failed _ | unknown => rfl
                · rfl
              rw [this, hcl_fn]; exact ih.2.2
            have hfn_abs : (Worker.finished cfg s_en rep).1.finish.map (·.1) ≠ some (Worker.callNumber salt₀ k) := by
              unfold Worker.finished; split
              · split
                · simp [Worker.unsent]
                · exact hno_new_fr _ (Nat.lt_of_lt_of_le hlt_m (Nat.le_trans hcl_nc hen_nc)) hs_en_lt64 (by simp)
              · exact hno_new_fr _ (Nat.lt_of_lt_of_le hlt_m (Nat.le_trans hcl_nc hen_nc)) hs_en_lt64 hen_fn_abs
            simp only [Worker.step, Worker.stored]
            rw [hfn_c, hfn_li]
            exact ⟨hen_cl_abs, hen_li_abs, hfn_abs⟩

omit [DecidableEq R] in
theorem horizon_waiting_true {horizon : Int64} (hfits : Fits cfg horizon) {id : Nat} :
    Worker.waiting cfg (some (id, horizon)) horizon = true := by
  unfold Worker.waiting
  simp only [decide_eq_true_eq]
  rw [Int64.lt_iff_toInt_lt]
  have h1 : horizon.toInt + cfg.claim_ms < 2 ^ 63 := by have := hfits.2.2.2.2.2.2; omega
  have h2 : -(2 ^ 63 : Int) ≤ horizon.toInt + cfg.claim_ms := by have := hfits.1; omega
  have h3 : cfg.claim_ms < 2 ^ 63 := by have := hfits.1; have := hfits.2.2.2.2.2.2; omega
  have h4 : (horizon + Int64.ofNat cfg.claim_ms).toInt = horizon.toInt + cfg.claim_ms := by
    rw [Int64.toInt_add, Int64.toInt_ofNat_of_lt h3]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [h4]
  have := hfits.2.2.1; omega

omit [DecidableEq R] in
private theorem old_not_waiting {horizon t : Int64} (hfits : Fits cfg horizon)
    (hle : t.toInt + cfg.jobs.lease_ms + cfg.claim_ms ≤ horizon.toInt) {id : Nat} :
    Worker.waiting cfg (some (id, t)) horizon = false := by
  unfold Worker.waiting
  simp only [decide_eq_false_iff_not]
  rw [Int64.lt_iff_toInt_lt]
  have h1 : t.toInt + cfg.claim_ms < 2 ^ 63 := by have := hfits.2.2.2.2.2.2; omega
  have h2 : -(2 ^ 63 : Int) ≤ t.toInt + cfg.claim_ms := by have := t.le_toInt; omega
  have h3 : cfg.claim_ms < 2 ^ 63 := by have := hfits.1; have := hfits.2.2.2.2.2.2; omega
  have h4 : (t + Int64.ofNat cfg.claim_ms).toInt = t.toInt + cfg.claim_ms := by
    rw [Int64.toInt_add, Int64.toInt_ofNat_of_lt h3]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [h4]; omega

omit [DecidableEq R] in
theorem old_not_leased {horizon t : Int64} (hfits : Fits cfg horizon)
    (hle : t.toInt + cfg.jobs.lease_ms + cfg.claim_ms ≤ horizon.toInt) :
    Worker.leased cfg horizon t = false := by
  unfold Worker.leased
  simp only [decide_eq_false_iff_not]
  rw [Int64.lt_iff_toInt_lt]
  have h1 : t.toInt + cfg.jobs.lease_ms < 2 ^ 63 := by have := hfits.2.2.2.2.2.2; omega
  have h2 : -(2 ^ 63 : Int) ≤ t.toInt + cfg.jobs.lease_ms := by have := t.le_toInt; omega
  have h3 : cfg.jobs.lease_ms < 2 ^ 63 := by have := hfits.1; have := hfits.2.2.2.2.2.2; omega
  have h4 : (t + Int64.ofNat cfg.jobs.lease_ms).toInt = t.toInt + cfg.jobs.lease_ms := by
    rw [Int64.toInt_add, Int64.toInt_ofNat_of_lt h3]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [h4]; omega

/-- From `m_ready` on, the worker is up at `horizon` with `salt₀`, no stale ticks remain, and
every `claims`, `finish`, and `running` entry is post-`n₀`. From `m_quiet ≥ max m_ready n` on,
every `[n₀, m_ready)` worker store call is answered, delivered, and `Gone` from all worlds, so
every active `claims`, `finish`, or waiting `listing` entry was emitted at `≥ m_ready` with
`since_ms = horizon`. -/
structure QuietRegime (r : Run cfg q app clients dbcfg start svc event ctxs fcfg)
    (n₀ salt₀ n : Nat) (horizon : Int64) where
  m_ready : Nat
  m_quiet : Nat
  hm_n0 : n₀ ≤ m_ready
  hm_rq : m_ready ≤ m_quiet
  hm_nq : n ≤ m_quiet
  hup : ∀ m, m_ready ≤ m → (r.state m).1.up = true
  hnow : ∀ m, m_ready ≤ m → (ws r m).now_ms = horizon
  hsalt : ∀ m, m_ready ≤ m → (ws r m).salt = some salt₀
  hticks_net : ∀ m, m_ready ≤ m → ∀ t salt,
    Sum.inl (Worker.In.tick t salt) ∈ (r.state m).1.inbox → t = horizon ∧ salt = salt₀
  hticks_inf : ∀ m, m_ready ≤ m → ∃ m', m ≤ m' ∧ r.label m' = some (.input (.inl (.tick horizon salt₀)))
  hpre_gone : ∀ m_c msg c, n₀ ≤ m_c → m_c < m_ready → r.label m_c = some (.deliver (.inl msg)) →
    (ws r (m_c + 1)).salt = some salt₀ →
    Worker.Out.store c ∈ (Worker.step cfg (ws r m_c) msg).2 →
    ∀ m, m_quiet ≤ m → ∀ w ∈ (storeAt r m).worlds, Gone (2 * c.id) w
  hclaims : ∀ m, m_quiet ≤ m → ∀ cl ∈ (ws r m).claims,
    cl.2 = horizon ∧
    ∃ m_c msg c, m_ready ≤ m_c ∧ m_c < m ∧ r.label m_c = some (.deliver (.inl msg)) ∧
      Worker.Out.store c ∈ (Worker.step cfg (ws r m_c) msg).2 ∧
      c.id = cl.1
  hfinish : ∀ m, m_quiet ≤ m → ∀ fn, (ws r m).finish = some fn →
    fn.2 = horizon ∧ (ws r m).sent ≠ [] ∧
    ∃ m_f msg c, m_ready ≤ m_f ∧ m_f < m ∧ r.label m_f = some (.deliver (.inl msg)) ∧
      Worker.Out.store c ∈ (Worker.step cfg (ws r m_f) msg).2 ∧
      c.id = fn.1
  hlisting : ∀ m, m_quiet ≤ m → ∀ li, (ws r m).listing = some li →
    Worker.waiting cfg (some li) horizon = true →
    li.2 = horizon ∧
    ∃ m_l msg c, m_ready ≤ m_l ∧ m_l < m ∧ r.label m_l = some (.deliver (.inl msg)) ∧
      Worker.Out.store c ∈ (Worker.step cfg (ws r m_l) msg).2 ∧
      c.id = li.1
  hrunning : ∀ m, m_ready ≤ m → ∀ a ∈ (ws r m).running,
    ∃ m_s msg run w, n₀ ≤ m_s ∧ m_s < m ∧ r.label m_s = some (.deliver (.inl msg)) ∧
      Worker.Out.run run a.lease cfg.attempt_ms w ∈ (Worker.step cfg (ws r m_s) msg).2 ∧
      run.job = a.id

theorem reach_quiet {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    (hfair : Fair r)
    {n₀ salt₀ wait_ms : Nat} {horizon : Int64} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.label m = some (.input (.inl (.tick t salt))) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.label m = some (.input (.inl (.tick t salt))) → salt ≠ salt₀)
    (hcommits : StoreCommits r n₀ wait_ms) (n : Nat) :
    Nonempty (QuietRegime r n₀ salt₀ n horizon) := by
  obtain ⟨m_t1, hm_t1, _, hall_t, hinf_t⟩ := horizon_tick_after hclock hsalt_post
  obtain ⟨m_clean, hm_clean, hclean_net⟩ := clean_bad_ticks hfair hsteady hm_t1 hall_t
  obtain ⟨m_t2, hm_t2, hev_t2⟩ := hinf_t m_clean (by omega)
  obtain ⟨m_d2, hm_d2, hev_d2⟩ := input_delivered hfair hsteady (by omega) hev_t2
  let m_ready := m_d2 + 1
  have hm_n0 : n₀ ≤ m_ready := by omega
  have hup_d2 : (r.state m_ready).1.up = true := (deliver_up hev_d2).2
  have hup : ∀ m, m_ready ≤ m → (r.state m).1.up = true := fun m hm =>
    up_stays_steady hsteady hm_n0 hm hup_d2
  have hnow_salt : ∀ m, m_ready ≤ m → (ws r m).now_ms = horizon ∧ (ws r m).salt = some salt₀ := by
    intro m hm
    induction m, hm using le_induction with
    | base =>
      obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hev_d2
      rw [hstate, step_now_eq, step_salt_eq]; exact ⟨rfl, rfl⟩
    | succ m hm ih =>
      have hm0 : n₀ ≤ m := by omega
      cases hev : r.label m with
      | none => dsimp only [ws]; rw [r.step_none hev]; exact ih
      | some ev =>
        cases ev with
        | input _ => rw [(worker_input_state hev).1]; exact ih
        | output _ => rw [(worker_output_state hev).1]; exact ih
        | crash => exact absurd hev (hsteady.1 m hm0)
        | restart =>
          have hdown := restart_down hev
          simp [hup m hm] at hdown
        | deliver x =>
          cases x with
          | inr _ => rw [(app_deliver_state hev).2.1]; exact ih
          | inl msg =>
            obtain ⟨hmem, hstate, -, -⟩ := worker_deliver_state hev
            rw [hstate]
            cases msg with
            | tick t salt =>
              obtain ⟨rfl, rfl⟩ := hclean_net m (by omega) t salt hmem
              rw [step_now_eq, step_salt_eq]; exact ⟨rfl, rfl⟩
            | store _ | ran _ _ _ =>
              rw [step_now_eq, step_salt_eq]; exact ih
  have hno_old : ∀ m, m_ready ≤ m →
      (∀ cl ∈ (ws r m).claims, PostCallOrigin r n₀ salt₀ m cl.1 cl.2) ∧
      (∀ fn, (ws r m).finish = some fn → (ws r m).sent ≠ [] ∧ PostCallOrigin r n₀ salt₀ m fn.1 fn.2) ∧
      (∀ a ∈ (ws r m).running,
        ∃ m_s msg run w, n₀ ≤ m_s ∧ m_s < m ∧ r.label m_s = some (.deliver (.inl msg)) ∧
          Worker.Out.run run a.lease cfg.attempt_ms w ∈ (Worker.step cfg (ws r m_s) msg).2 ∧
          run.job = a.id) := by
    have hor := origin_inv hsteady hclock hsalt_pos hsalt_post hsalt_pre
    have hfl_c (s0 : Worker.State) : (Worker.flush (W := W) cfg s0).1.claims = s0.claims := by
      unfold Worker.flush; split <;> simp [Worker.call]
    have hfl_r (s0 : Worker.State) : (Worker.flush (W := W) cfg s0).1.running = s0.running := by
      unfold Worker.flush; split <;> simp [Worker.call]
    have hfr_c (s0 : Worker.State) : (Worker.flushReady (W := W) cfg s0).1.claims = s0.claims := by
      unfold Worker.flushReady; split
      · exact hfl_c _
      · rfl
    have hfr_r (s0 : Worker.State) : (Worker.flushReady (W := W) cfg s0).1.running = s0.running := by
      unfold Worker.flushReady; split
      · exact hfl_r _
      · rfl
    have hli_c (s0 : Worker.State) : (Worker.list (W := W) cfg s0).1.claims = s0.claims := by
      unfold Worker.list; split <;> simp [Worker.call]
    have hli_fn (s0 : Worker.State) : (Worker.list (W := W) cfg s0).1.finish = s0.finish := by
      unfold Worker.list; split <;> simp [Worker.call]
    have hli_r (s0 : Worker.State) : (Worker.list (W := W) cfg s0).1.running = s0.running := by
      unfold Worker.list; split <;> simp [Worker.call]
    have hnot_old_at_horizon : ∀ id, ¬OldCallEntry cfg horizon salt₀ id horizon := by
      intro id hold; have h1 := hold.1; have h2 := hfits.2.2.1; have h3 := hfits.2.2.2.1; omega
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
          have hcl_ex : cl ∈ (Worker.expire cfg (ws r m_d2) horizon).claims := by split at hcl <;> exact hcl
          have hle := (List.mem_filter.mp hcl_ex).2
          rw [old_not_leased hfits hold.1] at hle; cases hle
        · exact hpost
      · intro fn hfn
        rcases (hor m_ready).2.2.1 fn hfn with hold | hpost
        · exfalso
          rcases fn with ⟨fid, ft⟩
          rw [hstate] at hfn
          simp only [Worker.step, Worker.tick, hli_fn] at hfn
          let s1 : Worker.State := { Worker.expire cfg (ws r m_d2) horizon with now_ms := horizon, salt := some salt₀ }
          let s2 : Worker.State := if Worker.waiting cfg s1.finish horizon then s1 else Worker.unsent s1
          have hfn' : (Worker.flush (W := W) cfg s2).1.finish = some (fid, ft) := hfn
          unfold Worker.flush at hfn'
          split at hfn'
          · dsimp only [s2] at hfn'
            split at hfn'
            · next hw => rw [hfn'] at hw; rw [old_not_waiting hfits hold.1] at hw; cases hw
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
          have ha_ex : a ∈ (Worker.expire cfg (ws r m_d2) horizon).running := by split at ha <;> exact ha
          have hle := (List.mem_filter.mp ha_ex).2
          rw [old_not_leased hfits hold] at hle; cases hle
        · exact hpost
    | succ m hm ih =>
      have hm0 : n₀ ≤ m := by omega
      have hnow_m := (hnow_salt m hm).1
      have hsame_next : ws r (m + 1) = ws r m →
          (∀ cl ∈ (ws r (m + 1)).claims, PostCallOrigin r n₀ salt₀ (m + 1) cl.1 cl.2) ∧
          (∀ fn, (ws r (m + 1)).finish = some fn →
            (ws r (m + 1)).sent ≠ [] ∧ PostCallOrigin r n₀ salt₀ (m + 1) fn.1 fn.2) ∧
          (∀ a ∈ (ws r (m + 1)).running,
            ∃ m_s msg run w, n₀ ≤ m_s ∧ m_s < m + 1 ∧ r.label m_s = some (.deliver (.inl msg)) ∧
              Worker.Out.run run a.lease cfg.attempt_ms w ∈ (Worker.step cfg (ws r m_s) msg).2 ∧
              run.job = a.id) := by
        intro heq; rw [heq]
        exact ⟨fun cl h => postCallOrigin_mono (ih.1 cl h),
          fun fn h => ⟨(ih.2.1 fn h).1, postCallOrigin_mono (ih.2.1 fn h).2⟩,
          fun a h => by obtain ⟨m_s, msg, run, w, h1, h2, h3, h4, h5⟩ := ih.2.2 a h
                        exact ⟨m_s, msg, run, w, h1, Nat.lt_succ_of_lt h2, h3, h4, h5⟩⟩
      cases hev : r.label m with
      | none => exact hsame_next (by dsimp only [ws]; rw [r.step_none hev])
      | some ev =>
        cases ev with
        | input _ => exact hsame_next (worker_input_state hev).1
        | output _ => exact hsame_next (worker_output_state hev).1
        | crash => exact absurd hev (hsteady.1 m hm0)
        | restart =>
          have hdown := restart_down hev; simp [hup m hm] at hdown
        | deliver x =>
          cases x with
          | inr _ => exact hsame_next (app_deliver_state hev).2.1
          | inl msg =>
            obtain ⟨hmem, hstate, -, -⟩ := worker_deliver_state hev
            refine ⟨?_, ?_, ?_⟩
            · intro cl hcl
              rcases (hor (m + 1)).1 cl hcl with hold | hpost
              · exfalso
                by_cases hprev : cl ∈ (ws r m).claims
                · obtain ⟨m_c, _, _, k, _, _, _, _, _, _, _, hcn, hklt⟩ := ih.1 cl hprev
                  exact hold.2 k (Nat.lt_trans hklt (hsteady.2 m)) hcn
                · rw [hstate] at hcl
                  cases msg with
                  | tick now_ms salt =>
                    simp only [Worker.step, Worker.tick, hli_c, hfl_c] at hcl
                    have : cl ∈ (Worker.expire cfg (ws r m) now_ms).claims := by split at hcl <;> exact hcl
                    exact hprev (List.mem_filter.mp this).1
                  | ran _ _ _ =>
                    simp only [Worker.step, Worker.ran] at hcl
                    split at hcl <;> (rw [hfr_c] at hcl; exact hprev hcl)
                  | store rep =>
                    have hfn_c (s0 : Worker.State) : (Worker.finished cfg s0 rep).1.claims = s0.claims := by
                      unfold Worker.finished; split
                      · split
                        · rfl
                        · exact hfr_c _
                      · exact hfr_c _
                    have hcn_new (s0 : Worker.State) (hnow0 : s0.now_ms = horizon)
                        (hmem0 : cl ∈ (Worker.claimNext (W := W) cfg s0).1.claims) :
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
                    let s_cl := (Worker.claimed cfg (ws r m) rep).1
                    have hs_cl_now : s_cl.now_ms = horizon := by
                      dsimp only [s_cl]; unfold Worker.claimed; split
                      · have hcn_n (s0 : Worker.State) : (Worker.claimNext (W := W) cfg s0).1.now_ms = s0.now_ms := by
                          unfold Worker.claimNext; split
                          · split <;> rfl
                          · rfl
                        dsimp only; rw [hcn_n]; unfold Worker.started; split <;> exact hnow_m
                      · exact hnow_m
                    have hcl_or : cl ∈ s_cl.claims ∨ cl.2 = horizon := by
                      unfold Worker.enlisted at hcl; split at hcl
                      · let s_mid : Worker.State := match rep.result with
                          | .committed (.due ids) =>
                            { s_cl with listing := none, listed := Worker.chosen cfg s_cl ids, turn := s_cl.turn + 1 }
                          | _ => { s_cl with listing := none }
                        have hmid : s_mid.now_ms = horizon ∧ s_mid.claims = s_cl.claims := by
                          dsimp only [s_mid]; cases rep.result with
                          | committed a => cases a <;> exact ⟨hs_cl_now, rfl⟩
                          | failed _ | unknown => exact ⟨hs_cl_now, rfl⟩
                        have hcl_mid : cl ∈ (Worker.claimNext (W := W) cfg s_mid).1.claims := hcl
                        rcases hcn_new s_mid hmid.1 hcl_mid with h | h
                        · exact .inl (hmid.2 ▸ h)
                        · exact .inr h
                      · exact .inl hcl
                    rcases hcl_or with hcl_cl | hcl_hz
                    · dsimp only [s_cl] at hcl_cl
                      unfold Worker.claimed at hcl_cl; split at hcl_cl
                      · next cl0 _ =>
                        let s_st := (Worker.started (W := W) cfg { ws r m with claims := (ws r m).claims.erase cl0 } cl0.2 rep.result).1
                        have hst_n : s_st.now_ms = horizon := by dsimp only [s_st]; unfold Worker.started; split <;> exact hnow_m
                        have hst_c : s_st.claims = (ws r m).claims.erase cl0 := by dsimp only [s_st]; unfold Worker.started; split <;> rfl
                        have hcl_st : cl ∈ (Worker.claimNext (W := W) cfg s_st).1.claims := hcl_cl
                        rcases hcn_new s_st hst_n hcl_st with h | h
                        · rw [hst_c] at h; exact hprev (List.mem_of_mem_erase h)
                        · exact hnot_old_at_horizon cl.1 (h ▸ hold)
                      · exact hprev hcl_cl
                    · exact hnot_old_at_horizon cl.1 (hcl_hz ▸ hold)
              · exact hpost
            · intro fn hfn
              rcases (hor (m + 1)).2.2.1 fn hfn with hold | hpost
              · exfalso
                by_cases hprev : (ws r m).finish = some fn
                · obtain ⟨-, m_f, _, _, k, _, _, _, _, _, _, _, hcn, hklt⟩ := ih.2.1 fn hprev
                  exact hold.2 k (Nat.lt_trans hklt (hsteady.2 m)) hcn
                · have hfl_new (s0 : Worker.State) (hnow0 : s0.now_ms = horizon)
                      (hf0 : (Worker.flush (W := W) cfg s0).1.finish = some fn) :
                      s0.finish = some fn ∨ fn.2 = horizon := by
                    unfold Worker.flush at hf0; split at hf0
                    · exact .inl hf0
                    · simp only [Option.some.injEq] at hf0; subst hf0; exact .inr hnow0
                  have hfr_new {s0 : Worker.State} (hf0 : (Worker.flushReady (W := W) cfg s0).1.finish = some fn)
                      (hnow0 : s0.now_ms = horizon) :
                      s0.finish = some fn ∨ fn.2 = horizon := by
                    unfold Worker.flushReady at hf0; split at hf0
                    · exact hfl_new s0 hnow0 hf0
                    · exact .inl hf0
                  rw [hstate] at hfn
                  cases msg with
                  | tick now_ms salt =>
                    obtain ⟨ht, hs⟩ := hclean_net m (by omega) now_ms salt hmem; subst now_ms; subst salt
                    simp only [Worker.step, Worker.tick, hli_fn] at hfn
                    let s1 : Worker.State := { Worker.expire cfg (ws r m) horizon with now_ms := horizon, salt := some salt₀ }
                    let s2 : Worker.State := if Worker.waiting cfg s1.finish horizon then s1 else Worker.unsent s1
                    have hs2_now : s2.now_ms = horizon := by dsimp only [s2]; split <;> rfl
                    have hfn_s2 : (Worker.flush (W := W) cfg s2).1.finish = some fn := hfn
                    rcases hfl_new s2 hs2_now hfn_s2 with hs2_fn | hhz
                    · dsimp only [s2] at hs2_fn; split at hs2_fn
                      · exact hprev hs2_fn
                      · cases hs2_fn
                    · exact hnot_old_at_horizon fn.1 (hhz ▸ hold)
                  | ran id lease reply =>
                    simp only [Worker.step, Worker.ran] at hfn
                    split at hfn
                    · rcases hfr_new hfn hnow_m with h | h
                      · exact hprev h
                      · exact hnot_old_at_horizon fn.1 (h ▸ hold)
                    · rcases hfr_new hfn hnow_m with h | h
                      · exact hprev h
                      · exact hnot_old_at_horizon fn.1 (h ▸ hold)
                  | store rep =>
                    simp only [Worker.step, Worker.stored] at hfn
                    let s_cl := (Worker.claimed cfg (ws r m) rep).1
                    let s_en := (Worker.enlisted cfg s_cl rep).1
                    have hs_en_now : s_en.now_ms = horizon := by
                      have hcn_n (s0 : Worker.State) : (Worker.claimNext (W := W) cfg s0).1.now_ms = s0.now_ms := by
                        unfold Worker.claimNext; split
                        · split <;> rfl
                        · rfl
                      have hs_cl_n : s_cl.now_ms = horizon := by
                        dsimp only [s_cl]; unfold Worker.claimed; split
                        · dsimp only; rw [hcn_n]; unfold Worker.started; split <;> exact hnow_m
                        · exact hnow_m
                      dsimp only [s_en]; unfold Worker.enlisted; split
                      · rw [hcn_n]; cases rep.result with
                        | committed a => cases a <;> exact hs_cl_n
                        | failed _ | unknown => exact hs_cl_n
                      · exact hs_cl_n
                    have hs_en_fn : s_en.finish = (ws r m).finish := by
                      have hcn_fn (s0 : Worker.State) : (Worker.claimNext (W := W) cfg s0).1.finish = s0.finish := by
                        unfold Worker.claimNext; split
                        · split <;> rfl
                        · rfl
                      have hs_cl_fn : s_cl.finish = (ws r m).finish := by
                        dsimp only [s_cl]; unfold Worker.claimed; split
                        · dsimp only; rw [hcn_fn]; unfold Worker.started; split <;> rfl
                        · rfl
                      dsimp only [s_en]; unfold Worker.enlisted; split
                      · rw [hcn_fn]; cases rep.result with
                        | committed a => cases a <;> exact hs_cl_fn
                        | failed _ | unknown => exact hs_cl_fn
                      · exact hs_cl_fn
                    have hfn_en : (Worker.finished cfg s_en rep).1.finish = some fn := hfn
                    unfold Worker.finished at hfn_en; split at hfn_en
                    · split at hfn_en
                      · cases hfn_en
                      · rcases hfr_new hfn_en hs_en_now with h | h
                        · cases h
                        · exact hnot_old_at_horizon fn.1 (h ▸ hold)
                    · rcases hfr_new hfn_en hs_en_now with h | h
                      · exact hprev (hs_en_fn ▸ h)
                      · exact hnot_old_at_horizon fn.1 (h ▸ hold)
              · exact hpost
            · intro a ha
              by_cases hprev : a ∈ (ws r m).running
              · obtain ⟨m_s, msg', run, w, h1, h2, h3, h4, h5⟩ := ih.2.2 a hprev
                exact ⟨m_s, msg', run, w, h1, Nat.lt_succ_of_lt h2, h3, h4, h5⟩
              · rw [hstate] at ha
                cases msg with
                | tick now_ms salt =>
                  simp only [Worker.step, Worker.tick, hli_r, hfl_r] at ha
                  have : a ∈ (Worker.expire cfg (ws r m) now_ms).running := by split at ha <;> exact ha
                  exact absurd (List.mem_filter.mp this).1 hprev
                | ran _ _ _ =>
                  simp only [Worker.step, Worker.ran] at ha
                  split at ha <;> (rw [hfr_r] at ha; exact absurd (List.mem_filter.mp ha).1 hprev)
                | store rep =>
                  have hfn_r (s0 : Worker.State) : (Worker.finished cfg s0 rep).1.running = s0.running := by
                    unfold Worker.finished; split
                    · split
                      · rfl
                      · exact hfr_r _
                    · exact hfr_r _
                  have hcn_r (s0 : Worker.State) : (Worker.claimNext (W := W) cfg s0).1.running = s0.running := by
                    unfold Worker.claimNext; split
                    · split <;> rfl
                    · rfl
                  have hen_r (s0 : Worker.State) : (Worker.enlisted cfg s0 rep).1.running = s0.running := by
                    unfold Worker.enlisted; split
                    · rw [hcn_r]; cases rep.result with
                      | committed a => cases a <;> rfl
                      | failed _ | unknown => rfl
                    · rfl
                  simp only [Worker.step, Worker.stored, hfn_r, hen_r] at ha
                  unfold Worker.claimed at ha; split at ha
                  · next cl0 hfind =>
                    dsimp only at ha; rw [hcn_r] at ha
                    unfold Worker.started at ha; split at ha
                    · next j hres =>
                      simp only [List.mem_append, List.mem_singleton] at ha
                      rcases ha with ha | rfl
                      · exact absurd ha hprev
                      · refine ⟨m, .store rep, j.run, j.work, hm0, Nat.lt_succ_self m, hev, ?_, rfl⟩
                        simp only [Worker.step, Worker.stored, List.mem_append]
                        left; left; unfold Worker.claimed; rw [hfind]
                        apply List.mem_append_left
                        unfold Worker.started; rw [hres]; simp [Worker.attempt]
                    · exact absurd ha hprev
                  · exact absurd ha hprev
  have hsingle_bound : ∀ (m_c : Nat) (msg : Worker.In W R) (outs : List (Worker.Out W)),
      n₀ ≤ m_c → r.label m_c = some (.deliver (.inl msg)) →
      (ws r (m_c + 1)).salt = some salt₀ →
      (∀ o ∈ outs, o ∈ (Worker.step cfg (ws r m_c) msg).2) →
      ∃ M, ∀ c, Worker.Out.store c ∈ outs →
        ∃ m_ans m_del a, m_c < m_ans ∧ m_ans < m_del ∧ m_del < M ∧
          r.label m_del = some (.deliver (.inl (.store ⟨c.id, .committed a⟩))) ∧
          (∀ m, M ≤ m → ∀ w ∈ (storeAt r m).worlds, Gone (2 * c.id) w) := by
    intro m_c msg outs hm_c hev hsalt hsub
    induction outs with
    | nil => exact ⟨0, fun _ h => nomatch h⟩
    | cons out rest ih =>
      obtain ⟨M_rest, hrest⟩ := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
      cases out with
      | store c0 =>
        obtain ⟨m_out, m_ans, a0, hm_out, hm_ans, hev_out, hev_ans, hgone_out, huniq, -, -, -⟩ :=
          fresh_call_post_n0 hfair hsteady hsalt_pos hsalt_pre hcommits hm_c hev hsalt
            (hsub _ List.mem_cons_self)
        obtain ⟨m_del, hm_del, hev_del⟩ := input_delivered hfair hsteady (by omega) hev_ans
        have hgone_after : ∀ m, m_ans + 1 ≤ m → ∀ w ∈ (storeAt r m).worlds, Gone (2 * c0.id) w := by
          have hpost := committed_call_post hm_ans hev_out hgone_out huniq hev_ans
            (P := fun _ _ => True)
            (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
            (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
          intro m hm w hw
          exact hpost.2 m hm w hw w (Db.expand_self w _)
        refine ⟨max (m_del + 1) M_rest, fun c hc => ?_⟩
        rcases List.mem_cons.mp hc with heq | hmem
        · cases heq
          exact ⟨m_ans, m_del, a0, by omega, hm_del, by omega, hev_del,
            fun m hm => hgone_after m (by omega)⟩
        · obtain ⟨ma, md, a', h1, h2, h3, h4, h5⟩ := hrest c hmem
          exact ⟨ma, md, a', h1, h2, by omega, h4, fun m hm => h5 m (by omega)⟩
      | run _ _ _ _ =>
        refine ⟨M_rest, fun c hc => ?_⟩
        rcases List.mem_cons.mp hc with heq | hmem
        · cases heq
        · exact hrest c hmem
  have hall_pre : ∀ bound, ∃ M, max m_ready n ≤ M ∧
      ∀ m_c msg c, n₀ ≤ m_c → m_c < bound → r.label m_c = some (.deliver (.inl msg)) →
        (ws r (m_c + 1)).salt = some salt₀ →
        Worker.Out.store c ∈ (Worker.step cfg (ws r m_c) msg).2 →
        ∃ m_del a, m_c < m_del ∧ m_del < M ∧
          r.label m_del = some (.deliver (.inl (.store ⟨c.id, .committed a⟩))) ∧
          (∀ m, M ≤ m → ∀ w ∈ (storeAt r m).worlds, Gone (2 * c.id) w) := by
    intro bound
    induction bound with
    | zero => exact ⟨max m_ready n, Nat.le_refl _, fun _ _ _ _ h => nomatch h⟩
    | succ b ih =>
      obtain ⟨M_prev, hM_prev, hprev⟩ := ih
      by_cases hbn0 : n₀ ≤ b
      · cases hev : r.label b with
        | none =>
          refine ⟨M_prev, hM_prev, fun m_c msg c h1 h2 hev' => ?_⟩
          have hlt : m_c < b := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h2) (fun h => by rw [h, hev] at hev'; cases hev')
          exact hprev m_c msg c h1 hlt hev'
        | some ev =>
          cases ev with
          | deliver x =>
            cases x with
            | inl msg0 =>
              by_cases hsb : (ws r (b + 1)).salt = some salt₀
              · obtain ⟨Mb, hMb⟩ := hsingle_bound b msg0 _ hbn0 hev hsb (fun _ h => h)
                refine ⟨max M_prev Mb, by omega, fun m_c msg c h1 h2 hev' hsalt hc => ?_⟩
                by_cases heqb : m_c = b
                · subst heqb
                  rw [hev] at hev'; cases hev'
                  obtain ⟨ma, md, a', h1', h2', h3', h4', h5'⟩ := hMb c hc
                  exact ⟨md, a', by omega, by omega, h4', fun m hm => h5' m (by omega)⟩
                · obtain ⟨md, a', h1', h2', h3', h4'⟩ := hprev m_c msg c h1 (by omega) hev' hsalt hc
                  exact ⟨md, a', h1', by omega, h3', fun m hm => h4' m (by omega)⟩
              · refine ⟨M_prev, hM_prev, fun m_c msg c h1 h2 hev' hsalt => ?_⟩
                have hlt : m_c < b := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h2) (fun h => by subst h; exact hsb hsalt)
                exact hprev m_c msg c h1 hlt hev' hsalt
            | inr _ =>
              refine ⟨M_prev, hM_prev, fun m_c msg c h1 h2 hev' => ?_⟩
              have hlt : m_c < b := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h2) (fun h => by rw [h, hev] at hev'; cases hev')
              exact hprev m_c msg c h1 hlt hev'
          | input _ | output _ | crash | restart =>
            refine ⟨M_prev, hM_prev, fun m_c msg c h1 h2 hev' => ?_⟩
            have hlt : m_c < b := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h2) (fun h => by rw [h, hev] at hev'; cases hev')
            exact hprev m_c msg c h1 hlt hev'
      · refine ⟨M_prev, hM_prev, fun m_c msg c h1 h2 => ?_⟩
        exact hprev m_c msg c h1 (by omega)
  obtain ⟨m_quiet, hm_qge, hpre_all⟩ := hall_pre m_ready
  have hmust_be_ge_ready : ∀ m, m_quiet ≤ m → ∀ id since_ms,
      PostCallOrigin r n₀ salt₀ m id since_ms →
      (∀ m_c msg c, m_ready ≤ m_c → m_c < m → r.label m_c = some (.deliver (.inl msg)) →
        Worker.Out.store c ∈ (Worker.step cfg (ws r m_c) msg).2 →
        c.id = id → since_ms = horizon → False) →
      (∀ cl ∈ (ws r m).claims, cl.1 ≠ id) ∧
      (ws r m).listing.map (·.1) ≠ some id ∧
      (ws r m).finish.map (·.1) ≠ some id := by
    intro m hm id since_ms hpo hno_ge
    obtain ⟨m_c, msg, c, k, hm_c0, hm_clt, hev_c, hsalt_c, hc_mem, hcid, hnow_c, hcn, hklt⟩ := hpo
    by_cases hlt_r : m_c < m_ready
    · obtain ⟨m_del, a', h1, h2, hdel, _⟩ := hpre_all m_c msg c hm_c0 hlt_r hev_c hsalt_c hc_mem
      rw [hcid, hcn] at hdel
      obtain ⟨-, hstate_c, -, -⟩ := worker_deliver_state hev_c
      obtain ⟨-, hnum, -⟩ := (Worker.step_calls_numbered cfg (ws r m_c) msg).1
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
      have hclr := call_cleared_after_delivery hsteady hclock hsalt_pos hsalt_post hsalt_pre hm_c0 h1 hk'hi hdel m (by omega)
      rw [← hcn] at hclr
      exact hclr
    · exfalso
      have hge_r : m_ready ≤ m_c := Nat.le_of_not_lt hlt_r
      have hnow_hz : since_ms = horizon := hnow_c.trans (hnow_salt (m_c + 1) (by omega)).1
      exact hno_ge m_c msg c hge_r hm_clt hev_c hc_mem hcid hnow_hz
  refine ⟨⟨m_ready, m_quiet, hm_n0, by omega, by omega, hup,
    fun m hm => (hnow_salt m hm).1, fun m hm => (hnow_salt m hm).2,
    fun m hm => hclean_net m (by omega),
    fun m hm => hinf_t m (by omega),
    fun m_c msg c h1 h2 h3 h4 h5 m hm => by
      obtain ⟨_, _, _, _, _, hgone⟩ := hpre_all m_c msg c h1 h2 h3 h4 h5
      exact hgone m hm,
    ?_, ?_, ?_, fun m hm => (hno_old m hm).2.2⟩⟩
  · intro m hm cl hcl
    have hpo := (hno_old m (by omega)).1 cl hcl
    refine Classical.byContradiction fun hnot => ?_
    have hclr := hmust_be_ge_ready m hm cl.1 cl.2 hpo (fun m_c msg c h1 h2 h3 h4 h5 h6 =>
      hnot ⟨h6, m_c, msg, c, h1, h2, h3, h4, h5⟩)
    exact hclr.1 cl hcl rfl
  · intro m hm fn hfn
    obtain ⟨hsent, hpo⟩ := (hno_old m (by omega)).2.1 fn hfn
    refine Classical.byContradiction fun hnot => ?_
    have hclr := hmust_be_ge_ready m hm fn.1 fn.2 hpo (fun m_c msg c h1 h2 h3 h4 h5 h6 =>
      hnot ⟨h6, hsent, m_c, msg, c, h1, h2, h3, h4, h5⟩)
    exact hclr.2.2 (by rw [hfn]; rfl)
  · intro m hm li hli hwait
    rcases (origin_inv hsteady hclock hsalt_pos hsalt_post hsalt_pre m).2.1 li hli with hold | hpo
    · rw [old_not_waiting hfits hold.1] at hwait; cases hwait
    · refine Classical.byContradiction fun hnot => ?_
      have hclr := hmust_be_ge_ready m hm li.1 li.2 hpo (fun m_c msg c h1 h2 h3 h4 h5 h6 =>
        hnot ⟨h6, m_c, msg, c, h1, h2, h3, h4, h5⟩)
      exact hclr.2.1 (by rw [hli]; rfl)

/-- Whenever `Worker.list` fires a `.due` call at `m_due ≥ Q.m_quiet`, every `HighClaim` for job `k`
is `Gone` from all worlds at `m_ans_due` (the step where that `.due` call commits). -/
theorem highClaims_gone_at_due {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    (hfair : Fair r)
    {n₀ salt₀ wait_ms n : Nat} {horizon k : Int64} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.label m = some (.input (.inl (.tick t salt))) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.label m = some (.input (.inl (.tick t salt))) → salt ≠ salt₀)
    (hcommits : StoreCommits r n₀ wait_ms)
    (qr : QuietRegime r n₀ salt₀ n horizon)
    {m_due m_ans_due : Nat} {c_due : Db.Call Req} {lim : Nat}
    (hm_due : qr.m_quiet ≤ m_due)
    (hev_due : r.label m_due = some (.deliver (.inl (.tick horizon salt₀))))
    (hc_due : Worker.Out.store (W := W) c_due ∈ (Worker.step (W := W) cfg (ws r m_due) (.tick horizon salt₀)).2)
    (_hreq_due : c_due.request = .due horizon lim)
    (hm_ans : m_due < m_ans_due)
    (hno_rep_due : ∀ j rep, j < m_ans_due → r.label j = some (.input (.inl (.store rep))) → rep.id ≠ c_due.id)
    (hlisting_due : (ws r (m_due + 1)).listing = some (c_due.id, horizon))
    (hlisted_due : (ws r (m_due + 1)).listed = [])
    (hno_wait_claims : (ws r m_due).claims.any (fun cl => Worker.waiting cfg (some cl) horizon) = false) :
    ∀ id, IsHighClaimId r horizon k id → ∀ w ∈ (storeAt r m_ans_due).worlds, Gone id w := by
  have hno_store_net : ∀ (cid M : Nat),
      (∀ j rep, j < M → r.label j = some (.input (.inl (.store rep))) → rep.id ≠ cid) →
      ∀ m, m ≤ M → ∀ rep, Sum.inl (Worker.In.store rep) ∈ (r.state m).1.inbox → rep.id ≠ cid := by
    intro cid M hno_rep m hm
    induction m with
    | zero =>
      have h0 := r.init
      simp only [WorldSpec, Process.withOutside] at h0
      rw [h0]; simp [Process.World.init]
    | succ m ih =>
      have ih' := ih (by omega)
      cases hev : r.label m with
      | none => rw [r.step_none hev]; exact ih'
      | some ev =>
        cases ev with
        | input x =>
          intro rep hmem
          rw [(worker_input_state hev).2.1] at hmem
          simp only [List.mem_append, List.mem_singleton] at hmem
          rcases hmem with hmem | hEq
          · exact ih' rep hmem
          · cases x with
            | inl wi =>
              cases wi with
              | store rep' =>
                simp only [Sum.inl.injEq, Worker.In.store.injEq] at hEq; subst hEq
                exact hno_rep m rep (by omega) hev
              | tick _ _ | ran _ _ _ => cases hEq
            | inr _ => cases hEq
        | output _ => rw [(worker_output_state hev).2.1]; exact ih'
        | crash => intro rep hmem; exact ih' rep ((worker_crash_state hev).2.1 _ hmem)
        | restart => rw [(worker_restart_state hev).2.1]; exact ih'
        | deliver x =>
          intro rep hmem
          cases x with
          | inl _ => exact ih' rep ((worker_deliver_state hev).2.2.1 _ hmem)
          | inr _ => exact ih' rep ((app_deliver_state hev).2.2.1 _ hmem)
  have hno_due_net := hno_store_net c_due.id m_ans_due hno_rep_due
  have hqr_n0 : n₀ ≤ qr.m_ready := qr.hm_n0
  have hqr_rq : qr.m_ready ≤ qr.m_quiet := qr.hm_rq
  have hstay_listed : ∀ m, m_due + 1 ≤ m → m ≤ m_ans_due →
      (ws r m).listing = some (c_due.id, horizon) ∧ (ws r m).listed = [] := by
    intro m hm hle
    induction m, hm using le_induction with
    | base => exact ⟨hlisting_due, hlisted_due⟩
    | succ m hm ih =>
      have ih' := ih (by omega)
      have hm0 : n₀ ≤ m := by omega
      cases hev : r.label m with
      | none => dsimp only [ws]; rw [r.step_none hev]; exact ih'
      | some ev =>
        cases ev with
        | input _ => rw [(worker_input_state hev).1]; exact ih'
        | output _ => rw [(worker_output_state hev).1]; exact ih'
        | crash => exact absurd hev (hsteady.1 m hm0)
        | restart =>
          have hdown := restart_down hev; simp [qr.hup m (by omega)] at hdown
        | deliver x =>
          cases x with
          | inr _ => rw [(app_deliver_state hev).2.1]; exact ih'
          | inl msg =>
            obtain ⟨hmem, hstate, -, -⟩ := worker_deliver_state hev
            rw [hstate]
            have hfl_ll (s0 : Worker.State) :
                (Worker.flush (W := W) cfg s0).1.listing = s0.listing ∧
                (Worker.flush (W := W) cfg s0).1.listed = s0.listed := by
              unfold Worker.flush; split <;> simp [Worker.call]
            have hfr_ll (s0 : Worker.State) :
                (Worker.flushReady (W := W) cfg s0).1.listing = s0.listing ∧
                (Worker.flushReady (W := W) cfg s0).1.listed = s0.listed := by
              unfold Worker.flushReady; split
              · exact hfl_ll _
              · exact ⟨rfl, rfl⟩
            cases msg with
            | tick t salt =>
              obtain ⟨ht, hs⟩ := qr.hticks_net m (by omega) t salt hmem; subst t; subst salt
              have hwait_li : Worker.waiting cfg (some (c_due.id, horizon)) horizon = true :=
                horizon_waiting_true hfits
              simp only [Worker.step, Worker.tick]
              let s1 : Worker.State := { Worker.expire cfg (ws r m) horizon with now_ms := horizon, salt := some salt₀ }
              let s2 : Worker.State := if Worker.waiting cfg s1.finish horizon then s1 else Worker.unsent s1
              have hs2_ll : s2.listing = some (c_due.id, horizon) ∧ s2.listed = [] ∧ s2.now_ms = horizon := by
                dsimp only [s2]; split <;> exact ⟨ih'.1, ih'.2, rfl⟩
              have hfl_now : (Worker.flush (W := W) cfg s2).1.now_ms = horizon := by
                unfold Worker.flush; split
                · exact hs2_ll.2.2
                · simp [Worker.call, hs2_ll.2.2]
              have hfl_s2 := hfl_ll s2
              have hli_s2 : (Worker.flush (W := W) cfg s2).1.listing = some (c_due.id, horizon) :=
                hfl_s2.1.trans hs2_ll.1
              have hls_s2 : (Worker.flush (W := W) cfg s2).1.listed = [] :=
                hfl_s2.2.trans hs2_ll.2.1
              unfold Worker.list
              rw [hli_s2, hfl_now, hwait_li]
              simp only [Bool.true_or, ↓reduceIte]
              exact ⟨hli_s2, hls_s2⟩
            | ran _ _ _ =>
              simp only [Worker.step, Worker.ran]
              split <;> exact ⟨(hfr_ll _).1.trans ih'.1, (hfr_ll _).2.trans ih'.2⟩
            | store rep =>
              have hne : rep.id ≠ c_due.id := hno_due_net m (by omega) rep hmem
              have hcl_ll : (Worker.claimed cfg (ws r m) rep).1.listing = some (c_due.id, horizon) ∧
                  (Worker.claimed cfg (ws r m) rep).1.listed = [] := by
                unfold Worker.claimed; split
                · next cl0 _ =>
                  have hst_ll (s0 : Worker.State) (t0 : Int64) :
                      (Worker.started (W := W) cfg s0 t0 rep.result).1.listing = s0.listing ∧
                      (Worker.started (W := W) cfg s0 t0 rep.result).1.listed = s0.listed := by
                    unfold Worker.started; split <;> exact ⟨rfl, rfl⟩
                  have hcn_nil (s0 : Worker.State) (hl : s0.listed = []) :
                      (Worker.claimNext (W := W) cfg s0).1 = s0 := by
                    unfold Worker.claimNext; rw [hl]
                  let s_st := (Worker.started (W := W) cfg
                    { ws r m with claims := (ws r m).claims.erase cl0 } cl0.2 rep.result).1
                  have hst_c := hst_ll { ws r m with claims := (ws r m).claims.erase cl0 } cl0.2
                  have hcn_eq : (Worker.claimNext (W := W) cfg s_st).1 = s_st :=
                    hcn_nil s_st (hst_c.2.trans ih'.2)
                  dsimp only; rw [hcn_eq]
                  exact ⟨hst_c.1.trans ih'.1, hst_c.2.trans ih'.2⟩
                · exact ih'
              have hen_eq : (Worker.enlisted cfg (Worker.claimed cfg (ws r m) rep).1 rep).1 =
                  (Worker.claimed cfg (ws r m) rep).1 := by
                unfold Worker.enlisted; rw [hcl_ll.1]
                have hne_opt : some c_due.id ≠ some rep.id := fun h => hne (Option.some.inj h).symm
                simp [hne_opt]
              have hfn_ll (s0 : Worker.State) :
                  (Worker.finished cfg s0 rep).1.listing = s0.listing ∧
                  (Worker.finished cfg s0 rep).1.listed = s0.listed := by
                unfold Worker.finished; split
                · split
                  · exact ⟨rfl, rfl⟩
                  · exact hfr_ll _
                · exact hfr_ll _
              simp only [Worker.step, Worker.stored]
              rw [(hfn_ll _).1, (hfn_ll _).2, hen_eq]
              exact hcl_ll
  have hno_claim_between : ∀ m msg c now_ms, m_due ≤ m → m ≤ m_ans_due →
      r.label m = some (.deliver (.inl msg)) →
      Worker.Out.store c ∈ (Worker.step cfg (ws r m) msg).2 →
      c.request = .claim k now_ms → False := by
    intro m msg c now_ms hm1 hm2 hev hc hreq
    have hfl_no (s0 : Worker.State) : Worker.Out.store c ∈ (Worker.flush (W := W) cfg s0).2 → False := by
      intro h; unfold Worker.flush at h; split at h
      · cases h
      · simp [Worker.call] at h; subst h; cases hreq
    have hli_no (s0 : Worker.State) : Worker.Out.store c ∈ (Worker.list (W := W) cfg s0).2 → False := by
      intro h; unfold Worker.list at h; split at h
      · cases h
      · simp [Worker.call] at h; subst h; cases hreq
    have hfr_no (s0 : Worker.State) : Worker.Out.store c ∈ (Worker.flushReady (W := W) cfg s0).2 → False := by
      intro h; unfold Worker.flushReady at h; split at h
      · exact hfl_no _ h
      · cases h
    by_cases hmeq : m = m_due
    · subst hmeq
      rw [hev_due] at hev; cases hev
      simp only [Worker.step, Worker.tick, List.mem_append] at hc
      rcases hc with hfl | hli
      · exact hfl_no _ hfl
      · exact hli_no _ hli
    · have hgt : m_due + 1 ≤ m := by omega
      obtain ⟨hli_m, hls_m⟩ := hstay_listed m hgt hm2
      cases msg with
      | tick _ _ =>
        simp only [Worker.step, Worker.tick, List.mem_append] at hc
        rcases hc with h | h
        · exact hfl_no _ h
        · exact hli_no _ h
      | ran _ _ _ =>
        simp only [Worker.step, Worker.ran] at hc
        split at hc <;> exact hfr_no _ hc
      | store rep =>
        obtain ⟨hmem_e, -, -, -⟩ := worker_deliver_state hev
        have hne : rep.id ≠ c_due.id := hno_due_net m hm2 rep hmem_e
        simp only [Worker.step, Worker.stored, List.mem_append] at hc
        rcases hc with (hcl | hen) | hfn
        · unfold Worker.claimed at hcl; split at hcl
          · next cl0 _ =>
            simp only [List.mem_append] at hcl
            rcases hcl with hst | hcn
            · unfold Worker.started at hst; split at hst
              · simp [Worker.attempt] at hst
              · cases hst
            · have hst_ls : (Worker.started (W := W) cfg
                  { ws r m with claims := (ws r m).claims.erase cl0 } cl0.2 rep.result).1.listed = [] := by
                unfold Worker.started; split <;> exact hls_m
              unfold Worker.claimNext at hcn; rw [hst_ls] at hcn; cases hcn
          · cases hcl
        · have hcl_li : (Worker.claimed cfg (ws r m) rep).1.listing = some (c_due.id, horizon) := by
            unfold Worker.claimed; split
            · next cl0 _ =>
              have hst_ls : (Worker.started (W := W) cfg
                  { ws r m with claims := (ws r m).claims.erase cl0 } cl0.2 rep.result).1.listed = [] := by
                unfold Worker.started; split <;> exact hls_m
              have hcn_nil (s0 : Worker.State) (hl : s0.listed = []) :
                  (Worker.claimNext (W := W) cfg s0).1 = s0 := by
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
  intro id ⟨m_c, msg_c, c, hev_c, hc_mem, ⟨now_c, hreq_c, hhi_c⟩, hcid⟩ w hw
  subst hcid
  have hpost_c := highClaim_salt_post_n0 hfits hsteady hclock hsalt_pos hsalt_post hsalt_pre hc_mem ⟨now_c, hreq_c, hhi_c⟩
  have hsalt_c1 : (ws r (m_c + 1)).salt = some salt₀ := by
    rw [(worker_deliver_state hev_c).2.1]; exact hpost_c.2.2
  simp only [Sum.inr.injEq] at hreq_c
  by_cases hlt_r : m_c < qr.m_ready
  · exact qr.hpre_gone m_c msg_c c hpost_c.1 hlt_r hev_c hsalt_c1 hc_mem m_ans_due (by omega) w hw
  · have hge_r : qr.m_ready ≤ m_c := Nat.le_of_not_lt hlt_r
    by_cases hlt_due : m_c < m_due
    · obtain ⟨m_out_c, m_ans_c, a_c, hm_out_c, hm_ans_c, hev_out_c, hev_ans_c, hgone_out_c, huniq_c, hno_rep_c, -, -⟩ :=
        fresh_call_post_n0 hfair hsteady hsalt_pos hsalt_pre hcommits hpost_c.1 hev_c hsalt_c1 hc_mem
      have hnow_mc : (ws r m_c).now_ms = horizon := qr.hnow m_c hge_r
      obtain ⟨hnow_eq, -, hcl_in, -⟩ := step_claim_emits hc_mem hreq_c
      rw [hnow_mc] at hnow_eq hcl_in
      subst now_c
      have hlt_ans : m_ans_c < m_due := by
        refine Classical.byContradiction fun hge_ans => ?_
        have hstay := claims_stay_until_reply hsteady hclock hhi_c (by omega : n₀ ≤ m_c + 1) (by omega : m_c + 1 ≤ m_due)
          (qr.hup (m_c + 1) (by omega)) (by rw [(worker_deliver_state hev_c).2.1]; exact hcl_in)
          (fun j rep hj1 hj2 hevj =>
            hno_store_net c.id m_ans_c hno_rep_c j (by omega) rep (worker_deliver_state hevj).1)
        have hany : ((ws r m_due).claims.any fun cl => Worker.waiting cfg (some cl) horizon) = true :=
          List.any_eq_true.mpr ⟨(c.id, horizon), hstay, horizon_waiting_true hfits⟩
        rw [hno_wait_claims] at hany; cases hany
      have hpost := committed_call_post hm_ans_c hev_out_c hgone_out_c huniq_c hev_ans_c
        (P := fun _ _ => True)
        (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
        (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
      exact hpost.2 m_ans_due (by omega) w hw w (Db.expand_self w _)
    · by_cases hle_ans : m_c ≤ m_ans_due
      · exact absurd hreq_c (hno_claim_between m_c msg_c c now_c (by omega) hle_ans hev_c hc_mem)
      · obtain ⟨-, hstate_c, -, -⟩ := worker_deliver_state hev_c
        obtain ⟨-, hnum, -⟩ := (Worker.step_calls_numbered cfg (ws r m_c) msg_c).1
        obtain ⟨k_c, hk_lo, hk_hi, hcid_eq⟩ := hnum c hc_mem
        rw [← hstate_c, hsalt_c1] at hcid_eq
        rw [← hstate_c] at hk_hi
        simp only [Option.getD_some] at hcid_eq
        have hk_lt64 : k_c < 2 ^ 64 := Nat.lt_trans hk_hi (hsteady.2 (m_c + 1))
        have hmono := nextCall_mono (r := r) (by omega : m_ans_due ≤ m_c)
        rw [hcid_eq]
        exact (post_n0_fresh_inv hsteady hsalt_pos hsalt_pre m_ans_due (by omega)).2.1 w hw k_c
          (Nat.le_trans hmono hk_lo) hk_lt64

end SteadyReady

end Lanes.Db.Jobs.Contract
