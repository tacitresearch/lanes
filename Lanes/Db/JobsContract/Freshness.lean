/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.JobsContract.World

/-! # The jobs contract: call freshness, store replies, and KReady persistence -/

@[expose] public section

namespace Lanes.Db.Jobs.Contract

open Lanes.Model

variable {W Q A R D S E : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R]

theorem le_induction {m : Nat} {P : ∀ n, m ≤ n → Prop} (base : P m (Nat.le_refl m))
    (succ : ∀ n hmn, P n hmn → P (n + 1) (Nat.le_succ_of_le hmn)) : ∀ n hmn, P n hmn := by
  intro n hmn
  induction hmn with
  | refl => exact base
  | step hmn ih => exact succ _ hmn ih

/-! ## Call freshness and store replies after `n₀` -/

section CallFreshness

variable {cfg : Worker.Config R} {q : Queue W} {app : Handler Q A}
  {clients : Outside (Worker.AppIn Q A W R) (Worker.AppOut Q W) D} {dbcfg : Db.Config}
  {start : Db} {svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E} {event : Q → Option E}
  {ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx app.ids)} {fcfg : Process.FaultConfig}

theorem callNumber_ne_of_salt_ne {a b n m : Nat}
    (hne : a ≠ b) (hn : n < 2 ^ 64) (hm : m < 2 ^ 64) :
    Worker.callNumber a n ≠ Worker.callNumber b m :=
  fun h => hne (Worker.callNumber_inj hn hm h).1

theorem callNumber_ne_of_lt {a n m : Nat}
    (hlt : n < m) (hm : m < 2 ^ 64) :
    Worker.callNumber a n ≠ Worker.callNumber a m :=
  fun h => Nat.ne_of_lt hlt (Worker.callNumber_inj (Nat.lt_trans hlt hm) hm h).2

omit [DecidableEq W] [DecidableEq R] in
theorem step_salt_eq {s : Worker.State} {msg : Worker.In W R} :
    (Worker.step cfg s msg).1.salt =
      match msg with
      | .tick _ salt => some salt
      | .store _ | .ran _ _ _ => s.salt := by
  cases msg with
  | tick now salt =>
    simp only [Worker.step, Worker.tick]
    have h1 : ∀ s0 : Worker.State, (Worker.flush (W := W) cfg s0).1.salt = s0.salt := by
      intro s0; unfold Worker.flush; split <;> simp [Worker.call]
    have h2 : ∀ s0 : Worker.State, (Worker.list (W := W) cfg s0).1.salt = s0.salt := by
      intro s0; unfold Worker.list; split <;> simp [Worker.call]
    rw [h2, h1]
    split <;> rfl
  | store rep =>
    simp only [Worker.step, Worker.stored]
    have hcn : ∀ s0 : Worker.State, (Worker.claimNext (W := W) cfg s0).1.salt = s0.salt := by
      intro s0; unfold Worker.claimNext; split
      · split <;> simp [Worker.call]
      · rfl
    have hst : ∀ s0 t r, (Worker.started (W := W) cfg s0 t r).1.salt = s0.salt := by
      intro s0 t r; unfold Worker.started; split <;> rfl
    have hcl : (Worker.claimed cfg s rep).1.salt = s.salt := by
      unfold Worker.claimed; split
      · rw [hcn, hst]
      · rfl
    have hen : ∀ s0 : Worker.State, (Worker.enlisted cfg s0 rep).1.salt = s0.salt := by
      intro s0; unfold Worker.enlisted; split
      · rw [hcn]; cases rep.result with
        | committed a => cases a <;> rfl
        | failed _ | unknown => rfl
      · rfl
    have hfr : ∀ s0 : Worker.State, (Worker.flushReady (W := W) cfg s0).1.salt = s0.salt := by
      intro s0; unfold Worker.flushReady; split
      · unfold Worker.flush; split <;> simp [Worker.call]
      · rfl
    have hfn : ∀ s0 : Worker.State, (Worker.finished cfg s0 rep).1.salt = s0.salt := by
      intro s0; unfold Worker.finished; split
      · split
        · rfl
        · rw [hfr]
      · rw [hfr]
    rw [hfn, hen, hcl]
  | ran _ _ _ =>
    simp only [Worker.step, Worker.ran]
    have hfr : ∀ s0 : Worker.State, (Worker.flushReady (W := W) cfg s0).1.salt = s0.salt := by
      intro s0; unfold Worker.flushReady; split
      · unfold Worker.flush; split <;> simp [Worker.call]
      · rfl
    split <;> rw [hfr]

theorem mem_of_contains_done {α : Type} {inst : BEq α} [LawfulBEq α]
    {l : List α} {p : α} (h : @List.contains α inst l p = true) : p ∈ l :=
  @List.elem_iff α inst _ p l |>.mp h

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
theorem allow_not_gone {s s' : Db.State (Q ⊕ Req) (A ⊕ Ans W)} {rep : Db.Reply (A ⊕ Ans W)}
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

theorem pre_n0_no_salt0 {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {n₀ salt₀ : Nat} (hsteady : Steady r n₀) (hsalt_pos : 0 < salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.label m = some (.input (.inl (.tick t salt))) → salt ≠ salt₀) :
    ∀ m, m ≤ n₀ →
      (ws r m).salt ≠ some salt₀ ∧
      (∀ t salt, Sum.inl (Worker.In.tick t salt) ∈ (r.state m).1.inbox → salt ≠ salt₀) ∧
      (∀ c, Sum.inl (Worker.Out.store c) ∈ (r.state m).1.outbox →
        ∀ nc < 2 ^ 64, c.id ≠ Worker.callNumber salt₀ nc) ∧
      (∀ w ∈ (storeAt r m).worlds, ∀ nc < 2 ^ 64, Gone (2 * Worker.callNumber salt₀ nc) w) ∧
      (∀ rep, Sum.inl (Worker.In.store rep) ∈ (r.state m).1.inbox →
        ∀ nc < 2 ^ 64, rep.id ≠ Worker.callNumber salt₀ nc) := by
  intro m hm
  induction m with
  | zero =>
    have h0 := r.init
    simp only [WorldSpec, Process.withOutside] at h0
    dsimp only [ws, storeAt]; rw [h0]
    refine ⟨by simp [Process.World.init, Worker.withApp, Process.par, Worker.process],
      by simp [Process.World.init],
      by simp [Process.World.init],
      fun w hw nc _ => ?_,
      by simp [Process.World.init]⟩
    simp only [Worker.world, Outside.combine, Db.outside, List.mem_singleton] at hw
    subst hw; exact ⟨by simp, by simp, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨hsalt, hntick, hout, hgone, hnstore⟩ := ih (Nat.le_of_succ_le hm)
    have hws := world_step_store (r := r) (m := m)
    cases hev : r.label m with
    | none =>
      rw [hev] at hws
      have hst := r.step_none hev
      refine ⟨by dsimp only [ws]; rw [hst]; exact hsalt,
        by rw [hst]; exact hntick, by rw [hst]; exact hout,
        fun w hw => hgone w (hws.1 ▸ hw), by rw [hst]; exact hnstore⟩
    | some ev =>
      rw [hev] at hws
      cases ev with
      | input x =>
        obtain ⟨hws', hin', hout'⟩ := worker_input_state hev
        cases x with
        | inl wx =>
          cases wx with
          | tick t salt =>
            have hne : salt ≠ salt₀ := hsalt_pre m t salt (by omega) hev
            refine ⟨hws' ▸ hsalt, fun t' s' hm' => ?_, hout' ▸ hout,
              fun w hw => hgone w (hws.1 ▸ hw), fun rep hm' => ?_⟩
            · rw [hin'] at hm'
              rcases List.mem_append.mp hm' with h | h
              · exact hntick t' s' h
              · simp only [List.mem_singleton, Sum.inl.injEq, Worker.In.tick.injEq] at h
                exact h.2 ▸ hne
            · rw [hin'] at hm'
              rcases List.mem_append.mp hm' with h | h
              · exact hnstore rep h
              · simp at h
          | store rep =>
            have hrep_ne : ∀ nc < 2 ^ 64, rep.id ≠ Worker.callNumber salt₀ nc := fun nc hnc heq =>
              allow_not_gone hws.1 (fun w hw => by
                have := hgone w hw nc hnc; simpa [dbReply, heq] using this)
            refine ⟨hws' ▸ hsalt, fun t' s' hm' => ?_, hout' ▸ hout, fun w hw nc hnc => ?_,
              fun rep' hm' nc hnc => ?_⟩
            · rw [hin'] at hm'
              rcases List.mem_append.mp hm' with h | h
              · exact hntick t' s' h
              · simp at h
            · obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hws.1 hw
              exact gone_answer (gone_expand _ v (hgone v hv nc hnc) u hu) hwu
            · rw [hin'] at hm'
              rcases List.mem_append.mp hm' with h | h
              · exact hnstore rep' h nc hnc
              · simp only [List.mem_singleton, Sum.inl.injEq, Worker.In.store.injEq] at h
                exact h ▸ hrep_ne nc hnc
          | ran _ _ _ =>
            refine ⟨hws' ▸ hsalt, fun t' s' hm' => ?_, hout' ▸ hout,
              fun w hw => hgone w (hws.1 ▸ hw), fun rep' hm' => ?_⟩
            · rw [hin'] at hm'
              rcases List.mem_append.mp hm' with h | h
              · exact hntick t' s' h
              · simp at h
            · rw [hin'] at hm'
              rcases List.mem_append.mp hm' with h | h
              · exact hnstore rep' h
              · simp at h
        | inr ax =>
          cases ax with
          | inl _ =>
            refine ⟨hws' ▸ hsalt, fun t' s' hm' => ?_, hout' ▸ hout,
              fun w hw => hgone w (hws.1 ▸ hw), fun rep' hm' => ?_⟩
            · rw [hin'] at hm'
              rcases List.mem_append.mp hm' with h | h
              · exact hntick t' s' h
              · simp at h
            · rw [hin'] at hm'
              rcases List.mem_append.mp hm' with h | h
              · exact hnstore rep' h
              · simp at h
          | inr rep =>
            refine ⟨hws' ▸ hsalt, fun t' s' hm' => ?_, hout' ▸ hout, fun w hw nc hnc => ?_,
              fun rep' hm' => ?_⟩
            · rw [hin'] at hm'
              rcases List.mem_append.mp hm' with h | h
              · exact hntick t' s' h
              · simp at h
            · obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hws.1 hw
              exact gone_answer (gone_expand _ v (hgone v hv nc hnc) u hu) hwu
            · rw [hin'] at hm'
              rcases List.mem_append.mp hm' with h | h
              · exact hnstore rep' h
              · simp at h
      | output out =>
        obtain ⟨hws', hin', hout'⟩ := worker_output_state hev
        have hout_sub : ∀ c, Sum.inl (Worker.Out.store c) ∈ (r.state (m + 1)).1.outbox →
            ∀ nc < 2 ^ 64, c.id ≠ Worker.callNumber salt₀ nc :=
          fun c hc => hout c (hout' ▸ List.mem_cons_of_mem _ hc)
        cases out with
        | inl wout =>
          cases wout with
          | store c =>
            refine ⟨hws' ▸ hsalt, hin' ▸ hntick, hout_sub, fun w hw nc hnc => ?_, hin' ▸ hnstore⟩
            rw [hws.1] at hw
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
            have hne : (dbCall (Q := Q) c).id ≠ 2 * Worker.callNumber salt₀ nc := by
              have := hout c (hout' ▸ List.mem_cons_self) nc hnc; simp; omega
            exact gone_send hne (hgone v hv nc hnc)
          | run _ _ _ _ =>
            exact ⟨hws' ▸ hsalt, hin' ▸ hntick, hout_sub, fun w hw => hgone w (hws.1 ▸ hw), hin' ▸ hnstore⟩
        | inr c =>
          refine ⟨hws' ▸ hsalt, hin' ▸ hntick, hout_sub, fun w hw nc hnc => ?_, hin' ▸ hnstore⟩
          rw [hws.1] at hw
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
          have hne : (2 * c.id + 1 : Nat) ≠ 2 * Worker.callNumber salt₀ nc := by omega
          exact gone_send hne (hgone v hv nc hnc)
      | deliver x =>
        cases x with
        | inl msg =>
          obtain ⟨hmem, hws', hin', hout'⟩ := worker_deliver_state hev
          have hsalt' : (ws r (m + 1)).salt ≠ some salt₀ := by
            rw [hws', step_salt_eq]
            cases msg with
            | tick t salt => exact fun h => hntick t salt hmem (Option.some.inj h)
            | store _ | ran _ _ _ => exact hsalt
          refine ⟨hsalt', fun t s hm' => hntick t s (hin' _ hm'), fun c hc nc hnc => ?_,
            fun w hw => hgone w (hws.1 ▸ hw), fun rep hm' => hnstore rep (hin' _ hm')⟩
          rw [hout'] at hc
          rcases List.mem_append.mp hc with h | h
          · exact hout c h nc hnc
          · obtain ⟨out, ho, heq⟩ := List.mem_map.mp h
            have hsc : Worker.Out.store c ∈ (Worker.step cfg (ws r m) msg).2 := Sum.inl.inj heq ▸ ho
            obtain ⟨-, hnum, -⟩ := (Worker.step_calls_numbered cfg (ws r m) msg).1
            obtain ⟨k, -, hkhi, hcid⟩ := hnum c hsc
            rw [← hws'] at hcid hkhi
            have hgetD : (ws r (m + 1)).salt.getD 0 ≠ salt₀ := by
              cases hs : (ws r (m + 1)).salt with
              | none => exact Nat.ne_of_lt hsalt_pos
              | some s => exact fun h => hsalt' (by simp only [Option.getD_some] at h; rw [hs, h])
            rw [hcid]
            exact callNumber_ne_of_salt_ne hgetD (Nat.lt_trans hkhi (hsteady.2 (m + 1))) hnc
        | inr msg =>
          obtain ⟨_, hws', hin', hout'⟩ := app_deliver_state hev
          exact ⟨hws' ▸ hsalt, fun t s hm' => hntick t s (hin' _ hm'),
            fun c hc => hout c ((hout' _).mp hc),
            fun w hw => hgone w (hws.1 ▸ hw), fun rep hm' => hnstore rep (hin' _ hm')⟩
      | crash =>
        obtain ⟨hws', hin', hout'⟩ := worker_crash_state hev
        exact ⟨hws' ▸ hsalt, fun t s hm' => hntick t s (hin' _ hm'),
          fun c hc => hout c (hout' _ hc),
          fun w hw => hgone w (hws.1 ▸ hw), fun rep hm' => hnstore rep (hin' _ hm')⟩
      | restart =>
        obtain ⟨hws', hin', hout'⟩ := worker_restart_state hev
        exact ⟨by rw [hws']; exact hsalt, hin' ▸ hntick, hout' ▸ hout,
          fun w hw => hgone w (hws.1 ▸ hw), hin' ▸ hnstore⟩

/-- `nextCall` never decreases at any step of any run. -/
theorem nextCall_step_le {r : Run cfg q app clients dbcfg start svc event ctxs fcfg} (m : Nat) :
    (ws r m).nextCall ≤ (ws r (m + 1)).nextCall := by
  cases hev : r.label m with
  | none => dsimp only [ws]; rw [r.step_none hev]; exact Nat.le_refl _
  | some ev =>
    cases ev with
    | input _ => rw [(worker_input_state hev).1]; exact Nat.le_refl _
    | output _ => rw [(worker_output_state hev).1]; exact Nat.le_refl _
    | crash => rw [(worker_crash_state hev).1]; exact Nat.le_refl _
    | restart => rw [(worker_restart_state hev).1]; exact Nat.le_refl _
    | deliver x =>
      cases x with
      | inl msg =>
        rw [(worker_deliver_state hev).2.1]
        exact (Worker.step_calls_numbered cfg (ws r m) msg).1.1
      | inr msg => rw [(app_deliver_state hev).2.1]; exact Nat.le_refl _

theorem nextCall_mono {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {m m' : Nat} (hle : m ≤ m') :
    (ws r m).nextCall ≤ (ws r m').nextCall := by
  induction m', hle using le_induction with
  | base => exact Nat.le_refl _
  | succ k _ ih => exact Nat.le_trans ih (nextCall_step_le k)

theorem post_n0_fresh_inv {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {n₀ salt₀ : Nat} (hsteady : Steady r n₀) (hsalt_pos : 0 < salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.label m = some (.input (.inl (.tick t salt))) → salt ≠ salt₀) :
    ∀ m, n₀ ≤ m →
      (∀ c, Sum.inl (Worker.Out.store c) ∈ (r.state m).1.outbox →
        ∀ nc, (ws r m).nextCall ≤ nc → nc < 2 ^ 64 → c.id ≠ Worker.callNumber salt₀ nc) ∧
      (∀ w ∈ (storeAt r m).worlds,
        ∀ nc, (ws r m).nextCall ≤ nc → nc < 2 ^ 64 → Gone (2 * Worker.callNumber salt₀ nc) w) ∧
      (∀ rep, Sum.inl (Worker.In.store rep) ∈ (r.state m).1.inbox →
        ∀ nc, (ws r m).nextCall ≤ nc → nc < 2 ^ 64 → rep.id ≠ Worker.callNumber salt₀ nc) := by
  intro m hm
  induction m, hm using le_induction with
  | base =>
    obtain ⟨-, -, hout, hgone, hnstore⟩ := pre_n0_no_salt0 hsteady hsalt_pos hsalt_pre n₀ (Nat.le_refl _)
    exact ⟨fun c hc nc _ hnc => hout c hc nc hnc,
      fun w hw nc _ hnc => hgone w hw nc hnc,
      fun rep hrep nc _ hnc => hnstore rep hrep nc hnc⟩
  | succ m hm ih =>
    obtain ⟨hout, hgone, hnstore⟩ := ih
    have hle := nextCall_step_le (r := r) m
    have hws := world_step_store (r := r) (m := m)
    cases hev : r.label m with
    | none =>
      rw [hev] at hws
      have hst := r.step_none hev
      refine ⟨fun c hc nc hlo hhi => hout c (hst ▸ hc) nc (Nat.le_trans hle hlo) hhi,
        fun w hw nc hlo hhi => hgone w (hws.1 ▸ hw) nc (Nat.le_trans hle hlo) hhi,
        fun rep hrep nc hlo hhi => hnstore rep (hst ▸ hrep) nc (Nat.le_trans hle hlo) hhi⟩
    | some ev =>
      rw [hev] at hws
      cases ev with
      | input x =>
        obtain ⟨hws', hin', hout'⟩ := worker_input_state hev
        cases x with
        | inl wx =>
          cases wx with
          | store rep =>
            have hrep_ne : ∀ nc, (ws r (m + 1)).nextCall ≤ nc → nc < 2 ^ 64 →
                rep.id ≠ Worker.callNumber salt₀ nc := fun nc hlo hhi heq =>
              allow_not_gone hws.1 (fun w hw => by
                have := hgone w hw nc (Nat.le_trans hle hlo) hhi; simpa [dbReply, heq] using this)
            refine ⟨fun c hc nc hlo hhi => hout c (hout' ▸ hc) nc (Nat.le_trans hle hlo) hhi,
              fun w hw nc hlo hhi => ?_, fun rep' hm' nc hlo hhi => ?_⟩
            · obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hws.1 hw
              exact gone_answer (gone_expand _ v (hgone v hv nc (Nat.le_trans hle hlo) hhi) u hu) hwu
            · rw [hin'] at hm'
              rcases List.mem_append.mp hm' with h | h
              · exact hnstore rep' h nc (Nat.le_trans hle hlo) hhi
              · simp only [List.mem_singleton, Sum.inl.injEq, Worker.In.store.injEq] at h
                exact h ▸ hrep_ne nc hlo hhi
          | tick _ _ | ran _ _ _ =>
            refine ⟨fun c hc nc hlo hhi => hout c (hout' ▸ hc) nc (Nat.le_trans hle hlo) hhi,
              fun w hw nc hlo hhi => hgone w (hws.1 ▸ hw) nc (Nat.le_trans hle hlo) hhi,
              fun rep' hm' nc hlo hhi => ?_⟩
            rw [hin'] at hm'
            rcases List.mem_append.mp hm' with h | h
            · exact hnstore rep' h nc (Nat.le_trans hle hlo) hhi
            · simp at h
        | inr ax =>
          cases ax with
          | inr rep =>
            refine ⟨fun c hc nc hlo hhi => hout c (hout' ▸ hc) nc (Nat.le_trans hle hlo) hhi,
              fun w hw nc hlo hhi => ?_, fun rep' hm' nc hlo hhi => ?_⟩
            · obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hws.1 hw
              exact gone_answer (gone_expand _ v (hgone v hv nc (Nat.le_trans hle hlo) hhi) u hu) hwu
            · rw [hin'] at hm'
              rcases List.mem_append.mp hm' with h | h
              · exact hnstore rep' h nc (Nat.le_trans hle hlo) hhi
              · simp at h
          | inl _ =>
            refine ⟨fun c hc nc hlo hhi => hout c (hout' ▸ hc) nc (Nat.le_trans hle hlo) hhi,
              fun w hw nc hlo hhi => hgone w (hws.1 ▸ hw) nc (Nat.le_trans hle hlo) hhi,
              fun rep' hm' nc hlo hhi => ?_⟩
            rw [hin'] at hm'
            rcases List.mem_append.mp hm' with h | h
            · exact hnstore rep' h nc (Nat.le_trans hle hlo) hhi
            · simp at h
      | output out =>
        obtain ⟨hws', hin', hout'⟩ := worker_output_state hev
        have hout_sub : ∀ c, Sum.inl (Worker.Out.store c) ∈ (r.state (m + 1)).1.outbox →
            ∀ nc, (ws r (m + 1)).nextCall ≤ nc → nc < 2 ^ 64 → c.id ≠ Worker.callNumber salt₀ nc :=
          fun c hc nc hlo hhi => hout c (hout' ▸ List.mem_cons_of_mem _ hc) nc (Nat.le_trans hle hlo) hhi
        cases out with
        | inl wout =>
          cases wout with
          | store c =>
            refine ⟨hout_sub, fun w hw nc hlo hhi => ?_,
              fun rep hm' nc hlo hhi => hnstore rep (hin' ▸ hm') nc (Nat.le_trans hle hlo) hhi⟩
            rw [hws.1] at hw
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
            have hne : (dbCall (Q := Q) c).id ≠ 2 * Worker.callNumber salt₀ nc := by
              have := hout c (hout' ▸ List.mem_cons_self) nc (Nat.le_trans hle hlo) hhi
              simp; omega
            exact gone_send hne (hgone v hv nc (Nat.le_trans hle hlo) hhi)
          | run _ _ _ _ =>
            exact ⟨hout_sub, fun w hw nc hlo hhi => hgone w (hws.1 ▸ hw) nc (Nat.le_trans hle hlo) hhi,
              fun rep hm' nc hlo hhi => hnstore rep (hin' ▸ hm') nc (Nat.le_trans hle hlo) hhi⟩
        | inr c =>
          refine ⟨hout_sub, fun w hw nc hlo hhi => ?_,
            fun rep hm' nc hlo hhi => hnstore rep (hin' ▸ hm') nc (Nat.le_trans hle hlo) hhi⟩
          rw [hws.1] at hw
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
          have hne : (2 * c.id + 1 : Nat) ≠ 2 * Worker.callNumber salt₀ nc := by omega
          exact gone_send hne (hgone v hv nc (Nat.le_trans hle hlo) hhi)
      | deliver x =>
        cases x with
        | inl msg =>
          obtain ⟨_, hws', hin', hout'⟩ := worker_deliver_state hev
          refine ⟨fun c hc nc hlo hhi => ?_,
            fun w hw nc hlo hhi => hgone w (hws.1 ▸ hw) nc (Nat.le_trans hle hlo) hhi,
            fun rep hm' nc hlo hhi => hnstore rep (hin' _ hm') nc (Nat.le_trans hle hlo) hhi⟩
          rw [hout'] at hc
          rcases List.mem_append.mp hc with h | h
          · exact hout c h nc (Nat.le_trans hle hlo) hhi
          · obtain ⟨out, ho, heq⟩ := List.mem_map.mp h
            have hsc : Worker.Out.store c ∈ (Worker.step cfg (ws r m) msg).2 := Sum.inl.inj heq ▸ ho
            obtain ⟨-, hnum, -⟩ := (Worker.step_calls_numbered cfg (ws r m) msg).1
            obtain ⟨k, -, hkhi, hcid⟩ := hnum c hsc
            rw [← hws'] at hcid hkhi
            have hk_lt : k < nc := Nat.lt_of_lt_of_le hkhi hlo
            rw [hcid]
            by_cases hsg : (ws r (m + 1)).salt.getD 0 = salt₀
            · rw [hsg]; exact callNumber_ne_of_lt hk_lt hhi
            · exact callNumber_ne_of_salt_ne hsg (Nat.lt_trans hk_lt hhi) hhi
        | inr msg =>
          obtain ⟨_, hws', hin', hout'⟩ := app_deliver_state hev
          exact ⟨fun c hc nc hlo hhi => hout c ((hout' _).mp hc) nc (Nat.le_trans hle hlo) hhi,
            fun w hw nc hlo hhi => hgone w (hws.1 ▸ hw) nc (Nat.le_trans hle hlo) hhi,
            fun rep hm' nc hlo hhi => hnstore rep (hin' _ hm') nc (Nat.le_trans hle hlo) hhi⟩
      | crash => exact absurd hev (hsteady.1 m hm)
      | restart =>
        obtain ⟨hws', hin', hout'⟩ := worker_restart_state hev
        exact ⟨fun c hc nc hlo hhi => hout c (hout' ▸ hc) nc (Nat.le_trans hle hlo) hhi,
          fun w hw nc hlo hhi => hgone w (hws.1 ▸ hw) nc (Nat.le_trans hle hlo) hhi,
          fun rep hm' nc hlo hhi => hnstore rep (hin' ▸ hm') nc (Nat.le_trans hle hlo) hhi⟩

/-- Count of worker store calls with id `id` in an outbox. -/
def outboxIdCount (id : Nat) (out : List (Worker.AppOut Q W)) : Nat :=
  out.countP fun
    | .inl (.store c) => c.id == id
    | _ => false

omit [DecidableEq Q] [DecidableEq W] in
private theorem countP_step_store_le_one {outs : List (Worker.Out W)}
    (hnd : (outs.filterMap fun | .store c => some c.id | .run .. => none).Nodup)
    (id : Nat) :
    outboxIdCount (Q := Q) id (outs.map .inl) ≤ 1 := by
  induction outs with
  | nil => simp [outboxIdCount]
  | cons o os ih =>
    cases o with
    | run _ _ _ _ =>
      simp only [List.filterMap_cons] at hnd
      simpa [outboxIdCount] using ih hnd
    | store c =>
      simp only [List.filterMap_cons, List.nodup_cons] at hnd
      simp only [outboxIdCount, List.map_cons, List.countP_cons]
      by_cases hc : c.id = id
      · subst hc
        have hzero : outboxIdCount (Q := Q) c.id (os.map .inl) = 0 := by
          simp only [outboxIdCount, List.countP_eq_zero]
          intro x hx
          obtain ⟨o', ho', rfl⟩ := List.mem_map.mp hx
          cases o' with
          | run _ _ _ _ => simp
          | store c' =>
            simp only [beq_iff_eq]
            intro heq
            exact hnd.1 (List.mem_filterMap.mpr ⟨.store c', ho', by simp [heq]⟩)
        simp only [outboxIdCount] at hzero
        simp [hzero]
      · simp only [beq_iff_eq, hc, ↓reduceIte, Nat.add_zero]
        exact ih hnd.2

omit [DecidableEq Q] [DecidableEq W] in
private theorem outboxIdCount_eq_zero_of_ne {id : Nat} {out : List (Worker.AppOut Q W)}
    (h : ∀ c, Sum.inl (Worker.Out.store c) ∈ out → c.id ≠ id) :
    outboxIdCount id out = 0 := by
  simp only [outboxIdCount, List.countP_eq_zero]
  intro x hx
  cases x with
  | inl wo =>
    cases wo with
    | store c => simpa using h c hx
    | run _ _ _ _ => simp
  | inr _ => simp

omit [DecidableEq Q] [DecidableEq W] in
private theorem outboxIdCount_eq_one_of_mem {id : Nat} {c : Db.Call Req} {out : List (Worker.AppOut Q W)}
    (hmem : Sum.inl (Worker.Out.store c) ∈ out) (hid : c.id = id) (hle : outboxIdCount id out ≤ 1) :
    outboxIdCount id out = 1 := by
  have hpos : 0 < outboxIdCount id out := List.countP_pos_iff.mpr ⟨_, hmem, by simp [hid]⟩
  omega

private theorem fresh_call_out_track {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    (hfair : Fair r) {n₀ salt₀ : Nat} (hsteady : Steady r n₀) (hsalt_pos : 0 < salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.label m = some (.input (.inl (.tick t salt))) → salt ≠ salt₀)
    {m : Nat} {msg : Worker.In W R} {c : Db.Call Req}
    (hm : n₀ ≤ m) (hev : r.label m = some (.deliver (.inl msg)))
    (hsalt : (ws r (m + 1)).salt = some salt₀)
    (hc : Worker.Out.store c ∈ (Worker.step cfg (ws r m) msg).2) :
    Sum.inl (Worker.Out.store c) ∉ (r.state m).1.outbox ∧
    Sum.inl (Worker.Out.store c) ∈ (r.state (m + 1)).1.outbox ∧
    ∃ m_out, m < m_out ∧
      r.label m_out = some (.output (.inl (.store c))) ∧
      (∀ j, m < j → j ≤ m_out → ∀ w ∈ (storeAt r j).worlds, Gone (2 * c.id) w) ∧
      (∀ j c', m_out < j → r.label j = some (.output (.inl (.store c'))) → c'.id ≠ c.id) := by
  obtain ⟨-, hws', -, hout'⟩ := worker_deliver_state hev
  obtain ⟨-, hnum, hnd⟩ := (Worker.step_calls_numbered cfg (ws r m) msg).1
  obtain ⟨k, hklo, hkhi, hcid⟩ := hnum c hc
  rw [← hws', hsalt] at hcid
  rw [← hws'] at hkhi
  simp only [Option.getD_some] at hcid
  have hklt : k < 2 ^ 64 := Nat.lt_trans hkhi (hsteady.2 (m + 1))
  obtain ⟨hout_m, hgone_m, -⟩ := post_n0_fresh_inv hsteady hsalt_pos hsalt_pre m hm
  have hnot_in : Sum.inl (Worker.Out.store c) ∉ (r.state m).1.outbox := fun h =>
    hout_m c h k hklo hklt hcid
  have hin : Sum.inl (Worker.Out.store c) ∈ (r.state (m + 1)).1.outbox := by
    rw [hout']; exact List.mem_append_right _ (List.mem_map.mpr ⟨.store c, hc, rfl⟩)
  have hcnt1 : outboxIdCount c.id (r.state (m + 1)).1.outbox = 1 := by
    rw [hout', outboxIdCount, List.countP_append]
    have h0 : outboxIdCount c.id (r.state m).1.outbox = 0 :=
      outboxIdCount_eq_zero_of_ne fun c' hc' heq => hout_m c' hc' k hklo hklt (heq.trans hcid)
    have h1 := countP_step_store_le_one (Q := Q) hnd c.id
    have hpos : 0 < outboxIdCount (Q := Q) c.id ((Worker.step cfg (ws r m) msg).2.map Sum.inl) := by
      unfold outboxIdCount
      exact List.countP_pos_iff.mpr ⟨.inl (.store c), List.mem_map.mpr ⟨.store c, hc, rfl⟩, by simp⟩
    simp only [outboxIdCount] at h0 h1 hpos
    omega
  have hgone_m1 : ∀ w ∈ (storeAt r (m + 1)).worlds, Gone (2 * c.id) w := by
    have hws := world_step_store (r := r) (m := m)
    rw [hev] at hws
    intro w hw; rw [hcid]
    exact hgone_m w (hws.1 ▸ hw) k hklo hklt
  -- After m + 1, no delivered worker step ever emits another call with id `c.id`.
  have hno_new : ∀ j, m + 1 ≤ j → ∀ msg' c',
      r.label j = some (.deliver (.inl msg')) →
      Worker.Out.store c' ∈ (Worker.step cfg (ws r j) msg').2 → c'.id ≠ c.id := by
    intro j hj msg' c' hevj hc'
    obtain ⟨-, hwsj, -, -⟩ := worker_deliver_state hevj
    obtain ⟨-, hnum', -⟩ := (Worker.step_calls_numbered cfg (ws r j) msg').1
    obtain ⟨k', hklo', hkhi', hcid'⟩ := hnum' c' hc'
    rw [← hwsj] at hkhi' hcid'
    have hlt_kk' : k < k' := Nat.lt_of_lt_of_le hkhi (Nat.le_trans (nextCall_mono hj) hklo')
    have hk'64 : k' < 2 ^ 64 := Nat.lt_trans hkhi' (hsteady.2 (j + 1))
    rw [hcid', hcid]
    by_cases hsg : (ws r (j + 1)).salt.getD 0 = salt₀
    · rw [hsg]; exact (callNumber_ne_of_lt hlt_kk' hk'64).symm
    · exact callNumber_ne_of_salt_ne hsg hk'64 hklt
  -- Obtain the emission step `m_out ≥ m + 1`.
  obtain ⟨m_out, hm_out, hev_out⟩ := output_taken_steady hfair hsteady (by omega) hin
  -- Track `outboxIdCount c.id` and `Gone (2 * c.id)` before and after `m_out`.
  have htrack : ∀ j, m + 1 ≤ j →
      (j ≤ m_out → outboxIdCount c.id (r.state j).1.outbox = 1 ∧
        ∀ w ∈ (storeAt r j).worlds, Gone (2 * c.id) w) ∧
      (m_out < j → outboxIdCount c.id (r.state j).1.outbox = 0) := by
    intro j hj
    induction j, hj using le_induction with
    | base =>
      exact ⟨fun _ => ⟨hcnt1, hgone_m1⟩, fun hlt => absurd hlt (by omega)⟩
    | succ j hj ih =>
      have hws := world_step_store (r := r) (m := j)
      have hcnt_step : ∀ (n : Nat), outboxIdCount c.id (r.state j).1.outbox = n →
          (∀ c', r.label j = some (.output (.inl (.store c'))) → c'.id = c.id →
            outboxIdCount c.id (r.state (j + 1)).1.outbox + 1 = n) ∧
          ((∀ c', r.label j = some (.output (.inl (.store c'))) → c'.id ≠ c.id) →
            outboxIdCount c.id (r.state (j + 1)).1.outbox = n) := by
        intro n hn
        cases hevj : r.label j with
        | none =>
          have hst := r.step_none hevj
          exact ⟨(fun _ h => by cases h), (fun _ => by rw [hst]; exact hn)⟩
        | some ev =>
          cases ev with
          | input _ =>
            have ho := (worker_input_state hevj).2.2
            exact ⟨(fun _ h => by cases h), (fun _ => by rw [ho]; exact hn)⟩
          | crash => exact absurd hevj (hsteady.1 j (by omega))
          | restart =>
            have ho := (worker_restart_state hevj).2.2
            exact ⟨(fun _ h => by cases h), (fun _ => by rw [ho]; exact hn)⟩
          | deliver x =>
            cases x with
            | inl msg' =>
              have ho := (worker_deliver_state hevj).2.2.2
              refine ⟨(fun _ h => by cases h), fun _ => ?_⟩
              rw [ho, outboxIdCount, List.countP_append]
              have h0 : outboxIdCount (Q := Q) c.id ((Worker.step cfg (ws r j) msg').2.map .inl) = 0 := by
                apply outboxIdCount_eq_zero_of_ne
                intro c' hc'
                obtain ⟨o, ho', heq⟩ := List.mem_map.mp hc'
                exact hno_new j hj msg' c' hevj (Sum.inl.inj heq ▸ ho')
              simp only [outboxIdCount] at hn h0
              omega
            | inr msg' =>
              have ho := (app_deliver_state hevj).2.2.2
              refine ⟨(fun _ h => by cases h), fun _ => ?_⟩
              have hst := (r.step_some hevj).1
              simp only [Process.stepWorld] at hst
              split at hst
              · cases hst
              · obtain ⟨rest, -, hstep⟩ := Option.map_eq_some_iff.mp hst
                rw [← hstep]
                cases msg' <;> simp [Worker.withApp, Process.par, Worker.appProcess, outboxIdCount,
                  List.countP_append] at hn ⊢ <;> exact hn
          | output y =>
            have ho := (worker_output_state hevj).2.2
            cases y with
            | inl wo =>
              cases wo with
              | store c'' =>
                rw [ho, outboxIdCount, List.countP_cons] at hn
                refine ⟨fun c' heq hcid' => ?_, fun hne => ?_⟩
                · cases heq
                  simp only [beq_iff_eq, hcid', ↓reduceIte] at hn
                  simp only [outboxIdCount]; omega
                · have hne' := hne c'' rfl
                  simp only [beq_iff_eq, hne', ↓reduceIte, Nat.add_zero] at hn
                  exact hn
              | run _ _ _ _ =>
                rw [ho, outboxIdCount, List.countP_cons] at hn
                exact ⟨(fun _ h => by cases h), (fun _ => by simpa [outboxIdCount] using hn)⟩
            | inr _ =>
              rw [ho, outboxIdCount, List.countP_cons] at hn
              exact ⟨(fun _ h => by cases h), (fun _ => by simpa [outboxIdCount] using hn)⟩
      -- Now establish both halves of the induction goal for `j + 1`.
      by_cases hjlt : j < m_out
      · have ⟨hcntj, hgonej⟩ := ih.1 (Nat.le_of_lt hjlt)
        have hnot_out : ∀ c', r.label j = some (.output (.inl (.store c'))) → c'.id ≠ c.id := by
          intro c' hevj hcid'
          have h0 : outboxIdCount c.id (r.state (j + 1)).1.outbox = 0 := by
            have := (hcnt_step 1 hcntj).1 c' hevj hcid'; omega
          -- If count became 0 at j + 1 ≤ m_out, then it stays 0 up to m_out, contradicting `hev_out`!
          have hstay0 : ∀ i, j + 1 ≤ i → outboxIdCount c.id (r.state i).1.outbox = 0 := by
            intro i hi
            induction i, hi using le_induction with
            | base => exact h0
            | succ i hi ihi =>
              cases hevi : r.label i with
              | none => rw [r.step_none hevi]; exact ihi
              | some ev =>
                cases ev with
                | input _ => rw [(worker_input_state hevi).2.2]; exact ihi
                | crash => exact absurd hevi (hsteady.1 i (by omega))
                | restart => rw [(worker_restart_state hevi).2.2]; exact ihi
                | output y =>
                  have hoi := (worker_output_state hevi).2.2
                  rw [hoi, outboxIdCount, List.countP_cons] at ihi
                  simp only [outboxIdCount]; omega
                | deliver x =>
                  cases x with
                  | inl msg' =>
                    have hoi := (worker_deliver_state hevi).2.2.2
                    rw [hoi, outboxIdCount, List.countP_append]
                    have hzero : outboxIdCount (Q := Q) c.id ((Worker.step cfg (ws r i) msg').2.map .inl) = 0 := by
                      apply outboxIdCount_eq_zero_of_ne
                      intro c'' hc''
                      obtain ⟨o, ho', heq⟩ := List.mem_map.mp hc''
                      exact hno_new i (by omega) msg' c'' hevi (Sum.inl.inj heq ▸ ho')
                    simp only [outboxIdCount] at ihi hzero; omega
                  | inr msg' =>
                    have hsti := (r.step_some hevi).1
                    simp only [Process.stepWorld] at hsti
                    split at hsti
                    · cases hsti
                    · obtain ⟨rest, -, hstep⟩ := Option.map_eq_some_iff.mp hsti
                      rw [← hstep]
                      cases msg' <;> simp [Worker.withApp, Process.par, Worker.appProcess,
                        outboxIdCount, List.countP_append] at ihi ⊢ <;> exact ihi
          have hmo0 := hstay0 m_out hjlt
          have homo := (worker_output_state hev_out).2.2
          rw [homo, outboxIdCount, List.countP_cons] at hmo0
          simp at hmo0
        have hcntj1 : outboxIdCount c.id (r.state (j + 1)).1.outbox = 1 := (hcnt_step 1 hcntj).2 hnot_out
        have hgonej1 : ∀ w ∈ (storeAt r (j + 1)).worlds, Gone (2 * c.id) w := by
          intro w hw
          cases hevj : r.label j with
          | none => rw [hevj] at hws; exact hgonej w (hws.1 ▸ hw)
          | some ev =>
            rw [hevj] at hws
            cases ev with
            | input x =>
              cases x with
              | inl wx =>
                cases wx with
                | store rep =>
                  obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hws.1 hw
                  exact gone_answer (gone_expand _ v (hgonej v hv) u hu) hwu
                | tick _ _ | ran _ _ _ => exact hgonej w (hws.1 ▸ hw)
              | inr ax =>
                cases ax with
                | inr rep =>
                  obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hws.1 hw
                  exact gone_answer (gone_expand _ v (hgonej v hv) u hu) hwu
                | inl _ => exact hgonej w (hws.1 ▸ hw)
            | output out =>
              cases out with
              | inl wo =>
                cases wo with
                | store c' =>
                  rw [hws.1] at hw
                  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
                  have hne : 2 * c'.id ≠ 2 * c.id := by have := hnot_out c' hevj; omega
                  exact gone_send hne (hgonej v hv)
                | run _ _ _ _ => exact hgonej w (hws.1 ▸ hw)
              | inr c' =>
                rw [hws.1] at hw
                obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
                exact gone_send (by dsimp only; omega) (hgonej v hv)
            | deliver _ | crash | restart => exact hgonej w (hws.1 ▸ hw)
        exact ⟨fun _ => ⟨hcntj1, hgonej1⟩, fun h => absurd h (by omega)⟩
      · by_cases hjeq : j = m_out
        · subst hjeq
          have ⟨hcntj, _⟩ := ih.1 (Nat.le_refl _)
          have h0 : outboxIdCount c.id (r.state (j + 1)).1.outbox = 0 := by
            have := (hcnt_step 1 hcntj).1 c hev_out rfl; omega
          exact ⟨fun h => absurd h (by omega), fun _ => h0⟩
        · have hjgt : m_out < j := by omega
          have h0j := ih.2 hjgt
          have hnot_out : ∀ c', r.label j = some (.output (.inl (.store c'))) → c'.id ≠ c.id := by
            intro c' hevj hcid'
            have hoj := (worker_output_state hevj).2.2
            rw [hoj, outboxIdCount, List.countP_cons] at h0j
            simp [hcid'] at h0j
          exact ⟨fun h => absurd h (by omega), fun _ => (hcnt_step 0 h0j).2 hnot_out⟩
  refine ⟨hnot_in, hin, m_out, hm_out, hev_out,
    fun j hj1 hj2 => (htrack j hj1).1 hj2 |>.2,
    fun j c' hj hevj hcid' => ?_⟩
  have h0j := (htrack j (by omega)).2 hj
  have hoj := (worker_output_state hevj).2.2
  rw [hoj, outboxIdCount, List.countP_cons] at h0j
  simp [hcid'] at h0j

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

private theorem no_reply_before_committed {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {c : Db.Call Req} {m_out m_ans : Nat} {a : Ans W}
    (hout : r.label m_out = some (.output (.inl (.store c))))
    (hgone : ∀ w ∈ (storeAt r m_out).worlds, Gone (2 * c.id) w)
    (hgone_le : ∀ j, j ≤ m_out → ∀ w ∈ (storeAt r j).worlds, Gone (2 * c.id) w)
    (huniq : ∀ j c', m_out < j → r.label j = some (.output (.inl (.store c'))) → c'.id ≠ c.id)
    (hans : r.label m_ans = some (.input (.inl (.store ⟨c.id, .committed a⟩)))) :
    m_out < m_ans ∧
    (∀ j rep, j < m_ans → r.label j = some (.input (.inl (.store rep))) → rep.id ≠ c.id) ∧
    (∀ j, m_out < j → j ≤ m_ans → ∀ w ∈ (storeAt r j).worlds, ∀ x ∈ w.lost, x.id ≠ 2 * c.id) := by
  have hlt : m_out < m_ans := by
    refine Classical.byContradiction fun hle => ?_
    have hle' : m_ans ≤ m_out := Nat.le_of_not_lt hle
    have hws := world_step_store (r := r) (m := m_ans)
    rw [hans] at hws
    exact allow_not_gone hws.1 (hgone_le m_ans hle')
  -- Track `CallTrack (dbCall c) (fun _ _ => True)` from `m_out + 1` until a reply for `c.id`.
  have hno_rep : ∀ j rep, j < m_ans → r.label j = some (.input (.inl (.store rep))) → rep.id ≠ c.id := by
    intro j rep hj hevj hrid
    by_cases hjle : j ≤ m_out
    · have hws := world_step_store (r := r) (m := j)
      rw [hevj] at hws
      exact allow_not_gone hws.1 (fun w hw => by
        have := hgone_le j hjle w hw; simpa [dbReply, hrid] using this)
    · have hjgt : m_out < j := Nat.lt_of_not_ge hjle
      -- Track `CallTrack` up to `j`
      have hct : ∀ i, m_out < i → i ≤ j → ∀ w ∈ (storeAt r i).worlds,
          CallTrack (dbCall c) (fun _ _ => True) w := by
        intro i hi hle
        induction i, hi using le_induction with
        | base =>
          have hws := world_step_store (r := r) (m := m_out)
          rw [hout] at hws
          intro w hw
          rw [hws.1] at hw
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
          obtain ⟨hp, hl, hdn, hr⟩ := hgone v hv
          unfold World.send; split
          · exact .inl ⟨by rw [List.countP_append, List.countP_eq_zero.mpr (fun x hx => by simpa using hp x hx)]; simp,
              List.mem_append_right _ List.mem_cons_self, hl, hdn, hr⟩
          · exact .inr (.inr ⟨hp, hdn⟩)
        | succ i hi ih =>
          have hprev := ih (Nat.le_of_succ_le hle)
          have hws := world_step_store (r := r) (m := i)
          intro w hw
          cases hevi : r.label i with
          | none => rw [hevi] at hws; exact hprev w (hws.1 ▸ hw)
          | some ev =>
            rw [hevi] at hws
            cases ev with
            | input x =>
              cases x with
              | inl wx =>
                cases wx with
                | store rep' =>
                  obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hws.1 hw
                  have htu := callTrack_expand (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) _ v (hprev v hv) u hu
                  by_cases heq : 2 * rep'.id = 2 * c.id
                  · rcases rep' with ⟨rid', rres'⟩
                    have hrid' : 2 * rid' = 2 * c.id := heq
                    have h3 := callTrack_answer_same_case3 htu (by simpa [dbReply, dbCall, hrid'] using hwu)
                    exact .inr (.inr h3)
                  · exact (callTrack_answer_other (fun _ _ _ _ _ _ => trivial) htu hwu).2 heq
                | tick _ _ | ran _ _ _ => exact hprev w (hws.1 ▸ hw)
              | inr ax =>
                cases ax with
                | inr rep' =>
                  obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hws.1 hw
                  have htu := callTrack_expand (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) _ v (hprev v hv) u hu
                  exact (callTrack_answer_other (fun _ _ _ _ _ _ => trivial) htu hwu).2 (by simp; omega)
                | inl _ => exact hprev w (hws.1 ▸ hw)
            | output out =>
              cases out with
              | inl wo =>
                cases wo with
                | store c' =>
                  rw [hws.1] at hw
                  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
                  have hne : 2 * c'.id ≠ 2 * c.id := by have := huniq i c' hi hevi; omega
                  exact callTrack_send_other (fun _ _ _ => trivial) hne (hprev v hv)
                | run _ _ _ _ => exact hprev w (hws.1 ▸ hw)
              | inr c' =>
                rw [hws.1] at hw
                obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
                exact callTrack_send_other (fun _ _ _ => trivial) (by simp; omega) (hprev v hv)
            | deliver _ | crash | restart => exact hprev w (hws.1 ▸ hw)
      -- At `j + 1`, every world satisfies case3 (`pending` and `done` have no `2 * c.id`), which persists to `m_ans`!
      have hmem_erase_any : ∀ {α : Type} {_ : BEq α} {x y : α} {l : List α}, x ∈ l.erase y → x ∈ l := by
        intro α _ x y l
        induction l with
        | nil => intro h; cases h
        | cons a l ih =>
          intro h; simp only [List.erase_cons] at h
          cases hbeq : (a == y)
          · rw [hbeq] at h; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at h
            rcases h with rfl | h
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih h)
          · rw [hbeq] at h; simp only [↓reduceIte] at h
            exact List.mem_cons_of_mem _ h
      have hcase3_answer : ∀ {u w : Db.World (Q ⊕ Req) (A ⊕ Ans W)} {rep' : Db.Reply (A ⊕ Ans W)},
          (∀ x ∈ u.pending, x.id ≠ 2 * c.id) ∧ (∀ p ∈ u.done, p.1 ≠ 2 * c.id) →
          w ∈ u.answer rep' →
          (∀ x ∈ w.pending, x.id ≠ 2 * c.id) ∧ (∀ p ∈ w.done, p.1 ≠ 2 * c.id) := by
        intro u w ⟨rid', rres'⟩ ⟨hp, hdn⟩ hwu
        cases rres' with
        | committed _ =>
          simp only [World.answer] at hwu
          split at hwu
          · simp only [List.mem_singleton] at hwu; subst hwu
            exact ⟨hp, fun p hp' => hdn p (hmem_erase_any hp')⟩
          · cases hwu
        | failed _ =>
          simp only [World.answer] at hwu
          split at hwu
          · simp only [List.mem_singleton] at hwu; subst hwu; exact ⟨hp, hdn⟩
          · split at hwu
            · simp only [List.mem_singleton] at hwu; subst hwu
              exact ⟨fun x hx => hp x (hmem_erase_any hx), hdn⟩
            · cases hwu
        | unknown =>
          simp only [World.answer] at hwu
          split at hwu
          · simp only [List.mem_singleton] at hwu; subst hwu
            exact ⟨fun x hx => hp x (hmem_erase_any hx), hdn⟩
          · simp only [List.mem_singleton] at hwu; subst hwu
            exact ⟨hp, fun p hp' => hdn p (hmem_erase_any hp')⟩
          · split at hwu
            · simp only [List.mem_singleton] at hwu; subst hwu; exact ⟨hp, hdn⟩
            · cases hwu
      have hcase3 : ∀ i, j < i → ∀ w ∈ (storeAt r i).worlds,
          (∀ x ∈ w.pending, x.id ≠ 2 * c.id) ∧ (∀ p ∈ w.done, p.1 ≠ 2 * c.id) := by
        intro i hi
        induction i, hi using le_induction with
        | base =>
          have hws := world_step_store (r := r) (m := j)
          rw [hevj] at hws
          intro w hw
          obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hws.1 hw
          have htu := callTrack_expand (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) _ v (hct j hjgt (Nat.le_refl _) v hv) u hu
          rcases rep with ⟨rid, rres⟩
          simp only at hrid; subst hrid
          exact callTrack_answer_same_case3 htu hwu
        | succ i hi ih =>
          have hws := world_step_store (r := r) (m := i)
          intro w hw
          cases hevi : r.label i with
          | none => rw [hevi] at hws; exact ih w (hws.1 ▸ hw)
          | some ev =>
            rw [hevi] at hws
            cases ev with
            | input x =>
              cases x with
              | inl wx =>
                cases wx with
                | store rep' =>
                  obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hws.1 hw
                  exact hcase3_answer (case3_expand v.fuel v (ih v hv) hu) hwu
                | tick _ _ | ran _ _ _ => exact ih w (hws.1 ▸ hw)
              | inr ax =>
                cases ax with
                | inr rep' =>
                  obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hws.1 hw
                  exact hcase3_answer (case3_expand v.fuel v (ih v hv) hu) hwu
                | inl _ => exact ih w (hws.1 ▸ hw)
            | output out =>
              cases out with
              | inl wo =>
                cases wo with
                | store c' =>
                  rw [hws.1] at hw
                  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
                  have hne : 2 * c'.id ≠ 2 * c.id := by have := huniq i c' (by omega) hevi; omega
                  unfold World.send; split
                  · exact ⟨fun x hx => by
                      rcases List.mem_append.mp hx with h | h
                      · exact (ih v hv).1 x h
                      · simp only [List.mem_singleton] at h; subst h; exact hne, (ih v hv).2⟩
                  · exact ih v hv
                | run _ _ _ _ => exact ih w (hws.1 ▸ hw)
              | inr c' =>
                rw [hws.1] at hw
                obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
                unfold World.send; split
                · exact ⟨fun x hx => by
                    rcases List.mem_append.mp hx with h | h
                    · exact (ih v hv).1 x h
                    · simp only [List.mem_singleton] at h; subst h; simp; omega, (ih v hv).2⟩
                · exact ih v hv
            | deliver _ | crash | restart => exact ih w (hws.1 ▸ hw)
      -- Now at `m_ans`, `.committed (.inr a)` requires `(2 * c.id, .inr a) ∈ u.done`, contradiction!
      have hws := world_step_store (r := r) (m := m_ans)
      rw [hans] at hws
      have hne_w := store_worlds_ne_nil r (m_ans + 1)
      cases hw : (storeAt r (m_ans + 1)).worlds with
      | nil => exact hne_w hw
      | cons w _ =>
        obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hws.1 (hw ▸ List.mem_cons_self)
        have h3u := case3_expand v.fuel v (hcase3 m_ans hj v hv) hu
        simp only [Db.Result.map, World.answer] at hwu
        split at hwu
        · next hcon => exact h3u.2 (2 * c.id, .inr a) (mem_of_contains_done hcon) rfl
        · cases hwu
  -- Finally, prove `x.id ≠ 2 * c.id` for `x ∈ w.lost` for `m_out < j ≤ m_ans` (never enters `lost` because no reply before `m_ans`).
  have hno_lost : ∀ j, m_out < j → j ≤ m_ans → ∀ w ∈ (storeAt r j).worlds, ∀ x ∈ w.lost, x.id ≠ 2 * c.id := by
    intro j hj hle
    induction j, hj using le_induction with
    | base =>
      have hws := world_step_store (r := r) (m := m_out)
      rw [hout] at hws
      intro w hw x hx
      rw [hws.1] at hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      have hl : (v.send dbcfg (dbCall c)).lost = v.lost := by unfold World.send; split <;> rfl
      rw [hl] at hx
      exact (hgone v hv).2.1 x hx
    | succ j hj ih =>
      have hprev := ih (Nat.le_of_succ_le hle)
      have hws := world_step_store (r := r) (m := j)
      intro w hw x hx
      cases hevj : r.label j with
      | none => rw [hevj] at hws; exact hprev w (hws.1 ▸ hw) x hx
      | some ev =>
        rw [hevj] at hws
        cases ev with
        | input xi =>
          cases xi with
          | inl wx =>
            cases wx with
            | store rep =>
              have hne : rep.id ≠ c.id := hno_rep j rep (by omega) hevj
              obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hws.1 hw
              have hlu : ∀ y ∈ u.lost, y.id ≠ 2 * c.id := by
                clear hwu
                have hfl : ∀ n (v0 : Db.World (Q ⊕ Req) (A ⊕ Ans W)),
                    (∀ y ∈ v0.lost, y.id ≠ 2 * c.id) →
                    ∀ u0 ∈ v0.expand (Worker.handler cfg q app) ctxs n, ∀ y ∈ u0.lost, y.id ≠ 2 * c.id := by
                  intro n; induction n with
                  | zero => intro v0 h0 u0 hu0; simp only [World.expand, List.mem_singleton] at hu0; subst hu0; exact h0
                  | succ n ihn =>
                    intro v0 h0 u0 hu0
                    simp only [World.expand, List.mem_cons, List.mem_flatMap] at hu0
                    rcases hu0 with rfl | ⟨v1, hv1, hu1⟩
                    · exact h0
                    · refine ihn v1 (fun y hy => ?_) u0 hu1
                      rcases mem_world_effects_full hv1 with ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
                      · exact h0 y hy
                      · exact h0 y (List.mem_of_mem_erase hy)
                exact hfl v.fuel v (hprev v hv) u hu
              rcases rep with ⟨rid, rres⟩
              cases rres with
              | committed _ =>
                simp only [Db.Result.map, World.answer] at hwu
                split at hwu
                · simp only [List.mem_singleton] at hwu; subst hwu; exact hlu x hx
                · cases hwu
              | failed _ =>
                simp only [Db.Result.map, World.answer] at hwu
                split at hwu
                · simp only [List.mem_singleton] at hwu; subst hwu; exact hlu x hx
                · split at hwu
                  · simp only [List.mem_singleton] at hwu; subst hwu; exact hlu x hx
                  · cases hwu
              | unknown =>
                simp only [Db.Result.map, World.answer] at hwu
                split at hwu
                · next c' hfind =>
                  simp only [List.mem_singleton] at hwu; subst hwu
                  rcases List.mem_append.mp hx with h | h
                  · exact hlu x h
                  · simp only [List.mem_singleton] at h; subst h
                    have hxid : x.id = 2 * rid := by simpa using List.find?_some hfind
                    rw [hxid]; simp at hne; omega
                · simp only [List.mem_singleton] at hwu; subst hwu; exact hlu x hx
                · split at hwu
                  · simp only [List.mem_singleton] at hwu; subst hwu; exact hlu x hx
                  · cases hwu
            | tick _ _ | ran _ _ _ => exact hprev w (hws.1 ▸ hw) x hx
          | inr ax =>
            cases ax with
            | inr rep =>
              obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hws.1 hw
              have hlu : ∀ y ∈ u.lost, y.id ≠ 2 * c.id := by
                clear hwu
                have hfl : ∀ n (v0 : Db.World (Q ⊕ Req) (A ⊕ Ans W)),
                    (∀ y ∈ v0.lost, y.id ≠ 2 * c.id) →
                    ∀ u0 ∈ v0.expand (Worker.handler cfg q app) ctxs n, ∀ y ∈ u0.lost, y.id ≠ 2 * c.id := by
                  intro n; induction n with
                  | zero => intro v0 h0 u0 hu0; simp only [World.expand, List.mem_singleton] at hu0; subst hu0; exact h0
                  | succ n ihn =>
                    intro v0 h0 u0 hu0
                    simp only [World.expand, List.mem_cons, List.mem_flatMap] at hu0
                    rcases hu0 with rfl | ⟨v1, hv1, hu1⟩
                    · exact h0
                    · refine ihn v1 (fun y hy => ?_) u0 hu1
                      rcases mem_world_effects_full hv1 with ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
                      · exact h0 y hy
                      · exact h0 y (List.mem_of_mem_erase hy)
                exact hfl v.fuel v (hprev v hv) u hu
              rcases rep with ⟨rid, rres⟩
              cases rres with
              | committed _ =>
                simp only [Db.Result.map, World.answer] at hwu
                split at hwu
                · simp only [List.mem_singleton] at hwu; subst hwu; exact hlu x hx
                · cases hwu
              | failed _ =>
                simp only [Db.Result.map, World.answer] at hwu
                split at hwu
                · simp only [List.mem_singleton] at hwu; subst hwu; exact hlu x hx
                · split at hwu
                  · simp only [List.mem_singleton] at hwu; subst hwu; exact hlu x hx
                  · cases hwu
              | unknown =>
                simp only [Db.Result.map, World.answer] at hwu
                split at hwu
                · next c' hfind =>
                  simp only [List.mem_singleton] at hwu; subst hwu
                  rcases List.mem_append.mp hx with h | h
                  · exact hlu x h
                  · simp only [List.mem_singleton] at h; subst h
                    have hxid : x.id = 2 * rid + 1 := by simpa using List.find?_some hfind
                    omega
                · simp only [List.mem_singleton] at hwu; subst hwu; exact hlu x hx
                · split at hwu
                  · simp only [List.mem_singleton] at hwu; subst hwu; exact hlu x hx
                  · cases hwu
            | inl _ => exact hprev w (hws.1 ▸ hw) x hx
        | output out =>
          cases out with
          | inl wo =>
            cases wo with
            | store c' =>
              rw [hws.1] at hw
              obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
              have hl : (v.send dbcfg (dbCall c')).lost = v.lost := by unfold World.send; split <;> rfl
              rw [hl] at hx
              exact hprev v hv x hx
            | run _ _ _ _ => exact hprev w (hws.1 ▸ hw) x hx
          | inr c' =>
            rw [hws.1] at hw
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
            have hl : (v.send dbcfg { id := 2 * c'.id + 1, request := .inl c'.request }).lost = v.lost := by
              unfold World.send; split <;> rfl
            rw [hl] at hx
            exact hprev v hv x hx
        | deliver _ | crash | restart => exact hprev w (hws.1 ▸ hw) x hx
  exact ⟨hlt, hno_rep, hno_lost⟩

/-- Every worker store call emitted at `m ≥ n₀` with `salt = some salt₀` is observed uniquely at
`m_out > m` with `Gone (2 * c.id)`, never observed again, never answered before `m_ans > m_out`,
never enters `lost`, and is answered `.committed a` at `m_ans`. -/
theorem fresh_call_post_n0 {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    (hfair : Fair r) {n₀ salt₀ wait_ms : Nat} (hsteady : Steady r n₀) (hsalt_pos : 0 < salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.label m = some (.input (.inl (.tick t salt))) → salt ≠ salt₀)
    (hcommits : StoreCommits r n₀ wait_ms)
    {m : Nat} {msg : Worker.In W R} {c : Db.Call Req}
    (hm : n₀ ≤ m) (hev : r.label m = some (.deliver (.inl msg)))
    (hsalt : (ws r (m + 1)).salt = some salt₀)
    (hc : Worker.Out.store c ∈ (Worker.step cfg (ws r m) msg).2) :
    ∃ m_out m_ans a, m < m_out ∧ m_out < m_ans ∧
      r.label m_out = some (.output (.inl (.store c))) ∧
      r.label m_ans = some (.input (.inl (.store ⟨c.id, .committed a⟩))) ∧
      (∀ w ∈ (storeAt r m_out).worlds, Gone (2 * c.id) w) ∧
      (∀ j c', m_out < j → r.label j = some (.output (.inl (.store c'))) → c'.id ≠ c.id) ∧
      (∀ j rep, j < m_ans → r.label j = some (.input (.inl (.store rep))) → rep.id ≠ c.id) ∧
      (∀ j, m_out < j → j ≤ m_ans → ∀ w ∈ (storeAt r j).worlds, ∀ x ∈ w.lost, x.id ≠ 2 * c.id) ∧
      (∀ i t salt, m < i → i < m_ans → r.label i = some (.input (.inl (.tick t salt))) →
        t < (ws r (m + 1)).now_ms + Int64.ofNat wait_ms) := by
  obtain ⟨hnot_in, hin, m_out, hm_out, hev_out, hgone_mid, huniq⟩ :=
    fresh_call_out_track hfair hsteady hsalt_pos hsalt_pre hm hev hsalt hc
  obtain ⟨m_ans, a, hm_ans, hev_ans, htick_bound⟩ := hcommits m c hm hin hnot_in
  obtain ⟨-, hws', -, -⟩ := worker_deliver_state hev
  obtain ⟨-, hnum, -⟩ := (Worker.step_calls_numbered cfg (ws r m) msg).1
  obtain ⟨k, hklo, hkhi, hcid⟩ := hnum c hc
  rw [← hws', hsalt] at hcid
  rw [← hws'] at hkhi
  simp only [Option.getD_some] at hcid
  have hklt : k < 2 ^ 64 := Nat.lt_trans hkhi (hsteady.2 (m + 1))
  have hgone_le : ∀ j, j ≤ m_out → ∀ w ∈ (storeAt r j).worlds, Gone (2 * c.id) w := by
    intro j hj w hw
    by_cases hjm : m < j
    · exact hgone_mid j hjm hj w hw
    · have hjle : j ≤ m := Nat.le_of_not_lt hjm
      by_cases hjn0 : j ≤ n₀
      · rw [hcid]
        exact (pre_n0_no_salt0 hsteady hsalt_pos hsalt_pre j hjn0).2.2.2.1 w hw k hklt
      · have hn0j : n₀ ≤ j := Nat.le_of_not_ge hjn0
        have hmono := nextCall_mono (r := r) hjle
        rw [hcid]
        exact (post_n0_fresh_inv hsteady hsalt_pos hsalt_pre j hn0j).2.1 w hw k (Nat.le_trans hmono hklo) hklt
  obtain ⟨hlt, hno_rep, hno_lost⟩ :=
    no_reply_before_committed hev_out (hgone_mid m_out hm_out (Nat.le_refl _)) hgone_le huniq hev_ans
  exact ⟨m_out, m_ans, a, hm_out, hlt, hev_out, hev_ans, hgone_mid m_out hm_out (Nat.le_refl _),
    huniq, hno_rep, hno_lost, htick_bound⟩

end CallFreshness

/-! ## High claims and `KReady` persistence -/

section KReadyInv

variable {Q A W R : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R]
variable {cfg : Worker.Config R}
variable {D S E : Type} {clients : Outside (Worker.AppIn Q A W R) (Worker.AppOut Q W) D}
  {dbcfg : Db.Config} {q : Queue W} {app : Handler Q A} {start : Db}
  {svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E} {event : Q → Option E}
  {ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx app.ids)}
  {fcfg : Process.FaultConfig}

omit [DecidableEq W] [DecidableEq R] in
theorem step_now_eq {s : Worker.State} {msg : Worker.In W R} :
    (Worker.step cfg s msg).1.now_ms =
      match msg with
      | .tick now _ => now
      | .store _ | .ran _ _ _ => s.now_ms := by
  cases msg with
  | tick now salt =>
    simp only [Worker.step, Worker.tick]
    have h1 : ∀ s0 : Worker.State, (Worker.flush (W := W) cfg s0).1.now_ms = s0.now_ms := by
      intro s0; unfold Worker.flush; split <;> simp [Worker.call]
    have h2 : ∀ s0 : Worker.State, (Worker.list (W := W) cfg s0).1.now_ms = s0.now_ms := by
      intro s0; unfold Worker.list; split <;> simp [Worker.call]
    rw [h2, h1]; split <;> rfl
  | store rep =>
    simp only [Worker.step, Worker.stored]
    have hcn : ∀ s0 : Worker.State, (Worker.claimNext (W := W) cfg s0).1.now_ms = s0.now_ms := by
      intro s0; unfold Worker.claimNext; split
      · split <;> simp [Worker.call]
      · rfl
    have hst : ∀ s0 t r, (Worker.started (W := W) cfg s0 t r).1.now_ms = s0.now_ms := by
      intro s0 t r; unfold Worker.started; split <;> rfl
    have hcl : (Worker.claimed cfg s rep).1.now_ms = s.now_ms := by
      unfold Worker.claimed; split
      · rw [hcn, hst]
      · rfl
    have hen : ∀ s0 : Worker.State, (Worker.enlisted cfg s0 rep).1.now_ms = s0.now_ms := by
      intro s0; unfold Worker.enlisted; split
      · rw [hcn]; cases rep.result with
        | committed a => cases a <;> rfl
        | failed _ | unknown => rfl
      · rfl
    have hfr : ∀ s0 : Worker.State, (Worker.flushReady (W := W) cfg s0).1.now_ms = s0.now_ms := by
      intro s0; unfold Worker.flushReady; split
      · unfold Worker.flush; split <;> simp [Worker.call]
      · rfl
    have hfn : ∀ s0 : Worker.State, (Worker.finished cfg s0 rep).1.now_ms = s0.now_ms := by
      intro s0; unfold Worker.finished; split
      · split
        · rfl
        · rw [hfr]
      · rw [hfr]
    rw [hfn, hen, hcl]
  | ran _ _ _ =>
    simp only [Worker.step, Worker.ran]
    have hfr : ∀ s0 : Worker.State, (Worker.flushReady (W := W) cfg s0).1.now_ms = s0.now_ms := by
      intro s0; unfold Worker.flushReady; split
      · unfold Worker.flush; split <;> simp [Worker.call]
      · rfl
    split <;> rw [hfr]

omit [DecidableEq W] [DecidableEq R] in
private theorem stored_preserves_idle {s : Worker.State} {rep : Db.Reply (Ans W)}
    (h : s.listed = [] ∧ s.listing = none ∧ s.claims = []) :
    (Worker.stored cfg s rep).1.listed = [] ∧
    (Worker.stored cfg s rep).1.listing = none ∧
    (Worker.stored cfg s rep).1.claims = [] := by
  obtain ⟨hl, hli, hcl⟩ := h
  have h1 : (Worker.claimed cfg s rep).1 = s := by simp [Worker.claimed, hcl]
  have h2 : (Worker.enlisted cfg s rep).1 = s := by simp [Worker.enlisted, hli]
  have hfr : ∀ s0 : Worker.State,
      (Worker.flushReady (W := W) cfg s0).1.listed = s0.listed ∧
      (Worker.flushReady (W := W) cfg s0).1.listing = s0.listing ∧
      (Worker.flushReady (W := W) cfg s0).1.claims = s0.claims := by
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

omit [DecidableEq W] [DecidableEq R] in
private theorem ran_preserves_idle {s : Worker.State} {id lease : Int64} {reply : Rpc.Reply R}
    (h : s.listed = [] ∧ s.listing = none ∧ s.claims = []) :
    (Worker.ran (W := W) cfg s id lease reply).1.listed = [] ∧
    (Worker.ran (W := W) cfg s id lease reply).1.listing = none ∧
    (Worker.ran (W := W) cfg s id lease reply).1.claims = [] := by
  have hfr : ∀ s0 : Worker.State,
      (Worker.flushReady (W := W) cfg s0).1.listed = s0.listed ∧
      (Worker.flushReady (W := W) cfg s0).1.listing = s0.listing ∧
      (Worker.flushReady (W := W) cfg s0).1.claims = s0.claims := by
    intro s0; unfold Worker.flushReady; split
    · unfold Worker.flush; split <;> simp [Worker.call]
    · exact ⟨rfl, rfl, rfl⟩
  simp only [Worker.ran]
  split
  · simpa [h.1, h.2.1, h.2.2] using hfr { s with running := s.running.filter _ }
  · simpa [h.1, h.2.1, h.2.2] using hfr { s with running := s.running.filter _, answers := s.answers ++ _ }

theorem state_time_inv {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {n₀ salt₀ : Nat} {horizon : Int64}
    (hclock : Clock r n₀ horizon)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.label m = some (.input (.inl (.tick t salt))) → salt = salt₀) :
    ∀ m,
      (∀ t salt, Sum.inl (Worker.In.tick t salt) ∈ (r.state m).1.inbox →
        t ≤ horizon ∧ (salt ≠ salt₀ → t.toInt + cfg.jobs.lease_ms + cfg.claim_ms ≤ horizon.toInt)) ∧
      (((ws r m).listed = [] ∧ (ws r m).listing = none ∧ (ws r m).claims = []) ∨
        ((ws r m).now_ms ≤ horizon ∧
          ((ws r m).salt ≠ some salt₀ →
            (ws r m).now_ms.toInt + cfg.jobs.lease_ms + cfg.claim_ms ≤ horizon.toInt))) := by
  intro m
  induction m with
  | zero =>
    have h0 := r.init
    simp only [WorldSpec, Process.withOutside] at h0
    dsimp only [ws]; rw [h0]
    exact ⟨by simp [Process.World.init],
      .inl (by simp [Process.World.init, Worker.withApp, Process.par, Worker.process])⟩
  | succ m ih =>
    obtain ⟨hnet_t, hst_t⟩ := ih
    cases hev : r.label m with
    | none =>
      have hst := r.step_none hev
      dsimp only [ws]; rw [hst]; exact ⟨hnet_t, hst_t⟩
    | some ev =>
      cases ev with
      | input x =>
        obtain ⟨hws', hin', -⟩ := worker_input_state hev
        refine ⟨?_, by rw [hws']; exact hst_t⟩
        intro t salt hmem
        rw [hin'] at hmem
        simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hmem | hEq
        · exact hnet_t t salt hmem
        · cases x with
          | inl wi =>
            cases wi with
            | tick t' salt' =>
              simp only [Sum.inl.injEq, Worker.In.tick.injEq] at hEq
              obtain ⟨rfl, rfl⟩ := hEq
              have hc1 := hclock.1 m t salt hev
              refine ⟨hc1.1, fun hne => ?_⟩
              by_cases hm : m < n₀
              · exact hc1.2 hm
              · exact absurd (hsalt_post m t salt (Nat.le_of_not_lt hm) hev) hne
            | store _ | ran _ _ _ => cases hEq
          | inr _ => cases hEq
      | output _ =>
        obtain ⟨hws', hin', -⟩ := worker_output_state hev
        exact ⟨by rw [hin']; exact hnet_t, by rw [hws']; exact hst_t⟩
      | crash =>
        obtain ⟨hws', hin', -⟩ := worker_crash_state hev
        exact ⟨fun t salt ht => hnet_t t salt (hin' _ ht), by rw [hws']; exact hst_t⟩
      | restart =>
        obtain ⟨hws', hin', -⟩ := worker_restart_state hev
        exact ⟨by rw [hin']; exact hnet_t, .inl (by rw [hws']; simp)⟩
      | deliver x =>
        cases x with
        | inl msg =>
          obtain ⟨hmem, hws', hin', -⟩ := worker_deliver_state hev
          refine ⟨fun t salt ht => hnet_t t salt (hin' _ ht), ?_⟩
          rw [hws']
          cases msg with
          | tick t salt =>
            have ht := hnet_t t salt hmem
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
        | inr ax =>
          obtain ⟨-, hws', hin', -⟩ := app_deliver_state hev
          exact ⟨fun t salt ht => hnet_t t salt (hin' _ ht), by rw [hws']; exact hst_t⟩

theorem deliver_up {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {m : Nat} {x : Worker.AppIn Q A W R} (hev : r.label m = some (.deliver x)) :
    (r.state m).1.up = true ∧ (r.state (m + 1)).1.up = true := by
  have hst := (r.step_some hev).1
  simp only [Process.stepWorld] at hst
  split at hst
  · cases hst
  · next hup =>
    obtain ⟨_, -, hstep⟩ := Option.map_eq_some_iff.mp hst
    have hup' : (r.state m).1.up = true := by cases hu : (r.state m).1.up <;> simp [hu] at hup ⊢
    exact ⟨hup', by rw [← hstep]; exact hup'⟩

theorem deliver_inbox_eq {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {m : Nat} {x : Worker.AppIn Q A W R} (hev : r.label m = some (.deliver x)) :
    (r.state (m + 1)).1.inbox = @List.erase _ instBEqOfDecidableEq (r.state m).1.inbox x ∨
    ∃ tl, (r.state m).1.inbox = x :: tl ∧ (r.state (m + 1)).1.inbox = tl := by
  have hst := (r.step_some hev).1
  simp only [Process.stepWorld] at hst
  split at hst
  · cases hst
  · obtain ⟨rest, hrest, hstep⟩ := Option.map_eq_some_iff.mp hst
    rw [← hstep]; dsimp only
    split at hrest
    · split at hrest
      · simp only [Option.some.injEq] at hrest; exact .inl hrest.symm
      · cases hrest
    · cases hbox : (r.state m).1.inbox with
      | nil => simp [hbox] at hrest
      | cons hd tl =>
        simp only [hbox] at hrest
        split at hrest
        · next heq =>
          simp only [beq_iff_eq] at heq; subst heq
          simp only [Option.some.injEq] at hrest; subst hrest
          exact .inr ⟨tl, rfl, rfl⟩
        · cases hrest

theorem restart_down {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {m : Nat} (hev : r.label m = some .restart) : (r.state m).1.up = false := by
  have hst := (r.step_some hev).1
  simp only [Process.stepWorld] at hst
  cases hu : (r.state m).1.up
  · rfl
  · simp [hu] at hst

omit [DecidableEq W] [DecidableEq R] in
private theorem claimNext_emits_claim {s : Worker.State} {c : Db.Call Req} {id now_ms : Int64}
    (hc : Worker.Out.store c ∈ (Worker.claimNext (W := W) cfg s).2)
    (hreq : c.request = .claim id now_ms) :
    now_ms = s.now_ms ∧ (c.id, s.now_ms) ∈ (Worker.claimNext (W := W) cfg s).1.claims := by
  unfold Worker.claimNext at hc ⊢
  split at hc
  · split at hc
    · cases hc
    · next hfree =>
      simp only [Worker.call, List.mem_singleton, Worker.Out.store.injEq] at hc
      subst hc
      simp only [Req.claim.injEq] at hreq
      refine ⟨hreq.2.symm, ?_⟩
      simp [hfree, Worker.call]
  · cases hc

omit [DecidableEq W] [DecidableEq R] in
theorem step_claim_emits {s : Worker.State} {msg : Worker.In W R}
    {c : Db.Call Req} {id now_ms : Int64}
    (hc : Worker.Out.store c ∈ (Worker.step cfg s msg).2)
    (hreq : c.request = .claim id now_ms) :
    now_ms = s.now_ms ∧
    ¬(s.listed = [] ∧ s.listing = none ∧ s.claims = []) ∧
    (c.id, s.now_ms) ∈ (Worker.step cfg s msg).1.claims ∧
    (Worker.step cfg s msg).1.salt = s.salt := by
  have hfl_claims : ∀ s0 : Worker.State, (Worker.flush (W := W) cfg s0).1.claims = s0.claims := by
    intro s0; unfold Worker.flush; split <;> simp [Worker.call]
  have hfr_claims : ∀ s0 : Worker.State, (Worker.flushReady (W := W) cfg s0).1.claims = s0.claims := by
    intro s0; unfold Worker.flushReady; split
    · exact hfl_claims s0
    · rfl
  have hfl_no_claim : ∀ s0 : Worker.State, Worker.Out.store c ∈ (Worker.flush (W := W) cfg s0).2 → False := by
    intro s0 h
    unfold Worker.flush at h; split at h
    · cases h
    · simp only [Worker.call, List.mem_singleton, Worker.Out.store.injEq] at h
      subst h; cases hreq
  have hli_no_claim : ∀ s0 : Worker.State, Worker.Out.store c ∈ (Worker.list (W := W) cfg s0).2 → False := by
    intro s0 h
    unfold Worker.list at h; split at h
    · cases h
    · simp only [Worker.call, List.mem_singleton, Worker.Out.store.injEq] at h
      subst h; cases hreq
  have hfr_no_claim : ∀ s0 : Worker.State, Worker.Out.store c ∈ (Worker.flushReady (W := W) cfg s0).2 → False := by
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
  | store rep =>
    have hs_eq : (Worker.step cfg s (.store rep)).1.salt = s.salt := by rw [step_salt_eq]
    have hfn_claims : ∀ s0 : Worker.State, (Worker.finished cfg s0 rep).1.claims = s0.claims := by
      intro s0; unfold Worker.finished; split
      · split
        · rfl
        · exact hfr_claims _
      · exact hfr_claims _
    have hfn_no_claim : ∀ s0 : Worker.State, Worker.Out.store c ∈ (Worker.finished cfg s0 rep).2 → False := by
      intro s0 h; unfold Worker.finished at h; split at h
      · split at h
        · cases h
        · exact hfr_no_claim _ h
      · exact hfr_no_claim _ h
    have hcn_claims_mono : ∀ s0 : Worker.State, ∀ cl ∈ s0.claims,
        cl ∈ (Worker.claimNext (W := W) cfg s0).1.claims := by
      intro s0 cl hcl
      unfold Worker.claimNext; split
      · split
        · exact hcl
        · exact List.mem_append_left _ hcl
      · exact hcl
    have hen_claims_mono : ∀ s0 : Worker.State, ∀ cl ∈ s0.claims,
        cl ∈ (Worker.enlisted cfg s0 rep).1.claims := by
      intro s0 cl hcl
      unfold Worker.enlisted; split
      · apply hcn_claims_mono
        cases rep.result with
        | committed a => cases a <;> exact hcl
        | failed _ | unknown => exact hcl
      · exact hcl
    simp only [Worker.step, Worker.stored, List.mem_append] at hc
    rcases hc with (hcl | hen) | hfn
    · unfold Worker.claimed at hcl
      split at hcl
      · next cl hfind =>
        have hcl_ne : s.claims ≠ [] := by intro he; rw [he] at hfind; cases hfind
        simp only [List.mem_append] at hcl
        rcases hcl with hst | hcn
        · exfalso; unfold Worker.started at hst; split at hst
          · simp [Worker.attempt] at hst
          · cases hst
        · obtain ⟨hnow, hmem⟩ := claimNext_emits_claim hcn hreq
          have hst_now : (Worker.started (W := W) cfg { s with claims := s.claims.erase cl } cl.2 rep.result).1.now_ms = s.now_ms := by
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
    · have hcn_now (s0 : Worker.State) : (Worker.claimNext (W := W) cfg s0).1.now_ms = s0.now_ms := by
        unfold Worker.claimNext; split
        · split <;> rfl
        · rfl
      have hcn_listing (s0 : Worker.State) : (Worker.claimNext (W := W) cfg s0).1.listing = s0.listing := by
        unfold Worker.claimNext; split
        · split <;> rfl
        · rfl
      have hst_now (s0 : Worker.State) (t0 : Int64) : (Worker.started (W := W) cfg s0 t0 rep.result).1.now_ms = s0.now_ms := by
        unfold Worker.started; split <;> rfl
      have hst_listing (s0 : Worker.State) (t0 : Int64) : (Worker.started (W := W) cfg s0 t0 rep.result).1.listing = s0.listing := by
        unfold Worker.started; split <;> rfl
      have hcl_now : (Worker.claimed cfg s rep).1.now_ms = s.now_ms := by
        unfold Worker.claimed; split
        · dsimp only; rw [hcn_now, hst_now]
        · rfl
      have hcl_listing : (Worker.claimed cfg s rep).1.listing = s.listing := by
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
            Worker.Out.store c ∈ (Worker.claimNext (W := W) cfg s_mid).2 →
            (Worker.enlisted cfg (Worker.claimed cfg s rep).1 rep).1 = (Worker.claimNext (W := W) cfg s_mid).1 →
            now_ms = s.now_ms ∧ ¬(s.listed = [] ∧ s.listing = none ∧ s.claims = []) ∧
              (c.id, s.now_ms) ∈ (Worker.step cfg s (Worker.In.store rep)).1.claims ∧
              (Worker.step cfg s (Worker.In.store rep)).1.salt = s.salt := by
          intro s_mid hnow_mid hcn_mid heq_mid
          obtain ⟨hnow, hmem⟩ := claimNext_emits_claim hcn_mid hreq
          rw [hnow_mid] at hnow hmem
          refine ⟨hnow, fun hidle => hli_ne hidle.2.1, ?_, hs_eq⟩
          simp only [Worker.step, Worker.stored]
          rw [hfn_claims, heq_mid]
          exact hmem
        refine hstep_en _ ?_ hen (by unfold Worker.enlisted; simp only [hli, ↓reduceIte])
        cases rep.result with
        | committed a => cases a <;> exact hcl_now
        | failed _ | unknown => exact hcl_now
      · cases hen
    · exact absurd hfn (hfn_no_claim _)

def HighClaim (cfg : Worker.Config R) (horizon k : Int64) (c : Db.Call (Q ⊕ Req)) : Prop :=
  ∃ now_ms, c.request = .inr (.claim k now_ms) ∧ horizon < now_ms + Int64.ofNat cfg.jobs.lease_ms

def IsHighClaimId (r : Run cfg q app clients dbcfg start svc event ctxs fcfg)
    (horizon k : Int64) (id : Nat) : Prop :=
  ∃ m_c msg c, r.label m_c = some (.deliver (.inl msg)) ∧
    Worker.Out.store c ∈ (Worker.step cfg (ws r m_c) msg).2 ∧
    HighClaim (Q := Q) cfg horizon k (dbCall c) ∧ 2 * c.id = id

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

theorem highClaim_salt_post_n0 {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {n₀ salt₀ : Nat} {horizon k : Int64} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.label m = some (.input (.inl (.tick t salt))) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.label m = some (.input (.inl (.tick t salt))) → salt ≠ salt₀)
    {m : Nat} {msg : Worker.In W R} {c : Db.Call Req}
    (hc : Worker.Out.store c ∈ (Worker.step cfg (ws r m) msg).2)
    (hhigh : HighClaim (Q := Q) cfg horizon k (dbCall c)) :
    n₀ ≤ m ∧ (ws r m).salt = some salt₀ ∧
    (Worker.step cfg (ws r m) msg).1.salt = some salt₀ := by
  obtain ⟨now_ms, hreq, hgt⟩ := hhigh
  simp only [Sum.inr.injEq] at hreq
  obtain ⟨hnow, hnot_idle, -, hs_eq⟩ := step_claim_emits hc hreq
  have hti := (state_time_inv hclock hsalt_post m).2
  rcases hti with hidle | ⟨-, hpre⟩
  · exact absurd hidle hnot_idle
  · have hsalt : (ws r m).salt = some salt₀ := by
      by_cases hs : (ws r m).salt = some salt₀
      · exact hs
      · exfalso
        have hle := add_lease_le_horizon hfits (hnow ▸ hpre hs)
        exact Int64.not_le.mpr hgt hle
    have hge : n₀ ≤ m := by
      by_cases hm : m ≤ n₀
      · exact absurd hsalt (pre_n0_no_salt0 hsteady hsalt_pos hsalt_pre m hm).1
      · exact Nat.le_of_not_ge hm
    exact ⟨hge, hsalt, hs_eq ▸ hsalt⟩

private theorem highClaim_emitted_only_deliver {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    (hfair : Fair r)
    {n₀ salt₀ wait_ms : Nat} {horizon k : Int64} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.label m = some (.input (.inl (.tick t salt))) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.label m = some (.input (.inl (.tick t salt))) → salt ≠ salt₀)
    (hcommits : StoreCommits r n₀ wait_ms) :
    ∀ m,
      (∀ c, Sum.inl (Worker.Out.store c) ∈ (r.state m).1.outbox → HighClaim (Q := Q) cfg horizon k (dbCall c) →
        IsHighClaimId r horizon k (2 * c.id)) ∧
      (∀ w ∈ (storeAt r m).worlds, ∀ c ∈ w.pending, HighClaim cfg horizon k c →
        IsHighClaimId r horizon k c.id) ∧
      (∀ w ∈ (storeAt r m).worlds, ∀ c ∈ w.lost, ¬HighClaim cfg horizon k c) := by
  have hno_lost_of_id : ∀ id, IsHighClaimId r horizon k id →
      ∀ m, ∀ w ∈ (storeAt r m).worlds, ∀ x ∈ w.lost, x.id ≠ id := by
    intro id ⟨m_c, msg, c, hevc, hce, hhigh, hid⟩
    subst hid
    obtain ⟨hge, -, hsalt'⟩ := highClaim_salt_post_n0 hfits hsteady hclock hsalt_pos hsalt_post hsalt_pre hce hhigh
    have hsalt_m1 : (ws r (m_c + 1)).salt = some salt₀ := by
      rw [(worker_deliver_state hevc).2.1]; exact hsalt'
    obtain ⟨m_out, m_ans, a, hm_out, hlt, hev_out, hev_ans, hgone_out, huniq, -, hno_lost, -⟩ :=
      fresh_call_post_n0 hfair hsteady hsalt_pos hsalt_pre hcommits hge hevc hsalt_m1 hce
    have hpost_gone := (committed_call_post hlt hev_out hgone_out huniq hev_ans
      (P := fun _ _ => True) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)).2
    obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hevc
    obtain ⟨-, hnum, -⟩ := (Worker.step_calls_numbered cfg (ws r m_c) msg).1
    obtain ⟨kc, hklo, hkhi, hcid⟩ := hnum c hce
    rw [← hstate, hsalt_m1] at hcid
    rw [← hstate] at hkhi
    simp only [Option.getD_some] at hcid
    have hklt : kc < 2 ^ 64 := Nat.lt_trans hkhi (hsteady.2 (m_c + 1))
    intro m w hw x hx
    by_cases h1 : m ≤ m_out
    · by_cases h2 : m_c < m
      · obtain ⟨-, -, m_out', hm_out', hev_out', hgone_mid, huniq'⟩ :=
          fresh_call_out_track hfair hsteady hsalt_pos hsalt_pre hge hevc hsalt_m1 hce
        have hm_eq : m_out' = m_out := by
          by_cases hlt1 : m_out' < m_out
          · exact absurd rfl (huniq' m_out c hlt1 hev_out)
          · by_cases hlt2 : m_out < m_out'
            · exact absurd rfl (huniq m_out' c hlt2 hev_out')
            · omega
        exact (hgone_mid m h2 (hm_eq ▸ h1) w hw).2.1 x hx
      · have hle : m ≤ m_c := Nat.le_of_not_lt h2
        by_cases h3 : m ≤ n₀
        · rw [hcid]
          exact (pre_n0_no_salt0 hsteady hsalt_pos hsalt_pre m h3).2.2.2.1 w hw kc hklt |>.2.1 x hx
        · have hn0m : n₀ ≤ m := Nat.le_of_not_ge h3
          have hmono := nextCall_mono (r := r) hle
          rw [hcid]
          exact (post_n0_fresh_inv hsteady hsalt_pos hsalt_pre m hn0m).2.1 w hw kc
            (Nat.le_trans hmono hklo) hklt |>.2.1 x hx
    · have hgt1 : m_out < m := Nat.lt_of_not_ge h1
      by_cases h2 : m ≤ m_ans
      · exact hno_lost m hgt1 h2 w hw x hx
      · exact (hpost_gone m (Nat.lt_of_not_ge h2) w hw w (Db.expand_self w _)).2.1 x hx
  intro m
  induction m with
  | zero =>
    have h0 := r.init
    simp only [WorldSpec, Process.withOutside] at h0
    refine ⟨?_, ?_, ?_⟩
    · rw [h0]; simp [Process.World.init]
    · intro w hw c hc
      dsimp only [storeAt] at hw; rw [h0] at hw
      simp only [Worker.world, Outside.combine, Db.outside, List.mem_singleton] at hw
      subst hw; cases hc
    · intro w hw c hc
      dsimp only [storeAt] at hw; rw [h0] at hw
      simp only [Worker.world, Outside.combine, Db.outside, List.mem_singleton] at hw
      subst hw; cases hc
  | succ m ih =>
    obtain ⟨hout, hpend, hlost⟩ := ih
    have hws := world_step_store (r := r) (m := m)
    have hst_eq : storeAt r (m + 1) = storeAt r m →
        (∀ w ∈ (storeAt r (m + 1)).worlds, ∀ c ∈ w.pending, HighClaim cfg horizon k c → IsHighClaimId r horizon k c.id) ∧
        (∀ w ∈ (storeAt r (m + 1)).worlds, ∀ c ∈ w.lost, ¬HighClaim cfg horizon k c) :=
      fun heq => ⟨fun w hw => hpend w (heq ▸ hw), fun w hw => hlost w (heq ▸ hw)⟩
    cases hev : r.label m with
    | none =>
      rw [hev] at hws
      have hst := r.step_none hev
      exact ⟨by rw [hst]; exact hout, (hst_eq hws.1).1, (hst_eq hws.1).2⟩
    | some ev =>
      rw [hev] at hws
      cases ev with
      | input x =>
        obtain ⟨-, -, hout'⟩ := worker_input_state hev
        have hp_u_of : ∀ (v u : Db.World (Q ⊕ Req) (A ⊕ Ans W)),
            u ∈ v.expand (Worker.handler cfg q app) ctxs v.fuel → ∀ x ∈ u.pending, x ∈ v.pending := by
          intro v u hu
          have hstep : ∀ (n : Nat) (v0 u0 : Db.World (Q ⊕ Req) (A ⊕ Ans W)),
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
        have hl_u_of : ∀ (v u : Db.World (Q ⊕ Req) (A ⊕ Ans W)),
            u ∈ v.expand (Worker.handler cfg q app) ctxs v.fuel → ∀ x ∈ u.lost, x ∈ v.lost := by
          intro v u hu
          have hstep : ∀ (n : Nat) (v0 u0 : Db.World (Q ⊕ Req) (A ⊕ Ans W)),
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
        have hallow_case : ∀ (rep : Db.Reply (A ⊕ Ans W)),
            (storeAt r m).allow (Worker.handler cfg q app) ctxs rep = some (storeAt r (m + 1)) →
            (∀ w ∈ (storeAt r (m + 1)).worlds, ∀ c ∈ w.pending, HighClaim cfg horizon k c → IsHighClaimId r horizon k c.id) ∧
            (∀ w ∈ (storeAt r (m + 1)).worlds, ∀ c ∈ w.lost, ¬HighClaim cfg horizon k c) := by
          intro rep hworlds
          refine ⟨?_, ?_⟩
          · intro w hw c hcp hhigh
            obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hworlds hw
            have hc_u : c ∈ u.pending := by
              have hpl := world_answer_pending_lost hwu c (List.mem_append_left _ hcp)
              rcases List.mem_append.mp hpl with h | h
              · exact h
              · exact absurd hhigh (hlost v hv c (hl_u_of v u hu c h))
            exact hpend v hv c (hp_u_of v u hu c hc_u) hhigh
          · intro w hw c hcl hhigh
            obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hworlds hw
            have hpl := world_answer_pending_lost hwu c (List.mem_append_right _ hcl)
            rcases List.mem_append.mp hpl with h | h
            · have hid := hpend v hv c (hp_u_of v u hu c h) hhigh
              exact hno_lost_of_id c.id hid (m + 1) w hw c hcl rfl
            · exact hlost v hv c (hl_u_of v u hu c h) hhigh
        cases x with
        | inl wi =>
          cases wi with
          | store rep => exact ⟨by rw [hout']; exact hout, (hallow_case _ hws.1).1, (hallow_case _ hws.1).2⟩
          | tick _ _ | ran _ _ _ => exact ⟨by rw [hout']; exact hout, (hst_eq hws.1).1, (hst_eq hws.1).2⟩
        | inr ax =>
          cases ax with
          | inr rep => exact ⟨by rw [hout']; exact hout, (hallow_case _ hws.1).1, (hallow_case _ hws.1).2⟩
          | inl _ => exact ⟨by rw [hout']; exact hout, (hst_eq hws.1).1, (hst_eq hws.1).2⟩
      | output out =>
        obtain ⟨-, -, hout_eq⟩ := worker_output_state hev
        have hout_next : ∀ c', Sum.inl (Worker.Out.store c') ∈ (r.state (m + 1)).1.outbox →
            HighClaim (Q := Q) cfg horizon k (dbCall c') → IsHighClaimId r horizon k (2 * c'.id) := by
          intro c' hc'm
          have hc'in : Sum.inl (Worker.Out.store c') ∈ (r.state m).1.outbox := by
            rw [hout_eq]; exact List.mem_cons_of_mem _ hc'm
          exact hout c' hc'in
        cases out with
        | inl wo =>
          cases wo with
          | store c =>
            refine ⟨hout_next, ?_, ?_⟩
            · intro w hw c' hc'p hhigh
              rw [hws.1] at hw
              obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
              unfold World.send at hc'p
              split at hc'p
              · rcases List.mem_append.mp hc'p with h | h
                · exact hpend v hv c' h hhigh
                · simp only [List.mem_singleton] at h; subst h
                  exact hout c (by rw [hout_eq]; exact List.mem_cons_self) hhigh
              · exact hpend v hv c' hc'p hhigh
            · intro w hw c' hc'l hhigh
              rw [hws.1] at hw
              obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
              unfold World.send at hc'l
              split at hc'l <;> exact hlost v hv c' hc'l hhigh
          | run _ _ _ _ => exact ⟨hout_next, (hst_eq hws.1).1, (hst_eq hws.1).2⟩
        | inr c =>
          refine ⟨hout_next, ?_, ?_⟩
          · intro w hw c' hc'p hhigh
            rw [hws.1] at hw
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
            unfold World.send at hc'p
            split at hc'p
            · rcases List.mem_append.mp hc'p with h | h
              · exact hpend v hv c' h hhigh
              · simp only [List.mem_singleton] at h; subst h
                obtain ⟨_, hreq, _⟩ := hhigh
                simp at hreq
            · exact hpend v hv c' hc'p hhigh
          · intro w hw c' hc'l hhigh
            rw [hws.1] at hw
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
            unfold World.send at hc'l
            split at hc'l <;> exact hlost v hv c' hc'l hhigh
      | crash =>
        obtain ⟨-, -, hout'⟩ := worker_crash_state hev
        exact ⟨fun c hc => hout c (hout' _ hc), (hst_eq hws.1).1, (hst_eq hws.1).2⟩
      | restart =>
        obtain ⟨-, -, hout'⟩ := worker_restart_state hev
        exact ⟨by rw [hout']; exact hout, (hst_eq hws.1).1, (hst_eq hws.1).2⟩
      | deliver x =>
        cases x with
        | inl msg =>
          obtain ⟨-, -, -, hout'⟩ := worker_deliver_state hev
          refine ⟨?_, (hst_eq hws.1).1, (hst_eq hws.1).2⟩
          intro c hc hhigh
          rw [hout', List.mem_append] at hc
          rcases hc with hc | hc
          · exact hout c hc hhigh
          · obtain ⟨wo, hwo, hEq⟩ := List.mem_map.mp hc
            simp only [Sum.inl.injEq] at hEq; subst hEq
            exact ⟨m, msg, c, hev, hwo, hhigh, rfl⟩
        | inr ax =>
          obtain ⟨-, -, -, hout'⟩ := app_deliver_state hev
          exact ⟨fun c hc => hout c ((hout' _).mp hc), (hst_eq hws.1).1, (hst_eq hws.1).2⟩

theorem claims_stay_until_reply {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {n₀ : Nat} {horizon : Int64}
    (hsteady : Steady r n₀) (hclock : Clock r n₀ horizon)
    {id : Nat} {now_ms : Int64} (hhigh : horizon < now_ms + Int64.ofNat cfg.jobs.lease_ms)
    {m₁ m₂ : Nat} (hm₁ : n₀ ≤ m₁) (hle : m₁ ≤ m₂) (hup : (r.state m₁).1.up = true)
    (hin : (id, now_ms) ∈ (ws r m₁).claims)
    (hno_del : ∀ j rep, m₁ ≤ j → j < m₂ → r.label j = some (.deliver (.inl (.store rep))) → rep.id ≠ id) :
    (id, now_ms) ∈ (ws r m₂).claims := by
  induction m₂, hle using le_induction with
  | base => exact hin
  | succ j hj ih =>
    have hjm : n₀ ≤ j := Nat.le_trans hm₁ hj
    have hprev := ih (fun i rep hi hij => hno_del i rep hi (Nat.lt_trans hij (Nat.lt_succ_self _)))
    cases hevj : r.label j with
    | none =>
      have hst := r.step_none hevj
      dsimp only [ws]; rw [hst]; exact hprev
    | some ev =>
      cases ev with
      | input _ => rw [(worker_input_state hevj).1]; exact hprev
      | output _ => rw [(worker_output_state hevj).1]; exact hprev
      | crash => exact absurd hevj (hsteady.1 j hjm)
      | restart =>
        have hdown := restart_down hevj
        have hupj := up_stays_steady hsteady hm₁ hj hup
        rw [hupj] at hdown; cases hdown
      | deliver x =>
        cases x with
        | inr ax => rw [(app_deliver_state hevj).2.1]; exact hprev
        | inl msg =>
          obtain ⟨hmem, hws', -, -⟩ := worker_deliver_state hevj
          rw [hws']
          cases msg with
          | tick t salt =>
            have htle : t ≤ horizon := by
              obtain ⟨salt₀, _, hs_post, _⟩ := hclock.2.2.2
              exact (state_time_inv hclock hs_post j).1 t salt hmem |>.1
            have hleased : Worker.leased cfg t now_ms = true := by
              simp only [Worker.leased, decide_eq_true_eq]
              exact Int64.lt_of_le_of_lt htle hhigh
            have hfl : ∀ s0 : Worker.State, (Worker.flush (W := W) cfg s0).1.claims = s0.claims := by
              intro s0; unfold Worker.flush; split <;> simp [Worker.call]
            have hli : ∀ s0 : Worker.State, (Worker.list (W := W) cfg s0).1.claims = s0.claims := by
              intro s0; unfold Worker.list; split <;> simp [Worker.call]
            simp only [Worker.step, Worker.tick]
            rw [hli, hfl]
            split
            · exact List.mem_filter.mpr ⟨hprev, hleased⟩
            · exact List.mem_filter.mpr ⟨hprev, hleased⟩
          | store rep =>
            have hne := hno_del j rep hj (Nat.lt_succ_self _) hevj
            have hcn_mono : ∀ s0 : Worker.State, ∀ cl ∈ s0.claims,
                cl ∈ (Worker.claimNext (W := W) cfg s0).1.claims := by
              intro s0 cl hcl; unfold Worker.claimNext; split
              · split
                · exact hcl
                · exact List.mem_append_left _ hcl
              · exact hcl
            have hfn : ∀ s0 : Worker.State, (Worker.finished cfg s0 rep).1.claims = s0.claims := by
              intro s0; unfold Worker.finished; split
              · split
                · rfl
                · unfold Worker.flushReady; split
                  · unfold Worker.flush; split <;> simp [Worker.call]
                  · rfl
              · unfold Worker.flushReady; split
                · unfold Worker.flush; split <;> simp [Worker.call]
                · rfl
            have hen : ∀ s0 : Worker.State, ∀ cl ∈ s0.claims, cl ∈ (Worker.enlisted cfg s0 rep).1.claims := by
              intro s0 cl hcl; unfold Worker.enlisted; split
              · apply hcn_mono
                cases rep.result with
                | committed a => cases a <;> exact hcl
                | failed _ | unknown => exact hcl
              · exact hcl
            simp only [Worker.step, Worker.stored]
            rw [hfn]
            apply hen
            unfold Worker.claimed; split
            · next cl hfind =>
              have hcl_id : cl.1 = rep.id := by simpa using List.find?_some hfind
              have hcl_ne : cl ≠ (id, now_ms) := fun heq => hne (hcl_id ▸ congrArg Prod.fst heq)
              have hin_er : (id, now_ms) ∈ (ws r j).claims.erase cl :=
                (List.mem_erase_of_ne (Ne.symm hcl_ne)).mpr hprev
              have hst_cl : (Worker.started (W := W) cfg { ws r j with claims := (ws r j).claims.erase cl } cl.2 rep.result).1.claims =
                  (ws r j).claims.erase cl := by
                unfold Worker.started; split <;> rfl
              rw [← hst_cl] at hin_er
              exact hcn_mono _ _ hin_er
            · exact hprev
          | ran _ _ _ =>
            have hfr : ∀ s0 : Worker.State, (Worker.flushReady (W := W) cfg s0).1.claims = s0.claims := by
              intro s0; unfold Worker.flushReady; split
              · unfold Worker.flush; split <;> simp [Worker.call]
              · rfl
            simp only [Worker.step, Worker.ran]
            split <;> rw [hfr] <;> exact hprev

private theorem highClaim_reply_not_k {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    (hfair : Fair r)
    {n₀ salt₀ wait_ms : Nat} {horizon k : Int64} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.label m = some (.input (.inl (.tick t salt))) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.label m = some (.input (.inl (.tick t salt))) → salt ≠ salt₀)
    (hcommits : StoreCommits r n₀ wait_ms) (hnoatt : ∀ m, ¬Attempted r k m)
    {m : Nat} {rep : Db.Reply (Ans W)}
    (hev : r.label m = some (.input (.inl (.store rep)))) (hid : IsHighClaimId r horizon k (2 * rep.id)) :
    ∃ a, rep.result = .committed a ∧ ∀ j, a = .claimed (some j) → j.id ≠ k := by
  obtain ⟨m_c, msg, c, hevc, hce, hhigh, hcid_eq⟩ := hid
  have hcid_rep : c.id = rep.id := by omega
  obtain ⟨hge, -, hsalt'⟩ := highClaim_salt_post_n0 hfits hsteady hclock hsalt_pos hsalt_post hsalt_pre hce hhigh
  obtain ⟨now_ms, hreq, hgt⟩ := hhigh
  simp only [Sum.inr.injEq] at hreq
  obtain ⟨hmem_c, hst_c, -, -⟩ := worker_deliver_state hevc
  have hsalt_m1 : (ws r (m_c + 1)).salt = some salt₀ := by rw [hst_c]; exact hsalt'
  obtain ⟨m_out, m_ans, a, hm_out, hlt, hev_out, hev_ans, hgone_out, huniq, hno_rep, -, -⟩ :=
    fresh_call_post_n0 hfair hsteady hsalt_pos hsalt_pre hcommits hge hevc hsalt_m1 hce
  have hpost_gone := (committed_call_post hlt hev_out hgone_out huniq hev_ans
    (P := fun _ _ => True) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)).2
  have hm_eq : m = m_ans := by
    by_cases h1 : m < m_ans
    · exact absurd hcid_rep.symm (hno_rep m rep h1 hev)
    · by_cases h2 : m_ans < m
      · exfalso
        have hws := world_step_store (r := r) (m := m)
        rw [hev] at hws
        exact allow_not_gone hws.1 (fun w hw => by
          dsimp only [dbReply]; rw [← hcid_eq]; exact hpost_gone m h2 w hw w (Db.expand_self w _))
      · omega
  rw [hm_eq, hev_ans] at hev
  simp only [Option.some.injEq, Process.Event.input.injEq, Sum.inl.injEq, Worker.In.store.injEq] at hev
  subst hev
  refine ⟨a, rfl, fun j ha hjk => ?_⟩
  subst ha
  obtain ⟨hnow, -, hcl_in, -⟩ := step_claim_emits hce hreq
  rw [← hst_c, ← hnow] at hcl_in
  have hup_m1 : (r.state (m_c + 1)).1.up = true := (deliver_up hevc).2
  obtain ⟨-, hnum, -⟩ := (Worker.step_calls_numbered cfg (ws r m_c) msg).1
  obtain ⟨kc, hklo, hkhi, hcid⟩ := hnum c hce
  rw [← hst_c, hsalt_m1] at hcid
  rw [← hst_c] at hkhi
  simp only [Option.getD_some] at hcid
  have hklt : kc < 2 ^ 64 := Nat.lt_trans hkhi (hsteady.2 (m_c + 1))
  have hnet_no_rep : ∀ t, m_c + 1 ≤ t → t ≤ m_ans →
      ∀ rep', Sum.inl (Worker.In.store rep') ∈ (r.state t).1.inbox → rep'.id ≠ c.id := by
    intro t ht1 ht2
    induction t, ht1 using le_induction with
    | base =>
      have hn := (post_n0_fresh_inv hsteady hsalt_pos hsalt_pre m_c hge).2.2
      obtain ⟨-, -, hin_c, -⟩ := worker_deliver_state hevc
      intro rep' hmem
      exact fun heq => hn rep' (hin_c _ hmem) kc hklo hklt (heq.trans hcid)
    | succ t ht ih =>
      have hprev := ih (Nat.le_of_succ_le ht2)
      have htn0 : n₀ ≤ t := Nat.le_trans hge (Nat.le_trans (Nat.le_succ _) ht)
      cases hevt : r.label t with
      | none => rw [r.step_none hevt]; exact hprev
      | some ev =>
        cases ev with
        | input x =>
          obtain ⟨-, hin', -⟩ := worker_input_state hevt
          intro rep' hmem
          rw [hin'] at hmem
          simp only [List.mem_append, List.mem_singleton] at hmem
          rcases hmem with hmem | hEq
          · exact hprev rep' hmem
          · cases x with
            | inl wi =>
              cases wi with
              | store rep0 =>
                simp only [Sum.inl.injEq, Worker.In.store.injEq] at hEq; subst hEq
                exact hno_rep t rep' ht2 hevt
              | tick _ _ | ran _ _ _ => cases hEq
            | inr _ => cases hEq
        | output _ => rw [(worker_output_state hevt).2.1]; exact hprev
        | crash => exact absurd hevt (hsteady.1 t htn0)
        | restart => rw [(worker_restart_state hevt).2.1]; exact hprev
        | deliver x =>
          cases x with
          | inl _ =>
            obtain ⟨-, -, hin0, -⟩ := worker_deliver_state hevt
            intro rep' hmem
            exact hprev rep' (hin0 _ hmem)
          | inr _ =>
            obtain ⟨-, -, hin0, -⟩ := app_deliver_state hevt
            intro rep' hmem
            exact hprev rep' (hin0 _ hmem)
  let msg_ans : Worker.AppIn Q A W R := .inl (.store ⟨c.id, .committed (.claimed (some j))⟩)
  have hmem_ans : msg_ans ∈ (r.state (m_ans + 1)).1.inbox := by
    obtain ⟨-, hin', -⟩ := worker_input_state hev_ans
    rw [hin']; simp [msg_ans]
  obtain ⟨m_del, hm_del, hev_del⟩ := delivered_steady hfair hsteady
    (Nat.le_trans hge (Nat.le_trans (Nat.le_of_lt hm_out) (Nat.le_trans (Nat.le_of_lt hlt) (Nat.le_succ _))))
    (fun u hu => up_stays_steady hsteady (Nat.le_trans hge (Nat.le_succ _))
      (Nat.le_trans (Nat.le_trans hm_out (Nat.le_of_lt hlt)) (Nat.le_trans (Nat.le_succ _) hu)) hup_m1)
    hmem_ans
  have hno_other_del : ∀ t rep', m_c + 1 ≤ t → t < m_del →
      r.label t = some (.deliver (.inl (.store rep'))) → rep'.id ≠ c.id := by
    intro t rep' ht1 ht2 hevt
    by_cases hta : t ≤ m_ans
    · exact hnet_no_rep t ht1 hta rep' (worker_deliver_state hevt).1
    · have hgt_a : m_ans < t := Nat.lt_of_not_ge hta
      intro heq
      exfalso
      let pred : Worker.AppIn Q A W R → Bool := fun x =>
        match x with | .inl (.store rep0) => rep0.id == c.id | _ => false
      let cnt := fun (inbox : List (Worker.AppIn Q A W R)) => inbox.countP pred
      have hcnt_ans : cnt (r.state m_ans).1.inbox = 0 := by
        simp only [cnt, List.countP_eq_zero]
        intro x hx; cases x with
        | inl wi =>
          cases wi with
          | store rep0 =>
            simpa [pred] using hnet_no_rep m_ans (Nat.le_trans hm_out (Nat.le_of_lt hlt)) (Nat.le_refl _) rep0 hx
          | tick _ _ | ran _ _ _ => simp [pred]
        | inr _ => simp [pred]
      have hcnt_a1 : cnt (r.state (m_ans + 1)).1.inbox = 1 := by
        obtain ⟨-, hin', -⟩ := worker_input_state hev_ans
        rw [hin']; simp only [cnt, List.countP_append, List.countP_singleton]
        simp only [cnt] at hcnt_ans; simp [hcnt_ans, pred]
      have hcnt_dec : ∀ i, m_ans + 1 ≤ i → cnt (r.state i).1.inbox ≤ 1 ∧
          (cnt (r.state i).1.inbox = 0 → ∀ u, i ≤ u → cnt (r.state u).1.inbox = 0) := by
        have hstep_le : ∀ i, m_ans + 1 ≤ i → cnt (r.state (i + 1)).1.inbox ≤ cnt (r.state i).1.inbox := by
          intro i hi
          have hin0 : n₀ ≤ i := Nat.le_trans hge (Nat.le_trans (Nat.le_of_lt hm_out) (Nat.le_trans (Nat.le_of_lt hlt) (Nat.le_trans (Nat.le_succ _) hi)))
          cases hevi : r.label i with
          | none => rw [r.step_none hevi]; exact Nat.le_refl _
          | some ev =>
            cases ev with
            | input x =>
              obtain ⟨-, hin', -⟩ := worker_input_state hevi
              rw [hin']; simp only [cnt, List.countP_append, List.countP_singleton]
              cases x with
              | inl wi =>
                cases wi with
                | store rep0 =>
                  have hne0 : rep0.id ≠ c.id := by
                    intro heq0
                    have hws := world_step_store (r := r) (m := i)
                    rw [hevi] at hws
                    exact allow_not_gone hws.1 (fun w hw => by
                      dsimp only [dbReply]; rw [heq0]; exact hpost_gone i hi w hw w (Db.expand_self w _))
                  simp [pred, beq_false_of_ne hne0]
                | tick _ _ | ran _ _ _ => simp [pred]
              | inr _ => simp [pred]
            | output _ => rw [(worker_output_state hevi).2.1]; exact Nat.le_refl _
            | crash => exact absurd hevi (hsteady.1 i hin0)
            | restart => rw [(worker_restart_state hevi).2.1]; exact Nat.le_refl _
            | deliver x =>
              rcases deliver_inbox_eq hevi with he | ⟨tl, hbox, htl⟩
              · rw [he]; exact List.Sublist.countP_le (@List.erase_sublist _ instBEqOfDecidableEq _ _)
              · rw [htl, hbox]; simp only [cnt, List.countP_cons]; split <;> omega
        have hmono_le : ∀ i u, m_ans + 1 ≤ i → i ≤ u → cnt (r.state u).1.inbox ≤ cnt (r.state i).1.inbox := by
          intro i u hi hiu
          induction u, hiu using le_induction with
          | base => exact Nat.le_refl _
          | succ u hu ihu => exact Nat.le_trans (hstep_le u (Nat.le_trans hi hu)) ihu
        intro i hi
        exact ⟨Nat.le_trans (hmono_le (m_ans + 1) i (Nat.le_refl _) hi) (by omega),
          fun h0 u hiu => Nat.eq_zero_of_le_zero (h0 ▸ hmono_le i u hi hiu)⟩
      have h1t : cnt (r.state t).1.inbox = 1 := by
        have hle1 := (hcnt_dec t hgt_a).1
        have hpos : 0 < cnt (r.state t).1.inbox := by
          simp only [cnt, List.countP_pos_iff]
          exact ⟨.inl (.store rep'), (worker_deliver_state hevt).1, by simp [pred, heq]⟩
        omega
      have h0t1 : cnt (r.state (t + 1)).1.inbox = 0 := by
        have hmem_t := (worker_deliver_state hevt).1
        rcases deliver_inbox_eq hevt with he | ⟨tl, hbox, htl⟩
        · rw [he]
          have h0 := countP_eq_one_erase h1t hmem_t (by simp [pred, heq])
          simp only [cnt, List.countP_eq_zero]
          exact fun y hy => by simp [h0 y hy]
        · rw [htl]
          rw [hbox] at h1t
          dsimp only [cnt] at h1t ⊢
          rw [List.countP_cons] at h1t
          have hpt : pred (.inl (.store rep')) = true := by simp [pred, heq]
          rw [hpt] at h1t; simp only [↓reduceIte] at h1t; omega
      have h0del := (hcnt_dec (t + 1) (Nat.le_trans hgt_a (Nat.le_succ _))).2 h0t1 m_del ht2
      have hpos_del : 0 < cnt (r.state m_del).1.inbox := by
        simp only [cnt, List.countP_pos_iff]
        exact ⟨msg_ans, (worker_deliver_state hev_del).1, by simp [msg_ans, pred]⟩
      omega
  have hcl_at_del := claims_stay_until_reply hsteady hclock hgt (Nat.le_trans hge (Nat.le_succ _))
    (Nat.le_trans (Nat.le_trans hm_out (Nat.le_of_lt hlt)) (Nat.le_trans (Nat.le_succ _) hm_del))
    hup_m1 hcl_in hno_other_del
  obtain ⟨-, hst_del, -, hout_del⟩ := worker_deliver_state hev_del
  have hfind : ∃ cl, (ws r m_del).claims.find? (fun x => x.1 == c.id) = some cl := by
    cases hf : (ws r m_del).claims.find? (fun x => x.1 == c.id) with
    | some cl => exact ⟨cl, rfl⟩
    | none =>
      have hnone := List.find?_eq_none.mp hf (c.id, now_ms) hcl_at_del
      simp at hnone
  obtain ⟨cl, hcl_find⟩ := hfind
  have hrun_in : Sum.inl (Worker.Out.run j.run j.lease cfg.attempt_ms j.work) ∈ (r.state (m_del + 1)).1.outbox := by
    rw [hout_del, List.mem_append]
    right
    apply List.mem_map.mpr
    refine ⟨Worker.Out.run j.run j.lease cfg.attempt_ms j.work, ?_, rfl⟩
    simp only [Worker.step, Worker.stored, Worker.claimed, hcl_find, Worker.started, Worker.attempt]
    simp
  obtain ⟨m_run, -, hev_run⟩ := output_taken_steady hfair hsteady
    (Nat.le_trans hge (Nat.le_trans (Nat.le_of_lt hm_out) (Nat.le_trans (Nat.le_of_lt hlt)
      (Nat.le_trans (Nat.le_succ _) (Nat.le_trans hm_del (Nat.le_succ _)))))) hrun_in
  exact hnoatt m_run ⟨j.run, j.lease, cfg.attempt_ms, j.work, hev_run, hjk⟩

def KReady (q : Queue W) (jobs : Jobs.Config) (horizon k : Int64) (db : Db) : Prop :=
  givenUpIn q jobs k db = true ∨
    ∃ j ∈ q.jobs db, j.id = k ∧ j.status = .pending ∧ j.due_ms ≤ horizon

def KWorld (r : Run cfg q app clients dbcfg start svc event ctxs fcfg) (q : Queue W) (horizon k : Int64)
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
    {db db' : Db} {res : Option (Job W)} (_hF : q.Functional db) (hU : q.KeyUnique db)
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
      · right
        simp only [hcond.1, ↓reduceIte] at hres
        exact ⟨_, hres.symm, hj0id⟩
    · simp at h2; exact .inl (h2.2 ▸ hK)

private theorem mem_erase_of_ne_any {α : Type} {inst : BEq α} [LawfulBEq α]
    {l : List α} {a b : α} (hne : a ≠ b) (h : a ∈ l) : a ∈ @List.erase α inst l b :=
  (@List.mem_erase_of_ne α inst _ a b l hne).mpr h

private theorem kworld_inv {horizon k : Int64} (hready : StartReady q horizon start)
    (hadds : AddsReady q horizon app) {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    (hfair : Fair r)
    {n₀ salt₀ wait_ms : Nat} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.label m = some (.input (.inl (.tick t salt))) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.label m = some (.input (.inl (.tick t salt))) → salt ≠ salt₀)
    (hcommits : StoreCommits r n₀ wait_ms) (hnoatt : ∀ m, ¬Attempted r k m)
    {n : Nat} (hcomm : Committed q k (storeAt r n)) (hdue : DueBy q horizon k (storeAt r n)) :
    ∀ m, n ≤ m → ∀ w ∈ (storeAt r m).worlds,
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
  have hbase : ∀ m, n ≤ m → ∀ w ∈ (storeAt r m).worlds, KWorld r q horizon k w := by
    intro m hm
    induction m, hm using le_induction with
    | base =>
      intro w hw
      obtain ⟨j, hj, hjk⟩ := hcomm w hw
      have hjd := hdue w hw j hj hjk
      have hS := ((no_ran_of_no_attempt hready hadds r hnoatt n).2.2.2.2.2 w hw w (Db.expand_self w _)).1 j hj hjk
      left
      rcases hS with hpend | ⟨hfail, hsp⟩
      · exact .inr ⟨j, hj, hjk, hpend, hjd⟩
      · left; simp only [givenUpIn, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
        exact ⟨j, hj, ⟨hjk, hfail⟩, hsp⟩
    | succ m hm ih =>
      have hws := world_step_store (r := r) (m := m)
      intro w hw
      cases hev : r.label m with
      | none => rw [hev] at hws; exact ih w (hws.1 ▸ hw)
      | some ev =>
        rw [hev] at hws
        cases ev with
        | input x =>
          cases x with
          | inl wi =>
            cases wi with
            | store rep =>
              obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hws.1 hw
              have hinv_v := db_invs hready hadds r m v hv
              have hnok_v := ((no_ran_of_no_attempt hready hadds r hnoatt m).2.2.2.2.2 v hv v (Db.expand_self v _)).2
              have hhi_m := highClaim_emitted_only_deliver (k := k) hfair hfits hsteady hclock hsalt_pos hsalt_post hsalt_pre hcommits m
              have hKWu := hstep_ex v.fuel v (fun u' hu' => ⟨(hinv_v u' hu').1, (hinv_v u' hu').2.1⟩) hnok_v
                (hhi_m.2.1 v hv) (hhi_m.2.2 v hv) (ih v hv) u hu
              rcases hKWu with hKu | ⟨p, hp, j, hp2, hjk, hpi⟩
              · exact .inl (by rw [World.answer_db u (dbReply rep) w hwu]; exact hKu)
              · right
                refine ⟨p, ?_, j, hp2, hjk, hpi⟩
                by_cases hpid : 2 * rep.id = p.1
                · obtain ⟨a, hres, hnotk⟩ := highClaim_reply_not_k hfair hfits hsteady hclock hsalt_pos
                    hsalt_post hsalt_pre hcommits hnoatt hev (hpid ▸ hpi)
                  rcases rep with ⟨rid, rres⟩
                  simp only at hpid hres; subst hres
                  simp only [Db.Result.map, World.answer] at hwu
                  split at hwu
                  · simp only [List.mem_singleton] at hwu; subst hwu
                    have hne_p : p ≠ (2 * rid, .inr a) := fun heq =>
                      hnotk j (by
                        have h2 := congrArg Prod.snd heq
                        rw [hp2] at h2
                        exact (Sum.inr.inj h2).symm) hjk
                    exact mem_erase_of_ne_any hne_p hp
                  · cases hwu
                · rcases rep with ⟨rid, rres⟩
                  simp only at hpid
                  simp only [Db.Result.map, World.answer] at hwu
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
                      have hd0 : d0.1 = 2 * rid := by simpa using List.find?_some hfind
                      exact mem_erase_of_ne_any (fun heq => hpid (hd0 ▸ congrArg Prod.fst heq).symm) hp
                    · split at hwu
                      · simp only [List.mem_singleton] at hwu; subst hwu; exact hp
                      · cases hwu
            | ran _ _ _ | tick _ _ => exact ih w (hws.1 ▸ hw)
          | inr ax =>
            cases ax with
            | inr rep =>
              obtain ⟨v, hv, u, hu, hwu⟩ := mem_allow_worlds hws.1 hw
              have hinv_v := db_invs hready hadds r m v hv
              have hnok_v := ((no_ran_of_no_attempt hready hadds r hnoatt m).2.2.2.2.2 v hv v (Db.expand_self v _)).2
              have hhi_m := highClaim_emitted_only_deliver (k := k) hfair hfits hsteady hclock hsalt_pos hsalt_post hsalt_pre hcommits m
              have hKWu := hstep_ex v.fuel v (fun u' hu' => ⟨(hinv_v u' hu').1, (hinv_v u' hu').2.1⟩) hnok_v
                (hhi_m.2.1 v hv) (hhi_m.2.2 v hv) (ih v hv) u hu
              rcases hKWu with hKu | ⟨p, hp, j, hp2, hjk, hpi⟩
              · exact .inl (by rw [World.answer_db u { id := 2 * rep.id + 1, result := rep.result.map Sum.inl } w hwu]; exact hKu)
              · right
                refine ⟨p, ?_, j, hp2, hjk, hpi⟩
                have hpid : 2 * rep.id + 1 ≠ p.1 := by
                  obtain ⟨_, _, c0, _, _, _, h2⟩ := hpi; omega
                rcases rep with ⟨rid, rres⟩
                simp only at hpid
                simp only [Db.Result.map, World.answer] at hwu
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
                    have hd0 : d0.1 = 2 * rid + 1 := by simpa using List.find?_some hfind
                    exact mem_erase_of_ne_any (fun heq => hpid (hd0 ▸ congrArg Prod.fst heq).symm) hp
                  · split at hwu
                    · simp only [List.mem_singleton] at hwu; subst hwu; exact hp
                    · cases hwu
            | inl _ => exact ih w (hws.1 ▸ hw)
        | output out =>
          cases out with
          | inl wo =>
            cases wo with
            | store c =>
              rw [hws.1] at hw
              obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
              unfold World.send; split <;> exact ih v hv
            | run _ _ _ _ => exact ih w (hws.1 ▸ hw)
          | inr c =>
            rw [hws.1] at hw
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
            unfold World.send; split <;> exact ih v hv
        | deliver _ | crash | restart => exact ih w (hws.1 ▸ hw)
  intro m hm w hw w' hw'
  have hinv := db_invs hready hadds r m w hw
  have hnok := ((no_ran_of_no_attempt hready hadds r hnoatt m).2.2.2.2.2 w hw w (Db.expand_self w _)).2
  have hhi_m := highClaim_emitted_only_deliver (k := k) hfair hfits hsteady hclock hsalt_pos hsalt_post hsalt_pre hcommits m
  exact hstep_ex w.fuel w (fun u hu => ⟨(hinv u hu).1, (hinv u hu).2.1⟩) hnok (hhi_m.2.1 w hw) (hhi_m.2.2 w hw) (hbase m hm w hw) w' hw'

theorem kready_when_no_highClaim {horizon k : Int64} (hready : StartReady q horizon start)
    (hadds : AddsReady q horizon app) {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    (hfair : Fair r)
    {n₀ salt₀ wait_ms : Nat} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.label m = some (.input (.inl (.tick t salt))) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.label m = some (.input (.inl (.tick t salt))) → salt ≠ salt₀)
    (hcommits : StoreCommits r n₀ wait_ms) (hnoatt : ∀ m, ¬Attempted r k m)
    {n m : Nat} (hcomm : Committed q k (storeAt r n)) (hdue : DueBy q horizon k (storeAt r n))
    (hm : n ≤ m)
    (hgone_hi : ∀ id, IsHighClaimId r horizon k id → ∀ w ∈ (storeAt r m).worlds, Gone id w) :
    ∀ w ∈ (storeAt r m).worlds, ∀ w' ∈ w.expand (Worker.handler cfg q app) ctxs w.fuel,
      KReady q cfg.jobs horizon k w'.db := by
  intro w hw w' hw'
  rcases kworld_inv hready hadds hfair hfits hsteady hclock hsalt_pos hsalt_post hsalt_pre
      hcommits hnoatt hcomm hdue m hm w hw w' hw' with hK | ⟨p, hp, _, _, _, hpi⟩
  · exact hK
  · exact absurd rfl ((gone_expand _ w (hgone_hi p.1 hpi w hw) w' hw').2.2.1 p hp)

end KReadyInv

end Lanes.Db.Jobs.Contract
