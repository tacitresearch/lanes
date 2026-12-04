/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Semantics.JobContract.World

/-! # The jobs contract: call freshness, store replies, and KReady persistence -/

@[expose] public section

namespace Lanes.Db.Jobs.Contract

variable {W : Type}
variable {Q A R : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R]
variable {cfg : Worker.Config R} {env : EnvModel (Worker.sig Q A W R)}

/-! ## Call freshness and store replies after `n₀` -/

section CallFreshness

variable {Q A W R : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R]
variable {cfg : Worker.Config R} {env : EnvModel (Worker.sig Q A W R)}
variable {D S E : Type} {clients : Outside (Worker.sig Q A W R) D} {dbcfg : Db.Config}
  {q : Queue W} {app : Handler Q A} {start : Db}
  {svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E} {event : Q → Option E}
  {ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx app.ids)}

theorem callNumber_ne_of_salt_ne {a b n m : Nat}
    (hne : a ≠ b) (hn : n < 2 ^ 64) (hm : m < 2 ^ 64) :
    Worker.callNumber a n ≠ Worker.callNumber b m :=
  fun h => hne (Worker.callNumber_inj hn hm h).1

theorem callNumber_ne_of_lt {a n m : Nat}
    (hlt : n < m) (hm : m < 2 ^ 64) :
    Worker.callNumber a n ≠ Worker.callNumber a m :=
  fun h => Nat.ne_of_lt hlt (Worker.callNumber_inj (Nat.lt_trans hlt hm) hm h).2

theorem step_salt_eq {s : Worker.State} {msg : Worker.In Q A W R} :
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

theorem mem_of_contains_done {α : Type} {inst : BEq α} [LawfulBEq α]
    {l : List α} {p : α} (h : @List.contains α inst l p = true) : p ∈ l :=
  @List.elem_iff α inst _ p l |>.mp h

theorem mem_of_mem_emits {effs : List (Effect (Worker.sig Q A W R) ())} {o : Worker.Out Q W}
    (h : o ∈ Effect.emits effs) : Effect.emit o ∈ effs := by
  simp only [Effect.emits, List.mem_filterMap] at h
  obtain ⟨e, he, hmap⟩ := h
  cases e with
  | emit o' => simp only [Option.some.injEq] at hmap; subst hmap; exact he
  | send _ _ | after _ _ | cancel _ | stop => simp at hmap

theorem mem_emits_of_mem {effs : List (Effect (Worker.sig Q A W R) ())} {o : Worker.Out Q W}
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

theorem pre_n0_no_salt0 {r : Run cfg env}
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
    · rw [r.init]; simp [SysState.init, SysState.startMachine, SysState.settle, SysState.performAll,
        SysState.blank, Worker.system, Worker.machine]
    · rw [r.init]; simp [SysState.init, SysState.startMachine, SysState.settle, SysState.performAll,
        SysState.blank, Worker.system, Worker.machine]
    · rw [r.init]; simp [SysState.init, SysState.startMachine, SysState.settle, SysState.performAll,
        SysState.blank, Worker.system, Worker.machine]
    · intro w hw nc _
      rw [← hd, h0] at hw
      simp only [List.mem_singleton] at hw; subst hw
      exact ⟨by simp, by simp, by simp, by simp⟩
    · rw [r.init]; simp [SysState.init, SysState.startMachine, SysState.settle, SysState.performAll,
        SysState.blank, Worker.system, Worker.machine]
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

theorem nextCall_step_le {r : Run cfg env} {n₀ m : Nat} (hsteady : Steady r n₀) (hm : n₀ ≤ m) :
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

theorem nextCall_mono {r : Run cfg env} {n₀ m m' : Nat} (hsteady : Steady r n₀)
    (hm : n₀ ≤ m) (hle : m ≤ m') :
    ((r.state m).state ()).nextCall ≤ ((r.state m').state ()).nextCall := by
  induction m', hle using le_induction with
  | base => exact Nat.le_refl _
  | succ k hk ih => exact Nat.le_trans ih (nextCall_step_le hsteady (Nat.le_trans hm hk))

theorem post_n0_fresh_inv {r : Run cfg env}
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

def outboxIdCount (id : Nat) (out : List (Worker.Out Q W)) : Nat :=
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
theorem fresh_call_post_n0 {r : Run cfg env}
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

theorem step_now_eq {s : Worker.State} {msg : Worker.In Q A W R} :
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

theorem state_time_inv {r : Run cfg env} {n₀ salt₀ : Nat} {horizon : Int64}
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
    refine ⟨by simp [SysState.init, SysState.startMachine, SysState.settle, SysState.performAll,
      SysState.blank, Worker.system, Worker.machine], .inl ?_⟩
    simp [SysState.init, SysState.startMachine, SysState.settle, SysState.performAll,
      SysState.blank, Worker.system, Worker.machine]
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

theorem step_claim_emits {s : Worker.State} {msg : Worker.In Q A W R}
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

def HighClaim (cfg : Worker.Config R) (horizon k : Int64) (c : Db.Call (Q ⊕ Req)) : Prop :=
  ∃ now_ms, c.request = .inr (.claim k now_ms) ∧ horizon < now_ms + Int64.ofNat cfg.jobs.lease_ms

def IsHighClaimId (r : Run cfg env) (horizon k : Int64) (id : Nat) : Prop :=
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

theorem highClaim_salt_post_n0 {r : Run cfg env}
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
    · rw [r.init]; simp [SysState.init, SysState.startMachine, SysState.settle, SysState.performAll,
        SysState.blank, Worker.system, Worker.machine]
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

theorem up_stays_steady {r : Run cfg env} {n₀ m₁ m₂ : Nat} (hsteady : Steady r n₀)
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

theorem claims_stay_until_reply {r : Run cfg env} {n₀ : Nat} {horizon : Int64}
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

def KReady (q : Queue W) (jobs : Jobs.Config) (horizon k : Int64) (db : Db) : Prop :=
  givenUpIn q jobs k db = true ∨
    ∃ j ∈ q.jobs db, j.id = k ∧ j.status = .pending ∧ j.due_ms ≤ horizon

def KWorld (r : Run cfg env) (q : Queue W) (horizon k : Int64)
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

theorem kready_when_no_highClaim {horizon k : Int64} (hready : StartReady q horizon start)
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

end Lanes.Db.Jobs.Contract
