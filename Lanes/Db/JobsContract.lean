/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.JobsContract.Queue
public import Lanes.Db.JobsContract.World
public import Lanes.Db.JobsContract.Freshness
public import Lanes.Db.JobsContract.Steady
public import Lanes.Db.JobsContract.Listing

/-! # The contract of jobs: a job committed is attempted at least once -/

@[expose] public section

namespace Lanes.Db.Jobs.Contract

open Lanes.Model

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
    (hp : p x = false) : ∀ l : List α, (@List.erase α instBEqOfDecidableEq l x).countP p = l.countP p
  | [] => rfl
  | y :: ys => by
    simp only [List.erase_cons]
    by_cases hyx : y = x
    · subst hyx; simp [hp]
    · simp only [beq_iff_eq, hyx, ↓reduceIte, List.countP_cons]
      rw [countP_erase_eq_of_false p hp ys]

private theorem countP_erase_le {α : Type} [DecidableEq α] (p : α → Bool) (x : α) :
    ∀ l : List α, (@List.erase α instBEqOfDecidableEq l x).countP p ≤ l.countP p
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
    (@List.erase α instBEqOfDecidableEq l₁ x).countP p + (l₂ ++ [x]).countP p = l₁.countP p + l₂.countP p := by
  rw [List.countP_append]
  cases hp : p x with
  | false =>
    rw [countP_erase_eq_of_false p hp l₁]
    simp [hp]
  | true =>
    have h1 := countP_erase_mem (inst := instBEqOfDecidableEq) p l₁ hx
    simp only [hp, ↓reduceIte] at h1
    have hpos : 0 < l₁.countP p := List.countP_pos_iff.mpr ⟨x, hx, hp⟩
    simp [hp]; omega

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

variable {Q A W R : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R]
variable {D S E : Type} {cfg : Worker.Config R} {q : Queue W} {app : Handler Q A}
variable {clients : Outside (Worker.AppIn Q A W R) (Worker.AppOut Q W) D}
variable {dbcfg : Db.Config} {start : Db}
variable {svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E} {event : Q → Option E}
variable {ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx app.ids)}
variable {fcfg : Process.FaultConfig}

private theorem app_deliver_outbox {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {m : Nat} {msg : Q ⊕ Db.Reply A} (hev : r.label m = some (.deliver (.inr msg))) :
    ∃ outs : List (Db.Call Q), (r.state (m + 1)).1.outbox = (r.state m).1.outbox ++ outs.map .inr := by
  have hst := (r.step_some hev).1
  simp only [Process.stepWorld] at hst
  split at hst
  · cases hst
  · obtain ⟨rest, -, hstep⟩ := Option.map_eq_some_iff.mp hst
    rw [← hstep]
    exact ⟨((Worker.appProcess Q A).step (r.state m).1.state.2 msg).2, rfl⟩

private theorem claim_emitted_after_absent {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {n₀ salt₀ n m₁ m₂ m_c : Nat} {horizon : Int64}
    (hsteady : Steady r n₀)
    (qr : QuietRegime r n₀ salt₀ n horizon)
    (_hm₁ : qr.m_quiet ≤ m₁) (hm₁₂ : m₁ ≤ m₂)
    {cl : Nat × Int64} {msg_c : Worker.In W R} {c_c : Db.Call Req}
    (hmc_r : qr.m_ready ≤ m_c) (hev_c : r.label m_c = some (.deliver (.inl msg_c)))
    (hc_c : Worker.Out.store c_c ∈ (Worker.step cfg (ws r m_c) msg_c).2)
    (hcid_c : c_c.id = cl.1)
    (hnot : cl ∉ (ws r m₁).claims)
    (hin : cl ∈ (ws r m₂).claims) :
    m₁ ≤ m_c := by
  have hqr_n0 := qr.hm_n0
  have hqr_rq := qr.hm_rq
  refine Classical.byContradiction fun hlt => ?_
  have hmc_lt : m_c + 1 ≤ m₁ := by omega
  have hstate_c := (worker_deliver_state hev_c).2.1
  obtain ⟨-, hnum, -⟩ := (Worker.step_calls_numbered cfg (ws r m_c) msg_c).1
  obtain ⟨k, -, hk_lt, hcn⟩ := hnum c_c hc_c
  rw [← hstate_c, qr.hsalt (m_c + 1) (by omega)] at hcn
  simp only [Option.getD_some] at hcn
  have hk_lt1 : k < (ws r (m_c + 1)).nextCall := by rw [hstate_c]; exact hk_lt
  have hno_add : ∀ j, m₁ ≤ j → cl ∉ (ws r j).claims := by
    intro j hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    induction d with
    | zero => exact hnot
    | succ d ih =>
      have ih' := ih (by omega)
      rw [show m₁ + (d + 1) = (m₁ + d) + 1 by omega]
      let i := m₁ + d
      rcases steady_state_eq_or_deliver hsteady qr i (by omega) with hsame | ⟨msg, hev_i⟩
      · rw [hsame]; exact ih'
      · obtain ⟨-, hstate_i, -, -⟩ := worker_deliver_state hev_i
        rw [hstate_i]
        have hk_lt_i : k < (ws r i).nextCall :=
          Nat.lt_of_lt_of_le hk_lt1 (nextCall_mono (by omega))
        have hlt64_i : (ws r i).nextCall < 2 ^ 64 := hsteady.2 i
        have hsalt_i : (ws r i).salt = some salt₀ := qr.hsalt i (by omega)
        have hfl_cl (s0 : Worker.State) : (Worker.flush (W := W) cfg s0).1.claims = s0.claims := by
          unfold Worker.flush; split <;> rfl
        have hfr_cl (s0 : Worker.State) : (Worker.flushReady (W := W) cfg s0).1.claims = s0.claims := by
          unfold Worker.flushReady; split
          · exact hfl_cl _
          · rfl
        have hcn_no (s0 : Worker.State) (hs0_salt : s0.salt = some salt₀)
            (hs0_nc : k < s0.nextCall) (hs0_64 : s0.nextCall < 2 ^ 64)
            (h0 : cl ∉ s0.claims) :
            cl ∉ (Worker.claimNext (W := W) cfg s0).1.claims := by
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
        cases msg with
        | ran _ _ _ =>
          simp only [Worker.step, Worker.ran]; split <;> (rw [hfr_cl]; exact ih')
        | tick t salt =>
          simp only [Worker.step, Worker.tick]
          have hli_cl (s0 : Worker.State) : (Worker.list (W := W) cfg s0).1.claims = s0.claims := by
            unfold Worker.list; split <;> rfl
          rw [hli_cl, hfl_cl]
          split <;> exact fun hm => ih' (List.mem_filter.mp hm).1
        | store rep =>
          simp only [Worker.step, Worker.stored]
          have hfn_cl (s0 : Worker.State) : (Worker.finished cfg s0 rep).1.claims = s0.claims := by
            unfold Worker.finished; split
            · split
              · rfl
              · exact hfr_cl _
            · exact hfr_cl _
          rw [hfn_cl]
          have hcl_res : cl ∉ (Worker.claimed cfg (ws r i) rep).1.claims ∧
              (Worker.claimed cfg (ws r i) rep).1.salt = some salt₀ ∧
              (ws r i).nextCall ≤ (Worker.claimed cfg (ws r i) rep).1.nextCall := by
            unfold Worker.claimed; split
            · next cl0 _ =>
              have hst_f (s0 : Worker.State) (t0 : Int64) :
                  (Worker.started cfg s0 t0 rep.result).1.claims = s0.claims ∧
                  (Worker.started cfg s0 t0 rep.result).1.salt = s0.salt ∧
                  (Worker.started cfg s0 t0 rep.result).1.nextCall = s0.nextCall := by
                unfold Worker.started; split <;> exact ⟨rfl, rfl, rfl⟩
              have hcn_sn (s0 : Worker.State) :
                  (Worker.claimNext (W := W) cfg s0).1.salt = s0.salt ∧
                  s0.nextCall ≤ (Worker.claimNext (W := W) cfg s0).1.nextCall := by
                unfold Worker.claimNext; split
                · split
                  · exact ⟨rfl, Nat.le_refl _⟩
                  · simp [Worker.call]
                · exact ⟨rfl, Nat.le_refl _⟩
              let s' := (Worker.started cfg { ws r i with claims := (ws r i).claims.erase cl0 } cl0.2 rep.result).1
              have hf := hst_f { ws r i with claims := (ws r i).claims.erase cl0 } cl0.2
              have hnot' : cl ∉ s'.claims := by rw [hf.1]; exact fun hm => ih' (List.mem_of_mem_erase hm)
              refine ⟨hcn_no s' (hf.2.1.trans hsalt_i) (by rw [hf.2.2]; exact hk_lt_i)
                (by rw [hf.2.2]; exact hlt64_i) hnot',
                (hcn_sn s').1.trans (hf.2.1.trans hsalt_i), ?_⟩
              exact Nat.le_trans (Nat.le_of_eq hf.2.2.symm) (hcn_sn s').2
            · exact ⟨ih', hsalt_i, Nat.le_refl _⟩
          have hen_nc_le : (Worker.claimed cfg (ws r i) rep).1.nextCall < 2 ^ 64 := by
            have h64_1 := hsteady.2 (i + 1)
            rw [hstate_i] at h64_1
            have hstep_le : (Worker.claimed cfg (ws r i) rep).1.nextCall ≤
                (Worker.step cfg (ws r i) (.store rep)).1.nextCall := by
              simp only [Worker.step, Worker.stored]
              have hfl_nc (s0 : Worker.State) : s0.nextCall ≤ (Worker.flush (W := W) cfg s0).1.nextCall := by
                unfold Worker.flush; split
                · exact Nat.le_refl _
                · simp [Worker.call]
              have hfr_nc (s0 : Worker.State) : s0.nextCall ≤ (Worker.flushReady (W := W) cfg s0).1.nextCall := by
                unfold Worker.flushReady; split
                · exact hfl_nc _
                · exact Nat.le_refl _
              have hfn_nc (s0 : Worker.State) : s0.nextCall ≤ (Worker.finished cfg s0 rep).1.nextCall := by
                unfold Worker.finished; split
                · split
                  · exact Nat.le_refl _
                  · exact hfr_nc { s0 with finish := none, sent := [] }
                · exact hfr_nc s0
              have hcn_nc (s0 : Worker.State) : s0.nextCall ≤ (Worker.claimNext (W := W) cfg s0).1.nextCall := by
                unfold Worker.claimNext; split
                · split
                  · exact Nat.le_refl _
                  · simp [Worker.call]
                · exact Nat.le_refl _
              have hen_nc (s0 : Worker.State) : s0.nextCall ≤ (Worker.enlisted cfg s0 rep).1.nextCall := by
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

private def isEarlyOut (horizon : Int64) : Worker.AppOut Q W → Bool
  | .inl (.store c) => !IsHorizonCall (Q := Q) horizon (dbCall c)
  | .inl (.run _ _ _ _) => false
  | .inr _ => false

private theorem step_emits_horizon {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {n₀ salt₀ n j : Nat} {horizon : Int64}
    (qr : QuietRegime r n₀ salt₀ n horizon)
    (hj : qr.m_ready ≤ j) {msg : Worker.In W R} {c : Db.Call Req}
    (hev : r.label j = some (.deliver (.inl msg)))
    (hc : Worker.Out.store c ∈ (Worker.step cfg (ws r j) msg).2) :
    IsHorizonCall (Q := Q) horizon (dbCall c) = true := by
  have hnow := qr.hnow j hj
  have hmem_e := (worker_deliver_state hev).1
  have hfl_hor (s0 : Worker.State) (hn : s0.now_ms = horizon)
      (h : Worker.Out.store c ∈ (Worker.flush (W := W) cfg s0).2) :
      IsHorizonCall (Q := Q) horizon (dbCall c) = true := by
    unfold Worker.flush at h; split at h
    · cases h
    · simp only [Worker.call, List.mem_singleton, Worker.Out.store.injEq] at h
      subst h; simp [IsHorizonCall, hn]
  have hfr_hor {s0 : Worker.State} (h : Worker.Out.store c ∈ (Worker.flushReady (W := W) cfg s0).2)
      (hn : s0.now_ms = horizon) :
      IsHorizonCall (Q := Q) horizon (dbCall c) = true := by
    unfold Worker.flushReady at h; split at h
    · exact hfl_hor s0 hn h
    · cases h
  have hcn_hor (s0 : Worker.State) (hn : s0.now_ms = horizon)
      (h : Worker.Out.store c ∈ (Worker.claimNext (W := W) cfg s0).2) :
      IsHorizonCall (Q := Q) horizon (dbCall c) = true := by
    unfold Worker.claimNext at h; split at h
    · split at h
      · cases h
      · simp only [Worker.call, List.mem_singleton, Worker.Out.store.injEq] at h
        subst h; simp [IsHorizonCall, hn]
    · cases h
  have hli_hor (s0 : Worker.State)
      (h : Worker.Out.store c ∈ (Worker.list (W := W) cfg s0).2) :
      IsHorizonCall (Q := Q) horizon (dbCall c) = true := by
    unfold Worker.list at h; split at h
    · cases h
    · simp only [Worker.call, List.mem_singleton, Worker.Out.store.injEq] at h
      subst h; rfl
  cases msg with
  | tick t salt =>
    obtain ⟨ht, hs⟩ := qr.hticks_net j hj t salt hmem_e
    subst t; subst salt
    simp only [Worker.step, Worker.tick, List.mem_append] at hc
    rcases hc with hc | hc
    · refine hfl_hor _ ?_ hc; split <;> rfl
    · exact hli_hor _ hc
  | ran id lease reply =>
    simp only [Worker.step, Worker.ran] at hc
    split at hc
    · exact hfr_hor hc hnow
    · exact hfr_hor hc hnow
  | store rep =>
    simp only [Worker.step, Worker.stored, List.mem_append] at hc
    have hcl_now : (Worker.claimed cfg (ws r j) rep).1.now_ms = horizon := by
      have hcn_n (s0 : Worker.State) : (Worker.claimNext (W := W) cfg s0).1.now_ms = s0.now_ms := by
        unfold Worker.claimNext; split
        · split
          · rfl
          · simp [Worker.call]
        · rfl
      unfold Worker.claimed; split
      · rw [hcn_n]; unfold Worker.started; split <;> exact hnow
      · exact hnow
    have hen_now : (Worker.enlisted cfg (Worker.claimed cfg (ws r j) rep).1 rep).1.now_ms = horizon := by
      have hcn_n (s0 : Worker.State) : (Worker.claimNext (W := W) cfg s0).1.now_ms = s0.now_ms := by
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
        · exact hfr_hor hc hen_now
      · exact hfr_hor hc hen_now

private theorem clean_early_outbox {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    (hfair : Fair r)
    {n₀ salt₀ n : Nat} {horizon : Int64} (hsteady : Steady r n₀)
    (qr : QuietRegime r n₀ salt₀ n horizon) :
    ∃ m_hor, qr.m_quiet ≤ m_hor ∧
      ∀ m c, m_hor ≤ m → r.label m = some (.output (.inl (.store c))) →
        IsHorizonCall (Q := Q) horizon (dbCall c) = true := by
  have hqr_n0 := qr.hm_n0
  have hqr_rq := qr.hm_rq
  have hcount_step : ∀ j, qr.m_ready ≤ j →
      (r.state (j + 1)).1.outbox.countP (isEarlyOut horizon) ≤
        (r.state j).1.outbox.countP (isEarlyOut horizon) := by
    intro j hj
    cases hev : r.label j with
    | none => rw [r.step_none hev]; exact Nat.le_refl _
    | some ev =>
      cases ev with
      | crash => exact absurd hev (hsteady.1 j (by omega))
      | restart =>
        have hdown := restart_down hev
        rw [qr.hup j hj] at hdown; cases hdown
      | input _ => rw [(worker_input_state hev).2.2]; exact Nat.le_refl _
      | output o =>
        have hout := (worker_output_state hev).2.2
        rw [hout, List.countP_cons]; split <;> omega
      | deliver x =>
        cases x with
        | inl msg =>
          obtain ⟨-, -, -, hout⟩ := worker_deliver_state hev
          rw [hout, List.countP_append]
          have hzero : ((Worker.step cfg (ws r j) msg).2.map Sum.inl).countP (isEarlyOut (Q := Q) horizon) = 0 := by
            refine List.countP_eq_zero.mpr fun o ho => ?_
            obtain ⟨wo, hwo, rfl⟩ := List.mem_map.mp ho
            cases wo with
            | run _ _ _ _ => simp [isEarlyOut]
            | store c =>
              have hhor := step_emits_horizon qr hj hev hwo
              simp [isEarlyOut, hhor]
          omega
        | inr msg =>
          obtain ⟨outs, hout⟩ := app_deliver_outbox hev
          rw [hout, List.countP_append]
          have hzero : (outs.map Sum.inr).countP (isEarlyOut (W := W) horizon) = 0 := by
            refine List.countP_eq_zero.mpr fun o ho => ?_
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp ho
            simp [isEarlyOut]
          omega
  have hcount_mono : ∀ j₁ j₂, qr.m_ready ≤ j₁ → j₁ ≤ j₂ →
      (r.state j₂).1.outbox.countP (isEarlyOut horizon) ≤
        (r.state j₁).1.outbox.countP (isEarlyOut horizon) := by
    intro j₁ j₂ hj1 hj2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj2
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih =>
      rw [show j₁ + (d + 1) = (j₁ + d) + 1 by omega]
      exact Nat.le_trans (hcount_step (j₁ + d) (by omega)) (ih (by omega))
  have hdrain : ∀ k m, qr.m_quiet ≤ m → (r.state m).1.outbox.countP (isEarlyOut horizon) ≤ k →
      ∃ m_hor, m ≤ m_hor ∧ (r.state m_hor).1.outbox.countP (isEarlyOut horizon) = 0 := by
    intro k
    induction k with
    | zero => intro m _ hle; exact ⟨m, Nat.le_refl _, by omega⟩
    | succ k ih =>
      intro m hm hle
      by_cases h0 : (r.state m).1.outbox.countP (isEarlyOut horizon) = 0
      · exact ⟨m, Nat.le_refl _, h0⟩
      · have hpos : 0 < (r.state m).1.outbox.countP (isEarlyOut horizon) := Nat.pos_of_ne_zero h0
        obtain ⟨o, ho_mem, ho_p⟩ := List.countP_pos_iff.mp hpos
        obtain ⟨m_out, hm_out, hev_out⟩ := output_taken_steady hfair hsteady (by omega) ho_mem
        have hout := (worker_output_state hev_out).2.2
        have hdrop : (r.state (m_out + 1)).1.outbox.countP (isEarlyOut horizon) + 1 =
            (r.state m_out).1.outbox.countP (isEarlyOut horizon) := by
          rw [hout, List.countP_cons, ho_p]; simp
        have hle_out := hcount_mono m m_out (by omega) hm_out
        obtain ⟨m_hor, hm_hor, h0'⟩ := ih (m_out + 1) (by omega) (by omega)
        exact ⟨m_hor, by omega, h0'⟩
  obtain ⟨m_hor, hm_hor, hzero⟩ :=
    hdrain ((r.state qr.m_quiet).1.outbox.countP (isEarlyOut horizon)) qr.m_quiet (Nat.le_refl _) (Nat.le_refl _)
  refine ⟨m_hor, hm_hor, fun m c hm hev => ?_⟩
  have h0m : (r.state m).1.outbox.countP (isEarlyOut horizon) = 0 := by
    have := hcount_mono m_hor m (by omega) hm; omega
  have hmem : Sum.inl (Worker.Out.store c) ∈ (r.state m).1.outbox := by
    rw [(worker_output_state hev).2.2]; exact List.mem_cons_self
  have hnot := (List.countP_eq_zero.mp h0m) (.inl (.store c)) hmem
  cases h : IsHorizonCall (Q := Q) horizon (dbCall c)
  · simp [isEarlyOut, h] at hnot
  · rfl

private def earlyStore (horizon : Int64) (w : Db.World (Q ⊕ Req) (A ⊕ Ans W)) : Nat :=
  w.pending.countP (fun c => !IsHorizonCall horizon c) +
  w.lost.countP (fun c => !IsHorizonCall horizon c)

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
    (hadds : AddsReady q horizon app) {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {m_hor m_base E : Nat} (hm_hb : m_hor ≤ m_base)
    (hhor_out : ∀ m c, m_hor ≤ m → r.label m = some (.output (.inl (.store c))) →
      IsHorizonCall (Q := Q) horizon (dbCall c) = true)
    (P : Nat → Db.World (Q ⊕ Req) (A ⊕ Ans W) → Prop)
    (hbase : ∀ w ∈ (storeAt r m_base).worlds, givenUpIn q cfg.jobs k w.db = false →
      earlyStore horizon w ≤ E ∧ (earlyStore horizon w = E → P m_base w))
    (heff_pend : ∀ m w c ctx a db', m_base ≤ m →
      (∃ w₀ ∈ (storeAt r m).worlds, w ∈ w₀.expand (Worker.handler cfg q app) ctxs w₀.fuel) →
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
      ((∃ wrep, r.label m = some (.input (.inl (.store wrep))) ∧ rep = dbReply wrep) ∨
       (∃ arep, r.label m = some (.input (.inr (.inr arep))) ∧ rep = { id := 2 * arep.id + 1, result := arep.result.map .inl })) →
      givenUpIn q cfg.jobs k w.db = false → earlyStore horizon w = E → P m w →
      w' ∈ w.answer rep → earlyStore horizon w' = E → P (m + 1) w')
    (hsend : ∀ m w c, m_base ≤ m →
      ((∃ wc, r.label m = some (.output (.inl (.store wc))) ∧ c = dbCall wc) ∨
       (∃ ac, r.label m = some (.output (.inr ac)) ∧ c = { id := 2 * ac.id + 1, request := .inl ac.request })) →
      IsHorizonCall horizon c = true →
      givenUpIn q cfg.jobs k w.db = false → earlyStore horizon w = E → P m w →
      P (m + 1) (w.send dbcfg c))
    (hstep_same : ∀ m w, m_base ≤ m →
      (∀ rep, r.label m ≠ some (.input (.inl (.store rep)))) →
      (∀ rep, r.label m ≠ some (.input (.inr (.inr rep)))) →
      (∀ c, r.label m ≠ some (.output (.inl (.store c)))) →
      (∀ c, r.label m ≠ some (.output (.inr c))) →
      givenUpIn q cfg.jobs k w.db = false → earlyStore horizon w = E → P m w →
      P (m + 1) w) :
    ∀ m, m_base ≤ m → ∀ w ∈ (storeAt r m).worlds, ∀ w' ∈ w.expand (Worker.handler cfg q app) ctxs w.fuel,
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
        ∃ w₀ ∈ (storeAt r m).worlds, u ∈ w₀.expand (Worker.handler cfg q app) ctxs w₀.fuel) →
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
            ∃ w₀ ∈ (storeAt r m).worlds, u ∈ w₀.expand (Worker.handler cfg q app) ctxs w₀.fuel :=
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
              have h1 := countP_erase_mem (inst := instBEqOfDecidableEq) (fun c => !IsHorizonCall horizon c) w.pending hc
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
              have h1 := countP_erase_mem (inst := instBEqOfDecidableEq) (fun c => !IsHorizonCall horizon c) w.lost hc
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
  have hans_step : ∀ j (hj : m_base ≤ j)
      (ih' : ∀ w ∈ (storeAt r j).worlds, givenUpIn q cfg.jobs k w.db = false →
        earlyStore horizon w ≤ E ∧ (earlyStore horizon w = E → P j w))
      (rep : Db.Reply (A ⊕ Ans W))
      (hrep_ev : (∃ wrep, r.label j = some (.input (.inl (.store wrep))) ∧ rep = dbReply wrep) ∨
                 (∃ arep, r.label j = some (.input (.inr (.inr arep))) ∧ rep = { id := 2 * arep.id + 1, result := arep.result.map .inl }))
      (hallow : (storeAt r j).allow (Worker.handler cfg q app) ctxs rep = some (storeAt r (j + 1)))
      (w' : Db.World (Q ⊕ Req) (A ⊕ Ans W)) (hw' : w' ∈ (storeAt r (j + 1)).worlds)
      (hgu' : givenUpIn q cfg.jobs k w'.db = false),
      earlyStore horizon w' ≤ E ∧ (earlyStore horizon w' = E → P (j + 1) w') := by
    intro j hj ih' rep hrep_ev hallow w' hw' hgu'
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
    obtain ⟨hle₁, hp₁⟩ := hexpand_step j hj w.fuel w (fun u hu => ⟨w, hw, hu⟩)
      (db_invs hready hadds r j w hw) (ih' w hw) w₁ hw₁ hgu₁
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
      hans j w₁ rep w' hj hrep_ev hgu₁ (by omega) (hp₁ (by omega)) hw'_ans heq⟩
  have hsend_step : ∀ j (hj : m_base ≤ j)
      (ih' : ∀ w ∈ (storeAt r j).worlds, givenUpIn q cfg.jobs k w.db = false →
        earlyStore horizon w ≤ E ∧ (earlyStore horizon w = E → P j w))
      (c : Db.Call (Q ⊕ Req))
      (hc_ev : (∃ wc, r.label j = some (.output (.inl (.store wc))) ∧ c = dbCall wc) ∨
               (∃ ac, r.label j = some (.output (.inr ac)) ∧ c = { id := 2 * ac.id + 1, request := .inl ac.request }))
      (hhor : IsHorizonCall horizon c = true)
      (hobs : storeAt r (j + 1) = (storeAt r j).observe dbcfg c)
      (w' : Db.World (Q ⊕ Req) (A ⊕ Ans W)) (hw' : w' ∈ (storeAt r (j + 1)).worlds)
      (hgu' : givenUpIn q cfg.jobs k w'.db = false),
      earlyStore horizon w' ≤ E ∧ (earlyStore horizon w' = E → P (j + 1) w') := by
    intro j hj ih' c hc_ev hhor hobs w' hw' hgu'
    rw [hobs] at hw'
    simp only [Db.State.observe, List.mem_map] at hw'
    obtain ⟨w, hw, rfl⟩ := hw'
    have hdb_eq : (w.send dbcfg c).db = w.db := by unfold Db.World.send; split <;> rfl
    have hes_eq : earlyStore horizon (w.send dbcfg c) = earlyStore horizon w := by
      unfold Db.World.send; split
      · simp [earlyStore, List.countP_append, hhor]
      · rfl
    have hgu_w : givenUpIn q cfg.jobs k w.db = false := hdb_eq ▸ hgu'
    obtain ⟨hle, hp⟩ := ih' w hw hgu_w
    rw [hes_eq]
    exact ⟨hle, fun heq => hsend j w c hj hc_ev hhor hgu_w heq (hp heq)⟩
  have hworlds : ∀ m, m_base ≤ m → ∀ w ∈ (storeAt r m).worlds,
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
      have hws := world_step_store (r := r) (m := j)
      cases hev : r.label j with
      | none =>
        rw [hev] at hws
        rw [hws.1] at hw'
        obtain ⟨hle, hp⟩ := ih' w' hw' hgu'
        exact ⟨hle, fun heq => hstep_same j w' (by omega) (by simp [hev]) (by simp [hev])
          (by simp [hev]) (by simp [hev]) hgu' heq (hp heq)⟩
      | some ev =>
        rw [hev] at hws
        cases ev with
        | input x =>
          cases x with
          | inl wx =>
            cases wx with
            | store wrep =>
              exact hans_step j (by omega) ih' (dbReply wrep) (.inl ⟨wrep, hev, rfl⟩) hws.1 w' hw' hgu'
            | ran _ _ _ | tick _ _ =>
              rw [hws.1] at hw'
              obtain ⟨hle, hp⟩ := ih' w' hw' hgu'
              exact ⟨hle, fun heq => hstep_same j w' (by omega) (by simp [hev]) (by simp [hev])
                (by simp [hev]) (by simp [hev]) hgu' heq (hp heq)⟩
          | inr ax =>
            cases ax with
            | inr arep =>
              exact hans_step j (by omega) ih' { id := 2 * arep.id + 1, result := arep.result.map .inl }
                (.inr ⟨arep, hev, rfl⟩) hws.1 w' hw' hgu'
            | inl _ =>
              rw [hws.1] at hw'
              obtain ⟨hle, hp⟩ := ih' w' hw' hgu'
              exact ⟨hle, fun heq => hstep_same j w' (by omega) (by simp [hev]) (by simp [hev])
                (by simp [hev]) (by simp [hev]) hgu' heq (hp heq)⟩
        | output o =>
          cases o with
          | inl wo =>
            cases wo with
            | store wc =>
              exact hsend_step j (by omega) ih' (dbCall wc) (.inl ⟨wc, hev, rfl⟩)
                (hhor_out j wc (by omega) hev) hws.1 w' hw' hgu'
            | run _ _ _ _ =>
              rw [hws.1] at hw'
              obtain ⟨hle, hp⟩ := ih' w' hw' hgu'
              exact ⟨hle, fun heq => hstep_same j w' (by omega) (by simp [hev]) (by simp [hev])
                (by simp [hev]) (by simp [hev]) hgu' heq (hp heq)⟩
          | inr ac =>
            exact hsend_step j (by omega) ih' { id := 2 * ac.id + 1, request := .inl ac.request }
              (.inr ⟨ac, hev, rfl⟩) rfl hws.1 w' hw' hgu'
        | deliver _ | crash | restart =>
          rw [hws.1] at hw'
          obtain ⟨hle, hp⟩ := ih' w' hw' hgu'
          exact ⟨hle, fun heq => hstep_same j w' (by omega) (by simp [hev]) (by simp [hev])
            (by simp [hev]) (by simp [hev]) hgu' heq (hp heq)⟩
  intro m hm w hw w' hw' hgu'
  exact hexpand_step m hm w.fuel w (fun u hu => ⟨w, hw, hu⟩) (db_invs hready hadds r m w hw)
    (hworlds m hm w hw) w' hw' hgu'

private def activeWorlds (q : Queue W) (jobs : Jobs.Config) (k : Int64)
    (ws : List (Db.World (Q ⊕ Req) (A ⊕ Ans W))) : List (Db.World (Q ⊕ Req) (A ⊕ Ans W)) :=
  ws.filter fun w => !givenUpIn q jobs k w.db

private def topWorlds (q : Queue W) (jobs : Jobs.Config) (horizon k : Int64) (E : Nat)
    (ws : List (Db.World (Q ⊕ Req) (A ⊕ Ans W))) : List (Db.World (Q ⊕ Req) (A ⊕ Ans W)) :=
  (activeWorlds q jobs k ws).filter fun w => decide (earlyStore horizon w = E)

/-- Two distinct post-`m_base` claim calls at the top `earlyStore` level `E` (assuming `topWorlds E M ≠ []`
for all `M ≥ m_base`) that commit returning `some j₁` and `some j₂` must claim distinct job ids. -/
private theorem post_base_claims_distinct_ids {horizon k : Int64} (hready : StartReady q horizon start)
    (hadds : AddsReady q horizon app) {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    {n₀ salt₀ m_hor m_base E : Nat} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hsalt_pos : 0 < salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.label m = some (.input (.inl (.tick t salt))) → salt ≠ salt₀)
    (hm_n0 : n₀ ≤ m_base) (hm_hb : m_hor ≤ m_base)
    (hhor_out : ∀ m c, m_hor ≤ m → r.label m = some (.output (.inl (.store c))) →
      IsHorizonCall (Q := Q) horizon (dbCall c) = true)
    (hle_E : ∀ w ∈ (storeAt r m_base).worlds, givenUpIn q cfg.jobs k w.db = false → earlyStore horizon w ≤ E)
    (htop_ne : ∀ M, m_base ≤ M → topWorlds q cfg.jobs horizon k E (storeAt r M).worlds ≠ [])
    {m_c1 m_ans1 m_c2 m_ans2 : Nat} {msg₁ msg₂ : Worker.In W R}
    {c₁ c₂ : Db.Call Req} {j₁ j₂ : Job W}
    (hm_c1 : m_base ≤ m_c1) (hev_c1 : r.label m_c1 = some (.deliver (.inl msg₁)))
    (hsalt1 : (ws r (m_c1 + 1)).salt = some salt₀)
    (hc1 : Worker.Out.store c₁ ∈ (Worker.step cfg (ws r m_c1) msg₁).2)
    (hm_ans1 : m_c1 < m_ans1)
    (hev_ans1 : r.label m_ans1 = some (.input (.inl (.store ⟨c₁.id, .committed (.claimed (some j₁))⟩))))
    (hm_c2 : m_base ≤ m_c2) (hev_c2 : r.label m_c2 = some (.deliver (.inl msg₂)))
    (hsalt2 : (ws r (m_c2 + 1)).salt = some salt₀)
    (hc2 : Worker.Out.store c₂ ∈ (Worker.step cfg (ws r m_c2) msg₂).2)
    (hm_ans2 : m_c2 < m_ans2)
    (hev_ans2 : r.label m_ans2 = some (.input (.inl (.store ⟨c₂.id, .committed (.claimed (some j₂))⟩))))
    (hne_cid : c₁.id ≠ c₂.id) :
    j₁.id ≠ j₂.id := by
  intro heq_jid
  have hgone_base : ∀ (m_c : Nat) (msg : Worker.In W R) (c : Db.Call Req),
      m_base ≤ m_c → r.label m_c = some (.deliver (.inl msg)) →
      (ws r (m_c + 1)).salt = some salt₀ →
      Worker.Out.store c ∈ (Worker.step cfg (ws r m_c) msg).2 →
      ∀ w ∈ (storeAt r m_base).worlds, Gone (2 * c.id) w := by
    intro m_c msg c hmc hevc hsc hcc w hw
    have hst := (worker_deliver_state hevc).2.1
    obtain ⟨-, hnum, -⟩ := (Worker.step_calls_numbered cfg (ws r m_c) msg).1
    obtain ⟨k0, hklo, hkhi, hcid⟩ := hnum c hcc
    rw [← hst, hsc] at hcid; simp only [Option.getD_some] at hcid
    rw [← hst] at hkhi
    have hklt : k0 < 2 ^ 64 := Nat.lt_trans hkhi (hsteady.2 (m_c + 1))
    have hmono := nextCall_mono (r := r) hmc
    rw [hcid]
    exact (post_n0_fresh_inv hsteady hsalt_pos hsalt_pre m_base hm_n0).2.1 w hw k0
      (Nat.le_trans hmono hklo) hklt
  have hmain : ∀ (cid₁ cid₂ ma₁ ma₂ : Nat) (ja₁ ja₂ : Job W),
      cid₁ ≠ cid₂ → m_base < ma₁ → ma₁ < ma₂ →
      ja₁.id = ja₂.id →
      (∀ w ∈ (storeAt r m_base).worlds, Gone (2 * cid₁) w) →
      (∀ w ∈ (storeAt r m_base).worlds, Gone (2 * cid₂) w) →
      r.label ma₁ = some (.input (.inl (.store ⟨cid₁, .committed (.claimed (some ja₁))⟩))) →
      r.label ma₂ = some (.input (.inl (.store ⟨cid₂, .committed (.claimed (some ja₂))⟩))) →
      False := by
    intro cid₁ cid₂ ma₁ ma₂ ja₁ ja₂ hne hma1_gt hma12 heq_id hgone1 hgone2 hev1 hev2
    let jid := ja₁.id
    let doneCl (dcid : Nat) (w : Db.World (Q ⊕ Req) (A ⊕ Ans W)) : Prop :=
      ∃ j : Job W, (dcid, .inr (.claimed (some j))) ∈ w.done ∧ j.id = jid
    let P (m : Nat) (w : Db.World (Q ⊕ Req) (A ⊕ Ans W)) : Prop :=
      ((doneCl (2 * cid₁) w ∨ ma₁ < m) → jobWeight q horizon w.db jid = 0) ∧
      ((doneCl (2 * cid₂) w ∨ ma₂ < m) → jobWeight q horizon w.db jid = 0) ∧
      ¬(doneCl (2 * cid₁) w ∧ doneCl (2 * cid₂) w) ∧
      (ma₁ < m → ¬doneCl (2 * cid₂) w) ∧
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
    have hinv := horizon_world_inv hready hadds hm_hb hhor_out P
      (fun w hw hgu => ⟨hle_E w hw hgu, fun _ => by
        have hg1 := hgone1 w hw
        have hg2 := hgone2 w hw
        have hnd1 : ¬doneCl (2 * cid₁) w := fun ⟨j, hj, _⟩ => hg1.2.2.1 _ hj rfl
        have hnd2 : ¬doneCl (2 * cid₂) w := fun ⟨j, hj, _⟩ => hg2.2.2.1 _ hj rfl
        exact ⟨fun h => h.elim (fun h => absurd h hnd1) (fun _ => by omega),
               fun h => h.elim (fun h => absurd h hnd2) (fun _ => by omega),
               fun h => hnd1 h.1, fun _ => by omega, fun _ => by omega⟩⟩)
      (fun m w c ctx a db' hm _ hF hU _ hP hgu _ ⟨hp1, hp2, hp3, hp4, hp5⟩ _ hhor hrun _ => by
        have hjw_le := horizon_effect_weight hfits hadds hhor hF hU hP hrun jid
        have hdone_iff (dcid : Nat) : doneCl dcid { w with db := db', pending := w.pending.erase c, done := w.done ++ [(c.id, a)] } ↔
            doneCl dcid w ∨ (c.id = dcid ∧ ∃ j : Job W, a = .inr (.claimed (some j)) ∧ j.id = jid) := by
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
          · rcases (hdone_iff (2 * cid₁)).mp h with hd | ⟨_, j, rfl, hid⟩
            · have := hp1 (.inl hd); dsimp only; omega
            · rw [← hid]; exact (hclaim_exec hF hU hhor hrun).2
          · have := hp1 (.inr h); dsimp only; omega
        · rcases h with h | h
          · rcases (hdone_iff (2 * cid₂)).mp h with hd | ⟨_, j, rfl, hid⟩
            · have := hp2 (.inl hd); dsimp only; omega
            · rw [← hid]; exact (hclaim_exec hF hU hhor hrun).2
          · have := hp2 (.inr h); dsimp only; omega
        · rcases (hdone_iff (2 * cid₁)).mp h1 with hd1 | ⟨hcid1, j, rfl, hid⟩
          · rcases (hdone_iff (2 * cid₂)).mp h2 with hd2 | ⟨_, j, rfl, hid⟩
            · exact hp3 ⟨hd1, hd2⟩
            · have h1w := (hclaim_exec hF hU hhor hrun).1
              rw [hid] at h1w; have := hp1 (.inl hd1); omega
          · rcases (hdone_iff (2 * cid₂)).mp h2 with hd2 | ⟨hcid2, _⟩
            · have h1w := (hclaim_exec hF hU hhor hrun).1
              rw [hid] at h1w; have := hp2 (.inl hd2); omega
            · omega
        · rcases (hdone_iff (2 * cid₂)).mp h2 with hd2 | ⟨_, j, rfl, hid⟩
          · exact hp4 hlt hd2
          · have h1w := (hclaim_exec hF hU hhor hrun).1
            rw [hid] at h1w; have := hp1 (.inr hlt); omega)
      (fun m w c ctx a db' _ hF hU _ hP _ _ ⟨hp1, hp2, hp3, hp4, hp5⟩ _ hhor hrun _ => by
        have hjw_le := horizon_effect_weight hfits hadds hhor hF hU hP hrun jid
        exact ⟨fun h => by have := hp1 h; dsimp only; omega,
               fun h => by have := hp2 h; dsimp only; omega, hp3, hp4, hp5⟩)
      (fun m w rep w' _ hrep_ev _ _ ⟨hp1, hp2, hp3, hp4, hp5⟩ hw'_ans _ => by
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
        have hd_sub (dcid : Nat) : doneCl dcid w' → doneCl dcid w := fun ⟨j, hj, hid⟩ => ⟨j, hdb_done.2 _ hj, hid⟩
        have h_at_ma1 : m = ma₁ → doneCl (2 * cid₁) w := by
          intro hm_eq; subst hm_eq
          rcases hrep_ev with ⟨wrep, hev_m, rfl⟩ | ⟨arep, hev_m, rfl⟩
          · rw [hev1] at hev_m
            injection hev_m with h1; injection h1 with h2; injection h2 with h3; injection h3 with h4
            subst h4
            simp only [Db.Result.map, Db.World.answer] at hw'_ans
            split at hw'_ans
            · next hcont => exact ⟨ja₁, mem_of_contains_done hcont, rfl⟩
            · cases hw'_ans
          · rw [hev1] at hev_m; cases hev_m
        have h_at_ma2 : m = ma₂ → doneCl (2 * cid₂) w := by
          intro hm_eq; subst hm_eq
          rcases hrep_ev with ⟨wrep, hev_m, rfl⟩ | ⟨arep, hev_m, rfl⟩
          · rw [hev2] at hev_m
            injection hev_m with h1; injection h1 with h2; injection h2 with h3; injection h3 with h4
            subst h4
            simp only [Db.Result.map, Db.World.answer] at hw'_ans
            split at hw'_ans
            · next hcont => exact ⟨ja₂, mem_of_contains_done hcont, heq_id.symm⟩
            · cases hw'_ans
          · rw [hev2] at hev_m; cases hev_m
        dsimp only [P]; rw [hdb_done.1]
        refine ⟨fun h => ?_, fun h => ?_, fun ⟨h1, h2⟩ => hp3 ⟨hd_sub (2 * cid₁) h1, hd_sub (2 * cid₂) h2⟩,
          fun hlt h2 => ?_, fun hlt => ?_⟩
        · rcases h with h | h
          · exact hp1 (.inl (hd_sub (2 * cid₁) h))
          · by_cases hm1 : m = ma₁
            · exact hp1 (.inl (h_at_ma1 hm1))
            · exact hp1 (.inr (by omega))
        · rcases h with h | h
          · exact hp2 (.inl (hd_sub (2 * cid₂) h))
          · by_cases hm2 : m = ma₂
            · exact hp2 (.inl (h_at_ma2 hm2))
            · exact hp2 (.inr (by omega))
        · by_cases hm1 : m = ma₁
          · exact hp3 ⟨h_at_ma1 hm1, hd_sub (2 * cid₂) h2⟩
          · exact hp4 (by omega) (hd_sub (2 * cid₂) h2)
        · by_cases hm2 : m = ma₂
          · exact hp4 (by omega) (h_at_ma2 hm2)
          · exact hp5 (by omega))
      (fun m w c _ hc_ev _ _ _ ⟨hp1, hp2, hp3, hp4, hp5⟩ => by
        have hne1 : m ≠ ma₁ := fun h => by
          subst h; rcases hc_ev with ⟨_, hev_m, _⟩ | ⟨_, hev_m, _⟩ <;> (rw [hev1] at hev_m; cases hev_m)
        have hne2 : m ≠ ma₂ := fun h => by
          subst h; rcases hc_ev with ⟨_, hev_m, _⟩ | ⟨_, hev_m, _⟩ <;> (rw [hev2] at hev_m; cases hev_m)
        have hsame : (w.send dbcfg c).db = w.db ∧ (w.send dbcfg c).done = w.done := by
          unfold Db.World.send; split <;> exact ⟨rfl, rfl⟩
        have hd_eq (dcid : Nat) : doneCl dcid (w.send dbcfg c) ↔ doneCl dcid w := by simp [doneCl, hsame.2]
        dsimp only [P]; rw [hsame.1]
        exact ⟨fun h => hp1 (by rcases h with h | h; exact .inl ((hd_eq (2 * cid₁)).mp h); exact .inr (by omega)),
               fun h => hp2 (by rcases h with h | h; exact .inl ((hd_eq (2 * cid₂)).mp h); exact .inr (by omega)),
               fun ⟨h1, h2⟩ => hp3 ⟨(hd_eq (2 * cid₁)).mp h1, (hd_eq (2 * cid₂)).mp h2⟩,
               fun hlt h2 => hp4 (by omega) ((hd_eq (2 * cid₂)).mp h2),
               fun hlt => hp5 (by omega)⟩)
      (fun m w _ hno_in _ _ _ _ _ ⟨hp1, hp2, hp3, hp4, hp5⟩ => by
        have hne1 : m ≠ ma₁ := fun h => by subst h; exact hno_in _ hev1
        have hne2 : m ≠ ma₂ := fun h => by subst h; exact hno_in _ hev2
        exact ⟨fun h => hp1 (by rcases h with h | h; exact .inl h; exact .inr (by omega)),
               fun h => hp2 (by rcases h with h | h; exact .inl h; exact .inr (by omega)),
               hp3, fun hlt h2 => hp4 (by omega) h2, fun hlt => hp5 (by omega)⟩)
    cases htw : topWorlds q cfg.jobs horizon k E (storeAt r (ma₂ + 1)).worlds with
    | nil => exact absurd htw (htop_ne (ma₂ + 1) (by omega))
    | cons w _ =>
      have hw_mem : w ∈ topWorlds q cfg.jobs horizon k E (storeAt r (ma₂ + 1)).worlds := by
        rw [htw]; exact List.mem_cons_self
      simp only [topWorlds, activeWorlds, List.mem_filter, Bool.not_eq_true', decide_eq_true_eq] at hw_mem
      have hp := (hinv (ma₂ + 1) (by omega) w hw_mem.1.1 w (Db.expand_self w _) hw_mem.1.2).2 hw_mem.2
      exact hp.2.2.2.2 (by omega)
  have hne_ans : m_ans1 ≠ m_ans2 := by
    intro heq; subst heq; rw [hev_ans1] at hev_ans2
    injection hev_ans2 with h1; injection h1 with h2; injection h2 with h3; injection h3 with h4
    injection h4 with h5
    exact hne_cid h5
  rcases Nat.lt_or_gt_of_ne hne_ans with hlt | hgt
  · exact hmain c₁.id c₂.id m_ans1 m_ans2 j₁ j₂ hne_cid (by omega) hlt heq_jid
      (hgone_base m_c1 msg₁ c₁ hm_c1 hev_c1 hsalt1 hc1)
      (hgone_base m_c2 msg₂ c₂ hm_c2 hev_c2 hsalt2 hc2)
      hev_ans1 hev_ans2
  · exact hmain c₂.id c₁.id m_ans2 m_ans1 j₂ j₁ hne_cid.symm (by omega) hgt heq_jid.symm
      (hgone_base m_c2 msg₂ c₂ hm_c2 hev_c2 hsalt2 hc2)
      (hgone_base m_c1 msg₁ c₁ hm_c1 hev_c1 hsalt1 hc1)
      hev_ans2 hev_ans1

private def isRunOut : Worker.AppOut Q W → Bool
  | .inl (.run _ _ _ _) => true
  | _ => false

private def isRanIn : Worker.AppIn Q A W R → Bool
  | .inl (.ran _ _ _) => true
  | _ => false

/-- Under `∀ M ≥ m_base, topWorlds E M ≠ []`, orphan `.ran` deliveries can happen only finitely many
times, so `NoOrphanRanFrom r m₁` holds from some `m₁ ≥ m_base`. -/
private theorem no_orphan_ran_eventually {horizon k : Int64} (hready : StartReady q horizon start)
    (hadds : AddsReady q horizon app) {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    (hfair : Fair r)
    {n₀ salt₀ wait_ms n m_hor m_base E : Nat} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.label m = some (.input (.inl (.tick t salt))) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.label m = some (.input (.inl (.tick t salt))) → salt ≠ salt₀)
    (hcommits : StoreCommits r n₀ wait_ms)
    (qr : QuietRegime r n₀ salt₀ n horizon)
    (hm_qh : qr.m_quiet ≤ m_hor) (hm_hb : m_hor ≤ m_base)
    (hhor_out : ∀ m c, m_hor ≤ m → r.label m = some (.output (.inl (.store c))) →
      IsHorizonCall (Q := Q) horizon (dbCall c) = true)
    (hle_E : ∀ w ∈ (storeAt r m_base).worlds, givenUpIn q cfg.jobs k w.db = false → earlyStore horizon w ≤ E)
    (htop_ne : ∀ M, m_base ≤ M → topWorlds q cfg.jobs horizon k E (storeAt r M).worlds ≠ []) :
    ∃ m₁, m_base ≤ m₁ ∧ NoOrphanRanFrom r m₁ := by
  have hqr_n0 := qr.hm_n0
  have hqr_rq := qr.hm_rq
  let rpcLen (m : Nat) : Nat := (rpcAt r m).pending.length
  let totalRans (m : Nat) : Nat :=
    (r.state m).1.outbox.countP isRunOut + rpcLen m + (r.state m).1.inbox.countP isRanIn
  let startClaim (j : Nat) : Option ((Nat × Int64) × Job W) :=
    match r.label j with
    | some (.deliver (.inl (.store rep))) =>
      match (ws r j).claims.find? (·.1 == rep.id), rep.result with
      | some cl, .committed (.claimed (some jb)) => some (cl, jb)
      | _, _ => none
    | _ => none
  let nonOrphId (j : Nat) : Option Int64 :=
    match r.label j with
    | some (.deliver (.inl (.ran id lease _))) =>
      if (ws r j).running.any (fun a => a.id == id && a.lease == lease) then some id else none
    | _ => none
  let isOrphStep (j : Nat) : Bool :=
    match r.label j with
    | some (.deliver (.inl (.ran id lease _))) =>
      !(ws r j).running.any (fun a => a.id == id && a.lease == lease)
    | _ => false
  have hstep_cons : ∀ j, m_base ≤ j →
      totalRans (j + 1) + (if isOrphStep j then 1 else 0) + (if (nonOrphId j).isSome then 1 else 0) =
      totalRans j + (if (startClaim j).isSome then 1 else 0) := by
    intro j hj
    have hws := world_step_store (r := r) (m := j)
    cases hev : r.label j with
    | none =>
      rw [hev] at hws
      have hst_eq := r.step_none hev
      simp only [totalRans, rpcLen, hst_eq, hws.2, isOrphStep, nonOrphId, startClaim, hev,
        Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    | some ev =>
      rw [hev] at hws
      cases ev with
      | crash => exact absurd hev (hsteady.1 j (by omega))
      | restart =>
        have hdown := restart_down hev
        rw [qr.hup j (by omega)] at hdown; cases hdown
      | input x =>
        obtain ⟨-, hin, hout⟩ := worker_input_state hev
        cases x with
        | inl wx =>
          cases wx with
          | ran id lease reply =>
            have hmem_p := hws.2.1
            have hlen_p : (rpcAt r (j + 1)).pending.length = (rpcAt r j).pending.length - 1 := by
              rw [hws.2.2, List.length_erase_of_mem hmem_p]
            have hpos_p := List.length_pos_of_mem hmem_p
            simp only [totalRans, rpcLen, hin, hout, hlen_p, List.countP_append, List.countP_cons,
              List.countP_nil, isRanIn, isOrphStep, nonOrphId, startClaim, hev,
              Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            omega
          | store _ | tick _ _ =>
            have hp_eq : (rpcAt r (j + 1)).pending = (rpcAt r j).pending := by rw [hws.2]
            simp only [totalRans, rpcLen, hin, hout, hp_eq, List.countP_append, List.countP_cons,
              List.countP_nil, isRanIn, isOrphStep, nonOrphId, startClaim, hev,
              Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            omega
        | inr ax =>
          cases ax with
          | inl _ =>
            have hp_eq : (rpcAt r (j + 1)).pending = (rpcAt r j).pending := hws.2
            simp only [totalRans, rpcLen, hin, hout, hp_eq, List.countP_append, List.countP_cons,
              List.countP_nil, isRanIn, isOrphStep, nonOrphId, startClaim, hev,
              Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            omega
          | inr _ =>
            have hp_eq : (rpcAt r (j + 1)).pending = (rpcAt r j).pending := by rw [hws.2]
            simp only [totalRans, rpcLen, hin, hout, hp_eq, List.countP_append, List.countP_cons,
              List.countP_nil, isRanIn, isOrphStep, nonOrphId, startClaim, hev,
              Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            omega
      | output o =>
        obtain ⟨-, hin, hout⟩ := worker_output_state hev
        cases o with
        | inl wo =>
          cases wo with
          | run run lease dl w =>
            have hlen_p : (rpcAt r (j + 1)).pending.length = (rpcAt r j).pending.length + 1 := by
              rw [hws.2]; rfl
            simp only [totalRans, rpcLen, hin, hout, hlen_p, List.countP_cons, isRunOut,
              isOrphStep, nonOrphId, startClaim, hev, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            omega
          | store c =>
            have hp_eq : (rpcAt r (j + 1)).pending = (rpcAt r j).pending := by rw [hws.2]
            simp only [totalRans, rpcLen, hin, hout, hp_eq, List.countP_cons, isRunOut,
              isOrphStep, nonOrphId, startClaim, hev, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            omega
        | inr c =>
          have hp_eq : (rpcAt r (j + 1)).pending = (rpcAt r j).pending := by rw [hws.2]
          simp only [totalRans, rpcLen, hin, hout, hp_eq, List.countP_cons, isRunOut,
            isOrphStep, nonOrphId, startClaim, hev, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          omega
      | deliver x =>
        have hin_same : isRanIn x = false →
            (r.state (j + 1)).1.inbox.countP isRanIn = (r.state j).1.inbox.countP isRanIn := by
          intro hf
          rcases deliver_inbox_eq hev with he | ⟨tl, hbox, htl⟩
          · rw [he]; exact countP_erase_eq_of_false isRanIn hf _
          · rw [htl, hbox, List.countP_cons, hf]; simp
        have hp_eq : (rpcAt r (j + 1)).pending = (rpcAt r j).pending := by rw [hws.2]
        cases x with
        | inr msg =>
          obtain ⟨outs, hout_e⟩ := app_deliver_outbox hev
          have hin_s := hin_same rfl
          have hout_zero : (outs.map Sum.inr).countP (isRunOut (Q := Q) (W := W)) = 0 := by
            refine List.countP_eq_zero.mpr fun o ho => ?_
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp ho; simp [isRunOut]
          simp only [totalRans, rpcLen, hout_e, hp_eq, hin_s, List.countP_append, hout_zero,
            isOrphStep, nonOrphId, startClaim, hev, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          omega
        | inl msg =>
          obtain ⟨hmem_e, -, -, hout_e⟩ := worker_deliver_state hev
          have hfl_no_run (s0 : Worker.State) :
              ((Worker.flush (W := W) cfg s0).2.map Sum.inl).countP (isRunOut (Q := Q)) = 0 := by
            unfold Worker.flush; split <;> simp [Worker.call, isRunOut]
          have hfr_no_run (s0 : Worker.State) :
              ((Worker.flushReady (W := W) cfg s0).2.map Sum.inl).countP (isRunOut (Q := Q)) = 0 := by
            unfold Worker.flushReady; split
            · exact hfl_no_run s0
            · rfl
          have hcn_no_run (s0 : Worker.State) :
              ((Worker.claimNext (W := W) cfg s0).2.map Sum.inl).countP (isRunOut (Q := Q)) = 0 := by
            unfold Worker.claimNext; split
            · split <;> simp [Worker.call, isRunOut]
            · rfl
          have hli_no_run (s0 : Worker.State) :
              ((Worker.list (W := W) cfg s0).2.map Sum.inl).countP (isRunOut (Q := Q)) = 0 := by
            unfold Worker.list; split <;> simp [Worker.call, isRunOut]
          cases msg with
          | tick t salt =>
            have hin_s := hin_same rfl
            have hem0 : ((Worker.step (W := W) cfg (ws r j) (.tick t salt)).2.map Sum.inl).countP (isRunOut (Q := Q)) = 0 := by
              simp only [Worker.step, Worker.tick, List.map_append, List.countP_append, hfl_no_run, hli_no_run]
            simp only [totalRans, rpcLen, hout_e, hp_eq, hin_s, List.countP_append, hem0,
              isOrphStep, nonOrphId, startClaim, hev, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            omega
          | ran id lease reply =>
            have hin_drop : (r.state (j + 1)).1.inbox.countP isRanIn + 1 = (r.state j).1.inbox.countP isRanIn := by
              rcases deliver_inbox_eq hev with he | ⟨tl, hbox, htl⟩
              · rw [he]
                have h1 := countP_erase_mem (inst := instBEqOfDecidableEq) isRanIn (r.state j).1.inbox hmem_e
                have hpos : 0 < (r.state j).1.inbox.countP isRanIn := List.countP_pos_iff.mpr ⟨_, hmem_e, rfl⟩
                simp only [isRanIn, ↓reduceIte] at h1; omega
              · rw [htl, hbox, List.countP_cons]; simp [isRanIn]
            have hem0 : ((Worker.step (W := W) cfg (ws r j) (.ran id lease reply)).2.map Sum.inl).countP (isRunOut (Q := Q)) = 0 := by
              simp only [Worker.step, Worker.ran]; split <;> exact hfr_no_run _
            simp only [totalRans, rpcLen, hout_e, hp_eq, List.countP_append, hem0,
              isOrphStep, nonOrphId, startClaim, hev, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            cases (ws r j).running.any (fun a => a.id == id && a.lease == lease) <;> simp <;> omega
          | store rep =>
            have hin_s := hin_same rfl
            have hfn_no_run (s0 : Worker.State) :
                ((Worker.finished cfg s0 rep).2.map Sum.inl).countP (isRunOut (Q := Q)) = 0 := by
              unfold Worker.finished; split
              · split
                · rfl
                · exact hfr_no_run _
              · exact hfr_no_run _
            have hen_no_run (s0 : Worker.State) :
                ((Worker.enlisted cfg s0 rep).2.map Sum.inl).countP (isRunOut (Q := Q)) = 0 := by
              unfold Worker.enlisted; split
              · exact hcn_no_run _
              · rfl
            have hem_eq : ((Worker.step cfg (ws r j) (.store rep)).2.map Sum.inl).countP (isRunOut (Q := Q)) =
                if (startClaim j).isSome then 1 else 0 := by
              simp only [Worker.step, Worker.stored, List.map_append, List.countP_append,
                hen_no_run, hfn_no_run, Nat.add_zero, startClaim, hev]
              unfold Worker.claimed
              cases hfind : (ws r j).claims.find? (·.1 == rep.id) with
              | none => simp
              | some cl =>
                simp only [List.map_append, List.countP_append, hcn_no_run, Nat.add_zero]
                unfold Worker.started
                cases rep.result with
                | failed _ | unknown => simp
                | committed ans =>
                  cases ans with
                  | due _ | finished => simp
                  | claimed oj =>
                    cases oj with
                    | none => simp
                    | some jb => simp [Worker.attempt, isRunOut]
            simp only [totalRans, rpcLen, hout_e, hp_eq, hin_s, List.countP_append, hem_eq,
              isOrphStep, nonOrphId, hev, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            omega
  let steps (d : Nat) : List Nat := (List.range d).map (· + m_base)
  let nOrph (d : Nat) : Nat := (steps d).countP isOrphStep
  let nNonOrph (d : Nat) : Nat := ((steps d).filterMap nonOrphId).length
  let nOldStart (d : Nat) : Nat :=
    ((steps d).filterMap fun j =>
      match startClaim j with
      | some (cl, _) => if cl ∈ (ws r m_base).claims then some cl.1 else none
      | none => none).length
  let nNewStart (d : Nat) : Nat :=
    ((steps d).filterMap fun j =>
      match startClaim j with
      | some (cl, jb) => if cl ∈ (ws r m_base).claims then none else some jb.id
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
            by_cases hmem : cl ∈ (ws r m_base).claims <;> simp [hmem] <;> omega
      rw [show m_base + (d + 1) = (m_base + d) + 1 by omega]
      omega
  have hstart_info : ∀ j cl jb, m_base ≤ j → startClaim j = some (cl, jb) →
      cl ∈ (ws r j).claims ∧ cl.2 = horizon ∧
      (∀ m, j < m → ∀ cl' ∈ (ws r m).claims, cl'.1 ≠ cl.1) ∧
      ∃ m_c msg_c c_c m_ans, qr.m_ready ≤ m_c ∧ m_c < m_ans ∧ m_ans < j ∧
        r.label m_c = some (.deliver (.inl msg_c)) ∧
        Worker.Out.store c_c ∈ (Worker.step cfg (ws r m_c) msg_c).2 ∧
        c_c.id = cl.1 ∧
        r.label m_ans = some (.input (.inl (.store ⟨c_c.id, .committed (.claimed (some jb))⟩))) := by
    intro j cl jb hj hsc
    dsimp only [startClaim] at hsc
    cases hev : r.label j with
    | none => simp only [hev] at hsc; cases hsc
    | some ev =>
      simp only [hev] at hsc
      cases ev with
      | deliver x =>
        cases x with
        | inr _ => cases hsc
        | inl msg =>
          cases msg with
          | store rep =>
            simp only at hsc
            cases hfind : (ws r j).claims.find? (·.1 == rep.id) with
            | none => simp only [hfind] at hsc; cases hsc
            | some cl0 =>
              simp only [hfind] at hsc
              cases hres : rep.result with
              | failed _ | unknown => simp only [hres] at hsc; cases hsc
              | committed ans =>
                simp only [hres] at hsc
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
                    obtain ⟨hcl_t, m_c, msg_c, c_c, hmc_r, hmc_lt, hev_c, hc_c, hcid_c⟩ :=
                      qr.hclaims j (by omega) cl0 hmem_cl
                    obtain ⟨m_out, m_ans, a_c, hm_out, hm_ans, -, hev_ans, -, -, huniq_in, hnet_only⟩ :=
                      post_n0_reply_only_committed hfair hsteady hsalt_pos hsalt_pre hcommits
                        (by omega) hev_c (qr.hsalt (m_c + 1) (by omega)) hc_c
                    have hmem_e := (worker_deliver_state hev).1
                    have ha_eq : a_c = .claimed (some jb0) := by
                      have := hnet_only j rep hmem_e (hid_cl.symm.trans hcid_c.symm)
                      rw [hres] at this; injection this with ha; exact ha.symm
                    subst ha_eq
                    have hrep_eq : rep = ⟨c_c.id, .committed (.claimed (some jb0))⟩ := by
                      cases rep; dsimp only at hid_cl hres; subst hres; rw [hcid_c, hid_cl]
                    have hev_del_eq : r.label j = some (.deliver (.inl (.store ⟨c_c.id, .committed (.claimed (some jb0))⟩))) := by
                      rw [← hrep_eq]; exact hev
                    have hcleared := call_cleared_of_emit hsteady hclock hsalt_pos hsalt_post hsalt_pre
                      (by omega) hev_c (qr.hsalt (m_c + 1) (by omega)) hc_c (by omega) hev_del_eq
                    have hmans_lt_j : m_ans < j := by
                      refine Classical.byContradiction fun hle => ?_
                      have hno_before : ∀ i, i ≤ m_ans → ∀ rep', Sum.inl (Worker.In.store rep') ∈ (r.state i).1.inbox → rep'.id ≠ c_c.id := by
                        intro i
                        induction i with
                        | zero =>
                          intro _ rep' hm
                          have h0 := r.init; simp only [WorldSpec, Process.withOutside] at h0
                          rw [h0] at hm; cases hm
                        | succ i ih =>
                          intro hi rep' hm
                          rcases inbox_mem_prev hm with hprev | hevx
                          · exact ih (by omega) rep' hprev
                          · intro hid; have := (huniq_in i rep' hevx hid).1; omega
                      exact hno_before j (by omega) rep hmem_e (hid_cl.symm.trans hcid_c.symm)
                    exact ⟨hmem_cl, hcl_t,
                      fun m hm cl' hcl' => by rw [← hcid_c]; exact (hcleared m hm).1 cl' hcl',
                      m_c, msg_c, c_c, m_ans, hmc_r, by omega, hmans_lt_j, hev_c, hc_c, hcid_c, hev_ans⟩
          | tick _ _ | ran _ _ _ => cases hsc
      | _ => cases hsc
  have hpw_steps : ∀ d, (steps d).Pairwise (· < ·) := by
    intro d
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
  have hold_le : ∀ d, nOldStart d ≤ (ws r m_base).claims.length := by
    intro d
    let fOld (j : Nat) : Option Nat :=
      match startClaim j with
      | some (cl, _) => if cl ∈ (ws r m_base).claims then some cl.1 else none
      | none => none
    have hnd : ((steps d).filterMap fOld).Nodup := by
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
      exact hpw_ne (hpw_steps d) fun j hj => by
        simp only [steps, List.mem_map] at hj; obtain ⟨_, _, rfl⟩ := hj; omega
    have hsub : ∀ cid ∈ (steps d).filterMap fOld, cid ∈ (ws r m_base).claims.map (·.1) := by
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
  have hnew_le : ∀ d, nNewStart d ≤ cfg.jobs.batch_max + nNonOrph d := by
    intro d
    let fNew (j : Nat) : Option Int64 :=
      match startClaim j with
      | some (cl, jb) => if cl ∈ (ws r m_base).claims then none else some jb.id
      | none => none
    have hnd : ((steps d).filterMap fNew).Nodup := by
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
                    obtain ⟨hcl1, -, hclr1, mc1, msg1, cc1, ma1, hmc1_r, hmc1_ma1, -, hevc1, hcc1, hcid1, heva1⟩ :=
                      hstart_info j cl1 jb1 (hge j List.mem_cons_self) hsc1
                    obtain ⟨hcl2, -, -, mc2, msg2, cc2, ma2, hmc2_r, hmc2_ma2, -, hevc2, hcc2, hcid2, heva2⟩ :=
                      hstart_info j' cl2 jb2 (hge j' (List.mem_cons_of_mem _ hj')) hsc2
                    have hmc1_ge := claim_emitted_after_absent hsteady qr (by omega) (hge j List.mem_cons_self)
                      hmc1_r hevc1 hcc1 hcid1 hnot1 hcl1
                    have hmc2_ge := claim_emitted_after_absent hsteady qr (by omega) (hge j' (List.mem_cons_of_mem _ hj'))
                      hmc2_r hevc2 hcc2 hcid2 hnot2 hcl2
                    have hne_cid : cc1.id ≠ cc2.id := by
                      rw [hcid1, hcid2]; exact fun heq => hclr1 j' hjj' cl2 hcl2 heq.symm
                    have hdist := post_base_claims_distinct_ids hready hadds hfits hsteady
                      hsalt_pos hsalt_pre (by omega) hm_hb hhor_out hle_E htop_ne
                      hmc1_ge hevc1 (qr.hsalt (mc1 + 1) (by omega)) hcc1 hmc1_ma1 heva1
                      hmc2_ge hevc2 (qr.hsalt (mc2 + 1) (by omega)) hcc2 hmc2_ma2 heva2 hne_cid
                    exact hdist (h1.trans h2.symm)
      exact hpw_ne (hpw_steps d) fun j hj => by
        simp only [steps, List.mem_map] at hj; obtain ⟨_, _, rfl⟩ := hj; omega
    have hsub : ∀ jid ∈ (steps d).filterMap fNew,
        jid ∈ (ws r (m_base + d)).running.map (·.id) ++ (steps d).filterMap nonOrphId := by
      intro jid hmem
      obtain ⟨j, hj_mem, hfj⟩ := List.mem_filterMap.mp hmem
      have hj_bounds : m_base ≤ j ∧ j < m_base + d := by
        simp only [steps, List.mem_map, List.mem_range] at hj_mem
        obtain ⟨x, hx, rfl⟩ := hj_mem; omega
      dsimp only [fNew] at hfj
      cases hsc : startClaim j with
      | none => simp only [hsc] at hfj; cases hfj
      | some p =>
        rcases p with ⟨pcl, pjb⟩
        simp only [hsc] at hfj; split at hfj
        · cases hfj
        · injection hfj with hjid_eq; subst hjid_eq
          obtain ⟨hcl, hcl_t, -⟩ := hstart_info j pcl pjb hj_bounds.1 hsc
          let a : Worker.Attempt := ⟨pjb.id, pjb.lease, horizon⟩
          have ha_in : a ∈ (ws r (j + 1)).running := by
            dsimp only [startClaim] at hsc
            cases hev : r.label j with
            | none => simp only [hev] at hsc; cases hsc
            | some ev =>
              simp only [hev] at hsc
              cases ev with
              | deliver x =>
                cases x with
                | inr _ => cases hsc
                | inl msg =>
                  obtain ⟨-, hstate, -, -⟩ := worker_deliver_state hev
                  rw [hstate]
                  cases msg with
                  | store rep =>
                    simp only [Worker.step, Worker.stored]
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
                    rw [hfn_ru, hen_ru]
                    unfold Worker.claimed
                    cases hfind : (ws r j).claims.find? (·.1 == rep.id) with
                    | none => simp only [hfind] at hsc; cases hsc
                    | some cl0 =>
                      simp only [hfind] at hsc; dsimp only; rw [hcn_ru]
                      cases hres : rep.result with
                      | failed _ | unknown => simp only [hres] at hsc; cases hsc
                      | committed ans =>
                        simp only [hres] at hsc
                        cases ans with
                        | due _ | finished => cases hsc
                        | claimed oj =>
                          cases oj with
                          | none => cases hsc
                          | some jb0 =>
                            simp only [Option.some.injEq, Prod.mk.injEq] at hsc
                            obtain ⟨hcl0, hjb0⟩ := hsc
                            subst hcl0; subst hjb0
                            unfold Worker.started; simp [a, hcl_t.symm]
                  | tick _ _ | ran _ _ _ => cases hsc
              | _ => cases hsc
          by_cases ha_end : a ∈ (ws r (m_base + d)).running
          · exact List.mem_append_left _ (List.mem_map.mpr ⟨a, ha_end, rfl⟩)
          · apply List.mem_append_right
            obtain ⟨i₀, hi₀_spec, hi₀_min⟩ := exists_min
              (P := fun i => j + 1 ≤ i ∧ a ∉ (ws r i).running)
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
            have ha_in_i : a ∈ (ws r i).running :=
              Classical.byContradiction fun hnot => hi₀_min i (by omega) ⟨by omega, hnot⟩
            have ha_out_i1 : a ∉ (ws r (i + 1)).running := by rw [hi_eq]; exact hi₀_spec.2
            rcases steady_state_eq_or_deliver hsteady qr i (by omega) with hsame | ⟨msg_i, hev_i⟩
            · rw [hsame] at ha_out_i1; exact absurd ha_in_i ha_out_i1
            · obtain ⟨hmem_ei, hstate_i, -, -⟩ := worker_deliver_state hev_i
              rw [hstate_i] at ha_out_i1
              have hfl_ru (s0 : Worker.State) : (Worker.flush (W := W) cfg s0).1.running = s0.running := by
                unfold Worker.flush; split <;> rfl
              have hfr_ru (s0 : Worker.State) : (Worker.flushReady (W := W) cfg s0).1.running = s0.running := by
                unfold Worker.flushReady; split
                · exact hfl_ru _
                · rfl
              cases msg_i with
              | tick t salt =>
                obtain ⟨ht, hs⟩ := qr.hticks_net i (by omega) t salt hmem_ei
                subst t; subst salt
                simp only [Worker.step, Worker.tick] at ha_out_i1
                have hli_ru (s0 : Worker.State) : (Worker.list (W := W) cfg s0).1.running = s0.running := by
                  unfold Worker.list; split <;> rfl
                rw [hli_ru, hfl_ru] at ha_out_i1
                have hmem_exp : a ∈ (Worker.expire cfg (ws r i) horizon).running :=
                  List.mem_filter.mpr ⟨ha_in_i, horizon_leased_true hfits⟩
                split at ha_out_i1 <;> exact absurd hmem_exp ha_out_i1
              | store rep =>
                simp only [Worker.step, Worker.stored] at ha_out_i1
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
                have hcl_mem : a ∈ (Worker.claimed cfg (ws r i) rep).1.running := by
                  unfold Worker.claimed; split
                  · rw [hcn_ru]; unfold Worker.started; split
                    · exact List.mem_append_left _ ha_in_i
                    · exact ha_in_i
                  · exact ha_in_i
                exact absurd hcl_mem ha_out_i1
              | ran id lease reply =>
                simp only [Worker.step, Worker.ran] at ha_out_i1
                have hnot_filt : a ∉ ((ws r i).running.filter fun x => !(x.id = id ∧ x.lease = lease)) := by
                  split at ha_out_i1 <;> (rw [hfr_ru] at ha_out_i1; exact ha_out_i1)
                have hmatch : a.id = id ∧ a.lease = lease := by
                  refine Classical.byContradiction fun hne => ?_
                  exact hnot_filt (List.mem_filter.mpr ⟨ha_in_i, by simp [hne]⟩)
                have hi_in_steps : i ∈ steps d := by
                  simp only [steps, List.mem_map, List.mem_range]
                  exact ⟨i - m_base, by omega, by omega⟩
                have hno_i : nonOrphId i = some pjb.id := by
                  simp only [nonOrphId, hev_i]
                  have hany : ((ws r i).running.any fun x => x.id == id && x.lease == lease) = true :=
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
  have hmono : ∀ d, nOrph d ≤ nOrph (d + 1) := by
    intro d
    have hsteps_succ : steps (d + 1) = steps d ++ [m_base + d] := by
      simp [steps, List.range_succ, List.map_append, Nat.add_comm]
    simp only [nOrph, hsteps_succ, List.countP_append]; omega
  have hbound : ∀ d, nOrph d ≤ totalRans m_base + (ws r m_base).claims.length + cfg.jobs.batch_max := by
    intro d
    have h1 := hcons_sum d
    have h2 := hold_le d
    have h3 := hnew_le d
    omega
  obtain ⟨d₁, hstab⟩ := bounded_mono_stabilizes hmono hbound
  refine ⟨m_base + d₁, by omega, fun j id lease reply hj hev => ?_⟩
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
  simp only [isOrphStep, hev, Bool.not_eq_false'] at h0
  obtain ⟨a, ha_mem, ha_eq⟩ := List.any_eq_true.mp h0
  simp only [Bool.and_eq_true, beq_iff_eq] at ha_eq
  exact ⟨a, ha_mem, ha_eq.1, ha_eq.2⟩

/-- Main 2-level induction on `(E = max earlyStore, W = max dbWeight)` proving `AtLeastOnce`. -/
private theorem main_progress {horizon k : Int64} (hready : StartReady q horizon start)
    (hadds : AddsReady q horizon app) {r : Run cfg q app clients dbcfg start svc event ctxs fcfg}
    (hfair : Fair r)
    {n₀ salt₀ wait_ms n : Nat} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hsalt_pos : 0 < salt₀)
    (hsalt_post : ∀ m t salt, n₀ ≤ m → r.label m = some (.input (.inl (.tick t salt))) → salt = salt₀)
    (hsalt_pre : ∀ m t salt, m < n₀ → r.label m = some (.input (.inl (.tick t salt))) → salt ≠ salt₀)
    (hcommits : StoreCommits r n₀ wait_ms) (hanswered : Answered r n₀)
    (hsettled : Settled cfg q app ctxs k (storeAt r) n₀)
    (hn : n₀ ≤ n) (hcomm : Committed q k (storeAt r n)) (hdue : DueBy q horizon k (storeAt r n)) :
    (∃ m, Attempted r k m) ∨ ∃ m, n ≤ m ∧ ∀ w ∈ (storeAt r m).worlds, givenUpIn q cfg.jobs k w.db := by
  by_cases hatt : ∃ m, Attempted r k m
  · exact .inl hatt
  right
  have hnoatt : ∀ m, ¬Attempted r k m := fun m h => hatt ⟨m, h⟩
  obtain ⟨qr⟩ := reach_quiet hfair hfits hsteady hclock hsalt_pos hsalt_post hsalt_pre hcommits n
  obtain ⟨m_hor, hm_qh, hhor_out⟩ := clean_early_outbox hfair hsteady qr
  have hqr_n0 := qr.hm_n0
  have hqr_rq := qr.hm_rq
  have hqr_nq := qr.hm_nq
  let S₀ : List Int64 := k :: ((storeAt r n₀).worlds.flatMap fun v =>
    (v.expand (Worker.handler cfg q app) ctxs v.fuel).flatMap fun v' =>
      (q.jobs v'.db).map (·.id))
  have hk_S0 : k ∈ S₀ := List.mem_cons_self
  have hahead_S0 : ∀ m, n₀ ≤ m → ∀ w ∈ (storeAt r m).worlds,
      ∀ w' ∈ w.expand (Worker.handler cfg q app) ctxs w.fuel,
      ∀ j ∈ ahead q k w'.db, j.id ∈ S₀ := by
    intro m hm w hw w' hw' j hj
    obtain ⟨v, hv, v', hv', i, hi, hid⟩ := hsettled m hm w hw w' hw' j hj
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨v, hv,
      List.mem_flatMap.mpr ⟨v', hv', List.mem_map.mpr ⟨i, hi, hid⟩⟩⟩)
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
  have hsend_db : ∀ (w : Db.World (Q ⊕ Req) (A ⊕ Ans W)) (c : Db.Call (Q ⊕ Req)),
      (w.send dbcfg c).db = w.db := by
    intro w c; unfold Db.World.send; split <;> rfl
  have early_mono : ∀ E m_base, m_hor ≤ m_base →
      (∀ w ∈ (storeAt r m_base).worlds, givenUpIn q cfg.jobs k w.db = false → earlyStore horizon w ≤ E) →
      ∀ m, m_base ≤ m → ∀ w ∈ (storeAt r m).worlds, ∀ w' ∈ w.expand (Worker.handler cfg q app) ctxs w.fuel,
        givenUpIn q cfg.jobs k w'.db = false → earlyStore horizon w' ≤ E := by
    intro E m_base hm_hb hle_E m hm w hw w' hw' hgu'
    exact (horizon_world_inv hready hadds hm_hb hhor_out (fun _ _ => True)
      (fun w hw hgu => ⟨hle_E w hw hgu, fun _ => trivial⟩)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ _ _ _ => trivial)
      m hm w hw w' hw' hgu').1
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
  have step_W_drop : ∀ E B m_base, m_hor ≤ m_base →
      (∀ w ∈ (storeAt r m_base).worlds, givenUpIn q cfg.jobs k w.db = false → earlyStore horizon w ≤ E) →
      (∀ w ∈ topWorlds q cfg.jobs horizon k E (storeAt r m_base).worlds, dbWeight q horizon S₀ w.db ≤ B) →
      (∀ M, m_base ≤ M → topWorlds q cfg.jobs horizon k E (storeAt r M).worlds ≠ []) →
      ∃ m_next, m_base ≤ m_next ∧
        ∀ w ∈ topWorlds q cfg.jobs horizon k E (storeAt r m_next).worlds,
          dbWeight q horizon S₀ w.db < B := by
    intro E B m_base hm_hb hle_E hle_W hall
    have hW_stay : ∀ m, m_base ≤ m → ∀ w ∈ (storeAt r m).worlds,
        ∀ w' ∈ w.expand (Worker.handler cfg q app) ctxs w.fuel,
        givenUpIn q cfg.jobs k w'.db = false → earlyStore horizon w' = E →
        dbWeight q horizon S₀ w'.db ≤ B := by
      intro m hm w hw w' hw' hgu' hes'
      exact (horizon_world_inv hready hadds hm_hb hhor_out
        (fun _ u => dbWeight q horizon S₀ u.db ≤ B)
        (fun u hu hgu => ⟨hle_E u hu hgu, fun heq =>
          hle_W u (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hu, by simp [hgu]⟩, by simp [heq]⟩)⟩)
        (fun _ u c ctx a db' _ _ hF hU _ hP _ _ hbw _ hhor hrun _ =>
          Nat.le_trans (dbWeight_le_of_le fun id _ => horizon_effect_weight hfits hadds hhor hF hU hP hrun id) hbw)
        (fun _ u c ctx a db' _ hF hU _ hP _ _ hbw _ hhor hrun _ =>
          Nat.le_trans (dbWeight_le_of_le fun id _ => horizon_effect_weight hfits hadds hhor hF hU hP hrun id) hbw)
        (fun _ u rep u' _ _ _ _ hbw hu' _ => by rw [hans_db hu']; exact hbw)
        (fun _ u c _ _ _ _ _ hbw => by rw [hsend_db]; exact hbw)
        (fun _ _ _ _ _ _ _ _ _ hbw => hbw)
        m hm w hw w' hw' hgu').2 hes'
    obtain ⟨m₁, hm₁, hnoorph⟩ := no_orphan_ran_eventually hready hadds hfair hfits hsteady
      hclock hsalt_pos hsalt_post hsalt_pre hcommits qr hm_qh hm_hb hhor_out hle_E hall
    obtain ⟨lc, hturn_mod⟩ := reach_earliest_listing hfair hfits hsteady hclock hsalt_pos hsalt_post
      hsalt_pre hcommits hanswered qr hnoorph (by omega) (Nat.le_refl _)
    have hlc_due := lc.hm_due
    have hlc_out := lc.hm_out
    have hlc_ans := lc.hm_ans
    have hlc_del := lc.hm_del
    have hkr_at : ∀ m, lc.m_out_due ≤ m → m ≤ lc.m_ans_due →
        ∀ w ∈ (storeAt r m).worlds, ∀ w' ∈ w.expand (Worker.handler cfg q app) ctxs w.fuel,
          KReady q cfg.jobs horizon k w'.db := by
      intro m hm1 hm2
      have hhi := highClaims_gone_at_due (k := k) (m_ans_due := m) hfair hfits hsteady hclock hsalt_pos hsalt_post
        hsalt_pre hcommits qr (by omega) lc.hev_due lc.hc_due lc.hreq_due
        (by omega) (fun j rep hlt hevj => lc.hno_rep j rep (by omega) hevj) lc.hlisting_due
        lc.hlisted_due lc.hno_wait_claims
      exact kready_when_no_highClaim hready hadds hfair hfits hsteady hclock hsalt_pos
        hsalt_post hsalt_pre hcommits hnoatt hcomm hdue (by omega) hhi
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
    let P_due (m : Nat) (w : Db.World (Q ⊕ Req) (A ⊕ Ans W)) : Prop :=
      dbWeight q horizon S₀ w.db ≤ B ∧
      (∀ c ∈ w.pending, c.id = 2 * lc.c_due.id → c = dbCall lc.c_due) ∧
      (m ≤ lc.m_ans_due → ∀ a, (2 * lc.c_due.id, a) ∈ w.done →
        ∃ j_id rest, a = .inr (.due (j_id :: rest)) ∧ j_id ∈ S₀ ∧
          (jobWeight q horizon w.db j_id = 1 ∨ dbWeight q horizon S₀ w.db < B)) ∧
      (lc.m_ans_due < m →
        ∃ j_id rest, lc.ids = j_id :: rest ∧ j_id ∈ S₀ ∧
          (jobWeight q horizon w.db j_id = 1 ∨ dbWeight q horizon S₀ w.db < B))
    have hdue_inv := horizon_world_inv hready hadds (by omega : m_hor ≤ lc.m_out_due) hhor_out P_due
      (fun w hw hgu => ⟨early_mono E m_base hm_hb hle_E lc.m_out_due (by omega) w hw w (Db.expand_self w _) hgu,
        fun heq => by
          have hg := lc.hgone_out w hw
          refine ⟨hW_stay lc.m_out_due (by omega) w hw w (Db.expand_self w _) hgu heq,
            fun c hc hid => absurd hid (hg.1 c hc),
            fun _ a ha => absurd rfl (hg.2.2.1 (2 * lc.c_due.id, a) ha),
            fun hlt => by omega⟩⟩)
      (fun m w c ctx a db' hm hsrc hF hU hD hP hgu _ ⟨hbw, hpc, hdone, hafter⟩ hc_mem hhor hrun _ => by
        have hjw_le := horizon_effect_weight hfits hadds hhor hF hU hP hrun
        have hbw' := Nat.le_trans (dbWeight_le_of_le fun id _ => hjw_le id) hbw
        refine ⟨hbw', fun c' hc' => hpc c' (List.mem_of_mem_erase hc'), fun hle_m a' ha' => ?_, fun hlt_m => ?_⟩
        · simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at ha'
          rcases ha' with ha' | ⟨hcid, rfl⟩
          · obtain ⟨j_id, rest, rfl, hj_S0, hdisj⟩ := hdone hle_m a' ha'
            exact ⟨j_id, rest, rfl, hj_S0, hdisj_step hj_S0 hbw hjw_le hdisj⟩
          · have hc_eq : c = dbCall lc.c_due := hpc c hc_mem hcid.symm
            subst hc_eq
            simp only [lc.hreq_due, Worker.handler, beside, Queue.handler, Query.txn_map] at hrun
            obtain ⟨b, hb, rfl⟩ := Queue.run_map _ _ hrun
            obtain ⟨ids0, hids0, rfl⟩ := Queue.run_map _ _ hb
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
      (fun m w rep w' _ hrep_ev _ _ ⟨hbw, hpc, hdone, hafter⟩ hw'_ans _ => by
        obtain ⟨hp_sub, hd_sub⟩ := hans_sub hw'_ans
        have hdb := hans_db hw'_ans
        dsimp only [P_due]; rw [hdb]
        refine ⟨hbw, fun c hc => hpc c (hp_sub c hc),
          fun hle_m a' ha' => hdone (by omega) a' (hd_sub _ ha'),
          fun hlt_m => ?_⟩
        by_cases hmeq : m = lc.m_ans_due
        · subst hmeq
          rcases hrep_ev with ⟨wrep, hev_m, rfl⟩ | ⟨arep, hev_m, rfl⟩
          · rw [lc.hev_ans] at hev_m
            injection hev_m with h1; injection h1 with h2; injection h2 with h3; injection h3 with h4
            subst h4
            simp only [Db.Result.map, Db.World.answer] at hw'_ans
            split at hw'_ans
            · next hcont =>
              obtain ⟨j_id, rest, h_eq, hj_S0, hdisj⟩ := hdone (Nat.le_refl _) _ (mem_of_contains_done hcont)
              injection h_eq with h_eq'; injection h_eq' with hids_eq
              exact ⟨j_id, rest, hids_eq, hj_S0, hdisj⟩
            · cases hw'_ans
          · rw [lc.hev_ans] at hev_m; cases hev_m
        · exact hafter (by omega))
      (fun m w c hm hc_ev _ _ _ ⟨hbw, hpc, hdone, hafter⟩ => by
        have hne_ans : m ≠ lc.m_ans_due := fun h => by
          subst h; rcases hc_ev with ⟨_, hev_m, _⟩ | ⟨_, hev_m, _⟩ <;> (rw [lc.hev_ans] at hev_m; cases hev_m)
        have hdone_eq : (w.send dbcfg c).done = w.done := by unfold Db.World.send; split <;> rfl
        have hpc' : ∀ c' ∈ (w.send dbcfg c).pending, c'.id = 2 * lc.c_due.id → c' = dbCall lc.c_due := by
          unfold Db.World.send; split
          · intro c' hc' hid
            simp only [List.mem_append, List.mem_singleton] at hc'
            rcases hc' with hc' | rfl
            · exact hpc c' hc' hid
            · rcases hc_ev with ⟨wc, hev_m, rfl⟩ | ⟨ac, _, rfl⟩
              · by_cases hmeq : m = lc.m_out_due
                · subst hmeq
                  rw [lc.hev_out] at hev_m
                  injection hev_m with h1; injection h1 with h2; injection h2 with h3; injection h3 with h4
                  rw [h4]
                · have hne := lc.huniq_out m wc (by omega) hev_m
                  dsimp only [dbCall] at hid; omega
              · dsimp only at hid; omega
          · exact hpc
        dsimp only [P_due]; rw [hsend_db, hdone_eq]
        exact ⟨hbw, hpc', fun hle_m => hdone (by omega), fun hlt_m => hafter (by omega)⟩)
      (fun m w _ hno_in _ _ _ _ _ ⟨hbw, hpc, hdone, hafter⟩ => by
        have hne_ans : m ≠ lc.m_ans_due := fun h => by subst h; exact hno_in _ lc.hev_ans
        exact ⟨hbw, hpc, fun hle_m => hdone (by omega), fun hlt_m => hafter (by omega)⟩)
    have hex_jid : ∃ j_id rest, lc.ids = j_id :: rest ∧ j_id ∈ S₀ := by
      cases htw : topWorlds q cfg.jobs horizon k E (storeAt r (lc.m_ans_due + 1)).worlds with
      | nil => exact absurd htw (hall (lc.m_ans_due + 1) (by omega))
      | cons w _ =>
        have hw_mem : w ∈ topWorlds q cfg.jobs horizon k E (storeAt r (lc.m_ans_due + 1)).worlds := by
          rw [htw]; exact List.mem_cons_self
        simp only [topWorlds, activeWorlds, List.mem_filter, Bool.not_eq_true', decide_eq_true_eq] at hw_mem
        have hp := (hdue_inv (lc.m_ans_due + 1) (by omega) w hw_mem.1.1 w (Db.expand_self w _) hw_mem.1.2).2 hw_mem.2
        obtain ⟨j_id, rest, hids_eq, hj_S0, -⟩ := hp.2.2.2 (by omega)
        exact ⟨j_id, rest, hids_eq, hj_S0⟩
    obtain ⟨j_id, rest, hids_eq, hj_S0⟩ := hex_jid
    have hdisj_all : ∀ m, lc.m_ans_due + 1 ≤ m → ∀ w ∈ (storeAt r m).worlds,
        ∀ w' ∈ w.expand (Worker.handler cfg q app) ctxs w.fuel,
        givenUpIn q cfg.jobs k w'.db = false → earlyStore horizon w' = E →
        jobWeight q horizon w'.db j_id = 1 ∨ dbWeight q horizon S₀ w'.db < B := by
      intro m hm w hw w' hw' hgu' hes'
      have hp := (hdue_inv m (by omega) w hw w' hw' hgu').2 hes'
      obtain ⟨j_id', rest', hids_eq', -, hdisj⟩ := hp.2.2.2 (by omega)
      rw [hids_eq] at hids_eq'; injection hids_eq' with hj_eq; subst hj_eq
      exact hdisj
    have hclaim_emit : ∃ c_cl : Db.Call Req,
        Worker.Out.store c_cl ∈ (Worker.step (W := W) cfg (ws r lc.m_del) (.store ⟨lc.c_due.id, .committed (.due lc.ids)⟩)).2 ∧
        c_cl.request = .claim j_id horizon := by
      let sd := ws r lc.m_del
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
      let c_cl : Db.Call Req := ⟨s_en.callId, .claim j_id horizon⟩
      refine ⟨c_cl, ?_, rfl⟩
      simp only [Worker.step, Worker.stored, List.mem_append]
      left; right
      have hcl_eq : (Worker.claimed (W := W) cfg sd ⟨lc.c_due.id, .committed (.due lc.ids)⟩).1 = sd := by
        unfold Worker.claimed; rw [lc.hclaims_del]; rfl
      rw [hcl_eq]
      unfold Worker.enlisted
      rw [lc.hlisting_del]; simp only [Option.map_some, ↓reduceIte]
      rw [hchosen, htake]
      change Worker.Out.store c_cl ∈ (Worker.claimNext (W := W) cfg s_en).2
      unfold Worker.claimNext
      have hfree_ne : Worker.free cfg s_en ≠ 0 := by
        have := lc.hfree_del
        dsimp only [Worker.free, Worker.held, s_en, sd] at this ⊢; omega
      simp only [hfree_ne, ↓reduceIte, Worker.call]
      simp [c_cl, s_en, hnow_sd]
    obtain ⟨c_cl, hc_cl, hreq_cl⟩ := hclaim_emit
    obtain ⟨m_out_cl, m_ans_cl, a_cl, hm_out_cl, hm_ans_cl, hev_out_cl, hev_ans_cl,
      hgone_out_cl, huniq_out_cl, -, -⟩ :=
      post_n0_reply_only_committed hfair hsteady hsalt_pos hsalt_pre hcommits
        (by omega) lc.hev_del (qr.hsalt (lc.m_del + 1) (by omega)) hc_cl
    let P_cl (m : Nat) (w : Db.World (Q ⊕ Req) (A ⊕ Ans W)) : Prop :=
      dbWeight q horizon S₀ w.db ≤ B ∧
      (∀ c ∈ w.pending, c.id = 2 * c_cl.id → c = dbCall c_cl) ∧
      (∀ a, (2 * c_cl.id, a) ∈ w.done → dbWeight q horizon S₀ w.db < B) ∧
      (m_ans_cl < m → dbWeight q horizon S₀ w.db < B)
    have hcl_inv := horizon_world_inv hready hadds (by omega : m_hor ≤ m_out_cl) hhor_out P_cl
      (fun w hw hgu => ⟨early_mono E m_base hm_hb hle_E m_out_cl (by omega) w hw w (Db.expand_self w _) hgu,
        fun heq => by
          have hg := hgone_out_cl w hw
          refine ⟨hW_stay m_out_cl (by omega) w hw w (Db.expand_self w _) hgu heq,
            fun c hc hid => absurd hid (hg.1 c hc),
            fun a ha => absurd rfl (hg.2.2.1 (2 * c_cl.id, a) ha),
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
        · have hc_eq : c = dbCall c_cl := hpc c hc_mem hcid.symm
          subst hc_eq
          obtain ⟨w₀, hw₀, hw_ex⟩ := hsrc
          have hdisj := hdisj_all m (by omega) w₀ hw₀ w hw_ex hgu hes
          simp only [hreq_cl, Worker.handler, beside, Queue.handler] at hrun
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
      (fun m w rep w' _ hrep_ev _ _ ⟨hbw, hpc, hdone, hafter⟩ hw'_ans _ => by
        obtain ⟨hp_sub, hd_sub⟩ := hans_sub hw'_ans
        dsimp only [P_cl]; rw [hans_db hw'_ans]
        refine ⟨hbw, fun c hc => hpc c (hp_sub c hc), fun a' ha' => hdone a' (hd_sub _ ha'), fun hlt_m => ?_⟩
        by_cases hmeq : m = m_ans_cl
        · subst hmeq
          rcases hrep_ev with ⟨wrep, hev_m, rfl⟩ | ⟨arep, hev_m, rfl⟩
          · rw [hev_ans_cl] at hev_m
            injection hev_m with h1; injection h1 with h2; injection h2 with h3; injection h3 with h4
            subst h4
            simp only [Db.Result.map, Db.World.answer] at hw'_ans
            split at hw'_ans
            · next hcont => exact hdone (.inr a_cl) (mem_of_contains_done hcont)
            · cases hw'_ans
          · rw [hev_ans_cl] at hev_m; cases hev_m
        · exact hafter (by omega))
      (fun m w c hm hc_ev _ _ _ ⟨hbw, hpc, hdone, hafter⟩ => by
        have hne_ans : m ≠ m_ans_cl := fun h => by
          subst h; rcases hc_ev with ⟨_, hev_m, _⟩ | ⟨_, hev_m, _⟩ <;> (rw [hev_ans_cl] at hev_m; cases hev_m)
        have hdone_eq : (w.send dbcfg c).done = w.done := by unfold Db.World.send; split <;> rfl
        have hpc' : ∀ c' ∈ (w.send dbcfg c).pending, c'.id = 2 * c_cl.id → c' = dbCall c_cl := by
          unfold Db.World.send; split
          · intro c' hc' hid
            simp only [List.mem_append, List.mem_singleton] at hc'
            rcases hc' with hc' | rfl
            · exact hpc c' hc' hid
            · rcases hc_ev with ⟨wc, hev_m, rfl⟩ | ⟨ac, _, rfl⟩
              · by_cases hmeq : m = m_out_cl
                · subst hmeq
                  rw [hev_out_cl] at hev_m
                  injection hev_m with h1; injection h1 with h2; injection h2 with h3; injection h3 with h4
                  rw [h4]
                · have hne := huniq_out_cl m wc (by omega) hev_m
                  dsimp only [dbCall] at hid; omega
              · dsimp only at hid; omega
          · exact hpc
        dsimp only [P_cl]; rw [hsend_db, hdone_eq]
        exact ⟨hbw, hpc', hdone, fun hlt_m => hafter (by omega)⟩)
      (fun m w _ hno_in _ _ _ _ _ ⟨hbw, hpc, hdone, hafter⟩ => by
        have hne_ans : m ≠ m_ans_cl := fun h => by subst h; exact hno_in _ hev_ans_cl
        exact ⟨hbw, hpc, hdone, fun hlt_m => hafter (by omega)⟩)
    refine ⟨m_ans_cl + 1, by omega, fun w hw => ?_⟩
    simp only [topWorlds, activeWorlds, List.mem_filter, Bool.not_eq_true', decide_eq_true_eq] at hw
    have hp := (hcl_inv (m_ans_cl + 1) (by omega) w hw.1.1 w (Db.expand_self w _) hw.1.2).2 hw.2
    exact hp.2.2.2 (by omega)
  have hind : ∀ E W m_base, m_hor ≤ m_base →
      (∀ w ∈ (storeAt r m_base).worlds, givenUpIn q cfg.jobs k w.db = false → earlyStore horizon w ≤ E) →
      (∀ w ∈ topWorlds q cfg.jobs horizon k E (storeAt r m_base).worlds, dbWeight q horizon S₀ w.db ≤ W) →
      ∃ m, n ≤ m ∧ ∀ w ∈ (storeAt r m).worlds, givenUpIn q cfg.jobs k w.db := by
    intro E
    induction E with
    | zero =>
      intro W
      induction W with
      | zero =>
        intro m_base hm_hb hle_E hle_W
        by_cases hall : ∀ M, m_base ≤ M → topWorlds q cfg.jobs horizon k 0 (storeAt r M).worlds ≠ []
        · obtain ⟨m_next, hm_next, hlt⟩ := step_W_drop 0 0 m_base hm_hb hle_E hle_W hall
          cases htw : topWorlds q cfg.jobs horizon k 0 (storeAt r m_next).worlds with
          | nil => exact absurd htw (hall m_next hm_next)
          | cons w _ =>
            have := hlt w (htw ▸ List.mem_cons_self)
            omega
        · have hex : ∃ M, m_base ≤ M ∧ topWorlds q cfg.jobs horizon k 0 (storeAt r M).worlds = [] :=
            Classical.byContradiction fun h => hall fun M hM hnil => h ⟨M, hM, hnil⟩
          obtain ⟨M, hM, hnil⟩ := hex
          refine ⟨M, by omega, fun w hw => ?_⟩
          cases hgu : givenUpIn q cfg.jobs k w.db with
          | true => rfl
          | false =>
            have h0 := early_mono 0 m_base hm_hb hle_E M hM w hw w (Db.expand_self w _) hgu
            have hmem : w ∈ topWorlds q cfg.jobs horizon k 0 (storeAt r M).worlds :=
              List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hw, by simp [hgu]⟩, by simp [Nat.eq_zero_of_le_zero h0]⟩
            rw [hnil] at hmem; cases hmem
      | succ W ihW =>
        intro m_base hm_hb hle_E hle_W
        by_cases hall : ∀ M, m_base ≤ M → topWorlds q cfg.jobs horizon k 0 (storeAt r M).worlds ≠ []
        · obtain ⟨m_next, hm_next, hlt⟩ := step_W_drop 0 (W + 1) m_base hm_hb hle_E hle_W hall
          exact ihW m_next (by omega)
            (fun w hw hgu => early_mono 0 m_base hm_hb hle_E m_next hm_next w hw w (Db.expand_self w _) hgu)
            (fun w hw => Nat.le_of_lt_succ (hlt w hw))
        · have hex : ∃ M, m_base ≤ M ∧ topWorlds q cfg.jobs horizon k 0 (storeAt r M).worlds = [] :=
            Classical.byContradiction fun h => hall fun M hM hnil => h ⟨M, hM, hnil⟩
          obtain ⟨M, hM, hnil⟩ := hex
          refine ⟨M, by omega, fun w hw => ?_⟩
          cases hgu : givenUpIn q cfg.jobs k w.db with
          | true => rfl
          | false =>
            have h0 := early_mono 0 m_base hm_hb hle_E M hM w hw w (Db.expand_self w _) hgu
            have hmem : w ∈ topWorlds q cfg.jobs horizon k 0 (storeAt r M).worlds :=
              List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hw, by simp [hgu]⟩, by simp [Nat.eq_zero_of_le_zero h0]⟩
            rw [hnil] at hmem; cases hmem
    | succ E ihE =>
      intro W
      induction W with
      | zero =>
        intro m_base hm_hb hle_E hle_W
        by_cases hall : ∀ M, m_base ≤ M → topWorlds q cfg.jobs horizon k (E + 1) (storeAt r M).worlds ≠ []
        · obtain ⟨m_next, hm_next, hlt⟩ := step_W_drop (E + 1) 0 m_base hm_hb hle_E hle_W hall
          cases htw : topWorlds q cfg.jobs horizon k (E + 1) (storeAt r m_next).worlds with
          | nil => exact absurd htw (hall m_next hm_next)
          | cons w _ =>
            have := hlt w (htw ▸ List.mem_cons_self)
            omega
        · have hex : ∃ M, m_base ≤ M ∧ topWorlds q cfg.jobs horizon k (E + 1) (storeAt r M).worlds = [] :=
            Classical.byContradiction fun h => hall fun M hM hnil => h ⟨M, hM, hnil⟩
          obtain ⟨M, hM, hnil⟩ := hex
          refine ihE (listMax (fun w => dbWeight q horizon S₀ w.db) (topWorlds q cfg.jobs horizon k E (storeAt r M).worlds))
            M (by omega) ?_ (fun w hw => le_listMax (fun w => dbWeight q horizon S₀ w.db) hw)
          intro w hw hgu
          have hle := early_mono (E + 1) m_base hm_hb hle_E M hM w hw w (Db.expand_self w _) hgu
          have hne : earlyStore horizon w ≠ E + 1 := fun heq => by
            have hmem : w ∈ topWorlds q cfg.jobs horizon k (E + 1) (storeAt r M).worlds :=
              List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hw, by simp [hgu]⟩, by simp [heq]⟩
            rw [hnil] at hmem; cases hmem
          omega
      | succ W ihW =>
        intro m_base hm_hb hle_E hle_W
        by_cases hall : ∀ M, m_base ≤ M → topWorlds q cfg.jobs horizon k (E + 1) (storeAt r M).worlds ≠ []
        · obtain ⟨m_next, hm_next, hlt⟩ := step_W_drop (E + 1) (W + 1) m_base hm_hb hle_E hle_W hall
          exact ihW m_next (by omega)
            (fun w hw hgu => early_mono (E + 1) m_base hm_hb hle_E m_next hm_next w hw w (Db.expand_self w _) hgu)
            (fun w hw => Nat.le_of_lt_succ (hlt w hw))
        · have hex : ∃ M, m_base ≤ M ∧ topWorlds q cfg.jobs horizon k (E + 1) (storeAt r M).worlds = [] :=
            Classical.byContradiction fun h => hall fun M hM hnil => h ⟨M, hM, hnil⟩
          obtain ⟨M, hM, hnil⟩ := hex
          refine ihE (listMax (fun w => dbWeight q horizon S₀ w.db) (topWorlds q cfg.jobs horizon k E (storeAt r M).worlds))
            M (by omega) ?_ (fun w hw => le_listMax (fun w => dbWeight q horizon S₀ w.db) hw)
          intro w hw hgu
          have hle := early_mono (E + 1) m_base hm_hb hle_E M hM w hw w (Db.expand_self w _) hgu
          have hne : earlyStore horizon w ≠ E + 1 := fun heq => by
            have hmem : w ∈ topWorlds q cfg.jobs horizon k (E + 1) (storeAt r M).worlds :=
              List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hw, by simp [hgu]⟩, by simp [heq]⟩
            rw [hnil] at hmem; cases hmem
          omega
  let E₀ := listMax (earlyStore horizon) (storeAt r m_hor).worlds
  let W₀ := listMax (fun w => dbWeight q horizon S₀ w.db) (topWorlds q cfg.jobs horizon k E₀ (storeAt r m_hor).worlds)
  exact hind E₀ W₀ m_hor (Nat.le_refl _) (fun w hw _ => le_listMax (earlyStore horizon) hw)
    (fun w hw => le_listMax (fun w => dbWeight q horizon S₀ w.db) hw)

end MainProof

/-- **The contract of jobs.** In a fair run of the worker beside its world, steady from `n₀` on,
with its clock, store, and adapter as assumed, from a well-formed start (`StartReady`) beside an
application that adds only pending jobs whose periods fit `horizon` (`AddsReady`): a job `k` in
every database the store may hold at a position after `n₀`, due by `horizon` there, is attempted at
some position, or is given up in every database the store may hold at a later position. -/
def AtLeastOnce {Q A W R D S E : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R]
    (cfg : Worker.Config R) (q : Queue W) (app : Handler Q A)
    (clients : Outside (Worker.AppIn Q A W R) (Worker.AppOut Q W) D) (dbcfg : Db.Config) (start : Db)
    (svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E) (event : Q → Option E)
    (ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx app.ids)) (fcfg : Process.FaultConfig) : Prop :=
  ∀ (r : Run cfg q app clients dbcfg start svc event ctxs fcfg), Fair r →
    ∀ (n₀ : Nat) (horizon : Int64) (k : Int64),
      StartReady q horizon start → AddsReady q horizon app →
      Fits cfg horizon → Steady r n₀ → Clock r n₀ horizon →
      StoreCommits r n₀ (min cfg.claim_ms cfg.jobs.lease_ms) → Answered r n₀ →
      Settled cfg q app ctxs k (storeAt r) n₀ →
      ∀ n, n₀ ≤ n → Committed q k (storeAt r n) → DueBy q horizon k (storeAt r n) →
        (∃ m, Attempted r k m) ∨ ∃ m, n ≤ m ∧ ∀ w ∈ (storeAt r m).worlds, givenUpIn q cfg.jobs k w.db

/-- **The worker satisfies the contract of jobs (`AtLeastOnce`).** -/
theorem worker_atLeastOnce {Q A W R D S E : Type}
    [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R]
    (cfg : Worker.Config R) (q : Queue W) (app : Handler Q A)
    (clients : Outside (Worker.AppIn Q A W R) (Worker.AppOut Q W) D) (dbcfg : Db.Config) (start : Db)
    (svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E) (event : Q → Option E)
    (ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx app.ids)) (fcfg : Process.FaultConfig) :
    AtLeastOnce cfg q app clients dbcfg start svc event ctxs fcfg := by
  intro r hfair n₀ horizon k hready hadds hfits hsteady hclock hcommits hanswered
    hsettled n hn hcomm hdue
  obtain ⟨salt₀, hsalt_pos, hsalt_post, hsalt_pre⟩ := hclock.2.2.2
  exact main_progress hready hadds hfair hfits hsteady hclock hsalt_pos hsalt_post hsalt_pre
    hcommits hanswered hsettled hn hcomm hdue

/-! ## Composition with an application's decision -/

/-- **Composition.** An application that keeps "where `X` holds, job `k` is in the table" (`I`)
and whose decision `X` holds in every database the store may hold at a position after `n₀`, beside
the worker: job `k` is attempted, or given up. -/
theorem decided_attempted {Q A W R D S E : Type}
    [DecidableEq Q] [DecidableEq A] [DecidableEq W] [DecidableEq R]
    {cfg : Worker.Config R} {q : Queue W} {app : Handler Q A}
    {clients : Outside (Worker.AppIn Q A W R) (Worker.AppOut Q W) D} {dbcfg : Db.Config} {start : Db}
    {svc : Rpc.Server S (Idempotent.Keyed Jobs.Run W) R E} {event : Q → Option E}
    {ctxs : Db.Call (Q ⊕ Req) → List (Handler.Ctx app.ids)} {fcfg : Process.FaultConfig}
    {I X : Db → Prop} {k : Int64} {horizon : Int64}
    (hready : StartReady q horizon start)
    (hadds : AddsReady q horizon app)
    (hI : Preserves (Worker.handler cfg q app) I) (hstart : I start)
    (hdecides : ∀ db, I db → X db → ∃ j ∈ q.jobs db, j.id = k)
    {r : Run cfg q app clients dbcfg start svc event ctxs fcfg} (hfair : Fair r)
    {n₀ : Nat} (hfits : Fits cfg horizon) (hsteady : Steady r n₀)
    (hclock : Clock r n₀ horizon) (hcommits : StoreCommits r n₀ (min cfg.claim_ms cfg.jobs.lease_ms))
    (hanswered : Answered r n₀) (hsettled : Settled cfg q app ctxs k (storeAt r) n₀) {n : Nat} (hn : n₀ ≤ n)
    (hX : ∀ w ∈ (storeAt r n).worlds, X w.db) (hdue : DueBy q horizon k (storeAt r n)) :
    (∃ m, Attempted r k m) ∨ ∃ m, n ≤ m ∧ ∀ w ∈ (storeAt r m).worlds, givenUpIn q cfg.jobs k w.db := by
  have hholds := holds_run hI hstart r n
  refine worker_atLeastOnce cfg q app clients dbcfg start svc event ctxs fcfg
    r hfair n₀ horizon k hready hadds hfits hsteady hclock hcommits hanswered hsettled
    n hn (fun w hw => hdecides w.db ?_ (hX w hw)) hdue
  exact hholds w hw w (Db.expand_self w _)

end Lanes.Db.Jobs.Contract
