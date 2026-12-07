/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Proofs.Charged

/-!
# An order is charged at most once

In every run of the shop's worker (`shopProcess`), under every environment model (lost, reordered
and repeated messages, crashes, and restarts of the process), beside any clients, `DbM.Store.outside`
running the shop's `DbM` transactions at any moment, and whatever the payment service does that its
model allows (answers late, never or `unknown`, refuses a repeat, reports a payment only by webhook,
late, twice or out of order), the service has made at most one payment for each order, counting
those it may have made without saying so (`charged_at_most_once`).

Also proves:
- Stripe answer classification (`classify_fatal`, `classify_rejected`),
- Webhook ownership and settlement (`hook?_create`, `hook?_other`, `hook?_named`, `settle_amount`),
- Schema migration safety (`first_keeps`),
- `Once.Keys` `*M` replay and payload-mismatch rejection (`placeOrder_idempotent`,
  `placeOrder_payload_mismatch`),
- Atomic `onChargeFinished` abort rollback (`onChargeFinished_atomic`).
-/

namespace Shop

open Lanes Lanes.Db Lanes.Db.DbM Lanes.Db.Jobs Lanes.Model

/-! ## At-most-once charging across all runs of `shopProcess` + `shopWorld` -/

private theorem world_expand_self {S E Q A : Type} [Tables S]
    [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]
    (exec : Q → TxnME S E A) (ctxs : Db.Call Q → List DbM.Store.CallCtx)
    (w : DbM.Store.World S E Q A) : ∀ n, w ∈ w.expand exec ctxs n
  | 0 => by simp [DbM.Store.World.expand]
  | _ + 1 => by simp [DbM.Store.World.expand]

private theorem world_effects_preserves (config : Config)
    (ctxs : Db.Call StoreReq → List DbM.Store.CallCtx)
    {w w' : DbM.Store.World ShopDb ShopError StoreReq StoreAns}
    (hI : ShopInv w.db)
    (hDone : ∀ id j, (id, Db.Outcome.ok (Sum.inr (Ans.claimed (some j)))) ∈ w.done →
      HasCharge j.run j.work w.db)
    (hmem : w' ∈ w.effects (execStore config) ctxs) :
    ShopInv w'.db ∧
    (∀ run work, HasCharge run work w.db → HasCharge run work w'.db) ∧
    (∀ id j, (id, Db.Outcome.ok (Sum.inr (Ans.claimed (some j)))) ∈ w'.done →
      HasCharge j.run j.work w'.db) := by
  unfold DbM.Store.World.effects at hmem
  rcases List.mem_append.mp hmem with h1 | h2
  · simp only [List.mem_flatMap, List.mem_map] at h1
    obtain ⟨c, _, ctx, _, rfl⟩ := h1
    cases hrun : DbM.Store.World.runAt (execStore config c.request) ctx w.db with
    | error e =>
      refine ⟨hI, fun _ _ h => h, fun id j hmem' => ?_⟩
      simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at hmem'
      rcases hmem' with hmem' | ⟨_, hEq⟩
      · exact hDone id j hmem'
      · cases hEq
    | ok res =>
      rcases res with ⟨a, db', n'⟩
      have hmemo := DbM.runMemo_eq_run (execStore config c.request) ctx.moment
        { next := ctx.baseId } 0 w.db (Nat.zero_le _)
      unfold DbM.Store.World.runAt at hrun
      rw [hrun] at hmemo
      obtain ⟨hK', hC', hMono, hClaimed⟩ :=
        DbM.wp_sound _ _ _ _ (execStore_preserves_all config c.request ctx.moment w.db hI.1 hI.2)
          _ 0 a db' n' hmemo.1.symm
      refine ⟨⟨hK', hC'⟩, hMono, fun id j hmem' => ?_⟩
      simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at hmem'
      rcases hmem' with hmem' | ⟨_, hEq⟩
      · exact hMono j.run j.work (hDone id j hmem')
      · cases hEq
        exact hClaimed j rfl
  · simp only [List.mem_flatMap, List.mem_filterMap] at h2
    obtain ⟨c, _, ctx, _, hstep⟩ := h2
    cases hrun : DbM.Store.World.runAt (execStore config c.request) ctx w.db with
    | error _ => simp [hrun] at hstep
    | ok res =>
      rcases res with ⟨a, db', n'⟩
      simp only [hrun, Option.some.injEq] at hstep
      subst hstep
      have hmemo := DbM.runMemo_eq_run (execStore config c.request) ctx.moment
        { next := ctx.baseId } 0 w.db (Nat.zero_le _)
      unfold DbM.Store.World.runAt at hrun
      rw [hrun] at hmemo
      obtain ⟨hK', hC', hMono, _⟩ :=
        DbM.wp_sound _ _ _ _ (execStore_preserves_all config c.request ctx.moment w.db hI.1 hI.2)
          _ 0 a db' n' hmemo.1.symm
      exact ⟨⟨hK', hC'⟩, hMono, fun id j hmem' => hMono j.run j.work (hDone id j hmem')⟩

private theorem world_expand_preserves (config : Config)
    (ctxs : Db.Call StoreReq → List DbM.Store.CallCtx) :
    ∀ (fuel : Nat) {w w' : DbM.Store.World ShopDb ShopError StoreReq StoreAns},
      ShopInv w.db →
      (∀ id j, (id, Db.Outcome.ok (Sum.inr (Ans.claimed (some j)))) ∈ w.done →
        HasCharge j.run j.work w.db) →
      w' ∈ w.expand (execStore config) ctxs fuel →
      ShopInv w'.db ∧
      (∀ run work, HasCharge run work w.db → HasCharge run work w'.db) ∧
      (∀ id j, (id, Db.Outcome.ok (Sum.inr (Ans.claimed (some j)))) ∈ w'.done →
        HasCharge j.run j.work w'.db)
  | 0, w, w', hI, hDone, hmem => by
    simp only [DbM.Store.World.expand, List.mem_singleton] at hmem
    subst hmem
    exact ⟨hI, fun _ _ h => h, hDone⟩
  | fuel + 1, w, w', hI, hDone, hmem => by
    simp only [DbM.Store.World.expand, List.mem_cons, List.mem_flatMap] at hmem
    rcases hmem with rfl | ⟨w₁, hw₁, hw'⟩
    · exact ⟨hI, fun _ _ h => h, hDone⟩
    · obtain ⟨hI₁, hMono₁, hDone₁⟩ := world_effects_preserves config ctxs hI hDone hw₁
      obtain ⟨hI₂, hMono₂, hDone₂⟩ := world_expand_preserves config ctxs fuel hI₁ hDone₁ hw'
      exact ⟨hI₂, fun run work hh => hMono₂ run work (hMono₁ run work hh), hDone₂⟩

private theorem world_answer_props {S E Q A : Type}
    [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]
    {w w' : DbM.Store.World S E Q A} {r : DbM.Store.Reply E A}
    (hmem : w' ∈ w.answer r) :
    w'.db = w.db ∧ (∀ d, d ∈ w'.done → d ∈ w.done) ∧
    (∀ a, r.outcome = .ok a → (r.id, Db.Outcome.ok a) ∈ w.done) := by
  unfold DbM.Store.World.answer at hmem
  cases hout : r.outcome with
  | ok a =>
    simp only [hout] at hmem
    split at hmem
    · next hcon =>
      simp only [List.mem_singleton] at hmem
      subst hmem
      refine ⟨rfl, fun d hd => List.mem_of_mem_erase hd, fun a' ha' => ?_⟩
      cases ha'
      simpa using hcon
    · cases hmem
  | aborted e =>
    simp only [hout] at hmem
    split at hmem
    · simp only [List.mem_singleton] at hmem
      subst hmem
      exact ⟨rfl, fun d hd => List.mem_of_mem_erase hd, fun _ h => by cases h⟩
    · cases hmem
  | failed why =>
    simp only [hout] at hmem
    split at hmem
    · simp only [List.mem_singleton] at hmem
      subst hmem
      exact ⟨rfl, fun _ h => h, fun _ h => by cases h⟩
    · split at hmem
      · simp only [List.mem_singleton] at hmem
        subst hmem
        exact ⟨rfl, fun _ h => h, fun _ h => by cases h⟩
      · cases hmem
  | unknown why =>
    simp only [hout] at hmem
    split at hmem
    · simp only [List.mem_singleton] at hmem
      subst hmem
      exact ⟨rfl, fun _ h => h, fun _ h => by cases h⟩
    · simp only [List.mem_singleton] at hmem
      subst hmem
      exact ⟨rfl, fun d hd => List.mem_of_mem_erase hd, fun _ h => by cases h⟩
    · split at hmem
      · simp only [List.mem_singleton] at hmem
        subst hmem
        exact ⟨rfl, fun _ h => h, fun _ h => by cases h⟩
      · cases hmem

private theorem shopService_allow_requests (maxDeliveries : Nat)
    {s s' : Rpc.State (Effects.Model Jobs.Run IntentId Payments.Status Charge)} {x : ShopIn}
    (h : (Rpc.outside shopRunPort (shopService maxDeliveries)).allow s x = some s') :
    Idempotent.requests s'.server = Idempotent.requests s.server := by
  simp only [Rpc.Port.outside] at h
  cases hin : shopRunPort.inEvent x with
  | none => simp [hin] at h
  | some ev =>
    simp only [hin] at h
    cases ev with
    | inl pair =>
      rcases pair with ⟨call, reply⟩
      simp only [Rpc.Server.toOutside] at h
      split at h
      · cases reply with
        | unknown =>
          simp only [Option.some.injEq] at h
          subst h; rfl
        | answer a =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨srv, hsrv, rfl⟩ := h
          simp only [shopService, Rpc.Server.read, Effects.service] at hsrv
          cases hm : Stripe.Answer.modelled a with
          | unknown =>
            simp only [hm, Option.some.injEq] at hsrv
            subst hsrv; rfl
          | answer a' =>
            simp only [hm, Idempotent.server] at hsrv
            split at hsrv
            · simp at hsrv
            · split at hsrv
              · cases hsrv; rfl
              · split at hsrv
                · simp at hsrv
                · split at hsrv
                  · simp at hsrv
                  · next slot hslot =>
                    split at hsrv
                    · split at hsrv
                      · cases hsrv; rfl
                      · simp at hsrv
                    · simp only [Option.map_eq_some_iff] at hsrv
                      obtain ⟨inner', _, rfl⟩ := hsrv
                      exact Idempotent.requests_set hslot inner'
      · simp at h
    | inr e =>
      simp only [Rpc.Server.toOutside, Option.map_eq_some_iff] at h
      obtain ⟨srv, hsrv, rfl⟩ := h
      simp only [shopService, Rpc.Server.read, Effects.service, Idempotent.server,
        Option.map_eq_some_iff] at hsrv
      obtain ⟨inner', _, rfl⟩ := hsrv
      rfl

private theorem shopService_observe_slots (maxDeliveries : Nat)
    (s : Rpc.State (Effects.Model Jobs.Run IntentId Payments.Status Charge)) (y : ShopOut)
    {slot : Idempotent.Slot Jobs.Run Charge (Payments.Answer IntentId)}
    (hmem : slot ∈ ((Rpc.outside shopRunPort (shopService maxDeliveries)).observe s y).server.slots) :
    slot ∈ s.server.slots ∨
    ∃ run lease dl, y = .inl (.run run lease dl slot.request) ∧ slot.key = some run := by
  simp only [Rpc.Port.outside] at hmem
  cases y with
  | inr c =>
    simp only [shopRunPort] at hmem
    exact Or.inl hmem
  | inl out =>
    cases out with
    | store c =>
      simp only [shopRunPort] at hmem
      exact Or.inl hmem
    | run run lease dl work =>
      simp only [shopRunPort, Rpc.Server.toOutside, shopService, Rpc.Server.read,
        Effects.service, Idempotent.server] at hmem
      split at hmem
      · exact Or.inl hmem
      · simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hmem | rfl
        · exact Or.inl hmem
        · exact Or.inr ⟨run, lease, dl, rfl, rfl⟩

private def AtMostOnceInv {D : Type}
    (pw : Process.World (Worker.State × Nat) ShopIn ShopOut)
    (d : DbM.Store.State ShopDb ShopError StoreReq StoreAns ×
      (D × Rpc.State (Effects.Model Jobs.Run IntentId Payments.Status Charge))) : Prop :=
  d.1.worlds ≠ [] ∧
  (∀ sw ∈ d.1.worlds, ShopInv sw.db ∧
    ∀ id j, (id, Db.Outcome.ok (Sum.inr (Ans.claimed (some j)))) ∈ sw.done →
      HasCharge j.run j.work sw.db) ∧
  (∀ r j, ShopIn.store r ∈ pw.inbox →
    r.outcome = Db.Outcome.ok (Sum.inr (Ans.claimed (some j))) →
    ∀ sw ∈ d.1.worlds, HasCharge j.run j.work sw.db) ∧
  (∀ run lease dl work, Sum.inl (Worker.Out.run run lease dl work) ∈ pw.outbox →
    ∀ sw ∈ d.1.worlds, HasCharge run work sw.db) ∧
  (∀ slot ∈ d.2.2.server.slots,
    ∃ run, slot.key = some run ∧ ∀ sw ∈ d.1.worlds, HasCharge run slot.request sw.db)

private theorem atMostOnceInv_step {D : Type} (clients : Outside ShopIn ShopOut D)
    (dbcfg : DbM.Store.Config) (config : Config) (maxDeliveries : Nat)
    (ctxs : Db.Call StoreReq → List DbM.Store.CallCtx) (fcfg : Process.FaultConfig)
    {pw pw' : Process.World (Worker.State × Nat) ShopIn ShopOut}
    {d d' : DbM.Store.State ShopDb ShopError StoreReq StoreAns ×
      (D × Rpc.State (Effects.Model Jobs.Run IntentId Payments.Status Charge))}
    {ev : Process.Event ShopIn ShopOut}
    (hInv : AtMostOnceInv pw d)
    (hstep : ((shopProcess config).withOutside
      (shopWorld clients dbcfg config ShopDb.empty maxDeliveries ctxs) fcfg).Tr (pw, d) ev (pw', d')) :
    AtMostOnceInv pw' d' := by
  obtain ⟨hne, hWorlds, hInbox, hOutbox, hSlots⟩ := hInv
  rcases hstep with ⟨hproc, hout⟩
  cases ev with
  | input x =>
    simp only [Process.stepWorld] at hproc
    split at hproc
    · simp only [Option.some.injEq] at hproc
      subst hproc
      simp only [Outside.seeEvent, shopWorld, Outside.combine] at hout
      cases hx : shopStorePort.replied x with
      | some r =>
        simp only [hx, Option.isSome_some, ↓reduceIte, Option.map_eq_some_iff] at hout
        obtain ⟨storeSt', hallow, rfl⟩ := hout
        have hxStore : x = .store r := by
          cases x with
          | store r' => simp only [shopStorePort, Option.some.injEq] at hx; subst hx; rfl
          | tick _ _ | ran _ _ _ | action _ => simp [shopStorePort] at hx
        subst hxStore
        simp only [DbM.Store.outside, shopStorePort, Option.bind_some, DbM.Store.State.allow] at hallow
        split at hallow
        · cases hallow
        · next hnotEmpty =>
          simp only [Option.some.injEq] at hallow
          subst hallow
          have hne' : (List.eraseDups (d.1.worlds.flatMap fun w =>
              (w.expand (execStore config) ctxs w.fuel).flatMap (·.answer r))) ≠ [] := by
            intro he; simp [he] at hnotEmpty
          have hstepW : ∀ sw' ∈ List.eraseDups (d.1.worlds.flatMap fun w =>
              (w.expand (execStore config) ctxs w.fuel).flatMap (·.answer r)),
              ∃ sw₀ ∈ d.1.worlds,
                ShopInv sw'.db ∧
                (∀ run work, HasCharge run work sw₀.db → HasCharge run work sw'.db) ∧
                (∀ id j, (id, Db.Outcome.ok (Sum.inr (Ans.claimed (some j)))) ∈ sw'.done →
                  HasCharge j.run j.work sw'.db) ∧
                (∀ j, r.outcome = Db.Outcome.ok (Sum.inr (Ans.claimed (some j))) →
                  HasCharge j.run j.work sw'.db) := by
            intro sw' hmem
            have hmem' := List.mem_eraseDups.mp hmem
            simp only [List.mem_flatMap] at hmem'
            obtain ⟨sw₀, hsw₀, sw₁, hsw₁, hans⟩ := hmem'
            obtain ⟨hI₀, hDone₀⟩ := hWorlds sw₀ hsw₀
            obtain ⟨hI₁, hMono₁, hDone₁⟩ := world_expand_preserves config ctxs sw₀.fuel hI₀ hDone₀ hsw₁
            obtain ⟨hdbEq, hDoneSub, hOkInDone⟩ := world_answer_props hans
            refine ⟨sw₀, hsw₀, hdbEq ▸ hI₁, fun run work hh => hdbEq ▸ hMono₁ run work hh,
              fun id j hd => hdbEq ▸ hDone₁ id j (hDoneSub _ hd), fun j hro => ?_⟩
            exact hdbEq ▸ hDone₁ r.id j (hOkInDone _ hro)
          refine ⟨hne', fun sw' hmem => ?_, fun r' j hin' hro' sw' hmem => ?_,
            fun run lease dl work hout' sw' hmem => ?_, fun slot hsl => ?_⟩
          · obtain ⟨_, _, hI', _, hDone', _⟩ := hstepW sw' hmem
            exact ⟨hI', hDone'⟩
          · obtain ⟨sw₀, hsw₀, _, hMono, _, hClaim⟩ := hstepW sw' hmem
            simp only [List.mem_append, List.mem_singleton, ShopIn.store.injEq] at hin'
            rcases hin' with hinOld | rfl
            · exact hMono j.run j.work (hInbox r' j hinOld hro' sw₀ hsw₀)
            · exact hClaim j hro'
          · obtain ⟨sw₀, hsw₀, _, hMono, _, _⟩ := hstepW sw' hmem
            exact hMono run work (hOutbox run lease dl work hout' sw₀ hsw₀)
          · obtain ⟨run, hkey, hhh⟩ := hSlots slot hsl
            refine ⟨run, hkey, fun sw' hmem => ?_⟩
            obtain ⟨sw₀, hsw₀, _, hMono, _, _⟩ := hstepW sw' hmem
            exact hMono run slot.request (hhh sw₀ hsw₀)
      | none =>
        simp only [hx, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          Option.map_eq_some_iff] at hout
        obtain ⟨ext', hext, rfl⟩ := hout
        have hNotStore : ∀ r', x ≠ .store r' := fun r' heq => by
          subst heq; simp [shopStorePort] at hx
        refine ⟨hne, hWorlds, fun r' j hin' hro' sw hsw => ?_, hOutbox, ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hin'
          rcases hin' with hinOld | hEq
          · exact hInbox r' j hinOld hro' sw hsw
          · exact absurd hEq.symm (hNotStore r')
        · simp only [shopExtOutside, Outside.combine] at hext
          split at hext
          · simp only [Option.map_eq_some_iff] at hext
            obtain ⟨_, _, rfl⟩ := hext
            exact hSlots
          · simp only [Option.map_eq_some_iff] at hext
            obtain ⟨rpc', hrpc, rfl⟩ := hext
            have hreq := shopService_allow_requests maxDeliveries hrpc
            intro slot hsl
            have hpair : (slot.key, slot.request) ∈ Idempotent.requests d.2.2.server := by
              rw [← hreq]
              exact List.mem_map.mpr ⟨slot, hsl, rfl⟩
            obtain ⟨slot₀, hsl₀, hkr⟩ := List.mem_map.mp hpair
            simp only [Prod.mk.injEq] at hkr
            obtain ⟨hk, hr⟩ := hkr
            obtain ⟨run, hkey₀, hhh⟩ := hSlots slot₀ hsl₀
            exact ⟨run, hk ▸ hkey₀, hr ▸ hhh⟩
    · simp at hproc
  | deliver x =>
    simp only [Outside.seeEvent, Option.some.injEq] at hout
    subst hout
    simp only [Process.stepWorld] at hproc
    split at hproc
    · simp at hproc
    · simp only [Option.map_eq_some_iff] at hproc
      obtain ⟨rest, hrem, rfl⟩ := hproc
      have hSub : x ∈ pw.inbox ∧ ∀ z ∈ rest, z ∈ pw.inbox := by
        split at hrem
        · split at hrem
          · next hmem =>
            simp only [Option.some.injEq] at hrem; subst hrem
            exact ⟨hmem, fun _ hz => List.mem_of_mem_erase hz⟩
          · simp at hrem
        · cases hin : pw.inbox with
          | nil => simp [hin] at hrem
          | cons hd tl =>
            simp only [hin] at hrem
            split at hrem
            · next heq =>
              simp only [beq_iff_eq] at heq; subst heq
              simp only [Option.some.injEq] at hrem; subst hrem
              exact ⟨by simp, fun _ hz => by simp [hz]⟩
            · simp at hrem
      refine ⟨hne, hWorlds, fun r' j hin' hro' sw hsw => hInbox r' j (hSub.2 _ hin') hro' sw hsw,
        fun run lease dl work hout' sw hsw => ?_, hSlots⟩
      simp only [List.mem_append] at hout'
      rcases hout' with houtOld | houtNew
      · exact hOutbox run lease dl work houtOld sw hsw
      · cases x with
        | tick now_ms salt =>
          simp only [shopProcess, List.mem_map, Sum.inl.injEq] at houtNew
          obtain ⟨out, houtM, rfl⟩ := houtNew
          obtain ⟨_, _, hmsg, _⟩ := Worker.stored_runs (cfg := config.worker) pw.state.1 (.tick now_ms salt) houtM
          cases hmsg
        | ran id lease' reply =>
          simp only [shopProcess, List.mem_map, Sum.inl.injEq] at houtNew
          obtain ⟨out, houtM, rfl⟩ := houtNew
          obtain ⟨_, _, hmsg, _⟩ := Worker.stored_runs (cfg := config.worker) pw.state.1 (.ran id lease' reply) houtM
          cases hmsg
        | action a =>
          simp only [shopProcess, List.mem_singleton] at houtNew
          cases houtNew
        | store r =>
          simp only [shopProcess] at houtNew
          split at houtNew
          · simp only [List.mem_map, Sum.inl.injEq] at houtNew
            obtain ⟨out, houtM, rfl⟩ := houtNew
            obtain ⟨rW, j, hmsg, hres, rfl, _, rfl⟩ := Worker.stored_runs (cfg := config.worker) pw.state.1
              (.store ⟨r.id / 2, workerOutcomeToResult r.outcome⟩) houtM
            cases hmsg
            have hro : r.outcome = Db.Outcome.ok (Sum.inr (Ans.claimed (some j))) := by
              cases hr : r.outcome with
              | ok a =>
                cases a with
                | inl _ => simp [hr, workerOutcomeToResult, Db.Outcome.mapError, Db.Outcome.toResult] at hres
                | inr ans =>
                  simp only [hr, workerOutcomeToResult, Db.Outcome.mapError, Db.Outcome.toResult,
                    Db.Result.committed.injEq] at hres
                  rw [hres]
              | aborted _ => simp [hr, workerOutcomeToResult, Db.Outcome.mapError, Db.Outcome.toResult] at hres
              | failed _ => simp [hr, workerOutcomeToResult, Db.Outcome.mapError, Db.Outcome.toResult] at hres
              | unknown _ => simp [hr, workerOutcomeToResult, Db.Outcome.mapError, Db.Outcome.toResult] at hres
            exact hInbox r j hSub.1 hro sw hsw
          · simp at houtNew
  | output y =>
    simp only [Outside.seeEvent, Option.some.injEq] at hout
    subst hout
    simp only [Process.stepWorld] at hproc
    cases houtb : pw.outbox with
    | nil => simp [houtb] at hproc
    | cons z rest =>
      simp only [houtb] at hproc
      split at hproc
      · next heq =>
        simp only [beq_iff_eq] at heq; subst heq
        simp only [Option.some.injEq] at hproc; subst hproc
        have hyIn : z ∈ pw.outbox := by simp [houtb]
        have hStoreObs : ∀ sw' ∈ (DbM.Store.outside dbcfg (execStore config) ShopDb.empty
            shopStorePort ctxs).observe d.1 z |>.worlds,
            ∃ sw ∈ d.1.worlds, sw'.db = sw.db ∧ sw'.done = sw.done := by
          intro sw' hsw'
          simp only [DbM.Store.outside] at hsw'
          cases hc : shopStorePort.call z with
          | none =>
            simp only [hc] at hsw'
            exact ⟨sw', hsw', rfl, rfl⟩
          | some c =>
            simp only [hc, DbM.Store.State.observe, List.mem_map] at hsw'
            obtain ⟨sw, hsw, rfl⟩ := hsw'
            refine ⟨sw, hsw, ?_, ?_⟩ <;> (unfold DbM.Store.World.send; split <;> rfl)
        have hne' : ((DbM.Store.outside dbcfg (execStore config) ShopDb.empty
            shopStorePort ctxs).observe d.1 z).worlds ≠ [] := by
          simp only [DbM.Store.outside]
          cases hc : shopStorePort.call z with
          | none => exact hne
          | some c =>
            simp only [DbM.Store.State.observe, ne_eq, List.map_eq_nil_iff]
            exact hne
        refine ⟨hne', fun sw' hsw' => ?_, fun r j hin hro sw' hsw' => ?_,
          fun run lease dl work hout' sw' hsw' => ?_, fun slot hsl => ?_⟩
        · obtain ⟨sw, hsw, hdb, hdn⟩ := hStoreObs sw' hsw'
          rw [hdb, hdn]; exact hWorlds sw hsw
        · obtain ⟨sw, hsw, hdb, _⟩ := hStoreObs sw' hsw'
          rw [hdb]; exact hInbox r j hin hro sw hsw
        · obtain ⟨sw, hsw, hdb, _⟩ := hStoreObs sw' hsw'
          rw [hdb]; exact hOutbox run lease dl work (by simp [houtb, hout']) sw hsw
        · simp only [shopWorld, Outside.combine, shopExtOutside] at hsl
          rcases shopService_observe_slots maxDeliveries d.2.2 z hsl with hslOld | ⟨run, lease, dl, rfl, hkey⟩
          · obtain ⟨run, hkey, hhh⟩ := hSlots slot hslOld
            refine ⟨run, hkey, fun sw' hsw' => ?_⟩
            obtain ⟨sw, hsw, hdb, _⟩ := hStoreObs sw' hsw'
            rw [hdb]; exact hhh sw hsw
          · refine ⟨run, hkey, fun sw' hsw' => ?_⟩
            obtain ⟨sw, hsw, hdb, _⟩ := hStoreObs sw' hsw'
            rw [hdb]; exact hOutbox run lease dl slot.request hyIn sw hsw
      · simp at hproc
  | crash =>
    simp only [Outside.seeEvent, Option.some.injEq] at hout
    subst hout
    simp only [Process.stepWorld] at hproc
    split at hproc
    · simp only [Option.some.injEq] at hproc
      subst hproc
      refine ⟨hne, hWorlds, fun r j hin hro sw hsw => ?_, fun run lease dl work hout' sw hsw => ?_, hSlots⟩
      · dsimp only at hin
        split at hin
        · cases hin
        · exact hInbox r j hin hro sw hsw
      · dsimp only at hout'
        split at hout'
        · cases hout'
        · exact hOutbox run lease dl work hout' sw hsw
    · simp at hproc
  | restart =>
    simp only [Outside.seeEvent, Option.some.injEq] at hout
    subst hout
    simp only [Process.stepWorld] at hproc
    split at hproc
    · simp only [Option.some.injEq] at hproc
      subst hproc
      refine ⟨hne, hWorlds, hInbox, fun run lease dl work hout' sw hsw => ?_, hSlots⟩
      simp only [shopProcess, List.append_nil] at hout'
      exact hOutbox run lease dl work hout' sw hsw
    · simp at hproc

private theorem atMostOnceInv_init {D : Type} (clients : Outside ShopIn ShopOut D)
    (dbcfg : DbM.Store.Config) (config : Config) (maxDeliveries : Nat)
    (ctxs : Db.Call StoreReq → List DbM.Store.CallCtx) :
    AtMostOnceInv (Process.World.init (shopProcess config))
      (shopWorld clients dbcfg config ShopDb.empty maxDeliveries ctxs).init := by
  refine ⟨by simp [shopWorld, Outside.combine, DbM.Store.outside], ?_, ?_, ?_, ?_⟩
  · intro sw hsw
    simp only [shopWorld, Outside.combine, DbM.Store.outside, List.mem_singleton] at hsw
    subst hsw
    exact ⟨shopInv_empty, fun _ _ h => by cases h⟩
  · intro _ _ h; cases h
  · intro _ _ _ _ h; cases h
  · intro slot hsl
    simp [shopWorld, Outside.combine, shopExtOutside, Rpc.Port.outside, Rpc.Server.toOutside,
      shopService, Rpc.Server.read, Effects.service, Idempotent.server] at hsl

theorem count_le {α : Type} (l : List α) (key : α → Option Jobs.Run) (p : α → Bool)
    (hnd : (l.filterMap key).Nodup) (hsame : ∀ a ∈ l, ∀ b ∈ l, p a → p b → key a = key b)
    (hsome : ∀ a ∈ l, p a → (key a).isSome) : (l.filter p).length ≤ 1 := by
  cases h : l.filter p with
  | nil => simp
  | cons a rest =>
    have ha : a ∈ l.filter p := h ▸ List.mem_cons_self
    obtain ⟨hal, hpa⟩ := List.mem_filter.mp ha
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (hsome a hal hpa)
    have heq : l.filter p = (l.filter fun x => key x == some k).filter p := by
      rw [List.filter_filter]
      refine List.filter_congr fun x hx => ?_
      by_cases hpx : p x
      · simp [hpx, hsame x hx a hal hpx hpa, hk]
      · simp [hpx]
    rw [← h, heq]
    exact Nat.le_trans (List.length_filter_le _ _) (Worker.filter_key_le l hnd k)

/-- **An order is charged at most once.** In every run of the shop worker under every fault
configuration, process restarts included, beside any clients, `DbM.Store.outside` running the
shop's transactions, and the payment service's model, the service has made at most one payment for
each order, seen or not. -/
theorem charged_at_most_once {D : Type} (clients : Outside ShopIn ShopOut D)
    (dbcfg : DbM.Store.Config) (config : Config) (maxDeliveries : Nat)
    (ctxs : Db.Call StoreReq → List DbM.Store.CallCtx) (fcfg : Process.FaultConfig)
    {evs : List (Process.Event ShopIn ShopOut)}
    {pw : Process.World (Worker.State × Nat) ShopIn ShopOut}
    {d : DbM.Store.State ShopDb ShopError StoreReq StoreAns ×
      (D × Rpc.State (Effects.Model Jobs.Run IntentId Payments.Status Charge))}
    (hrun : ((shopProcess config).withOutside
      (shopWorld clients dbcfg config ShopDb.empty maxDeliveries ctxs) fcfg).MTr
      (Process.World.init (shopProcess config),
        (shopWorld clients dbcfg config ShopDb.empty maxDeliveries ctxs).init) evs (pw, d))
    (order : Int64) : chargesFor d.2.2 order ≤ 1 := by
  have hInv : AtMostOnceInv pw d := by
    have hreach : ∀ s₁ s₂ evs,
        ((shopProcess config).withOutside
          (shopWorld clients dbcfg config ShopDb.empty maxDeliveries ctxs) fcfg).MTr s₁ evs s₂ →
        AtMostOnceInv s₁.1 s₁.2 → AtMostOnceInv s₂.1 s₂.2 := by
      intro s₁ s₂ evs htr
      induction htr with
      | refl => intro h; exact h
      | step hst _ ih => intro h; exact ih (atMostOnceInv_step clients dbcfg config maxDeliveries ctxs fcfg h hst)
    exact hreach _ _ _ hrun (atMostOnceInv_init clients dbcfg config maxDeliveries ctxs)
  obtain ⟨hne, hWorlds, _, _, hSlots⟩ := hInv
  obtain ⟨sw, hsw⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨⟨hK, _⟩, _⟩ := hWorlds sw hsw
  have hd := Process.withOutside_trace_after hrun
  have hrpc := (Outside.after_combine _ _ _ (Outside.after_combine _ _ _ hd).2).2
  change (shopRunPort.outside ((Effects.service Payments.lifecycle maxDeliveries).read
    Stripe.Answer.modelled)).after _ = some d.2.2 at hrpc
  rw [Rpc.Port.outside_read] at hrpc
  have hnd : (d.2.2.server.slots.filterMap (·.key)).Nodup :=
    Idempotent.keys_nodup _ _ _ hrpc
  unfold chargesFor
  refine count_le _ (fun s : Idempotent.Slot Jobs.Run Charge (Payments.Answer IntentId) => s.key)
    (fun s => s.request.order == order) hnd ?_ ?_
  · intro a ha b hb hpa hpb
    have hoa : a.request.order = order := by simpa using hpa
    have hob : b.request.order = order := by simpa using hpb
    obtain ⟨ra, hka, hha⟩ := hSlots a ha
    obtain ⟨rb, hkb, hhb⟩ := hSlots b hb
    obtain ⟨rawA, jA, hgetA, hdecA, hidA, hworkA, hrunsA⟩ := hha sw hsw
    obtain ⟨rawB, jB, hgetB, hdecB, hidB, hworkB, hrunsB⟩ := hhb sw hsw
    have hordA : ra.job = order := by
      have h1 := ((hK ra.job rawA hgetA).2 jA hdecA).2.2
      rw [hworkA, hoa] at h1
      exact h1.symm
    have hordB : rb.job = order := by
      have h1 := ((hK rb.job rawB hgetB).2 jB hdecB).2.2
      rw [hworkB, hob] at h1
      exact h1.symm
    have hjobEq : ra.job = rb.job := hordA.trans hordB.symm
    rw [hjobEq, hgetB, Option.some.injEq] at hgetA
    subst hgetA
    rw [hdecB, Option.some.injEq] at hdecA
    subst hdecA
    have hrunEq : ra = rb := by
      cases ra; cases rb
      simp only [Jobs.Run.mk.injEq] at hjobEq ⊢
      exact ⟨hjobEq, hrunsA.symm.trans hrunsB⟩
    rw [hka, hkb, hrunEq]
  · intro a ha _
    obtain ⟨ra, hka, _⟩ := hSlots a ha
    simp [hka]

/-! ## A charge failed at once -/

/-- A charge is failed at once only when Stripe rejected it, with a status other than `429`:
never after a repeat refused or an answer that leaves the payment uncertain. Its note is the
status and Stripe's code. -/
theorem classify_fatal {a : Stripe.Answer} {why : String} (h : classify a = .fatal why) :
    ∃ status code, a = .rejected status code ∧ status ≠ 429 ∧ why = s!"{status} {code}" := by
  cases a with
  | rejected status code =>
    simp only [classify] at h
    split at h
    · cases h
    · next hs => exact ⟨status, code, rfl, hs, by cases h; rfl⟩
  | made | refused | uncertain => cases h

/-- A rejection other than a `429` fails the charge at once. -/
theorem classify_rejected (status : Nat) (code : String) (h : status ≠ 429) :
    classify (.rejected status code) = .fatal s!"{status} {code}" := by
  simp [classify, h]

/-! ## A webhook is the shop's own -/

/-- A webhook about the payment this shop made for a charge names that charge: the order and
when it was placed by the payment's metadata, the amount by the payment's. -/
theorem hook?_create (config : Config) (c : Charge) (h : 0 ≤ c.amount) (intent : String)
    (status : Payments.Status) :
    config.hook? ⟨intent, status, (config.create c).amount, (config.create c).metadata⟩
      = some ⟨intent, status, c⟩ := by
  simp [Config.hook?, Config.charge?, Config.create, List.lookup, Payload.decode_encode (p := Payload.int64),
    Int64.ofNat_toNatClampNeg _ h]

/-- A webhook about a payment another shop of the account made says nothing to this one. -/
theorem hook?_other (config other : Config) (hne : other.name ≠ config.name) (c : Charge)
    (intent : String) (status : Payments.Status) :
    config.hook? ⟨intent, status, (other.create c).amount, (other.create c).metadata⟩ = none := by
  have : other.name.val ≠ config.name.val := fun h => hne (Subtype.ext h)
  simp [Config.hook?, Config.charge?, Config.create, this]

/-- A webhook the shop takes is about a payment that carries the shop's name. -/
theorem hook?_named {config : Config} {e : Stripe.Event} {w : Webhook} (h : config.hook? e = some w) :
    e.metadata.lookup "shop" = some config.name.val ∧ w.id = e.intent ∧ w.state = e.status ∧
      w.params.amount = Int64.ofNat e.amount := by
  simp only [Config.hook?, Config.charge?, Option.map_eq_some_iff] at h
  obtain ⟨c, hc, rfl⟩ := h
  split at hc
  · next hname =>
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨_, _, _, _, rfl⟩ := hc
    exact ⟨hname, rfl, rfl, rfl⟩
  · simp at hc

/-- A webhook changes an order only of its payment's amount, and keeps its id and amount unchanged. -/
theorem settle_amount {o o' : Order} {amount : Int64} {status : Payments.Status}
    {intentId : Option String} (h : settle o amount status intentId = some o') :
    o.amount = amount ∧ o'.id = o.id ∧ o'.amount = o.amount := by
  unfold settle at h
  split at h
  · next ha =>
    refine ⟨ha, ?_⟩
    split at h <;> (try split at h) <;> simp_all <;> (subst h; exact ⟨rfl, rfl⟩)
  · simp at h

/-! ## Schema migration, idempotency replay / payload mismatch, and atomic `onFinish` -/

/-- The initial migration creates `ShopDb.schema` with every table empty, and `ShopDb.empty`
satisfies `AllKeyed ∧ Charged`. -/
theorem first_keeps :
    first.schema [] = ShopDb.schema ∧
    (∀ t ∈ ShopDb.schema, (first.apply (Db.empty [])).rows t.name = []) ∧
    ShopInv ShopDb.empty := by
  refine ⟨by decide, ?_, shopInv_empty⟩
  intro t ht
  simp only [ShopDb.schema, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> decide

private theorem dbm_run_bind {eff : Effect} {S E α β : Type} [Tables S] :
    (t : DbM eff S E α) → (f : α → DbM eff S E β) → (m : Moment) → (ids : Nat → Int64) →
    (i : Nat) → (db : S) →
    (DbM.bind t f).run m ids i db =
      match t.run m ids i db with
      | .error e => .error e
      | .ok (a, db', i') => (f a).run m ids i' db'
  | .pure _, _, _, _, _, _ => rfl
  | .abort _, _, _, _, _, _ => rfl
  | .moment k, f, m, ids, i, db => dbm_run_bind (k m) f m ids i db
  | .freshIdK _ k, f, m, ids, i, db => dbm_run_bind (k (ids i)) f m ids (i + 1) db
  | .read op k, f, m, ids, i, db => dbm_run_bind (k (op.eval db)) f m ids i db
  | .write _ op k, f, m, ids, i, db => dbm_run_bind (k (op.eval db).1) f m ids i (op.eval db).2
  | .bothK _ l r k, f, m, ids, i, db => by
    simp only [DbM.bind, DbM.run]
    cases hl : l.run m ids i db with
    | error e => rfl
    | ok resl =>
      rcases resl with ⟨a, db₁, i₁⟩
      simp only []
      cases hr' : r.run m ids i₁ db₁ with
      | error e => simp only []
      | ok resr =>
        rcases resr with ⟨b, db₂, i₂⟩
        exact dbm_run_bind (k (a, b)) f m ids i₂ db₂

/-- Replaying `placeOrder` under the same idempotency key and `(order, amount)` returns the
recorded `Reply` without mutating the database. -/
theorem placeOrder_idempotent (key : String) (order amount : Int64)
    (m m' : Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : ShopDb} {r : Reply}
    (h : (placeOrder key order amount).run m ids i db = .ok (r, db', i')) :
    (placeOrder key order amount).run m' ids' i₂ db' = .ok (r, db', i₂) := by
  unfold placeOrder at h ⊢
  rw [DbM.bind_eq, dbm_run_bind] at h ⊢
  cases h1 : (placed.onceM ShopDb.placedRef key (placeHash order amount)
      (do let now_ms ← DbM.nowMs; addOrder now_ms order amount)
      (.keyPayloadMismatch key)).run m ids i db with
  | error e => simp [h1] at h
  | ok res =>
    rcases res with ⟨added, db₁, i₁⟩
    simp only [h1, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hrep := placed.onceM_replay ShopDb.placedRef (fun _ => rfl) key (placeHash order amount)
      (do let now_ms ← DbM.nowMs; addOrder now_ms order amount)
      (do let now_ms ← DbM.nowMs; addOrder now_ms order amount)
      (ShopError.keyPayloadMismatch key) (ShopError.keyPayloadMismatch key) m m' ids ids' i i₁ i₂ h1
    simp [hrep, DbM.pure_eq, DbM.run]

/-- Reusing an `Idempotency-Key` with a different `(order', amount')` whose `placeHash` differs
aborts with `ShopError.keyPayloadMismatch key`. -/
theorem placeOrder_payload_mismatch (key : String) (order amount order' amount' : Int64)
    (hne : placeHash order' amount' ≠ placeHash order amount)
    (m m' : Moment) (ids ids' : Nat → Int64) (i i' i₂ : Nat) {db db' : ShopDb} {r : Reply}
    (h : (placeOrder key order amount).run m ids i db = .ok (r, db', i')) :
    (placeOrder key order' amount').run m' ids' i₂ db' = .error (.keyPayloadMismatch key) := by
  unfold placeOrder at h ⊢
  rw [DbM.bind_eq, dbm_run_bind] at h ⊢
  cases h1 : (placed.onceM ShopDb.placedRef key (placeHash order amount)
      (do let now_ms ← DbM.nowMs; addOrder now_ms order amount)
      (.keyPayloadMismatch key)).run m ids i db with
  | error e => simp [h1] at h
  | ok res =>
    rcases res with ⟨added, db₁, i₁⟩
    simp only [h1, DbM.pure_eq, DbM.run, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have hmis := placed.onceM_mismatch ShopDb.placedRef (fun _ => rfl) key
      (placeHash order amount) (placeHash order' amount') hne
      (do let now_ms ← DbM.nowMs; addOrder now_ms order amount)
      (do let now_ms ← DbM.nowMs; addOrder now_ms order' amount')
      (ShopError.keyPayloadMismatch key) (ShopError.keyPayloadMismatch key) m m' ids ids' i i₁ i₂ h1
    simp [hmis]

/-- Atomic `onFinish` saga rollback: if `onChargeFinished` aborts with `e`, the enclosing
`finishWithM` transaction aborts with `e` so neither the job row nor the order commits partially. -/
theorem onChargeFinished_atomic (config : Config) (id lease now_ms : Int64) (v : Verdict)
    (m : Moment) (ids : Nat → Int64) (i : Nat) (db : ShopDb) {raw : JobRow} {j : Job Charge}
    {e : ShopError}
    (hget : db.charges.get id = some raw)
    (hdec : charges.decodeJobRow raw = some j)
    (hmatch : j.status = .pending ∧ j.lease = lease)
    (hid : j.id = id)
    (hadmit : charges.table.admits (JobRow.toRow (charges.encodeJobRow (config.jobs.finished now_ms j v))) = true)
    (hclash : ShopDb.chargesRef.clashes db.charges (charges.encodeJobRow (config.jobs.finished now_ms j v)) = false)
    (habort : (onChargeFinished config j v).run m ids i
      { db with charges := (db.charges.update id (fun _ => charges.encodeJobRow (config.jobs.finished now_ms j v))).2 } =
      .error e) :
    (charges.finishWithM ShopDb.chargesRef config.jobs (onChargeFinished config) id lease now_ms v).run m ids i db =
      .error e :=
  charges.finishWithM_abort ShopDb.chargesRef (fun _ => rfl) config.jobs (onChargeFinished config)
    id lease now_ms v m ids i db hget hdec hmatch hid hadmit hclash habort

end Shop
