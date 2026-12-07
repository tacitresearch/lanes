/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.DbMModel
public import Lanes.Db.DbMSound

/-!
# Store-level all-runs invariant theorems for `DbM`

Bridges per-command `DbM.wp` proofs (`DbM.CmdPreserves`) to:
- `DbM.Store.invariant`: `I` holds in EVERY database state reachable by `Store.spec h initDb`
  across arbitrary interleaved commands, serialization retries/failures, typed aborts, lost
  `COMMIT`s (`Outcome.unknown`), and crashes/restarts.
- `DbM.Store.invariant_sql`: combining `DbM.Store.invariant` with `DbM.runViaSql_eq_run`, `I`
  and schema representation `Rep` hold in EVERY raw SQL database state reachable by
  `Store.sqlSpec h initRaw` executing transactions purely via `DbM.runViaSql`.
- `DbM.Store.outside_invariant`: `I` holds in EVERY world the executable `Store.outside` model
  may hold after any accepted trace (and across all `expand` worlds of pending/lost calls).
-/

@[expose] public section

namespace Lanes.Db.DbM

open Lanes.Model

namespace Store

theorem leanExec_ok {S E : Type} [Tables S] {Cmd : Type → Type} {h : CmdHandlerE S E Cmd}
    {R : Type} {cmd : Cmd R} {m : Moment} {ids : Nat → Int64} {db db' : S} {a : R}
    (hexec : leanExec h cmd m ids db = some (.ok (a, db'))) :
    ∃ n, (h.run cmd).run m ids 0 db = .ok (a, db', n) := by
  simp only [leanExec, Option.some.injEq] at hexec
  cases hrun : (h.run cmd).run m ids 0 db with
  | error e => rw [hrun] at hexec; cases hexec
  | ok res =>
    rcases res with ⟨a', db'', n⟩
    rw [hrun] at hexec
    cases hexec
    exact ⟨n, rfl⟩

/-- **Store-level all-runs invariant theorem (`DbM`).**
If `I initDb` and every command of `h : CmdHandlerE S E Cmd` preserves `I` (`CmdPreserves h.run I`),
then `I` holds in EVERY database state `Store.spec h initDb` can reach across arbitrary interleaved
commands, retries/failures, typed aborts, lost `COMMIT`s (taking effect late or never), and
crashes/restarts. -/
theorem invariant {S E : Type} [Tables S] {Cmd : Type → Type}
    {h : CmdHandlerE S E Cmd} {initDb : S} {I : S → Prop}
    (hinit : I initDb) (hpres : CmdPreserves h.run I) :
    (Store.spec h initDb).Invariant (fun w => I w.db) := by
  apply Spec.Invariant.of_inductive
  · intro w hw
    subst hw
    exact hinit
  · intro w ev w' hI hstep
    cases hstep with
    | send _ _ => exact hI
    | commitPending _ hexec =>
      obtain ⟨n, hrun⟩ := leanExec_ok hexec
      exact DbM.wp_sound _ _ _ _ (hpres _ _ _ hI) _ _ _ _ _ hrun
    | abortPending _ _ => exact hI
    | failPending _ => exact hI
    | losePending _ => exact hI
    | commitLost _ hexec =>
      obtain ⟨n, hrun⟩ := leanExec_ok hexec
      exact DbM.wp_sound _ _ _ _ (hpres _ _ _ hI) _ _ _ _ _ hrun
    | dropLost _ => exact hI
    | deliver _ => exact hI
    | loseReply _ => exact hI
    | crash _ _ => exact hI

/-- The typed snapshot whose database the raw snapshot's database stores, with the same calls in
flight. -/
def Stores {S E : Type} [Tables S] {Cmd : Type → Type}
    (raw : Snapshot Db E Cmd) (w : Snapshot S E Cmd) : Prop :=
  Tables.Rep w.db raw.db ∧ raw.pending = w.pending ∧ raw.done = w.done ∧ raw.lost = w.lost
    ∧ raw.crashes = w.crashes

/-- What SQL commits, `DbM.run` commits, on the state the raw database stores. -/
theorem leanExec_of_sqlExec_ok {S E : Type} [Tables S] {Cmd : Type → Type}
    {h : CmdHandlerE S E Cmd} {R : Type} {cmd : Cmd R} {m : Moment} {ids : Nat → Int64} {s : S}
    {raw raw' : Db} {a : R} (hr : Tables.Rep s raw)
    (hexec : sqlExec h cmd m ids raw = some (.ok (a, raw'))) :
    ∃ s', leanExec h cmd m ids s = some (.ok (a, s')) ∧ Tables.Rep s' raw' := by
  unfold sqlExec at hexec
  unfold leanExec
  cases hsql : (h.run cmd).runViaSql m ids 0 raw with
  | ok res =>
    rcases res with ⟨a', raw'', n⟩
    rw [hsql] at hexec
    cases hexec
    obtain ⟨s', hrun, hr'⟩ := DbM.run_of_runViaSql_ok hr hsql
    exact ⟨s', by simp [hrun, Except.map], hr'⟩
  | error err => rw [hsql] at hexec; cases err <;> cases hexec

/-- A typed abort of the SQL run is the typed abort of `DbM.run`. -/
theorem leanExec_of_sqlExec_error {S E : Type} [Tables S] {Cmd : Type → Type}
    {h : CmdHandlerE S E Cmd} {R : Type} {cmd : Cmd R} {m : Moment} {ids : Nat → Int64} {s : S}
    {raw : Db} {e : E} (hr : Tables.Rep s raw)
    (hexec : sqlExec h cmd m ids raw = some (.error e)) :
    leanExec h cmd m ids s = some (.error e) := by
  unfold sqlExec at hexec
  unfold leanExec
  cases hsql : (h.run cmd).runViaSql m ids 0 raw with
  | ok res => rw [hsql] at hexec; cases hexec
  | error err =>
    rw [hsql] at hexec
    cases err with
    | aborted e' =>
      cases hexec
      simp [DbM.run_of_runViaSql_aborted hr hsql, Except.map]
    | sql _ => cases hexec

/-- The store running SQL refines the store running `DbM.run`: every raw snapshot it reaches
stores a typed snapshot `Store.spec` reaches. -/
theorem sqlSpec_refines {S E : Type} [Tables S] {Cmd : Type → Type}
    (h : CmdHandlerE S E Cmd) {initDb : S} {initRaw : Db} (hinit : Tables.Rep initDb initRaw) :
    Refines (Store.sqlSpec h initRaw) (Store.spec h initDb) Stores where
  init raw hraw := by
    subst hraw
    exact ⟨{ db := initDb }, rfl, hinit, rfl, rfl, rfl, rfl⟩
  step raw w ev raw' hR hstep := by
    obtain ⟨hrep, hp, hd, hl, hc⟩ := hR
    cases hstep with
    | send id cmd =>
      refine ⟨[_], _, .single (.send id cmd), ?_⟩
      exact ⟨hrep, by simp [hp], hd, hl, hc⟩
    | commitPending hrem hexec =>
      obtain ⟨s', hlean, hrep'⟩ := leanExec_of_sqlExec_ok hrep hexec
      refine ⟨[_], _, .single (.commitPending (hp ▸ hrem) hlean), ?_⟩
      exact ⟨hrep', rfl, by simp [hd], hl, hc⟩
    | abortPending hrem hexec =>
      have hlean := leanExec_of_sqlExec_error hrep hexec
      refine ⟨[_], _, .single (.abortPending (hp ▸ hrem) hlean), ?_⟩
      exact ⟨hrep, rfl, by simp [hd], hl, hc⟩
    | @failPending _ _ _ why _ hrem =>
      refine ⟨[_], _, .single (.failPending (why := why) (hp ▸ hrem)), ?_⟩
      exact ⟨hrep, rfl, hd, hl, hc⟩
    | losePending hrem =>
      refine ⟨[_], _, .single (.losePending (hp ▸ hrem)), ?_⟩
      exact ⟨hrep, rfl, hd, by simp [hl], hc⟩
    | commitLost hrem hexec =>
      obtain ⟨s', hlean, hrep'⟩ := leanExec_of_sqlExec_ok hrep hexec
      refine ⟨[_], _, .single (.commitLost (hl ▸ hrem) hlean), ?_⟩
      exact ⟨hrep', hp, hd, rfl, hc⟩
    | dropLost hrem =>
      refine ⟨[_], _, .single (.dropLost (hl ▸ hrem)), ?_⟩
      exact ⟨hrep, hp, hd, rfl, hc⟩
    | deliver hrem =>
      refine ⟨[_], _, .single (.deliver (hd ▸ hrem)), ?_⟩
      exact ⟨hrep, hp, rfl, hl, hc⟩
    | loseReply hrem =>
      refine ⟨[_], _, .single (.loseReply (hd ▸ hrem)), ?_⟩
      exact ⟨hrep, hp, rfl, hl, hc⟩
    | crash inFlightLost hmem =>
      refine ⟨[_], _, .single (.crash inFlightLost (hp ▸ hmem)), ?_⟩
      exact ⟨hrep, rfl, rfl, by simp [hl], by simp [hc]⟩

/-- **End-to-end SQL store-level all-runs invariant theorem.**
If the raw database `initRaw` stores `initDb`, `I initDb`, and every command of `h` preserves `I`
(`CmdPreserves h.run I`), then every raw database `Store.sqlSpec h initRaw` reaches (running every
transaction by `DbM.runViaSql` across arbitrary concurrency, retries, refusals, aborts, lost
commits, and crashes) stores a typed state satisfying `I`. -/
theorem invariant_sql {S E : Type} [Tables S] {Cmd : Type → Type}
    {h : CmdHandlerE S E Cmd} {initDb : S} {initRaw : Db} {I : S → Prop}
    (hrep : Tables.Rep initDb initRaw) (hinit : I initDb) (hpres : CmdPreserves h.run I) :
    (Store.sqlSpec h initRaw).Invariant (fun w => ∃ s : S, Tables.Rep s w.db ∧ I s) :=
  ((sqlSpec_refines h hrep).preserves_invariant (invariant hinit hpres)).mono
    fun _ ⟨w, hR, hI⟩ => ⟨w.db, hR.1, hI⟩

/-! ## Executable `Store.outside` all-worlds invariant theorem -/

private theorem world_effects_invariant {S E Q A : Type} [Tables S]
    [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]
    {exec : Q → TxnME S E A} {ctxs : Call Q → List CallCtx} {I : S → Prop}
    (hpres : ∀ q m db, I db → (exec q).wp (fun _ db' => I db') m db)
    {w w' : World S E Q A} (hI : I w.db) (hmem : w' ∈ w.effects exec ctxs) :
    I w'.db := by
  unfold World.effects at hmem
  rcases List.mem_append.mp hmem with h1 | h2
  · simp only [List.mem_flatMap, List.mem_map] at h1
    obtain ⟨c, _, ctx, _, rfl⟩ := h1
    cases hrun : World.runAt (exec c.request) ctx w.db with
    | error _ => exact hI
    | ok res =>
      rcases res with ⟨a, db', n'⟩
      dsimp only
      have hmemo := DbM.runMemo_eq_run (exec c.request) ctx.moment { next := ctx.baseId } 0 w.db (Nat.zero_le _)
      unfold World.runAt at hrun
      rw [hrun] at hmemo
      exact DbM.wp_sound _ _ _ _ (hpres c.request ctx.moment w.db hI) _ 0 a db' n' hmemo.1.symm
  · simp only [List.mem_flatMap, List.mem_filterMap] at h2
    obtain ⟨c, _, ctx, _, hstep⟩ := h2
    cases hrun : World.runAt (exec c.request) ctx w.db with
    | error _ => simp [hrun] at hstep
    | ok res =>
      rcases res with ⟨a, db', n'⟩
      simp only [hrun, Option.some.injEq] at hstep
      subst hstep
      have hmemo := DbM.runMemo_eq_run (exec c.request) ctx.moment { next := ctx.baseId } 0 w.db (Nat.zero_le _)
      unfold World.runAt at hrun
      rw [hrun] at hmemo
      exact DbM.wp_sound _ _ _ _ (hpres c.request ctx.moment w.db hI) _ 0 a db' n' hmemo.1.symm

private theorem world_expand_invariant {S E Q A : Type} [Tables S]
    [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]
    {exec : Q → TxnME S E A} {ctxs : Call Q → List CallCtx} {I : S → Prop}
    (hpres : ∀ q m db, I db → (exec q).wp (fun _ db' => I db') m db) :
    ∀ (fuel : Nat) {w w' : World S E Q A}, I w.db → w' ∈ w.expand exec ctxs fuel → I w'.db
  | 0, _, _, hI, hmem => by
    simp only [World.expand, List.mem_singleton] at hmem
    exact hmem ▸ hI
  | fuel + 1, _, _, hI, hmem => by
    simp only [World.expand, List.mem_cons, List.mem_flatMap] at hmem
    rcases hmem with rfl | ⟨w₁, hw₁, hw'⟩
    · exact hI
    · exact world_expand_invariant hpres fuel (world_effects_invariant hpres hI hw₁) hw'

theorem world_expand_self {S E Q A : Type} [Tables S]
    [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]
    {exec : Q → TxnME S E A} {ctxs : Call Q → List CallCtx}
    (w : World S E Q A) : ∀ fuel, w ∈ w.expand exec ctxs fuel
  | 0 => List.mem_singleton_self w
  | _ + 1 => List.mem_cons_self

theorem world_answer_db {S E Q A : Type}
    [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]
    {w w' : World S E Q A} {r : Reply E A} (hmem : w' ∈ w.answer r) : w'.db = w.db := by
  unfold World.answer at hmem
  cases h : r.outcome with
  | ok a =>
    simp only [h] at hmem
    split at hmem
    · simp only [List.mem_singleton] at hmem; rw [hmem]
    · cases hmem
  | aborted e =>
    simp only [h] at hmem
    split at hmem
    · simp only [List.mem_singleton] at hmem; rw [hmem]
    · cases hmem
  | failed why =>
    simp only [h] at hmem
    split at hmem
    · simp only [List.mem_singleton] at hmem; rw [hmem]
    · split at hmem
      · simp only [List.mem_singleton] at hmem; rw [hmem]
      · cases hmem
  | unknown why =>
    simp only [h] at hmem
    split at hmem
    · simp only [List.mem_singleton] at hmem; rw [hmem]
    · simp only [List.mem_singleton] at hmem; rw [hmem]
    · split at hmem
      · simp only [List.mem_singleton] at hmem; rw [hmem]
      · cases hmem

theorem world_answer_done {S E Q A : Type}
    [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]
    {w w' : World S E Q A} {r : Reply E A} (hmem : w' ∈ w.answer r) :
    ∀ p ∈ w'.done, p ∈ w.done := by
  unfold World.answer at hmem
  cases h : r.outcome with
  | ok a =>
    simp only [h] at hmem
    split at hmem
    · simp only [List.mem_singleton] at hmem; subst hmem
      intro p hp; exact List.mem_of_mem_erase hp
    · cases hmem
  | aborted e =>
    simp only [h] at hmem
    split at hmem
    · simp only [List.mem_singleton] at hmem; subst hmem
      intro p hp; exact List.mem_of_mem_erase hp
    · cases hmem
  | failed why =>
    simp only [h] at hmem
    split at hmem
    · simp only [List.mem_singleton] at hmem; subst hmem; exact fun _ hp => hp
    · split at hmem
      · simp only [List.mem_singleton] at hmem; subst hmem; exact fun _ hp => hp
      · cases hmem
  | unknown why =>
    simp only [h] at hmem
    split at hmem
    · simp only [List.mem_singleton] at hmem; subst hmem; exact fun _ hp => hp
    · simp only [List.mem_singleton] at hmem; subst hmem
      intro p hp; exact List.mem_of_mem_erase hp
    · split at hmem
      · simp only [List.mem_singleton] at hmem; subst hmem; exact fun _ hp => hp
      · cases hmem

theorem world_answer_ok {S E Q A : Type}
    [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]
    {w w' : World S E Q A} {id : Nat} {a : A}
    (hmem : w' ∈ w.answer ⟨id, .ok a⟩) : (id, Outcome.ok a) ∈ w.done ∧ w'.db = w.db := by
  unfold World.answer at hmem
  dsimp only at hmem
  split at hmem
  · next hcon =>
    simp only [List.mem_singleton] at hmem
    exact ⟨List.contains_iff_mem.mp hcon, by rw [hmem]⟩
  · cases hmem

theorem world_send_done {S E Q A : Type} (cfg : Config) (w : World S E Q A) (c : Call Q) :
    (w.send cfg c).db = w.db ∧ (w.send cfg c).done = w.done := by
  unfold World.send
  split <;> exact ⟨rfl, rfl⟩

/-- A world-level invariant preserved by serial effects, reply matching, and call submission. -/
structure WorldInv {S E Q A : Type} [Tables S] [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]
    (exec : Q → TxnME S E A) (ctxs : Call Q → List CallCtx) (P : World S E Q A → Prop) : Prop where
  effects : ∀ w, P w → ∀ w' ∈ w.effects exec ctxs, P w'
  answer : ∀ w r, P w → ∀ w' ∈ w.answer r, P w'
  send : ∀ cfg w c, P w → P (w.send cfg c)

theorem world_expand_inv {S E Q A : Type} [Tables S]
    [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]
    {exec : Q → TxnME S E A} {ctxs : Call Q → List CallCtx} {P : World S E Q A → Prop}
    (hinv : WorldInv exec ctxs P) :
    ∀ (fuel : Nat) (w : World S E Q A), P w → ∀ w' ∈ w.expand exec ctxs fuel, P w'
  | 0, w, hw, w', hm => by simp only [World.expand, List.mem_singleton] at hm; exact hm ▸ hw
  | fuel + 1, w, hw, w', hm => by
    simp only [World.expand, List.mem_cons, List.mem_flatMap] at hm
    rcases hm with rfl | ⟨w₁, hw₁, hw'⟩
    · exact hw
    · exact world_expand_inv hinv fuel w₁ (hinv.effects w hw w₁ hw₁) w' hw'

/-- Every world in `s.worlds`, and every world reachable from it via `expand`, satisfies `P`. -/
def WorldHolds {S E Q A : Type} [Tables S] [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]
    (exec : Q → TxnME S E A) (ctxs : Call Q → List CallCtx) (P : World S E Q A → Prop)
    (s : State S E Q A) : Prop :=
  ∀ w ∈ s.worlds, ∀ w' ∈ w.expand exec ctxs w.fuel, P w'

/-- Every world in `s.worlds`, and every world reachable from it via `expand`, has `I w'.db`. -/
def Holds {S E Q A : Type} [Tables S] [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]
    (exec : Q → TxnME S E A) (ctxs : Call Q → List CallCtx) (I : S → Prop)
    (s : State S E Q A) : Prop :=
  WorldHolds exec ctxs (fun w => I w.db) s

theorem worldInv_allow {S E Q A : Type} [Tables S]
    [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]
    {exec : Q → TxnME S E A} {ctxs : Call Q → List CallCtx} {P : World S E Q A → Prop}
    (hinv : WorldInv exec ctxs P) {s s' : State S E Q A} {r : Reply E A}
    (hs : WorldHolds exec ctxs P s) (hall : s.allow exec ctxs r = some s') :
    WorldHolds exec ctxs P s' := by
  unfold State.allow at hall
  dsimp only at hall
  split at hall
  · cases hall
  · simp only [Option.some.injEq] at hall
    subst hall
    intro w hw w' hw'
    have hw := List.mem_eraseDups.mp hw
    simp only [List.mem_flatMap] at hw
    obtain ⟨w₀, hw₀, w₁, hw₁, hans⟩ := hw
    exact world_expand_inv hinv w.fuel w (hinv.answer w₁ r (hs w₀ hw₀ w₁ hw₁) w hans) w' hw'

theorem worldInv_observe {S E Q A : Type} [Tables S]
    [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]
    {exec : Q → TxnME S E A} {ctxs : Call Q → List CallCtx} {P : World S E Q A → Prop}
    (hinv : WorldInv exec ctxs P) (cfg : Config) {s : State S E Q A} (c : Call Q)
    (hs : WorldHolds exec ctxs P s) : WorldHolds exec ctxs P (s.observe cfg c) := by
  intro w hw w' hw'
  simp only [State.observe, List.mem_map] at hw
  obtain ⟨w₀, hw₀, rfl⟩ := hw
  exact world_expand_inv hinv _ _ (hinv.send cfg w₀ c (hs w₀ hw₀ w₀ (world_expand_self w₀ _))) w' hw'

theorem dbInv_worldInv {S E Q A : Type} [Tables S]
    [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]
    {exec : Q → TxnME S E A} {ctxs : Call Q → List CallCtx} {I : S → Prop}
    (hpres : ∀ q m db, I db → (exec q).wp (fun _ db' => I db') m db) :
    WorldInv exec ctxs (fun w => I w.db) where
  effects _ hw _ hm := world_effects_invariant hpres hw hm
  answer _ _ hw _ hm := world_answer_db hm ▸ hw
  send cfg w c hw := (world_send_done cfg w c).1 ▸ hw

theorem worlds_ne_nil {In Out S E Q A : Type} [Tables S]
    [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]
    {cfg : Config} {exec : Q → TxnME S E A} {start : S}
    {port : Port In Out E Q A} {ctxs : Call Q → List CallCtx}
    {tr : List (Out ⊕ In)} {s : State S E Q A}
    (ha : (Store.outside cfg exec start port ctxs).after tr = some s) :
    s.worlds ≠ [] := by
  apply Outside.after_invariant (o := Store.outside cfg exec start port ctxs)
    (good := fun _ => True) (P := fun st => st.worlds ≠ [])
  · simp [outside]
  · intro st x st' _ hall
    simp only [outside, Option.bind_eq_some_iff] at hall
    obtain ⟨r, _, hallow⟩ := hall
    unfold State.allow at hallow
    dsimp only at hallow
    split at hallow
    · cases hallow
    · next hne =>
      simp only [Option.some.injEq] at hallow
      subst hallow
      simpa using hne
  · intro st y hst _
    simp only [outside]
    split
    · simp [State.observe, hst]
    · exact hst
  · intro _ _; trivial
  · exact ha

/-- **Executable `Store.outside` all-worlds invariant theorem.**
Every world `w` consistent with any trace accepted by `Store.outside` — and every world reachable
from `w` by letting remaining pending or lost calls commit in any order — satisfies `I w.db`. -/
theorem outside_invariant {In Out S E Q A : Type} [Tables S]
    [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]
    {cfg : Config} {exec : Q → TxnME S E A} {start : S}
    {port : Port In Out E Q A} {ctxs : Call Q → List CallCtx} {I : S → Prop}
    (hinit : I start)
    (hpres : ∀ q m db, I db → (exec q).wp (fun _ db' => I db') m db)
    {tr : List (Out ⊕ In)} {s : State S E Q A}
    (ha : (Store.outside cfg exec start port ctxs).after tr = some s) :
    ∀ w ∈ s.worlds, ∀ w' ∈ w.expand exec ctxs w.fuel, I w'.db := by
  have hinv := dbInv_worldInv (ctxs := ctxs) hpres
  exact Outside.after_invariant (o := Store.outside cfg exec start port ctxs)
    (good := fun _ => True) (P := WorldHolds exec ctxs (fun w => I w.db))
    (fun w hw w' hw' => by
      simp only [outside, List.mem_singleton] at hw
      subst hw
      exact world_expand_inv hinv _ _ hinit w' hw')
    (fun st x st' hst hall => by
      simp only [outside, Option.bind_eq_some_iff] at hall
      obtain ⟨r, _, hallow⟩ := hall
      exact worldInv_allow hinv hst hallow)
    (fun st y hst _ => by
      simp only [outside]
      split
      · exact worldInv_observe hinv cfg _ hst
      · exact hst)
    (fun _ _ => trivial)
    ha

end Store

end Lanes.Db.DbM
