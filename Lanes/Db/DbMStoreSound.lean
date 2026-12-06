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

/-- Every command of `h : CmdHandlerE S E Cmd` is SQL-sound under schema representation `Rep`. -/
def CmdSqlSound {S E : Type} {Cmd : Type → Type} (h : CmdHandlerE S E Cmd)
    (Rep : S → Db → Prop) : Prop :=
  ∀ {R : Type} (cmd : Cmd R), (h.run cmd).AllSqlSound Rep

namespace Store

/-- **Store-level all-runs invariant theorem (`DbM`).**
If `I initDb` and every command of `h : CmdHandlerE S E Cmd` preserves `I` (`CmdPreserves h.run I`),
then `I` holds in EVERY database state `Store.spec h initDb` can reach across arbitrary interleaved
commands, retries/failures, typed aborts, lost `COMMIT`s (taking effect late or never), and
crashes/restarts. -/
theorem invariant {S E : Type} {Cmd : Type → Type}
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
    | commitPending _ hrun =>
      exact DbM.wp_sound _ _ _ _ (hpres _ _ _ hI) _ _ _ _ _ hrun
    | abortPending _ _ => exact hI
    | failPending _ => exact hI
    | losePending _ => exact hI
    | commitLost _ hrun =>
      exact DbM.wp_sound _ _ _ _ (hpres _ _ _ hI) _ _ _ _ _ hrun
    | dropLost _ => exact hI
    | deliver _ => exact hI
    | loseReply _ => exact hI
    | crash _ _ => exact hI

/-- **End-to-end SQL store-level all-runs invariant theorem (`DbM` + `runViaSql_eq_run`).**
If `Rep initS initRaw`, `I initS`, every command of `h` preserves `I` (`CmdPreserves h.run I`), and
every command is SQL-sound under `Rep` (`CmdSqlSound h Rep`), then in EVERY raw SQL database state
`w.db` reachable by `Store.sqlSpec h initRaw` (executing every transaction purely via
`DbM.runViaSql` across arbitrary concurrency, retries, aborts, lost commits, and crashes), there
exists a typed state `s : S` representing `w.db` (`Rep s w.db`) that satisfies `I s`. -/
theorem invariant_sql {S E : Type} {Cmd : Type → Type}
    {h : CmdHandlerE S E Cmd} {Rep : S → Db → Prop}
    {initS : S} {initRaw : Db} {I : S → Prop}
    (hrep : Rep initS initRaw) (hinit : I initS)
    (hpres : CmdPreserves h.run I) (hsql : CmdSqlSound h Rep) :
    (Store.sqlSpec h initRaw).Invariant (fun w => ∃ s : S, Rep s w.db ∧ I s) := by
  apply Spec.Invariant.of_inductive
  · intro w hw
    subst hw
    exact ⟨initS, hrep, hinit⟩
  · intro w ev w' ⟨s, hrep_s, hI_s⟩ hstep
    cases hstep with
    | send _ _ => exact ⟨s, hrep_s, hI_s⟩
    | @commitPending _ _ id cmd m ids _ _ _ _ _ hrunSql =>
      have hsim := DbM.runViaSql_eq_run (h.run cmd) (hsql cmd) m ids 0 s w.db hrep_s
      cases hrun : (h.run cmd).run m ids 0 s with
      | error e =>
        rw [hrun] at hsim
        rw [hsim] at hrunSql
        cases hrunSql
      | ok res =>
        rcases res with ⟨a', s', n''⟩
        rw [hrun] at hsim
        obtain ⟨raw'', hsql_ok, hrep'⟩ := hsim
        rw [hsql_ok, Except.ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at hrunSql
        obtain ⟨_, rfl, _⟩ := hrunSql
        exact ⟨s', hrep', DbM.wp_sound _ _ _ _ (hpres cmd m s hI_s) ids 0 a' s' n'' hrun⟩
    | abortPending _ _ => exact ⟨s, hrep_s, hI_s⟩
    | failPending _ => exact ⟨s, hrep_s, hI_s⟩
    | losePending _ => exact ⟨s, hrep_s, hI_s⟩
    | @commitLost _ _ id cmd m ids _ _ _ _ _ hrunSql =>
      have hsim := DbM.runViaSql_eq_run (h.run cmd) (hsql cmd) m ids 0 s w.db hrep_s
      cases hrun : (h.run cmd).run m ids 0 s with
      | error e =>
        rw [hrun] at hsim
        rw [hsim] at hrunSql
        cases hrunSql
      | ok res =>
        rcases res with ⟨a', s', n''⟩
        rw [hrun] at hsim
        obtain ⟨raw'', hsql_ok, hrep'⟩ := hsim
        rw [hsql_ok, Except.ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at hrunSql
        obtain ⟨_, rfl, _⟩ := hrunSql
        exact ⟨s', hrep', DbM.wp_sound _ _ _ _ (hpres cmd m s hI_s) ids 0 a' s' n'' hrun⟩
    | dropLost _ => exact ⟨s, hrep_s, hI_s⟩
    | deliver _ => exact ⟨s, hrep_s, hI_s⟩
    | loseReply _ => exact ⟨s, hrep_s, hI_s⟩
    | crash _ _ => exact ⟨s, hrep_s, hI_s⟩

/-! ## Executable `Store.outside` all-worlds invariant theorem -/

private theorem world_effects_invariant {S E Q A : Type}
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

private theorem world_expand_invariant {S E Q A : Type}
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

theorem world_expand_self {S E Q A : Type}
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
structure WorldInv {S E Q A : Type} [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]
    (exec : Q → TxnME S E A) (ctxs : Call Q → List CallCtx) (P : World S E Q A → Prop) : Prop where
  effects : ∀ w, P w → ∀ w' ∈ w.effects exec ctxs, P w'
  answer : ∀ w r, P w → ∀ w' ∈ w.answer r, P w'
  send : ∀ cfg w c, P w → P (w.send cfg c)

theorem world_expand_inv {S E Q A : Type}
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
def WorldHolds {S E Q A : Type} [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]
    (exec : Q → TxnME S E A) (ctxs : Call Q → List CallCtx) (P : World S E Q A → Prop)
    (s : State S E Q A) : Prop :=
  ∀ w ∈ s.worlds, ∀ w' ∈ w.expand exec ctxs w.fuel, P w'

/-- Every world in `s.worlds`, and every world reachable from it via `expand`, has `I w'.db`. -/
def Holds {S E Q A : Type} [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]
    (exec : Q → TxnME S E A) (ctxs : Call Q → List CallCtx) (I : S → Prop)
    (s : State S E Q A) : Prop :=
  WorldHolds exec ctxs (fun w => I w.db) s

theorem worldInv_allow {S E Q A : Type}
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

theorem worldInv_observe {S E Q A : Type}
    [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]
    {exec : Q → TxnME S E A} {ctxs : Call Q → List CallCtx} {P : World S E Q A → Prop}
    (hinv : WorldInv exec ctxs P) (cfg : Config) {s : State S E Q A} (c : Call Q)
    (hs : WorldHolds exec ctxs P s) : WorldHolds exec ctxs P (s.observe cfg c) := by
  intro w hw w' hw'
  simp only [State.observe, List.mem_map] at hw
  obtain ⟨w₀, hw₀, rfl⟩ := hw
  exact world_expand_inv hinv _ _ (hinv.send cfg w₀ c (hs w₀ hw₀ w₀ (world_expand_self w₀ _))) w' hw'

theorem dbInv_worldInv {S E Q A : Type}
    [DecidableEq S] [DecidableEq E] [DecidableEq Q] [DecidableEq A]
    {exec : Q → TxnME S E A} {ctxs : Call Q → List CallCtx} {I : S → Prop}
    (hpres : ∀ q m db, I db → (exec q).wp (fun _ db' => I db') m db) :
    WorldInv exec ctxs (fun w => I w.db) where
  effects _ hw _ hm := world_effects_invariant hpres hw hm
  answer _ _ hw _ hm := world_answer_db hm ▸ hw
  send cfg w c hw := (world_send_done cfg w c).1 ▸ hw

theorem worlds_ne_nil {In Out S E Q A : Type}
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
theorem outside_invariant {In Out S E Q A : Type}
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
