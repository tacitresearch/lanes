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

private theorem world_answer_db {S E Q A : Type}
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
  have hworlds : ∀ w ∈ s.worlds, I w.db := by
    apply Outside.after_invariant (o := Store.outside cfg exec start port ctxs)
      (good := fun _ => True) (P := fun st => ∀ w ∈ st.worlds, I w.db)
    · intro w hw
      simp only [outside, List.mem_singleton] at hw
      exact hw ▸ hinit
    · intro st x st' hst hall
      simp only [outside, Option.bind_eq_some_iff] at hall
      obtain ⟨r, _, hallow⟩ := hall
      unfold State.allow at hallow
      dsimp only at hallow
      split at hallow
      · cases hallow
      · simp only [Option.some.injEq] at hallow
        subst hallow
        intro w hw
        have hw' := List.mem_eraseDups.mp hw
        simp only [List.mem_flatMap] at hw'
        obtain ⟨w₀, hw₀, w₁, hw₁, hans⟩ := hw'
        rw [world_answer_db hans]
        exact world_expand_invariant hpres w₀.fuel (hst w₀ hw₀) hw₁
    · intro st y hst _
      simp only [outside]
      split
      · intro w hw
        simp only [State.observe, List.mem_map] at hw
        obtain ⟨w₀, hw₀, rfl⟩ := hw
        unfold World.send
        split <;> exact hst w₀ hw₀
      · exact hst
    · intro _ _; trivial
    · exact ha
  intro w hw w' hw'
  exact world_expand_invariant hpres w.fuel (hworlds w hw) hw'

end Store

end Lanes.Db.DbM
