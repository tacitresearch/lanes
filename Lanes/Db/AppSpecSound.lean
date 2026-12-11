/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.AppSpec
public import Lanes.Db.DbMStoreSound
public import Lanes.Db.Migration

/-! An invariant (`Spec.Preserves`) or two-state transition relation (`Spec.StepPreserves`) every component of an `App.Spec` preserves holds over every store history of the whole application, and `Spec.invariant_sql_after_migration` bridges Day-1 and Day-2 schemas across `Migration.Keeps`. -/

@[expose] public section

namespace Lanes.App

open Lanes.Db Lanes.Db.DbM Lanes.Model

variable {S E : Type} [DbState S] {Cmd : Type → Type}

/-- Each of a worker's transactions, a round's claim and an attempt's finish, preserves `I`. -/
def Worker.Preserves (w : Worker S E) (I : S → Prop) : Prop :=
  CmdPreserves w.handler.run I

/-- A prune task preserves `I` whatever its cutoff. -/
def _root_.Lanes.Db.PruneTask.Preserves (t : PruneTask S E) (I : S → Prop) : Prop :=
  ∀ cutoff_ms, (t.run cutoff_ms).Preserves I

/-- One obligation per component of `spec`: its commands, each worker and each prune task preserve `I`. -/
structure Spec.Preserves (spec : Spec S E Cmd) (I : S → Prop) : Prop where
  commands : CmdPreserves spec.handler.run I
  workers : ∀ w ∈ spec.workers, w.Preserves I
  prunes : ∀ t ∈ spec.prunes, t.Preserves I

/-- An application with neither workers nor prune tasks preserves what its commands preserve. -/
theorem Spec.Preserves.of_commands {spec : Spec S E Cmd} {I : S → Prop}
    (hw : spec.workers = []) (hp : spec.prunes = []) (hc : CmdPreserves spec.handler.run I) :
    spec.Preserves I where
  commands := hc
  workers := by rw [hw]; exact fun _ h => nomatch h
  prunes := by rw [hp]; exact fun _ h => nomatch h

/-- **Every transaction of the application preserves `I`** once each component does. -/
theorem Spec.preserves {spec : Spec S E Cmd} {I : S → Prop} (h : spec.Preserves I) :
    CmdPreserves spec.alphabet.run I := by
  intro R c
  cases c with
  | command c => exact h.commands c
  | worker i c => exact h.workers _ (List.getElem_mem i.isLt) c
  | prune i cutoff_ms deleted => cases deleted; exact h.prunes _ (List.getElem_mem i.isLt) cutoff_ms

/-- **Store-level invariant of the whole application.** If `I initDb`, every component of
`spec` preserves `I`, and `I` survives `DbState.clearUnlogged`, then `I` holds in every database
`Semantics.spec spec.alphabet initDb` reaches across committed commands, workers, prune tasks, and
database crashes. -/
theorem Spec.invariant {spec : Spec S E Cmd} {initDb : S} {I : S → Prop}
    (hinit : I initDb) (h : spec.Preserves I)
    (hcrash : ∀ s, I s → I (DbState.clearUnlogged s) := by intro s h; exact h) :
    (Semantics.spec spec.alphabet initDb).Invariant (fun w => I w.db) :=
  Semantics.invariant hinit (Spec.preserves h) hcrash

/-- **SQL store-level invariant of the whole application.** If the raw database `initRaw` stores
`initDb`, `I initDb`, every component of `spec` preserves `I`, and `I` survives `DbState.clearUnlogged`,
then every raw database the store reaches running any of `spec`'s transactions as SQL across
commits and database crashes stores a state satisfying `I`. -/
theorem Spec.invariant_sql {spec : Spec S E Cmd} {initDb : S} {initRaw : Sql.State} {I : S → Prop}
    (hrep : DbState.Stores initRaw initDb) (hinit : I initDb) (h : spec.Preserves I)
    (hcrash : ∀ s, I s → I (DbState.clearUnlogged s) := by intro s h; exact h) :
    (Semantics.sqlSpec spec.alphabet initRaw).Invariant (fun w => ∃ s : S, DbState.Stores w.db s ∧ I s) :=
  Semantics.invariant_sql hrep hinit (Spec.preserves h) hcrash

/-! ### Two-state transition obligations (`Spec.StepPreserves`, `Spec.stepInvariant_sql`) -/

/-- Each of a worker's transactions satisfies `StepPreserves I T`. -/
def Worker.StepPreserves (w : Worker S E) (I : S → Prop) (T : S → S → Prop) : Prop :=
  CmdStepPreserves w.handler.run I T

/-- A prune task satisfies `StepPreserves I T` whatever its cutoff. -/
def _root_.Lanes.Db.PruneTask.StepPreserves (t : PruneTask S E) (I : S → Prop) (T : S → S → Prop) : Prop :=
  ∀ cutoff_ms, (t.run cutoff_ms).StepPreserves I T

/-- One two-state transition obligation per component of `spec`. -/
structure Spec.StepPreserves (spec : Spec S E Cmd) (I : S → Prop) (T : S → S → Prop) : Prop where
  commands : CmdStepPreserves spec.handler.run I T
  workers : ∀ w ∈ spec.workers, w.StepPreserves I T
  prunes : ∀ t ∈ spec.prunes, t.StepPreserves I T

theorem Spec.StepPreserves.of_commands {spec : Spec S E Cmd} {I : S → Prop} {T : S → S → Prop}
    (hw : spec.workers = []) (hp : spec.prunes = []) (hc : CmdStepPreserves spec.handler.run I T) :
    spec.StepPreserves I T where
  commands := hc
  workers := by rw [hw]; exact fun _ h => nomatch h
  prunes := by rw [hp]; exact fun _ h => nomatch h

theorem Spec.stepPreserves {spec : Spec S E Cmd} {I : S → Prop} {T : S → S → Prop}
    (h : spec.StepPreserves I T) : CmdStepPreserves spec.alphabet.run I T := by
  intro R c
  cases c with
  | command c => exact h.commands c
  | worker i c => exact h.workers _ (List.getElem_mem i.isLt) c
  | prune i cutoff_ms deleted => cases deleted; exact h.prunes _ (List.getElem_mem i.isLt) cutoff_ms

/-- **Store-level transition (`StepInvariant`) theorem of the whole application.** -/
theorem Spec.stepInvariant {spec : Spec S E Cmd} {initDb : S} {I : S → Prop} {T : S → S → Prop}
    (hinit : I initDb) (hkeeps : spec.Preserves I) (hstep : spec.StepPreserves I T)
    (hcrashI : ∀ s, I s → I (DbState.clearUnlogged s) := by intro s h; exact h)
    (hcrashT : ∀ s, I s → T s (DbState.clearUnlogged s)) :
    (Semantics.spec spec.alphabet initDb).StepInvariant (fun w w' => T w.db w'.db) :=
  Semantics.stepInvariant hinit (Spec.preserves hkeeps) (Spec.stepPreserves hstep) hcrashI hcrashT

/-- **SQL store-level transition (`StepInvariant`) theorem of the whole application.** -/
theorem Spec.stepInvariant_sql {spec : Spec S E Cmd} {initDb : S} {initRaw : Sql.State}
    {I : S → Prop} {T : S → S → Prop}
    (hrep : DbState.Stores initRaw initDb) (hinit : I initDb)
    (hkeeps : spec.Preserves I) (hstep : spec.StepPreserves I T)
    (hcrashI : ∀ s, I s → I (DbState.clearUnlogged s) := by intro s h; exact h)
    (hcrashT : ∀ s, I s → T s (DbState.clearUnlogged s)) :
    (Semantics.sqlSpec spec.alphabet initRaw).StepInvariant
      (fun raw raw' => ∃ s s' : S, DbState.Stores raw.db s ∧ DbState.Stores raw'.db s' ∧ I s ∧ I s' ∧ T s s') :=
  Semantics.stepInvariant_sql hrep hinit (Spec.preserves hkeeps) (Spec.stepPreserves hstep) hcrashI hcrashT

/-- **Multi-step SQL monotonicity of the whole application.** When `T` is reflexive on `I` and
transitive, any multi-step SQL execution `raw →* raw'` from a reachable `raw` storing `s` (`I s`)
ends in `raw'` storing some `s'` satisfying `I s' ∧ T s s'`. -/
theorem Spec.mtr_sql {spec : Spec S E Cmd} {initRaw : Sql.State} {I : S → Prop} {T : S → S → Prop}
    (hkeeps : spec.Preserves I) (hstep : spec.StepPreserves I T)
    (hcrashI : ∀ s, I s → I (DbState.clearUnlogged s) := by intro s h; exact h)
    (hcrashT : ∀ s, I s → T s (DbState.clearUnlogged s))
    (hrefl : ∀ s, I s → T s s)
    (htrans : ∀ a b c, T a b → T b c → T a c)
    {raw raw' : Semantics.Snapshot Sql.State} {ls : List (Semantics.Event spec.Txn)}
    (hmtr : (Semantics.sqlSpec spec.alphabet initRaw).MTr raw ls raw')
    {s : S} (hR : DbState.Stores raw.db s) (hI : I s) :
    ∃ s' : S, DbState.Stores raw'.db s' ∧ I s' ∧ T s s' :=
  Semantics.mtr_sql_rel (Spec.preserves hkeeps) (Spec.stepPreserves hstep)
    hcrashI hcrashT hrefl htrans hmtr hR hI

/-! ### Day-1 → Day-2 SQL invariant bridge across a `Migration` -/

/-- **Day-1 → Day-2 SQL store invariant bridge (`Spec.invariant_sql_after_migration`).**
If `w₀` is any Day-1 SQL database reachable by `Semantics.sqlSpec spec₁.alphabet initRaw` (where `I₁`
held), `mig.Keeps` carries stored `I₁` databases on `S₁` to stored `I₂` databases on the evolved
schema `S₂`, and `spec₂.Preserves I₂`, then every Day-2 SQL database reachable from `mig.apply w₀.db`
by `Semantics.sqlSpec spec₂.alphabet` stores a state satisfying `I₂`. -/
theorem Spec.invariant_sql_after_migration
    {S₁ E₁ : Type} [DbState S₁] {Cmd₁ : Type → Type}
    {S₂ E₂ : Type} [DbState S₂] {Cmd₂ : Type → Type}
    {spec₁ : Spec S₁ E₁ Cmd₁} {spec₂ : Spec S₂ E₂ Cmd₂}
    {initDb₁ : S₁} {initRaw : Sql.State} {I₁ : S₁ → Prop} {I₂ : S₂ → Prop}
    {mig : Migration} {w₀ : Semantics.Snapshot Sql.State}
    (hrep₁ : DbState.Stores initRaw initDb₁) (hinit₁ : I₁ initDb₁) (hkeeps₁ : spec₁.Preserves I₁)
    (hreach₁ : (Semantics.sqlSpec spec₁.alphabet initRaw).Reachable w₀)
    (hmig : mig.Keeps (fun raw => ∃ s₁ : S₁, DbState.Stores raw s₁ ∧ I₁ s₁)
                      (fun raw => ∃ s₂ : S₂, DbState.Stores raw s₂ ∧ I₂ s₂))
    (hkeeps₂ : spec₂.Preserves I₂)
    (hcrash₁ : ∀ s, I₁ s → I₁ (DbState.clearUnlogged s) := by intro s h; exact h)
    (hcrash₂ : ∀ s, I₂ s → I₂ (DbState.clearUnlogged s) := by intro s h; exact h) :
    (Semantics.sqlSpec spec₂.alphabet (mig.apply w₀.db)).Invariant
      (fun w => ∃ s₂ : S₂, DbState.Stores w.db s₂ ∧ I₂ s₂) := by
  obtain ⟨s₂, hrep₂, hI₂⟩ := hmig w₀.db (spec₁.invariant_sql hrep₁ hinit₁ hkeeps₁ hcrash₁ w₀ hreach₁)
  exact spec₂.invariant_sql hrep₂ hI₂ hkeeps₂ hcrash₂

end Lanes.App
