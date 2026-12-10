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

variable {S E : Type} [Tables S] {Cmd : Type → Type}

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
`spec` preserves `I`, and `I` survives `Tables.clearUnlogged`, then `I` holds in every database
`Store.spec spec.alphabet initDb` reaches across committed commands, workers, prune tasks, and
database crashes. -/
theorem Spec.invariant {spec : Spec S E Cmd} {initDb : S} {I : S → Prop}
    (hinit : I initDb) (h : spec.Preserves I)
    (hcrash : ∀ s, I s → I (Tables.clearUnlogged s) := by intro s h; exact h) :
    (Store.spec spec.alphabet initDb).Invariant (fun w => I w.db) :=
  Store.invariant hinit (Spec.preserves h) hcrash

/-- **SQL store-level invariant of the whole application.** If the raw database `initRaw` stores
`initDb`, `I initDb`, every component of `spec` preserves `I`, and `I` survives `Tables.clearUnlogged`,
then every raw database the store reaches running any of `spec`'s transactions as SQL across
commits and database crashes stores a state satisfying `I`. -/
theorem Spec.invariant_sql {spec : Spec S E Cmd} {initDb : S} {initRaw : Raw} {I : S → Prop}
    (hrep : Tables.Rep initDb initRaw) (hinit : I initDb) (h : spec.Preserves I)
    (hcrash : ∀ s, I s → I (Tables.clearUnlogged s) := by intro s h; exact h) :
    (Store.sqlSpec spec.alphabet initRaw).Invariant (fun w => ∃ s : S, Tables.Rep s w.db ∧ I s) :=
  Store.invariant_sql hrep hinit (Spec.preserves h) hcrash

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
    (hcrashI : ∀ s, I s → I (Tables.clearUnlogged s) := by intro s h; exact h)
    (hcrashT : ∀ s, I s → T s (Tables.clearUnlogged s)) :
    (Store.spec spec.alphabet initDb).StepInvariant (fun w w' => T w.db w'.db) :=
  Store.stepInvariant hinit (Spec.preserves hkeeps) (Spec.stepPreserves hstep) hcrashI hcrashT

/-- **SQL store-level transition (`StepInvariant`) theorem of the whole application.** -/
theorem Spec.stepInvariant_sql {spec : Spec S E Cmd} {initDb : S} {initRaw : Raw}
    {I : S → Prop} {T : S → S → Prop}
    (hrep : Tables.Rep initDb initRaw) (hinit : I initDb)
    (hkeeps : spec.Preserves I) (hstep : spec.StepPreserves I T)
    (hcrashI : ∀ s, I s → I (Tables.clearUnlogged s) := by intro s h; exact h)
    (hcrashT : ∀ s, I s → T s (Tables.clearUnlogged s)) :
    (Store.sqlSpec spec.alphabet initRaw).StepInvariant
      (fun raw raw' => ∃ s s' : S, Tables.Rep s raw.db ∧ Tables.Rep s' raw'.db ∧ I s ∧ I s' ∧ T s s') :=
  Store.stepInvariant_sql hrep hinit (Spec.preserves hkeeps) (Spec.stepPreserves hstep) hcrashI hcrashT

/-- **Multi-step SQL monotonicity of the whole application.** When `T` is reflexive on `I` and
transitive, any multi-step SQL execution `raw →* raw'` from a reachable `raw` storing `s` (`I s`)
ends in `raw'` storing some `s'` satisfying `I s' ∧ T s s'`. -/
theorem Spec.mtr_sql {spec : Spec S E Cmd} {initRaw : Raw} {I : S → Prop} {T : S → S → Prop}
    (hkeeps : spec.Preserves I) (hstep : spec.StepPreserves I T)
    (hcrashI : ∀ s, I s → I (Tables.clearUnlogged s) := by intro s h; exact h)
    (hcrashT : ∀ s, I s → T s (Tables.clearUnlogged s))
    (hrefl : ∀ s, I s → T s s)
    (htrans : ∀ a b c, T a b → T b c → T a c)
    {raw raw' : Store.Snapshot Raw} {ls : List (Store.Event spec.Txn)}
    (hmtr : (Store.sqlSpec spec.alphabet initRaw).MTr raw ls raw')
    {s : S} (hR : Tables.Rep s raw.db) (hI : I s) :
    ∃ s' : S, Tables.Rep s' raw'.db ∧ I s' ∧ T s s' :=
  Store.mtr_sql_rel (Spec.preserves hkeeps) (Spec.stepPreserves hstep)
    hcrashI hcrashT hrefl htrans hmtr hR hI

/-! ### Day-1 → Day-2 SQL invariant bridge across a `Migration` -/

/-- **Day-1 → Day-2 SQL store invariant bridge (`Spec.invariant_sql_after_migration`).**
If `w₀` is any Day-1 SQL database reachable by `Store.sqlSpec spec₁.alphabet initRaw` (where `I₁`
held), `mig.Keeps` carries stored `I₁` databases on `S₁` to stored `I₂` databases on the evolved
schema `S₂`, and `spec₂.Preserves I₂`, then every Day-2 SQL database reachable from `mig.apply w₀.db`
by `Store.sqlSpec spec₂.alphabet` stores a state satisfying `I₂`. -/
theorem Spec.invariant_sql_after_migration
    {S₁ E₁ : Type} [Tables S₁] {Cmd₁ : Type → Type}
    {S₂ E₂ : Type} [Tables S₂] {Cmd₂ : Type → Type}
    {spec₁ : Spec S₁ E₁ Cmd₁} {spec₂ : Spec S₂ E₂ Cmd₂}
    {initDb₁ : S₁} {initRaw : Raw} {I₁ : S₁ → Prop} {I₂ : S₂ → Prop}
    {mig : Migration} {w₀ : Store.Snapshot Raw}
    (hrep₁ : Tables.Rep initDb₁ initRaw) (hinit₁ : I₁ initDb₁) (hkeeps₁ : spec₁.Preserves I₁)
    (hreach₁ : (Store.sqlSpec spec₁.alphabet initRaw).Reachable w₀)
    (hmig : mig.Keeps (fun raw => ∃ s₁ : S₁, Tables.Rep s₁ raw ∧ I₁ s₁)
                      (fun raw => ∃ s₂ : S₂, Tables.Rep s₂ raw ∧ I₂ s₂))
    (hkeeps₂ : spec₂.Preserves I₂)
    (hcrash₁ : ∀ s, I₁ s → I₁ (Tables.clearUnlogged s) := by intro s h; exact h)
    (hcrash₂ : ∀ s, I₂ s → I₂ (Tables.clearUnlogged s) := by intro s h; exact h) :
    (Store.sqlSpec spec₂.alphabet (mig.apply w₀.db)).Invariant
      (fun w => ∃ s₂ : S₂, Tables.Rep s₂ w.db ∧ I₂ s₂) := by
  obtain ⟨s₂, hrep₂, hI₂⟩ := hmig w₀.db (spec₁.invariant_sql hrep₁ hinit₁ hkeeps₁ hcrash₁ w₀ hreach₁)
  exact spec₂.invariant_sql hrep₂ hI₂ hkeeps₂ hcrash₂

end Lanes.App
