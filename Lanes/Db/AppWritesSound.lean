/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.AppWrites
public import Lanes.Db.DbMStoreSound
public import Lanes.Db.Migration

/-! An invariant (`Writes.Preserves`) or two-state transition relation (`Writes.StepPreserves`) every component of an `App.Writes` preserves holds over every store history of the whole application, and `Writes.invariant_sql_after_migration` bridges Day-1 and Day-2 schemas across `Migration.Keeps`. -/

@[expose] public section

namespace Lanes.App

open Lanes.Db Lanes.Db.DbM Lanes.Model

variable {S E : Type} [DbState S] {Cmd : Type → Type}

/-- Each of a worker's transactions, a round's claim and an attempt's finish, preserves `I`. -/
def Worker.Preserves (w : Worker S E) (I : S → Prop) : Prop :=
  CmdPreserves w.handler.run I

/-- Each of a worker's transactions preserves `I` on stored pre-states. -/
def Worker.PreservesStored (w : Worker S E) (I : S → Prop) : Prop :=
  CmdPreservesStored w.handler.run I

theorem Worker.Preserves.toStored {w : Worker S E} {I : S → Prop} (h : w.Preserves I) :
    w.PreservesStored I :=
  CmdPreserves.toStored h

/-- A prune task preserves `I` whatever its cutoff. -/
def _root_.Lanes.Db.PruneTask.Preserves (t : PruneTask S E) (I : S → Prop) : Prop :=
  ∀ cutoff_ms, (t.run cutoff_ms).Preserves I

/-- A prune task preserves `I` on stored pre-states whatever its cutoff. -/
def _root_.Lanes.Db.PruneTask.PreservesStored (t : PruneTask S E) (I : S → Prop) : Prop :=
  ∀ cutoff_ms, (t.run cutoff_ms).PreservesStored I

theorem _root_.Lanes.Db.PruneTask.Preserves.toStored {t : PruneTask S E} {I : S → Prop}
    (h : t.Preserves I) : t.PreservesStored I :=
  fun cutoff_ms => (h cutoff_ms).toStored

/-- One obligation per component of `writes`: its commands, each worker and each prune task preserve `I`. -/
structure Writes.Preserves (writes : Writes S E Cmd) (I : S → Prop) : Prop where
  commands : CmdPreserves writes.commands.run I
  workers : ∀ w ∈ writes.workers, w.Preserves I
  prunes : ∀ t ∈ writes.prunes, t.Preserves I

/-- One stored-state obligation per component of `writes`: its commands, each worker and each
prune task preserve `I` assuming `DbState.Stored` of the pre-state (which gives `TableRef.Keyed`
via `TableRef.keyed_of_stored`). Sound for SQL store runs (`Writes.always_stored`,
`Writes.invariant_sql_stored`). -/
structure Writes.PreservesStored (writes : Writes S E Cmd) (I : S → Prop) : Prop where
  commands : CmdPreservesStored writes.commands.run I
  workers : ∀ w ∈ writes.workers, w.PreservesStored I
  prunes : ∀ t ∈ writes.prunes, t.PreservesStored I

/-- Unconditional preservation implies stored-state preservation. -/
theorem Writes.Preserves.toStored {writes : Writes S E Cmd} {I : S → Prop} (h : writes.Preserves I) :
    writes.PreservesStored I where
  commands := CmdPreserves.toStored h.commands
  workers w hw := Worker.Preserves.toStored (h.workers w hw)
  prunes t ht := PruneTask.Preserves.toStored (h.prunes t ht)

/-- An application with neither workers nor prune tasks preserves what its commands preserve. -/
theorem Writes.Preserves.of_commands {writes : Writes S E Cmd} {I : S → Prop}
    (hw : writes.workers = []) (hp : writes.prunes = []) (hc : CmdPreserves writes.commands.run I) :
    writes.Preserves I where
  commands := hc
  workers := by rw [hw]; exact fun _ h => nomatch h
  prunes := by rw [hp]; exact fun _ h => nomatch h

/-- An application with neither workers nor prune tasks preserves on stored states what its
commands preserve on stored states. -/
theorem Writes.PreservesStored.of_commands {writes : Writes S E Cmd} {I : S → Prop}
    (hw : writes.workers = []) (hp : writes.prunes = [])
    (hc : CmdPreservesStored writes.commands.run I) :
    writes.PreservesStored I where
  commands := hc
  workers := by rw [hw]; exact fun _ h => nomatch h
  prunes := by rw [hp]; exact fun _ h => nomatch h

/-- **Every transaction of the application preserves `I`** once each component does. -/
theorem Writes.preserves {writes : Writes S E Cmd} {I : S → Prop} (h : writes.Preserves I) :
    CmdPreserves writes.alphabet.run I := by
  intro R c
  cases c with
  | command c => exact h.commands c
  | worker i c => exact h.workers _ (List.getElem_mem i.isLt) c
  | prune i cutoff_ms deleted => cases deleted; exact h.prunes _ (List.getElem_mem i.isLt) cutoff_ms

/-- **Every transaction of the application preserves `I` on stored states** once each component does. -/
theorem Writes.preservesStored {writes : Writes S E Cmd} {I : S → Prop}
    (h : writes.PreservesStored I) :
    CmdPreservesStored writes.alphabet.run I := by
  intro R c
  cases c with
  | command c => exact h.commands c
  | worker i c => exact h.workers _ (List.getElem_mem i.isLt) c
  | prune i cutoff_ms deleted => cases deleted; exact h.prunes _ (List.getElem_mem i.isLt) cutoff_ms

/-- **Store-level invariant of the whole application.** If `I initDb`, every component of
`writes` preserves `I`, and `I` survives `DbState.clearUnlogged`, then `I` holds in every database
`Semantics.spec writes.alphabet initDb` reaches across committed commands, workers, prune tasks, and
database crashes. -/
theorem Writes.invariant {writes : Writes S E Cmd} {initDb : S} {I : S → Prop}
    (hinit : I initDb) (h : writes.Preserves I)
    (hcrash : ∀ s, I s → I (DbState.clearUnlogged s) := by intro s h; exact h) :
    (Semantics.spec writes.alphabet initDb).Invariant (fun w => I w.db) :=
  Semantics.invariant hinit (Writes.preserves h) hcrash

/-- **SQL store-level invariant of the whole application (stored pre-state).** Like
`Writes.invariant_sql`, but each component's preservation obligation may assume `DbState.Stored`
of the pre-state (and hence `TableRef.Keyed` via `TableRef.keyed_of_stored`). -/
theorem Writes.invariant_sql_stored {writes : Writes S E Cmd} {initDb : S} {initRaw : Sql.State}
    {I : S → Prop} (hrep : DbState.Stores initRaw initDb) (hinit : I initDb)
    (h : writes.PreservesStored I)
    (hcrash : ∀ s, DbState.Stored s → I s → I (DbState.clearUnlogged s) := by intro _ _ h; exact h) :
    (Semantics.sqlSpec writes.alphabet initRaw).Invariant (fun w => ∃ s : S, DbState.Stores w.db s ∧ I s) :=
  Semantics.invariant_sql_stored hrep hinit (Writes.preservesStored h) hcrash

/-- **SQL store-level invariant of the whole application.** If the raw database `initRaw` stores
`initDb`, `I initDb`, every component of `writes` preserves `I`, and `I` survives `DbState.clearUnlogged`,
then every raw database the store reaches running any of `writes`'s transactions as SQL across
commits and database crashes stores a state satisfying `I`. It is for any start state, such as
the database after a migration (`Writes.invariant_sql_after_migration`): an application's
headline, from the empty database, is stated as `writes.Always I` and proved by `Writes.always`. -/
theorem Writes.invariant_sql {writes : Writes S E Cmd} {initDb : S} {initRaw : Sql.State} {I : S → Prop}
    (hrep : DbState.Stores initRaw initDb) (hinit : I initDb) (h : writes.Preserves I)
    (hcrash : ∀ s, I s → I (DbState.clearUnlogged s) := by intro s h; exact h) :
    (Semantics.sqlSpec writes.alphabet initRaw).Invariant (fun w => ∃ s : S, DbState.Stores w.db s ∧ I s) :=
  Writes.invariant_sql_stored hrep hinit h.toStored (fun s _ hI => hcrash s hI)

/-- **`I` holds always**: every raw database the store reaches from the empty database of the
schema `S` declares (`Sql.State.empty (DbState.schema S)`), running any of `writes`'s transactions
as SQL across commits, aborts, commits not answered and database crashes, stores a state
satisfying `I`. An application's headline invariant is stated as `writes.Always I` and proved by
`Writes.always`.

What a deployment starts from can differ. `App.Config.schema` defaults to `DbState.schema S`, and
`App.run` checks the live database against it after `App.Config.migrations`, failing to start on a
mismatch; nothing checks an `App.Config.schema` set to another schema against `DbState.schema S`.
Rows a migration keeps or changes are not this start state either: `Migration.Keeps` and
`Writes.invariant_sql_after_migration` carry an invariant across them. -/
def Writes.Always (writes : Writes S E Cmd) (I : S → Prop) : Prop :=
  (Semantics.sqlSpec writes.alphabet (Sql.State.empty (DbState.schema S))).Invariant
    fun w => ∃ s : S, DbState.Stores w.db s ∧ I s

/-- **`writes.Always I` from stored-state preservation**: `Writes.invariant_sql_stored` from the
empty database. -/
theorem Writes.always_stored {writes : Writes S E Cmd} {initDb : S} {I : S → Prop}
    (hrep : DbState.Stores (Sql.State.empty (DbState.schema S)) initDb) (hinit : I initDb)
    (h : writes.PreservesStored I)
    (hcrash : ∀ s, DbState.Stored s → I s → I (DbState.clearUnlogged s) := by intro _ _ h; exact h) :
    writes.Always I :=
  Writes.invariant_sql_stored hrep hinit h hcrash

/-- **`writes.Always I`** when the empty database stores `initDb`, `I initDb`, every component of
`writes` preserves `I`, and `I` survives `DbState.clearUnlogged`: `Writes.invariant_sql` from the
empty database. -/
theorem Writes.always {writes : Writes S E Cmd} {initDb : S} {I : S → Prop}
    (hrep : DbState.Stores (Sql.State.empty (DbState.schema S)) initDb) (hinit : I initDb)
    (h : writes.Preserves I)
    (hcrash : ∀ s, I s → I (DbState.clearUnlogged s) := by intro s h; exact h) :
    writes.Always I :=
  Writes.invariant_sql hrep hinit h hcrash

/-- **What every stored state has holds always**: `I` of each state the database stores, such as
`TableRef.Keyed` (`TableRef.keyed_of_stores`), with no transaction to preserve it. -/
theorem Writes.always_of_stores {writes : Writes S E Cmd} {initDb : S} {I : S → Prop}
    (hrep : DbState.Stores (Sql.State.empty (DbState.schema S)) initDb)
    (h : ∀ {raw : Sql.State} {s : S}, DbState.Stores raw s → I s) : writes.Always I := by
  have hall : writes.Always fun _ => True :=
    Writes.always hrep trivial
      { commands := fun _ _ _ _ => DbM.wp_true _ _ _
        workers := fun _ _ _ _ _ _ _ => DbM.wp_true _ _ _
        prunes := fun _ _ _ _ _ _ => DbM.wp_true _ _ _ }
  intro w hw
  obtain ⟨s, hs, -⟩ := hall w hw
  exact ⟨s, hs, h hs⟩

/-! ### Two-state transition obligations (`Writes.StepPreserves`, `Writes.StepPreservesStored`, `Writes.stepInvariant_sql`) -/

/-- Each of a worker's transactions satisfies `StepPreserves I T`. -/
def Worker.StepPreserves (w : Worker S E) (I : S → Prop) (T : S → S → Prop) : Prop :=
  CmdStepPreserves w.handler.run I T

/-- Each of a worker's transactions satisfies `StepPreservesStored I T`. -/
def Worker.StepPreservesStored (w : Worker S E) (I : S → Prop) (T : S → S → Prop) : Prop :=
  CmdStepPreservesStored w.handler.run I T

theorem Worker.StepPreserves.toStored {w : Worker S E} {I : S → Prop} {T : S → S → Prop}
    (h : w.StepPreserves I T) : w.StepPreservesStored I T :=
  CmdStepPreserves.toStored h

/-- A prune task satisfies `StepPreserves I T` whatever its cutoff. -/
def _root_.Lanes.Db.PruneTask.StepPreserves (t : PruneTask S E) (I : S → Prop) (T : S → S → Prop) : Prop :=
  ∀ cutoff_ms, (t.run cutoff_ms).StepPreserves I T

/-- A prune task satisfies `StepPreservesStored I T` whatever its cutoff. -/
def _root_.Lanes.Db.PruneTask.StepPreservesStored (t : PruneTask S E) (I : S → Prop) (T : S → S → Prop) : Prop :=
  ∀ cutoff_ms, (t.run cutoff_ms).StepPreservesStored I T

theorem _root_.Lanes.Db.PruneTask.StepPreserves.toStored {t : PruneTask S E} {I : S → Prop}
    {T : S → S → Prop} (h : t.StepPreserves I T) : t.StepPreservesStored I T :=
  fun cutoff_ms => (h cutoff_ms).toStored

/-- One two-state transition obligation per component of `writes`. -/
structure Writes.StepPreserves (writes : Writes S E Cmd) (I : S → Prop) (T : S → S → Prop) : Prop where
  commands : CmdStepPreserves writes.commands.run I T
  workers : ∀ w ∈ writes.workers, w.StepPreserves I T
  prunes : ∀ t ∈ writes.prunes, t.StepPreserves I T

/-- One stored-state two-state transition obligation per component of `writes`. -/
structure Writes.StepPreservesStored (writes : Writes S E Cmd) (I : S → Prop) (T : S → S → Prop) : Prop where
  commands : CmdStepPreservesStored writes.commands.run I T
  workers : ∀ w ∈ writes.workers, w.StepPreservesStored I T
  prunes : ∀ t ∈ writes.prunes, t.StepPreservesStored I T

theorem Writes.StepPreserves.toStored {writes : Writes S E Cmd} {I : S → Prop} {T : S → S → Prop}
    (h : writes.StepPreserves I T) : writes.StepPreservesStored I T where
  commands := CmdStepPreserves.toStored h.commands
  workers w hw := Worker.StepPreserves.toStored (h.workers w hw)
  prunes t ht := PruneTask.StepPreserves.toStored (h.prunes t ht)

theorem Writes.StepPreserves.of_commands {writes : Writes S E Cmd} {I : S → Prop} {T : S → S → Prop}
    (hw : writes.workers = []) (hp : writes.prunes = []) (hc : CmdStepPreserves writes.commands.run I T) :
    writes.StepPreserves I T where
  commands := hc
  workers := by rw [hw]; exact fun _ h => nomatch h
  prunes := by rw [hp]; exact fun _ h => nomatch h

theorem Writes.StepPreservesStored.of_commands {writes : Writes S E Cmd} {I : S → Prop}
    {T : S → S → Prop} (hw : writes.workers = []) (hp : writes.prunes = [])
    (hc : CmdStepPreservesStored writes.commands.run I T) :
    writes.StepPreservesStored I T where
  commands := hc
  workers := by rw [hw]; exact fun _ h => nomatch h
  prunes := by rw [hp]; exact fun _ h => nomatch h

theorem Writes.stepPreserves {writes : Writes S E Cmd} {I : S → Prop} {T : S → S → Prop}
    (h : writes.StepPreserves I T) : CmdStepPreserves writes.alphabet.run I T := by
  intro R c
  cases c with
  | command c => exact h.commands c
  | worker i c => exact h.workers _ (List.getElem_mem i.isLt) c
  | prune i cutoff_ms deleted => cases deleted; exact h.prunes _ (List.getElem_mem i.isLt) cutoff_ms

theorem Writes.stepPreservesStored {writes : Writes S E Cmd} {I : S → Prop} {T : S → S → Prop}
    (h : writes.StepPreservesStored I T) : CmdStepPreservesStored writes.alphabet.run I T := by
  intro R c
  cases c with
  | command c => exact h.commands c
  | worker i c => exact h.workers _ (List.getElem_mem i.isLt) c
  | prune i cutoff_ms deleted => cases deleted; exact h.prunes _ (List.getElem_mem i.isLt) cutoff_ms

/-- **Store-level transition (`StepInvariant`) theorem of the whole application.** -/
theorem Writes.stepInvariant {writes : Writes S E Cmd} {initDb : S} {I : S → Prop} {T : S → S → Prop}
    (hinit : I initDb) (hkeeps : writes.Preserves I) (hstep : writes.StepPreserves I T)
    (hcrashI : ∀ s, I s → I (DbState.clearUnlogged s) := by intro s h; exact h)
    (hcrashT : ∀ s, I s → T s (DbState.clearUnlogged s)) :
    (Semantics.spec writes.alphabet initDb).StepInvariant (fun w w' => T w.db w'.db) :=
  Semantics.stepInvariant hinit (Writes.preserves hkeeps) (Writes.stepPreserves hstep) hcrashI hcrashT

/-- **SQL store-level transition (`StepInvariant`) theorem of the whole application (stored pre-state).** -/
theorem Writes.stepInvariant_sql_stored {writes : Writes S E Cmd} {initDb : S} {initRaw : Sql.State}
    {I : S → Prop} {T : S → S → Prop}
    (hrep : DbState.Stores initRaw initDb) (hinit : I initDb)
    (hkeeps : writes.PreservesStored I) (hstep : writes.StepPreservesStored I T)
    (hcrashI : ∀ s, DbState.Stored s → I s → I (DbState.clearUnlogged s) := by intro _ _ h; exact h)
    (hcrashT : ∀ s, DbState.Stored s → I s → T s (DbState.clearUnlogged s)) :
    (Semantics.sqlSpec writes.alphabet initRaw).StepInvariant
      (fun raw raw' => ∃ s s' : S, DbState.Stores raw.db s ∧ DbState.Stores raw'.db s' ∧ I s ∧ I s' ∧ T s s') :=
  Semantics.stepInvariant_sql_stored hrep hinit (Writes.preservesStored hkeeps)
    (Writes.stepPreservesStored hstep) hcrashI hcrashT

/-- **SQL store-level transition (`StepInvariant`) theorem of the whole application.** -/
theorem Writes.stepInvariant_sql {writes : Writes S E Cmd} {initDb : S} {initRaw : Sql.State}
    {I : S → Prop} {T : S → S → Prop}
    (hrep : DbState.Stores initRaw initDb) (hinit : I initDb)
    (hkeeps : writes.Preserves I) (hstep : writes.StepPreserves I T)
    (hcrashI : ∀ s, I s → I (DbState.clearUnlogged s) := by intro s h; exact h)
    (hcrashT : ∀ s, I s → T s (DbState.clearUnlogged s)) :
    (Semantics.sqlSpec writes.alphabet initRaw).StepInvariant
      (fun raw raw' => ∃ s s' : S, DbState.Stores raw.db s ∧ DbState.Stores raw'.db s' ∧ I s ∧ I s' ∧ T s s') :=
  Writes.stepInvariant_sql_stored hrep hinit hkeeps.toStored hstep.toStored
    (fun s _ hI => hcrashI s hI) (fun s _ hI => hcrashT s hI)

/-- **Multi-step SQL monotonicity of the whole application (stored pre-state).** When `T` is
reflexive on stored `I` states and transitive, any multi-step SQL execution `raw →* raw'` from a
reachable `raw` storing `s` (`I s`) ends in `raw'` storing some `s'` satisfying `I s' ∧ T s s'`. -/
theorem Writes.mtr_sql_stored {writes : Writes S E Cmd} {initRaw : Sql.State} {I : S → Prop}
    {T : S → S → Prop}
    (hkeeps : writes.PreservesStored I) (hstep : writes.StepPreservesStored I T)
    (hcrashI : ∀ s, DbState.Stored s → I s → I (DbState.clearUnlogged s) := by intro _ _ h; exact h)
    (hcrashT : ∀ s, DbState.Stored s → I s → T s (DbState.clearUnlogged s))
    (hrefl : ∀ s, DbState.Stored s → I s → T s s)
    (htrans : ∀ a b c, T a b → T b c → T a c)
    {raw raw' : Semantics.Snapshot Sql.State} {ls : List (Semantics.Event writes.Txn)}
    (hmtr : (Semantics.sqlSpec writes.alphabet initRaw).MTr raw ls raw')
    {s : S} (hR : DbState.Stores raw.db s) (hI : I s) :
    ∃ s' : S, DbState.Stores raw'.db s' ∧ I s' ∧ T s s' :=
  Semantics.mtr_sql_rel_stored (Writes.preservesStored hkeeps) (Writes.stepPreservesStored hstep)
    hcrashI hcrashT hrefl htrans hmtr hR hI

/-- **Multi-step SQL monotonicity of the whole application.** When `T` is reflexive on `I` and
transitive, any multi-step SQL execution `raw →* raw'` from a reachable `raw` storing `s` (`I s`)
ends in `raw'` storing some `s'` satisfying `I s' ∧ T s s'`. -/
theorem Writes.mtr_sql {writes : Writes S E Cmd} {initRaw : Sql.State} {I : S → Prop} {T : S → S → Prop}
    (hkeeps : writes.Preserves I) (hstep : writes.StepPreserves I T)
    (hcrashI : ∀ s, I s → I (DbState.clearUnlogged s) := by intro s h; exact h)
    (hcrashT : ∀ s, I s → T s (DbState.clearUnlogged s))
    (hrefl : ∀ s, I s → T s s)
    (htrans : ∀ a b c, T a b → T b c → T a c)
    {raw raw' : Semantics.Snapshot Sql.State} {ls : List (Semantics.Event writes.Txn)}
    (hmtr : (Semantics.sqlSpec writes.alphabet initRaw).MTr raw ls raw')
    {s : S} (hR : DbState.Stores raw.db s) (hI : I s) :
    ∃ s' : S, DbState.Stores raw'.db s' ∧ I s' ∧ T s s' :=
  Writes.mtr_sql_stored hkeeps.toStored hstep.toStored
    (fun s _ hI => hcrashI s hI) (fun s _ hI => hcrashT s hI) (fun s _ hI => hrefl s hI)
    htrans hmtr hR hI

/-! ### Day-1 → Day-2 SQL invariant bridge across a `Migration` -/

/-- **Day-1 → Day-2 SQL store invariant bridge (stored pre-state).** Like
`Writes.invariant_sql_after_migration`, allowing both Day-1 and Day-2 preservation obligations to
assume `DbState.Stored`. -/
theorem Writes.invariant_sql_after_migration_stored
    {S₁ E₁ : Type} [DbState S₁] {Cmd₁ : Type → Type}
    {S₂ E₂ : Type} [DbState S₂] {Cmd₂ : Type → Type}
    {writes₁ : Writes S₁ E₁ Cmd₁} {writes₂ : Writes S₂ E₂ Cmd₂}
    {initDb₁ : S₁} {initRaw : Sql.State} {I₁ : S₁ → Prop} {I₂ : S₂ → Prop}
    {mig : Migration} {w₀ : Semantics.Snapshot Sql.State}
    (hrep₁ : DbState.Stores initRaw initDb₁) (hinit₁ : I₁ initDb₁)
    (hkeeps₁ : writes₁.PreservesStored I₁)
    (hreach₁ : (Semantics.sqlSpec writes₁.alphabet initRaw).Reachable w₀)
    (hmig : mig.Keeps (fun raw => ∃ s₁ : S₁, DbState.Stores raw s₁ ∧ I₁ s₁)
                      (fun raw => ∃ s₂ : S₂, DbState.Stores raw s₂ ∧ I₂ s₂))
    (hkeeps₂ : writes₂.PreservesStored I₂)
    (hcrash₁ : ∀ s, DbState.Stored s → I₁ s → I₁ (DbState.clearUnlogged s) := by intro _ _ h; exact h)
    (hcrash₂ : ∀ s, DbState.Stored s → I₂ s → I₂ (DbState.clearUnlogged s) := by intro _ _ h; exact h) :
    (Semantics.sqlSpec writes₂.alphabet (mig.apply w₀.db)).Invariant
      (fun w => ∃ s₂ : S₂, DbState.Stores w.db s₂ ∧ I₂ s₂) := by
  obtain ⟨s₂, hrep₂, hI₂⟩ :=
    hmig w₀.db (writes₁.invariant_sql_stored hrep₁ hinit₁ hkeeps₁ hcrash₁ w₀ hreach₁)
  exact writes₂.invariant_sql_stored hrep₂ hI₂ hkeeps₂ hcrash₂

/-- **Day-1 → Day-2 SQL store invariant bridge (`Writes.invariant_sql_after_migration`).**
If `w₀` is any Day-1 SQL database reachable by `Semantics.sqlSpec writes₁.alphabet initRaw` (where `I₁`
held), `mig.Keeps` carries stored `I₁` databases on `S₁` to stored `I₂` databases on the evolved
schema `S₂`, and `writes₂.Preserves I₂`, then every Day-2 SQL database reachable from `mig.apply w₀.db`
by `Semantics.sqlSpec writes₂.alphabet` stores a state satisfying `I₂`. -/
theorem Writes.invariant_sql_after_migration
    {S₁ E₁ : Type} [DbState S₁] {Cmd₁ : Type → Type}
    {S₂ E₂ : Type} [DbState S₂] {Cmd₂ : Type → Type}
    {writes₁ : Writes S₁ E₁ Cmd₁} {writes₂ : Writes S₂ E₂ Cmd₂}
    {initDb₁ : S₁} {initRaw : Sql.State} {I₁ : S₁ → Prop} {I₂ : S₂ → Prop}
    {mig : Migration} {w₀ : Semantics.Snapshot Sql.State}
    (hrep₁ : DbState.Stores initRaw initDb₁) (hinit₁ : I₁ initDb₁) (hkeeps₁ : writes₁.Preserves I₁)
    (hreach₁ : (Semantics.sqlSpec writes₁.alphabet initRaw).Reachable w₀)
    (hmig : mig.Keeps (fun raw => ∃ s₁ : S₁, DbState.Stores raw s₁ ∧ I₁ s₁)
                      (fun raw => ∃ s₂ : S₂, DbState.Stores raw s₂ ∧ I₂ s₂))
    (hkeeps₂ : writes₂.Preserves I₂)
    (hcrash₁ : ∀ s, I₁ s → I₁ (DbState.clearUnlogged s) := by intro s h; exact h)
    (hcrash₂ : ∀ s, I₂ s → I₂ (DbState.clearUnlogged s) := by intro s h; exact h) :
    (Semantics.sqlSpec writes₂.alphabet (mig.apply w₀.db)).Invariant
      (fun w => ∃ s₂ : S₂, DbState.Stores w.db s₂ ∧ I₂ s₂) :=
  Writes.invariant_sql_after_migration_stored hrep₁ hinit₁ hkeeps₁.toStored hreach₁ hmig
    hkeeps₂.toStored (fun s _ hI => hcrash₁ s hI) (fun s _ hI => hcrash₂ s hI)

end Lanes.App
