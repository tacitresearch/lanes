/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.AppSpec
public import Lanes.Db.DbMStoreSound

/-! An invariant every component of an `App.Spec` keeps holds over every store history of the whole application: its commands, its workers and its prune tasks together. -/

@[expose] public section

namespace Lanes.App

open Lanes.Db Lanes.Db.DbM Lanes.Model

variable {S E : Type} [Tables S] {Cmd : Type → Type}

/-- Each of a worker's transactions, a round's claim and an attempt's finish, keeps `I`. -/
def Worker.Keeps (w : Worker S E) (I : S → Prop) : Prop :=
  CmdPreserves w.handler.run I

/-- A prune task keeps `I` whatever its cutoff. -/
def PruneKeeps (t : PruneTask S E) (I : S → Prop) : Prop :=
  ∀ cutoff_ms, (t.run cutoff_ms).Preserves I

/-- One obligation per component of `spec`: its commands, each worker and each prune task keep `I`. -/
structure Spec.Keeps (spec : Spec S E Cmd) (I : S → Prop) : Prop where
  commands : CmdPreserves spec.handler.run I
  workers : ∀ w ∈ spec.workers, w.Keeps I
  prunes : ∀ t ∈ spec.prunes, PruneKeeps t I

/-- An application with neither workers nor prune tasks keeps what its commands keep. -/
theorem Spec.Keeps.of_commands {spec : Spec S E Cmd} {I : S → Prop}
    (hw : spec.workers = []) (hp : spec.prunes = []) (hc : CmdPreserves spec.handler.run I) :
    spec.Keeps I where
  commands := hc
  workers := by rw [hw]; exact fun _ h => nomatch h
  prunes := by rw [hp]; exact fun _ h => nomatch h

/-- **Every transaction of the application keeps `I`** once each component does. -/
theorem Spec.preserves {spec : Spec S E Cmd} {I : S → Prop} (h : spec.Keeps I) :
    CmdPreserves spec.alphabet.run I := by
  intro R c
  cases c with
  | command c => exact h.commands c
  | worker i c => exact h.workers _ (List.getElem_mem i.isLt) c
  | prune i cutoff_ms deleted => cases deleted; exact h.prunes _ (List.getElem_mem i.isLt) cutoff_ms

/-- **Store-level invariant of the whole application.** If `I initDb`, every component of
`spec` keeps `I`, and `I` survives `Tables.clearUnlogged`, then `I` holds in every database
`Store.spec spec.alphabet initDb` reaches across committed commands, workers, prune tasks, and
database crashes. -/
theorem Spec.invariant {spec : Spec S E Cmd} {initDb : S} {I : S → Prop}
    (hinit : I initDb) (h : spec.Keeps I)
    (hcrash : ∀ s, I s → I (Tables.clearUnlogged s) := by intro s h; exact h) :
    (Store.spec spec.alphabet initDb).Invariant (fun w => I w.db) :=
  Store.invariant hinit (Spec.preserves h) hcrash

/-- **SQL store-level invariant of the whole application.** If the raw database `initRaw` stores
`initDb`, `I initDb`, every component of `spec` keeps `I`, and `I` survives `Tables.clearUnlogged`,
then every raw database the store reaches running any of `spec`'s transactions as SQL across
commits and database crashes stores a state satisfying `I`. -/
theorem Spec.invariant_sql {spec : Spec S E Cmd} {initDb : S} {initRaw : Db} {I : S → Prop}
    (hrep : Tables.Rep initDb initRaw) (hinit : I initDb) (h : spec.Keeps I)
    (hcrash : ∀ s, I s → I (Tables.clearUnlogged s) := by intro s h; exact h) :
    (Store.sqlSpec spec.alphabet initRaw).Invariant (fun w => ∃ s : S, Tables.Rep s w.db ∧ I s) :=
  Store.invariant_sql hrep hinit (Spec.preserves h) hcrash

end Lanes.App
