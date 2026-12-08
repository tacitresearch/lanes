/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.DbMModel
public import Lanes.Db.DbMSound

/-! An invariant every command preserves holds of every database `Store.spec` reaches, and of every raw database `Store.sqlSpec` reaches. -/

@[expose] public section

namespace Lanes.Db.DbM

open Lanes.Model

namespace Store

theorem leanExec_ok {S E : Type} [Tables S] {Cmd : Type → Type} {h : CmdHandler S E Cmd}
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
If `I initDb` and every command of `h : CmdHandler S E Cmd` preserves `I` (`CmdPreserves h.run I`),
then `I` holds in every database state `Store.spec h initDb` can reach across every sequence of
committed commands (faults such as retries, aborts, lost `COMMIT`s, and crashes are covered by
`Check.Service.model` via `Check.Service.refines_store`). -/
theorem invariant {S E : Type} [Tables S] {Cmd : Type → Type}
    {h : CmdHandler S E Cmd} {initDb : S} {I : S → Prop}
    (hinit : I initDb) (hpres : CmdPreserves h.run I) :
    (Store.spec h initDb).Invariant (fun w => I w.db) := by
  apply Spec.Invariant.of_inductive
  · intro w hw
    subst hw
    exact hinit
  · intro w ev w' hI hstep
    cases hstep with
    | commit hexec =>
      obtain ⟨n, hrun⟩ := leanExec_ok hexec
      exact DbM.wp_sound _ _ _ _ (hpres _ _ _ hI) _ _ _ _ _ hrun

/-- The typed snapshot whose database the raw snapshot's database stores. -/
def Stores {S : Type} [Tables S] (raw : Snapshot Db) (w : Snapshot S) : Prop :=
  Tables.Rep w.db raw.db

/-- What SQL commits, `DbM.run` commits, on the state the raw database stores. -/
theorem leanExec_of_sqlExec_ok {S E : Type} [Tables S] {Cmd : Type → Type}
    {h : CmdHandler S E Cmd} {R : Type} {cmd : Cmd R} {m : Moment} {ids : Nat → Int64} {s : S}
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

/-- The store running SQL refines the store running `DbM.run`: every raw snapshot it reaches
stores a typed snapshot `Store.spec` reaches. -/
theorem sqlSpec_refines {S E : Type} [Tables S] {Cmd : Type → Type}
    (h : CmdHandler S E Cmd) {initDb : S} {initRaw : Db} (hinit : Tables.Rep initDb initRaw) :
    Refines (Store.sqlSpec h initRaw) (Store.spec h initDb) Stores where
  init raw hraw := by
    subst hraw
    exact ⟨{ db := initDb }, rfl, hinit⟩
  step raw w ev raw' hR hstep := by
    cases hstep with
    | commit hexec =>
      obtain ⟨s', hlean, hrep'⟩ := leanExec_of_sqlExec_ok hR hexec
      exact ⟨[_], _, .single (.commit hlean), hrep'⟩

/-- **End-to-end SQL store-level all-runs invariant theorem.**
If the raw database `initRaw` stores `initDb`, `I initDb`, and every command of `h` preserves `I`
(`CmdPreserves h.run I`), then every raw database `Store.sqlSpec h initRaw` reaches across every
sequence of transactions committed by `DbM.runViaSql` stores a typed state satisfying `I` (faults
such as retries, refusals, aborts, lost commits, and crashes are covered by `Check.Service.model`
via `Check.Service.refines_store`). -/
theorem invariant_sql {S E : Type} [Tables S] {Cmd : Type → Type}
    {h : CmdHandler S E Cmd} {initDb : S} {initRaw : Db} {I : S → Prop}
    (hrep : Tables.Rep initDb initRaw) (hinit : I initDb) (hpres : CmdPreserves h.run I) :
    (Store.sqlSpec h initRaw).Invariant (fun w => ∃ s : S, Tables.Rep s w.db ∧ I s) :=
  ((sqlSpec_refines h hrep).preserves_invariant (invariant hinit hpres)).mono
    fun _ ⟨w, hR, hI⟩ => ⟨w.db, hR, hI⟩

end Store

end Lanes.Db.DbM
