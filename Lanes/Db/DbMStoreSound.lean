/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.DbMModel
public import Lanes.Db.DbMSound

/-! An invariant every command preserves holds of every database `Semantics.spec` reaches, and of every raw database `Semantics.sqlSpec` reaches. -/

@[expose] public section

namespace Lanes.Db.DbM

open Lanes.Db.Sql

open Lanes.Model

namespace Semantics

theorem leanExec_ok {S E : Type} [DbState S] {Cmd : Type → Type} {h : CmdHandler S E Cmd}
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
If `I initDb`, every command of `h : CmdHandler S E Cmd` preserves `I` (`CmdPreserves h.run I`),
and `I` survives `DbState.clearUnlogged` across a database crash (discharged automatically when `I`
depends only on logged tables), then `I` holds in every database state `Semantics.spec h initDb` can
reach across every sequence of committed commands and crashes. -/
theorem invariant {S E : Type} [DbState S] {Cmd : Type → Type}
    {h : CmdHandler S E Cmd} {initDb : S} {I : S → Prop}
    (hinit : I initDb) (hpres : CmdPreserves h.run I)
    (hcrash : ∀ s, I s → I (DbState.clearUnlogged s) := by intro s h; exact h) :
    (Semantics.spec h initDb).Invariant (fun w => I w.db) := by
  apply Spec.Invariant.of_inductive
  · intro w hw
    subst hw
    exact hinit
  · intro w ev w' hI hstep
    cases hstep with
    | commit hexec =>
      obtain ⟨n, hrun⟩ := leanExec_ok hexec
      exact DbM.wp_sound _ _ _ _ (hpres _ _ _ hI) _ _ _ _ _ hrun
    | crash =>
      exact hcrash w.db hI

/-- The typed snapshot whose database the raw snapshot's database stores. -/
def Stores {S : Type} [DbState S] (raw : Snapshot Sql.State) (w : Snapshot S) : Prop :=
  DbState.Stores raw.db w.db

/-- What SQL commits, `DbM.run` commits, on the state the raw database stores. -/
theorem leanExec_of_sqlExec_ok {S E : Type} [DbState S] {Cmd : Type → Type}
    {h : CmdHandler S E Cmd} {R : Type} {cmd : Cmd R} {m : Moment} {ids : Nat → Int64} {s : S}
    {raw raw' : Sql.State} {a : R} (hr : DbState.Stores raw s)
    (hexec : sqlExec h cmd m ids raw = some (.ok (a, raw'))) :
    ∃ s', leanExec h cmd m ids s = some (.ok (a, s')) ∧ DbState.Stores raw' s' := by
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
stores a typed snapshot `Semantics.spec` reaches. -/
theorem sqlSpec_refines {S E : Type} [DbState S] {Cmd : Type → Type}
    (h : CmdHandler S E Cmd) {initDb : S} {initRaw : Sql.State} (hinit : DbState.Stores initRaw initDb) :
    Refines (Semantics.sqlSpec h initRaw) (Semantics.spec h initDb) Stores where
  init raw hraw := by
    subst hraw
    exact ⟨{ db := initDb }, rfl, hinit⟩
  step raw w ev raw' hR hstep := by
    cases hstep with
    | commit hexec =>
      obtain ⟨s', hlean, hrep'⟩ := leanExec_of_sqlExec_ok hR hexec
      exact ⟨[_], _, .single (.commit hlean), hrep'⟩
    | crash =>
      exact ⟨[.crash], _, .single .crash, DbState.stores_clearUnlogged hR⟩

/-- **End-to-end SQL store-level all-runs invariant theorem (stored pre-state).**
If the raw database `initRaw` stores `initDb`, `I initDb`, every command of `h` preserves `I`
on stored pre-states (`CmdPreservesStored h.run I`), and `I` survives `DbState.clearUnlogged`
across a database crash, then every raw database `Semantics.sqlSpec h initRaw` reaches across
every sequence of transactions committed by `DbM.runViaSql` and database crashes stores a typed
state satisfying `I`. -/
theorem invariant_sql_stored {S E : Type} [DbState S] {Cmd : Type → Type}
    {h : CmdHandler S E Cmd} {initDb : S} {initRaw : Sql.State} {I : S → Prop}
    (hrep : DbState.Stores initRaw initDb) (hinit : I initDb) (hpres : CmdPreservesStored h.run I)
    (hcrash : ∀ s, DbState.Stored s → I s → I (DbState.clearUnlogged s) := by intro _ _ h; exact h) :
    (Semantics.sqlSpec h initRaw).Invariant (fun w => ∃ s : S, DbState.Stores w.db s ∧ I s) := by
  apply Spec.Invariant.of_inductive
  · intro w hw
    subst hw
    exact ⟨initDb, hrep, hinit⟩
  · intro raw ev raw' ⟨s, hR, hI⟩ hstep
    cases hstep with
    | commit hexec =>
      obtain ⟨s', hlean, hR'⟩ := leanExec_of_sqlExec_ok hR hexec
      obtain ⟨n, hrun⟩ := leanExec_ok hlean
      exact ⟨s', hR', (hpres _).run_ok (.of_stores hR) hI hrun⟩
    | crash =>
      exact ⟨DbState.clearUnlogged s, DbState.stores_clearUnlogged hR,
        hcrash s (.of_stores hR) hI⟩

/-- **End-to-end SQL store-level all-runs invariant theorem.**
If the raw database `initRaw` stores `initDb`, `I initDb`, every command of `h` preserves `I`
(`CmdPreserves h.run I`), and `I` survives `DbState.clearUnlogged` across a database crash, then
every raw database `Semantics.sqlSpec h initRaw` reaches across every sequence of transactions committed
by `DbM.runViaSql` and database crashes stores a typed state satisfying `I`. -/
theorem invariant_sql {S E : Type} [DbState S] {Cmd : Type → Type}
    {h : CmdHandler S E Cmd} {initDb : S} {initRaw : Sql.State} {I : S → Prop}
    (hrep : DbState.Stores initRaw initDb) (hinit : I initDb) (hpres : CmdPreserves h.run I)
    (hcrash : ∀ s, I s → I (DbState.clearUnlogged s) := by intro s h; exact h) :
    (Semantics.sqlSpec h initRaw).Invariant (fun w => ∃ s : S, DbState.Stores w.db s ∧ I s) :=
  invariant_sql_stored hrep hinit hpres.toStored (fun s _ hI => hcrash s hI)

/-- **Store-level transition (`StepInvariant`) theorem (`DbM`).**
Under reachable invariant `I`, if every command of `h` satisfies `StepPreserves I T` and
`T s (DbState.clearUnlogged s)` holds across crashes, every store transition `w → w'` from a
reachable state satisfies `T w.db w'.db`. -/
theorem stepInvariant {S E : Type} [DbState S] {Cmd : Type → Type}
    {h : CmdHandler S E Cmd} {initDb : S} {I : S → Prop} {T : S → S → Prop}
    (hinit : I initDb) (hpres : CmdPreserves h.run I) (hstep : CmdStepPreserves h.run I T)
    (hcrashI : ∀ s, I s → I (DbState.clearUnlogged s) := by intro s h; exact h)
    (hcrashT : ∀ s, I s → T s (DbState.clearUnlogged s)) :
    (Semantics.spec h initDb).StepInvariant (fun w w' => T w.db w'.db) := by
  refine Spec.StepInvariant.of_under (invariant hinit hpres hcrashI) fun w ev w' hI htr => ?_
  cases htr with
  | commit hexec =>
    obtain ⟨n, hrun⟩ := leanExec_ok hexec
    exact (hstep _).run_ok hI hrun
  | crash => exact hcrashT w.db hI

/-- Every single SQL store transition from `raw` storing `s` (`I s`) advances to a `raw'` storing
some `s'` satisfying `I s' ∧ T s s'`, when preservation obligations assume `DbState.Stored`. -/
theorem step_sql_rel_stored {S E : Type} [DbState S] {Cmd : Type → Type}
    {h : CmdHandler S E Cmd} {initRaw : Sql.State} {I : S → Prop} {T : S → S → Prop}
    (hpres : CmdPreservesStored h.run I) (hstep : CmdStepPreservesStored h.run I T)
    (hcrashI : ∀ s, DbState.Stored s → I s → I (DbState.clearUnlogged s))
    (hcrashT : ∀ s, DbState.Stored s → I s → T s (DbState.clearUnlogged s))
    {raw raw' : Snapshot Sql.State} {ev : Event Cmd}
    (htr : (Semantics.sqlSpec h initRaw).Tr raw ev raw')
    {s : S} (hR : DbState.Stores raw.db s) (hI : I s) :
    ∃ s' : S, DbState.Stores raw'.db s' ∧ I s' ∧ T s s' := by
  cases htr with
  | commit hexec =>
    obtain ⟨s', hlean, hR'⟩ := leanExec_of_sqlExec_ok hR hexec
    obtain ⟨n, hrun⟩ := leanExec_ok hlean
    exact ⟨s', hR', (hpres _).run_ok (.of_stores hR) hI hrun,
      (hstep _).run_ok (.of_stores hR) hI hrun⟩
  | crash =>
    exact ⟨DbState.clearUnlogged s, DbState.stores_clearUnlogged hR,
      hcrashI s (.of_stores hR) hI, hcrashT s (.of_stores hR) hI⟩

/-- Every single SQL store transition from `raw` storing `s` (`I s`) advances to a `raw'` storing
some `s'` satisfying `I s' ∧ T s s'`. -/
theorem step_sql_rel {S E : Type} [DbState S] {Cmd : Type → Type}
    {h : CmdHandler S E Cmd} {initRaw : Sql.State} {I : S → Prop} {T : S → S → Prop}
    (hpres : CmdPreserves h.run I) (hstep : CmdStepPreserves h.run I T)
    (hcrashI : ∀ s, I s → I (DbState.clearUnlogged s))
    (hcrashT : ∀ s, I s → T s (DbState.clearUnlogged s))
    {raw raw' : Snapshot Sql.State} {ev : Event Cmd}
    (htr : (Semantics.sqlSpec h initRaw).Tr raw ev raw')
    {s : S} (hR : DbState.Stores raw.db s) (hI : I s) :
    ∃ s' : S, DbState.Stores raw'.db s' ∧ I s' ∧ T s s' :=
  step_sql_rel_stored hpres.toStored hstep.toStored
    (fun s _ hI => hcrashI s hI) (fun s _ hI => hcrashT s hI) htr hR hI

/-- **End-to-end SQL store-level transition (`StepInvariant`) theorem (stored pre-state).**
Every SQL store step `raw → raw'` from a reachable state relates pre/post typed states `(s, s')`
satisfying `I s ∧ I s' ∧ T s s'`. -/
theorem stepInvariant_sql_stored {S E : Type} [DbState S] {Cmd : Type → Type}
    {h : CmdHandler S E Cmd} {initDb : S} {initRaw : Sql.State} {I : S → Prop} {T : S → S → Prop}
    (hrep : DbState.Stores initRaw initDb) (hinit : I initDb)
    (hpres : CmdPreservesStored h.run I) (hstep : CmdStepPreservesStored h.run I T)
    (hcrashI : ∀ s, DbState.Stored s → I s → I (DbState.clearUnlogged s) := by intro _ _ h; exact h)
    (hcrashT : ∀ s, DbState.Stored s → I s → T s (DbState.clearUnlogged s)) :
    (Semantics.sqlSpec h initRaw).StepInvariant
      (fun raw raw' => ∃ s s' : S, DbState.Stores raw.db s ∧ DbState.Stores raw'.db s' ∧ I s ∧ I s' ∧ T s s') := by
  refine Spec.StepInvariant.of_under (invariant_sql_stored hrep hinit hpres hcrashI)
    fun raw ev raw' ⟨s, hR, hI⟩ htr => ?_
  obtain ⟨s', hR', hI', hT⟩ := step_sql_rel_stored hpres hstep hcrashI hcrashT htr hR hI
  exact ⟨s, s', hR, hR', hI, hI', hT⟩

/-- **End-to-end SQL store-level transition (`StepInvariant`) theorem.**
Every SQL store step `raw → raw'` from a reachable state relates pre/post typed states `(s, s')`
satisfying `I s ∧ I s' ∧ T s s'`. -/
theorem stepInvariant_sql {S E : Type} [DbState S] {Cmd : Type → Type}
    {h : CmdHandler S E Cmd} {initDb : S} {initRaw : Sql.State} {I : S → Prop} {T : S → S → Prop}
    (hrep : DbState.Stores initRaw initDb) (hinit : I initDb)
    (hpres : CmdPreserves h.run I) (hstep : CmdStepPreserves h.run I T)
    (hcrashI : ∀ s, I s → I (DbState.clearUnlogged s) := by intro s h; exact h)
    (hcrashT : ∀ s, I s → T s (DbState.clearUnlogged s)) :
    (Semantics.sqlSpec h initRaw).StepInvariant
      (fun raw raw' => ∃ s s' : S, DbState.Stores raw.db s ∧ DbState.Stores raw'.db s' ∧ I s ∧ I s' ∧ T s s') :=
  stepInvariant_sql_stored hrep hinit hpres.toStored hstep.toStored
    (fun s _ hI => hcrashI s hI) (fun s _ hI => hcrashT s hI)

/-- Multi-step SQL store monotonicity (stored pre-state): when `T` is reflexive on stored `I`
states and transitive, any multi-step SQL run `raw →* raw'` from `raw` storing `s` (`I s`)
reaches `raw'` storing some `s'` with `I s' ∧ T s s'`. -/
theorem mtr_sql_rel_stored {S E : Type} [DbState S] {Cmd : Type → Type}
    {h : CmdHandler S E Cmd} {initRaw : Sql.State} {I : S → Prop} {T : S → S → Prop}
    (hpres : CmdPreservesStored h.run I) (hstep : CmdStepPreservesStored h.run I T)
    (hcrashI : ∀ s, DbState.Stored s → I s → I (DbState.clearUnlogged s))
    (hcrashT : ∀ s, DbState.Stored s → I s → T s (DbState.clearUnlogged s))
    (hrefl : ∀ s, DbState.Stored s → I s → T s s)
    (htrans : ∀ a b c, T a b → T b c → T a c)
    {raw raw' : Snapshot Sql.State} {ls : List (Event Cmd)}
    (hmtr : (Semantics.sqlSpec h initRaw).MTr raw ls raw')
    {s : S} (hR : DbState.Stores raw.db s) (hI : I s) :
    ∃ s' : S, DbState.Stores raw'.db s' ∧ I s' ∧ T s s' := by
  induction hmtr generalizing s with
  | refl => exact ⟨s, hR, hI, hrefl s (.of_stores hR) hI⟩
  | step htr _ ih =>
    obtain ⟨s₁, hR₁, hI₁, hT₁⟩ := step_sql_rel_stored hpres hstep hcrashI hcrashT htr hR hI
    obtain ⟨s₂, hR₂, hI₂, hT₂⟩ := ih hR₁ hI₁
    exact ⟨s₂, hR₂, hI₂, htrans s s₁ s₂ hT₁ hT₂⟩

/-- Multi-step SQL store monotonicity: when `T` is reflexive on `I` and transitive, any multi-step
SQL run `raw →* raw'` from `raw` storing `s` (`I s`) reaches `raw'` storing some `s'` with
`I s' ∧ T s s'`. -/
theorem mtr_sql_rel {S E : Type} [DbState S] {Cmd : Type → Type}
    {h : CmdHandler S E Cmd} {initRaw : Sql.State} {I : S → Prop} {T : S → S → Prop}
    (hpres : CmdPreserves h.run I) (hstep : CmdStepPreserves h.run I T)
    (hcrashI : ∀ s, I s → I (DbState.clearUnlogged s))
    (hcrashT : ∀ s, I s → T s (DbState.clearUnlogged s))
    (hrefl : ∀ s, I s → T s s)
    (htrans : ∀ a b c, T a b → T b c → T a c)
    {raw raw' : Snapshot Sql.State} {ls : List (Event Cmd)}
    (hmtr : (Semantics.sqlSpec h initRaw).MTr raw ls raw')
    {s : S} (hR : DbState.Stores raw.db s) (hI : I s) :
    ∃ s' : S, DbState.Stores raw'.db s' ∧ I s' ∧ T s s' :=
  mtr_sql_rel_stored hpres.toStored hstep.toStored
    (fun s _ hI => hcrashI s hI) (fun s _ hI => hcrashT s hI) (fun s _ hI => hrefl s hI)
    htrans hmtr hR hI

end Semantics

end Lanes.Db.DbM
