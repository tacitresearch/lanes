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

end Store

end Lanes.Db.DbM
