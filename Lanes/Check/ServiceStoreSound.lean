/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.ServiceSound
public import Lanes.Db.DbMStoreSound

/-! `Service.model` refines the store's step relation: every database a service reaches, the store running its commands reaches. -/

@[expose] public section

namespace Lanes.Check.Service

open Lanes.Db Lanes.Db.DbM Lanes.Model

variable {X S E Q A R D OE : Type} [DbState S] {L : Type → Type} {M : Type} {Cmd : Type → Type}

/-- Every transaction the program can come to is a command of `h`. -/
def Uses (h : CmdHandler S E Cmd) : Workflow S E Q A R → Prop
  | .done _ => True
  | .query _ k => ∀ o, Uses h (k o)
  | .txn t k => (∃ cmd, t = h.run cmd) ∧ ∀ o, Uses h (k o)
  | .watch _ k => ∀ o, Uses h (k o)
  | .call _ _ k => ∀ reply, Uses h (k reply)

theorem Uses.rest {h : CmdHandler S E Cmd} : ∀ (seen : List (Seen S A M)) {t : Workflow S E Q A R},
    Uses h t → Uses h (rest seen t)
  | [], _, hu => hu
  | saw :: seen, t, hu => by
    cases t with
    | offload op => exact nomatch op
    | _ =>
      cases saw <;> simp only [Service.rest] <;>
        first
          | exact hu
          | exact Uses.rest seen (hu _)
          | exact Uses.rest seen (hu.2 _)

theorem Uses.map {h : CmdHandler S E Cmd} {R' : Type} (f : R → R') :
    ∀ {t : Workflow S E Q A R}, Uses h t → Uses h (t.map f)
  | .done _, _ => trivial
  | .query _ _, hu => fun o => Uses.map f (hu o)
  | .txn _ _, hu => ⟨hu.1, fun o => Uses.map f (hu.2 o)⟩
  | .watch _ _, hu => fun o => Uses.map f (hu o)
  | .call .., hu => fun reply => Uses.map f (hu reply)

/-- A program whose transactions are commands of `h` keeps what every command preserves. -/
theorem Uses.preserves {h : CmdHandler S E Cmd} {I : S → Prop} (hpres : CmdPreserves h.run I) :
    ∀ {t : Workflow S E Q A R}, Uses h t → Preserves I t
  | .done _, _ => trivial
  | .query _ _, hu => fun o => Uses.preserves hpres (hu o)
  | .txn _ _, hu => ⟨by obtain ⟨cmd, rfl⟩ := hu.1; exact hpres cmd, fun o => Uses.preserves hpres (hu.2 o)⟩
  | .watch _ _, hu => fun o => Uses.preserves hpres (hu o)
  | .call .., hu => fun reply => Uses.preserves hpres (hu reply)

/-- Every transaction the `Program` can come to is a command of `h`. -/
def UsesProgram (h : CmdHandler S E Cmd) : Program S E Q A R L → Prop
  | .done _ => True
  | .query _ k => ∀ o, UsesProgram h (k o)
  | .txn t k => (∃ cmd, t = h.run cmd) ∧ ∀ o, UsesProgram h (k o)
  | .watch _ k => ∀ o, UsesProgram h (k o)
  | .call _ _ k => ∀ reply, UsesProgram h (k reply)
  | .offload (.bytes _) k => ∀ b, UsesProgram h (k b)
  | .offload (.mem _) k => ∀ b, UsesProgram h (k b)

theorem UsesProgram.ofWorkflow {h : CmdHandler S E Cmd} :
    ∀ {t : Workflow S E Q A R}, Uses h t → UsesProgram h (Program.ofWorkflow (L := L) t)
  | .done _, _ => trivial
  | .query _ _, hu => fun o => ofWorkflow (hu o)
  | .txn _ _, hu => ⟨hu.1, fun o => ofWorkflow (hu.2 o)⟩
  | .watch _ _, hu => fun o => ofWorkflow (hu o)
  | .call _ _ _, hu => fun reply => ofWorkflow (hu reply)
  | .offload op _, _ => nomatch op

theorem UsesProgram.restProgram {h : CmdHandler S E Cmd} (mem : Model.Mem L M) :
    ∀ (seen : List (Seen S A M)) {t : Program S E Q A R L},
      UsesProgram h t → UsesProgram h (Service.restProgram mem seen t)
  | [], _, hu => hu
  | saw :: seen, t, hu => by
    cases t with
    | offload op k =>
      cases op with
      | bytes n =>
        cases saw <;> simp only [Service.restProgram]
        all_goals first
          | exact hu
          | exact UsesProgram.restProgram mem seen (hu _)
      | mem op =>
        cases saw <;> simp only [Service.restProgram]
        all_goals first
          | exact hu
          | exact UsesProgram.restProgram mem seen (hu _)
    | _ =>
      cases saw <;> simp only [Service.restProgram] <;>
        first
          | exact hu
          | exact UsesProgram.restProgram mem seen (hu _)
          | exact UsesProgram.restProgram mem seen (hu.2 _)

variable (app : Setup X S E Q A R D OE L M)

/-- The database a step leaves is the one it found, or the one a transaction of a task in
flight, or of one not answered, commits from it. -/
theorem stepTask_commits {s s' : State X S A R D M} {i : Nat} {r : Running X S A M} {l : Label X A OE}
    (h : (l, s') ∈ app.stepTask s i r) :
    s'.db = s.db ∨ ∃ (β : Type) (c : TxnM S E β) (k : Outcome E β → Program S E Q A R L) (a : β)
      (used : Nat), app.left r = .txn c k ∧
        c.run (app.moment s) (ids s.nextId) 0 s.db = .ok (a, s'.db, used) := by
  unfold Setup.stepTask at h
  split at h
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; exact .inl rfl
  · simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩ | h
    · exact .inl rfl
    · exact .inl (storeFaults_db (fun _ => rfl) h)
  · next c k heq =>
    simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩ | h
    · cases hrun : c.run (app.moment s) (ids s.nextId) 0 s.db with
      | error e => exact .inl (by simp [Setup.commit, Setup.put, hrun])
      | ok res =>
        obtain ⟨a, db', used⟩ := res
        exact .inr ⟨_, c, k, a, used, heq, by simp [Setup.commit, Setup.put, hrun]⟩
    · exact .inl (storeFaults_db (lose := fun s => { s with lost := s.lost ++ [r] }) (fun _ => rfl) h)
  · simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩ | h
    · exact .inl rfl
    · exact .inl (storeFaults_db (fun _ => rfl) h)
  · split at h
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; exact .inl rfl
    · simp only [List.mem_append, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨_, -, _, -, -, rfl⟩ | h
      · exact .inl rfl
      · split at h <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at h
        obtain ⟨-, rfl⟩ := h; exact .inl rfl
  · simp only [List.mem_map, Prod.mk.injEq] at h
    obtain ⟨_, -, -, rfl⟩ := h; exact .inl rfl
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; exact .inl rfl

variable [BEq X]

theorem next_commits {s s' : State X S A R D M} {l : Label X A OE} (h : (l, s') ∈ app.next s) :
    s'.db = s.db ∨ s'.db = DbState.clearUnlogged s.db ∨
      ∃ (r : Running X S A M) (β : Type) (c : TxnM S E β)
        (k : Outcome E β → Program S E Q A R L) (a : β) (used : Nat) (moment : Moment) (firstId : Int64),
        app.left r = .txn c k ∧ c.run moment (ids firstId) 0 s.db = .ok (a, s'.db, used) := by
  simp only [Setup.next, List.mem_append] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
  · obtain ⟨_, _, -, -, ⟨-, rfl⟩ | ⟨-, -, rfl⟩⟩ := (mem_startSteps app).mp h <;> exact .inl rfl
  · simp only [Setup.taskSteps, List.mem_flatMap] at h
    obtain ⟨⟨r, i⟩, -, h⟩ := h
    rcases stepTask_commits app h with hdb | ⟨β, c, k, a, used, heq, hrun⟩
    · exact .inl hdb
    · exact .inr (.inr ⟨r, β, c, k, a, used, _, _, heq, hrun⟩)
  · unfold Setup.crashSteps at h
    split at h <;> simp only [List.mem_map, Prod.mk.injEq, List.not_mem_nil] at h
    obtain ⟨_, -, -, rfl⟩ := h; exact .inl rfl
  · simp only [Setup.lateSteps, List.mem_map] at h
    obtain ⟨⟨r, i⟩, -, h⟩ := h
    split at h
    · next c k heq =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj h
      cases hrun : c.run (app.moment s) (ids s.nextId) 0 s.db with
      | error e =>
        refine .inl ?_
        simp only [Setup.commit]
        rw [show app.moment { s with lost := s.lost.eraseIdx i } = app.moment s from rfl, hrun]
      | ok res =>
        obtain ⟨a, db', used⟩ := res
        refine .inr (.inr ⟨r, _, c, k, a, used, app.moment s, s.nextId, heq, ?_⟩)
        simp only [Setup.commit]
        rw [show app.moment { s with lost := s.lost.eraseIdx i } = app.moment s from rfl, hrun]
    all_goals obtain ⟨-, rfl⟩ := Prod.mk.inj h; exact .inl rfl
  · obtain ⟨_, _, _, _, -, -, -, -, -, rfl⟩ := (mem_eventSteps app).mp h; exact .inl rfl
  · simp only [Setup.tickSteps, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨_, -, -, rfl⟩ := h; exact .inl rfl
  · obtain ⟨_, -, -, -, -, rfl⟩ := (mem_restartSteps app).mp h; exact .inl rfl
  · unfold Setup.dbCrashSteps at h
    split at h <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at h
    obtain ⟨-, rfl⟩ := h; exact .inr (.inl rfl)

/-- **Program services refine the store (including nondeterministic `randomBytes` branching).** -/
theorem refines_storeProgram (h : CmdHandler S E Cmd)
    (huses : ∀ t x, UsesProgram h (app.runProgram t x)) :
    Refines (model app).toSpec (Semantics.spec h app.db)
      (fun s w => w.db = s.db) where
  init s hs := by
    simp only [Machine.toSpec, model, List.mem_singleton] at hs
    subst hs
    exact ⟨{ db := app.db }, rfl, rfl⟩
  step s w l s' hR htr := by
    rcases next_commits app htr with
      hsame | hcrash | ⟨r, β, c, k, a, used, moment, firstId, heq, hrun⟩
    · exact ⟨[], w, .refl, hR.trans hsame.symm⟩
    · exact ⟨[.crash], { db := DbState.clearUnlogged w.db }, .single .crash, by
        dsimp; rw [hR, hcrash]⟩
    · have hu : UsesProgram h (app.left r) :=
        UsesProgram.restProgram app.mem r.seen (huses r.started_ms r.start)
      rw [heq] at hu
      obtain ⟨cmd, rfl⟩ := hu.1
      have hexec : Semantics.leanExec h cmd moment (ids firstId) w.db = some (.ok (a, s'.db)) := by
        simp [Semantics.leanExec, hR, hrun, Except.map]
      exact ⟨_, { db := s'.db }, .single (.commit hexec), rfl⟩

/-- **Clock-aware services refine the store.** When every transaction of `app.runProgram t x` is a
command of `h`, each step of `Service.model` leaves the database as it was, resets unlogged tables
on a database crash (`Semantics.Step.crash`), or is a committed command of `Semantics.spec h`. -/
theorem refines_storeAt (h : CmdHandler S E Cmd) (huses : ∀ t x, UsesProgram h (app.runProgram t x)) :
    Refines (model app).toSpec (Semantics.spec h app.db)
      (fun s w => w.db = s.db) :=
  refines_storeProgram app h huses

/-- **The service refines the store.** When every transaction of every task is a command of
`h`, each step of `Service.model` leaves the database as it was, resets unlogged tables on a
database crash, or is a committed command of `Semantics.spec h`: the model reaches no database the
store's step relation does not. -/
theorem refines_store (h : CmdHandler S E Cmd) (huses : ∀ x, Uses h (app.task x))
    (htaskAt : app.taskAt = none := by rfl) :
    Refines (model app).toSpec (Semantics.spec h app.db)
      (fun s w => w.db = s.db) :=
  refines_storeProgram app h fun _ x => by
    simp [Setup.runProgram, htaskAt]; exact UsesProgram.ofWorkflow (huses x)

theorem invariantAt_of_store (h : CmdHandler S E Cmd) (huses : ∀ t x, UsesProgram h (app.runProgram t x))
    {I : S → Prop} (hinit : I app.db) (hpres : CmdPreserves h.run I)
    (hcrash : ∀ s, I s → I (DbState.clearUnlogged s) := by intro s h; exact h) :
    (model app).toSpec.Invariant fun s => I s.db := fun s hs => by
  obtain ⟨w, hdb, hI⟩ :=
    (refines_storeAt app h huses).preserves_invariant (Semantics.invariant hinit hpres hcrash) s hs
  exact hdb ▸ hI

/-- What every command of `h` preserves holds of the database in every state of a service whose
transactions are commands of `h`: `Semantics.invariant`, carried along the refinement. -/
theorem invariant_of_store (h : CmdHandler S E Cmd) (huses : ∀ x, Uses h (app.task x))
    {I : S → Prop} (hinit : I app.db) (hpres : CmdPreserves h.run I)
    (htaskAt : app.taskAt = none := by rfl)
    (hcrash : ∀ s, I s → I (DbState.clearUnlogged s) := by intro s h; exact h) :
    (model app).toSpec.Invariant fun s => I s.db :=
  invariantAt_of_store app h
    (fun _ x => by simp [Setup.runProgram, htaskAt]; exact UsesProgram.ofWorkflow (huses x))
    hinit hpres hcrash

end Lanes.Check.Service
