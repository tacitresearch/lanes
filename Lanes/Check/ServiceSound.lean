/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.Service
public import Lanes.Db.DbMSound

/-! An invariant every transaction of every task preserves holds in every state of `Service.model`. -/

@[expose] public section

namespace Lanes.Check.Service

open Lanes.Db

variable {X S E Q A R D OE : Type} [Tables S]

/-- Every transaction the program can come to, whatever it is answered, preserves `I`. -/
def Keeps (I : S → Prop) : Program S E Q A R → Prop
  | .done _ => True
  | .query _ k => ∀ o, Keeps I (k o)
  | .txn c k => c.Preserves I ∧ ∀ o, Keeps I (k o)
  | .watch _ k => ∀ o, Keeps I (k o)
  | .call _ _ k => ∀ reply, Keeps I (k reply)

theorem Keeps.rest {I : S → Prop} : ∀ (seen : List (Seen S A)) {t : Program S E Q A R},
    Keeps I t → Keeps I (rest seen t)
  | [], _, h => h
  | saw :: seen, t, h => by
    cases t <;> cases saw <;> simp only [Service.rest] <;>
      first
        | exact h
        | exact Keeps.rest seen (h _)
        | exact Keeps.rest seen (h.2 _)

/-- A program that calls nothing outside, each of whose transactions `Txn` admits. -/
def Front (Txn : ∀ {β : Type}, TxnME S E β → Prop) : Program S E Q A R → Prop
  | .done _ => True
  | .query _ k => ∀ o, Front Txn (k o)
  | .txn t k => Txn t ∧ ∀ o, Front Txn (k o)
  | .watch _ k => ∀ o, Front Txn (k o)
  | .call .. => False

theorem Front.imp {Txn Txn' : ∀ {β : Type}, TxnME S E β → Prop}
    (h : ∀ {β : Type} (t : TxnME S E β), Txn t → Txn' t) :
    ∀ {p : Program S E Q A R}, Front Txn p → Front Txn' p
  | .done _, _ => trivial
  | .query _ _, hp => fun o => Front.imp h (hp o)
  | .txn _ _, hp => ⟨h _ hp.1, fun o => Front.imp h (hp.2 o)⟩
  | .watch _ _, hp => fun o => Front.imp h (hp o)
  | .call .., hp => hp

variable (app : App X S E Q A R D OE) {I : S → Prop}

theorem commit_db {β : Type} {c : TxnME S E β} (hc : c.Preserves I) {s : State X S A R D}
    (hs : I s.db) : I (app.commit c s).db := by
  unfold App.commit
  split
  · next hrun => exact hc.run_ok hs hrun
  · exact hs

omit [Tables S] in
theorem storeFaults_db {s s' : State X S A R D} {i : Nat} {r : Running X S A}
    {lose : State X S A R D → State X S A R D} {l : Label X A OE}
    (hlose : ∀ s, (lose s).db = s.db) (h : (l, s') ∈ App.storeFaults s i r lose) : s'.db = s.db := by
  simp only [App.storeFaults, List.mem_append] at h
  rcases h with h | h <;> split at h <;> simp only [List.mem_singleton, Prod.mk.injEq,
    List.not_mem_nil] at h
  · obtain ⟨-, rfl⟩ := h; rfl
  · obtain ⟨-, rfl⟩ := h; simp [App.put, hlose]

theorem stepTask_db (hkeeps : ∀ x, Keeps I (app.task x)) {s s' : State X S A R D} {i : Nat}
    {r : Running X S A} {l : Label X A OE} (hs : I s.db) (h : (l, s') ∈ app.stepTask s i r) :
    I s'.db := by
  have hleft : Keeps I (app.left r) := Keeps.rest r.seen (hkeeps r.start)
  unfold App.stepTask at h
  split at h
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; exact hs
  · simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩ | h
    · exact hs
    · exact storeFaults_db (fun _ => rfl) h ▸ hs
  · next c k heq =>
    rw [heq] at hleft
    simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩ | h
    · exact commit_db app hleft.1 hs
    · have hdb : s'.db = s.db :=
        storeFaults_db (lose := fun s => { s with lost := s.lost ++ [r] }) (fun _ => rfl) h
      exact hdb ▸ hs
  · simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩ | h
    · exact hs
    · exact storeFaults_db (fun _ => rfl) h ▸ hs
  · split at h
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; exact hs
    · simp only [List.mem_append, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨_, -, _, -, -, rfl⟩ | h
      · exact hs
      · split at h <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at h
        obtain ⟨-, rfl⟩ := h; exact hs

variable [BEq X]

/-- A step of the model keeps what every transaction of every task preserves. -/
theorem next_db (hkeeps : ∀ x, Keeps I (app.task x)) {s s' : State X S A R D} {l : Label X A OE}
    (hs : I s.db) (h : (l, s') ∈ app.next s) : I s'.db := by
  simp only [App.next, List.mem_append] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · simp only [App.startSteps, List.mem_append, List.mem_map, Prod.mk.injEq] at h
    rcases h with ⟨_, -, -, rfl⟩ | h
    · exact hs
    · split at h <;> simp only [List.mem_map, Prod.mk.injEq, List.not_mem_nil] at h
      obtain ⟨_, -, -, rfl⟩ := h; exact hs
  · simp only [App.taskSteps, List.mem_flatMap] at h
    obtain ⟨_, -, h⟩ := h
    exact stepTask_db app hkeeps hs h
  · unfold App.crashSteps at h
    split at h <;> simp only [List.mem_map, Prod.mk.injEq, List.not_mem_nil] at h
    obtain ⟨_, -, -, rfl⟩ := h; exact hs
  · simp only [App.lateSteps, List.mem_map] at h
    obtain ⟨⟨r, i⟩, -, h⟩ := h
    have hleft : Keeps I (app.left r) := Keeps.rest r.seen (hkeeps r.start)
    split at h
    · next c k heq =>
      rw [heq] at hleft
      obtain ⟨-, rfl⟩ := Prod.mk.inj h
      exact commit_db app hleft.1 hs
    all_goals obtain ⟨-, rfl⟩ := Prod.mk.inj h; exact hs
  · simp only [App.eventSteps, List.mem_filterMap] at h
    obtain ⟨_, -, h⟩ := h
    split at h
    · obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨-, rfl⟩ := Prod.mk.inj h; exact hs
    · simp at h
  · simp only [App.tickSteps, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨_, -, -, rfl⟩ := h; exact hs

/-- **Per-transaction invariants hold of the service.** If the database starts in `I` and every
transaction a task can issue preserves `I` (`DbM.Preserves`), `I` holds of the database in every
reachable state of `Service.model`: under every interleaving of the tasks' steps, crash, failed
or unanswered call, late commit, outside event and move of the clock. -/
theorem invariant (hinit : I app.db) (hkeeps : ∀ x, Keeps I (app.task x)) :
    (model app).toSpec.Invariant fun s => I s.db := by
  refine Lanes.Model.Spec.Invariant.of_inductive ?_ ?_
  · intro s hs
    simp only [Model.toSpec, model, List.mem_singleton] at hs
    subst hs; exact hinit
  · intro s l s' hs htr
    exact next_db app hkeeps hs htr

section Routes

open Lanes.Http Lanes.Http.Effect

universe u v

/-- A route's task keeps what every command and query of the application preserves. -/
theorem Routes.task_keeps {Q' : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type}
    {OQ OA : Type} (rt : Routes Q' Cmd Ext S E OQ OA) (observe : Response → R)
    (hcmd : ∀ {β : Type} (c : Cmd β), (rt.cmd c).Preserves I) :
    ∀ e : RouteEff Q' Cmd Ext E Response, Keeps I (rt.task observe e) := by
  intro e
  induction e with
  | pure _ => trivial
  | query _ _ ih => exact fun o => ih o
  | liveQuery _ _ _ ih => exact fun _ => ih _ _
  | txn c _ ih => exact ⟨hcmd c, fun o => ih o⟩
  | hashPassword _ _ ih => exact ih _
  | verifyPassword _ _ _ ih => exact ih _
  | randomBytes _ _ ih => exact ih _
  | httpCall req _ ih =>
    simp only [Routes.task]
    split
    · exact fun reply => ih _
    · exact ih _
  | stream _ _ _ => trivial
  | streamPull _ _ _ => trivial
  | ws handler post =>
    intro o
    simp only
    split <;> trivial
  | ext _ _ ih => exact ih _

/-- A route's task that maps no outbound request to an outside call is the application's own:
it calls nothing outside, and each of its transactions is a command of the application. -/
theorem Routes.task_front {Q' : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type}
    {OQ OA : Type} (rt : Routes Q' Cmd Ext S E OQ OA) (observe : Response → R)
    (hhttp : ∀ req, rt.http req = none) :
    ∀ e : RouteEff Q' Cmd Ext E Response,
      Front (fun {β} t => ∃ c : Cmd β, t = rt.cmd c) (rt.task observe e) := by
  intro e
  induction e with
  | pure _ => trivial
  | query _ _ ih => exact fun o => ih o
  | liveQuery _ _ _ ih => exact fun _ => ih _ _
  | txn c _ ih => exact ⟨⟨c, rfl⟩, fun o => ih o⟩
  | hashPassword _ _ ih => exact ih _
  | verifyPassword _ _ _ ih => exact ih _
  | randomBytes _ _ ih => exact ih _
  | httpCall req _ ih =>
    simp only [Routes.task, hhttp]
    exact ih _
  | stream _ _ _ => trivial
  | streamPull _ _ _ => trivial
  | ws handler post =>
    intro o
    simp only
    split <;> trivial
  | ext _ _ ih => exact ih _

end Routes

end Lanes.Check.Service
