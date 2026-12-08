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
    cases t with
    | offload op => exact nomatch op
    | _ =>
      cases saw <;> simp only [Service.rest] <;>
        first
          | exact h
          | exact Keeps.rest seen (h _)
          | exact Keeps.rest seen (h.2 _)

/-- A program that calls nothing outside, each of whose transactions `Txn` admits. -/
def Front (Txn : ∀ {β : Type}, TxnM S E β → Prop) : Program S E Q A R → Prop
  | .done _ => True
  | .query _ k => ∀ o, Front Txn (k o)
  | .txn t k => Txn t ∧ ∀ o, Front Txn (k o)
  | .watch _ k => ∀ o, Front Txn (k o)
  | .call .. => False

theorem Front.imp {Txn Txn' : ∀ {β : Type}, TxnM S E β → Prop}
    (h : ∀ {β : Type} (t : TxnM S E β), Txn t → Txn' t) :
    ∀ {p : Program S E Q A R}, Front Txn p → Front Txn' p
  | .done _, _ => trivial
  | .query _ _, hp => fun o => Front.imp h (hp o)
  | .txn _ _, hp => ⟨h _ hp.1, fun o => Front.imp h (hp.2 o)⟩
  | .watch _ _, hp => fun o => Front.imp h (hp o)
  | .call .., hp => hp

variable (app : App X S E Q A R D OE) {I : S → Prop}

theorem commit_db {β : Type} {c : TxnM S E β} (hc : c.Preserves I) {s : State X S A R D}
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

/-! ## The bounds of a run: tasks in flight, and faults -/

/-- The tasks still to start are among those the application starts with, and with the tasks in
flight they are at most `tasks_max` more. -/
def Within (s : State X S A R D) : Prop :=
  s.todo.length ≤ app.todo.length ∧
    s.tasks.length + s.todo.length ≤ app.tasks_max + app.todo.length

/-- What the faults still to come can take: two steps for each fault left, since a transaction
not answered may commit late, and one for each transaction that may yet commit late. -/
def owed (s : State X S A R D) : Nat :=
  2 * (s.faults.crashes + s.faults.storeFails + s.faults.storeUnknowns + s.faults.callUnknowns)
    + s.lost.length

omit [BEq X] in
theorem commit_sizes {β : Type} (c : TxnM S E β) (s : State X S A R D) :
    (app.commit c s).tasks = s.tasks ∧ (app.commit c s).todo = s.todo
      ∧ (app.commit c s).faults = s.faults ∧ (app.commit c s).lost = s.lost := by
  unfold App.commit
  split <;> simp

/-- What a step leaves of the tasks: as many, or one fewer and those the finished one starts. -/
def Sized (s s' : State X S A R D) : Prop :=
  s'.todo = s.todo ∧
    (s'.tasks.length = s.tasks.length ∨
      ∃ x r, s'.tasks.length + 1 = s.tasks.length + (app.follow x r).length)

omit [BEq X] in
theorem storeFaults_sized {s s' : State X S A R D} {i : Nat} {r : Running X S A}
    {lose : State X S A R D → State X S A R D} {l : Label X A OE}
    (hlose : ∀ s, (lose s).tasks = s.tasks ∧ (lose s).todo = s.todo)
    (h : (l, s') ∈ App.storeFaults s i r lose) : Sized app s s' := by
  simp only [App.storeFaults, List.mem_append] at h
  rcases h with h | h <;> split at h <;> simp only [List.mem_singleton, Prod.mk.injEq,
    List.not_mem_nil] at h
  · obtain ⟨-, rfl⟩ := h; exact ⟨rfl, .inl (by simp [App.put])⟩
  · obtain ⟨-, rfl⟩ := h; exact ⟨by simp [App.put, hlose], .inl (by simp [App.put, hlose])⟩

omit [BEq X] in
theorem stepTask_sized {s s' : State X S A R D} {i : Nat} {r : Running X S A} {l : Label X A OE}
    (hi : i < s.tasks.length) (h : (l, s') ∈ app.stepTask s i r) : Sized app s s' := by
  unfold App.stepTask at h
  split at h
  · next result _ =>
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    refine ⟨rfl, .inr ⟨r.start, result, ?_⟩⟩
    simp only [App.finish, List.length_append, List.length_eraseIdx, hi, ite_true, List.length_map]
    omega
  · simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩ | h
    · exact ⟨rfl, .inl (by simp [App.put])⟩
    · exact storeFaults_sized app (fun _ => ⟨rfl, rfl⟩) h
  · simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩ | h
    · exact ⟨by simp [App.put, commit_sizes], .inl (by simp [App.put, commit_sizes])⟩
    · exact storeFaults_sized app (lose := fun s => { s with lost := s.lost ++ [r] })
        (fun _ => ⟨rfl, rfl⟩) h
  · simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩ | h
    · exact ⟨rfl, .inl (by simp [App.put])⟩
    · exact storeFaults_sized app (fun _ => ⟨rfl, rfl⟩) h
  · split at h
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; exact ⟨rfl, .inl (by simp)⟩
    · simp only [List.mem_append, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨_, -, _, -, -, rfl⟩ | h
      · exact ⟨rfl, .inl (by simp [App.put])⟩
      · split at h <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at h
        obtain ⟨-, rfl⟩ := h; exact ⟨rfl, .inl (by simp [App.put])⟩

/-- A step keeps the tasks within their bound, where a finished task starts at most one. -/
theorem next_within [LawfulBEq X] (hfollow : ∀ x r, (app.follow x r).length ≤ 1) {s s' : State X S A R D}
    {l : Label X A OE} (hs : Within app s) (h : (l, s') ∈ app.next s) : Within app s' := by
  unfold Within at hs ⊢
  simp only [App.next, List.mem_append] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · simp only [App.startSteps, List.mem_append, List.mem_map, Prod.mk.injEq] at h
    rcases h with ⟨x, hx, -, rfl⟩ | h
    · have hmem : x ∈ s.todo := List.mem_eraseDups.mp hx
      have hpos : 0 < s.todo.length := List.length_pos_of_mem hmem
      simp only [List.length_append, List.length_singleton, List.length_erase_of_mem hmem]
      omega
    · split at h <;> simp only [List.mem_map, Prod.mk.injEq, List.not_mem_nil] at h
      obtain ⟨_, -, -, rfl⟩ := h
      simp only [List.length_append, List.length_singleton]
      omega
  · simp only [App.taskSteps, List.mem_flatMap] at h
    obtain ⟨⟨r, i⟩, hmem, h⟩ := h
    have hi : i < s.tasks.length := by
      have := List.mem_zipIdx hmem
      omega
    obtain ⟨htodo, hlen | ⟨x, result, hlen⟩⟩ := stepTask_sized app hi h
    all_goals rw [htodo]
    · omega
    · have := hfollow x result
      omega
  · unfold App.crashSteps at h
    split at h <;> simp only [List.mem_map, Prod.mk.injEq, List.not_mem_nil] at h
    obtain ⟨_, -, -, rfl⟩ := h
    have := List.length_eraseIdx_le s.tasks ‹_ × _›.2
    simp only
    omega
  · simp only [App.lateSteps, List.mem_map] at h
    obtain ⟨⟨r, i⟩, -, h⟩ := h
    split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj h
      simpa only [commit_sizes] using hs
    all_goals obtain ⟨-, rfl⟩ := Prod.mk.inj h; exact hs
  · simp only [App.eventSteps, List.mem_filterMap] at h
    obtain ⟨⟨e, xs⟩, -, h⟩ := h
    dsimp only at h
    split at h
    · obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨-, rfl⟩ := Prod.mk.inj h
      simp only [List.length_append, List.length_map]
      omega
    · simp at h
  · simp only [App.tickSteps, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨_, -, -, rfl⟩ := h; exact hs

/-- **The tasks stay within their bound.** Where a finished task starts at most one, the tasks in
flight and those still to start are at most `tasks_max` and the tasks the application starts
with, in every reachable state of `Service.model`. -/
theorem within [LawfulBEq X] (hfollow : ∀ x r, (app.follow x r).length ≤ 1) :
    (model app).toSpec.Invariant (Within app) := by
  refine Lanes.Model.Spec.Invariant.of_inductive ?_ ?_
  · intro s hs
    simp only [Model.toSpec, model, List.mem_singleton] at hs
    subst hs
    simp [Within, App.init]
  · intro s l s' hs htr
    exact next_within app hfollow hs htr

/-- An application that starts with no task has at most `tasks_max` in flight. -/
theorem tasks_le [LawfulBEq X] (htodo : app.todo = []) (hfollow : ∀ x r, (app.follow x r).length ≤ 1) :
    (model app).toSpec.Invariant fun s => s.tasks.length ≤ app.tasks_max := by
  intro s hs
  have := (within app hfollow s hs).2
  simp only [htodo, List.length_nil] at this
  omega

omit [Tables S] [BEq X] in
theorem storeFaults_owed {s s' : State X S A R D} {i : Nat} {r : Running X S A}
    {lose : State X S A R D → State X S A R D} {l : Label X A OE}
    (hlose : ∀ s, (lose s).faults = s.faults ∧ (lose s).lost.length ≤ s.lost.length + 1)
    (h : (l, s') ∈ App.storeFaults s i r lose) : owed s' < owed s := by
  simp only [App.storeFaults, List.mem_append] at h
  rcases h with h | h <;> split at h <;> simp only [List.mem_singleton, Prod.mk.injEq,
    List.not_mem_nil] at h
  · obtain ⟨-, rfl⟩ := h
    simp only [owed, App.put]
    omega
  · obtain ⟨-, rfl⟩ := h
    obtain ⟨hfaults, hlost⟩ :=
      hlose { s with faults := { s.faults with storeUnknowns := s.faults.storeUnknowns - 1 } }
    simp only [owed, App.put, hfaults]
    dsimp only at hlost ⊢
    omega

omit [BEq X] in
theorem stepTask_owed {s s' : State X S A R D} {i : Nat} {r : Running X S A} {l : Label X A OE}
    (h : (l, s') ∈ app.stepTask s i r) : owed s' ≤ owed s ∧ (l.role = .fault → owed s' < owed s) := by
  unfold App.stepTask at h
  split at h
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [owed, App.finish, Label.role]
  · simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp [owed, App.put, Label.role]
    · have := storeFaults_owed (fun _ => ⟨rfl, Nat.le_succ _⟩) h
      exact ⟨Nat.le_of_lt this, fun _ => this⟩
  · simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp [owed, App.put, commit_sizes, Label.role]
    · have := storeFaults_owed (lose := fun s => { s with lost := s.lost ++ [r] })
        (fun _ => ⟨rfl, by simp⟩) h
      exact ⟨Nat.le_of_lt this, fun _ => this⟩
  · simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp [owed, App.put, Label.role]
    · have := storeFaults_owed (fun _ => ⟨rfl, Nat.le_succ _⟩) h
      exact ⟨Nat.le_of_lt this, fun _ => this⟩
  · split at h
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [owed, Label.role]
    · simp only [List.mem_append, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨_, -, _, -, rfl, rfl⟩ | h
      · simp [owed, App.put, Label.role]
      · split at h <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at h
        obtain ⟨-, rfl⟩ := h
        simp only [owed, App.put]
        omega

/-- **The faults of a run are spent.** No step of the model adds to what its faults can still
take (`owed`), and each fault step, a late commit among them, takes from it: a run has at most
`owed app.init` fault steps. -/
theorem next_owed {s s' : State X S A R D} {l : Label X A OE} (h : (l, s') ∈ app.next s) :
    owed s' ≤ owed s ∧ (l.role = .fault → owed s' < owed s) := by
  simp only [App.next, List.mem_append] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · simp only [App.startSteps, List.mem_append, List.mem_map, Prod.mk.injEq] at h
    rcases h with ⟨_, -, rfl, rfl⟩ | h
    · simp [owed, Label.role]
    · split at h <;> simp only [List.mem_map, Prod.mk.injEq, List.not_mem_nil] at h
      obtain ⟨_, -, rfl, rfl⟩ := h
      simp [owed, Label.role]
  · simp only [App.taskSteps, List.mem_flatMap] at h
    obtain ⟨_, -, h⟩ := h
    exact stepTask_owed app h
  · unfold App.crashSteps at h
    split at h <;> simp only [List.mem_map, Prod.mk.injEq, List.not_mem_nil] at h
    obtain ⟨_, -, -, rfl⟩ := h
    refine ⟨?_, fun _ => ?_⟩ <;> simp only [owed] <;> omega
  · simp only [App.lateSteps, List.mem_map] at h
    obtain ⟨⟨r, i⟩, hmem, h⟩ := h
    have hi : i < s.lost.length := by
      have := List.mem_zipIdx hmem
      omega
    have : owed s' < owed s := by
      split at h
      all_goals obtain ⟨-, rfl⟩ := Prod.mk.inj h
      all_goals simp only [owed, commit_sizes, List.length_eraseIdx, hi, ite_true]
      all_goals omega
    exact ⟨Nat.le_of_lt this, fun _ => this⟩
  · simp only [App.eventSteps, List.mem_filterMap] at h
    obtain ⟨_, -, h⟩ := h
    split at h
    · obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp [owed, Label.role]
    · simp at h
  · simp only [App.tickSteps, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨_, -, rfl, rfl⟩ := h
    simp [owed, Label.role]

/-! ## Which steps there are -/

/-- What fairness owes a start is what a start step starts. -/
theorem startable_iff {s : State X S A R D} {x : X} :
    x ∈ app.startable s ↔ ∃ s', (Label.start x, s') ∈ app.startSteps s := by
  by_cases hlt : s.tasks.length < app.tasks_max
  · simp only [App.startable, App.startSteps, hlt, ite_true, List.mem_append, List.mem_map,
      Prod.mk.injEq, Label.start.injEq]
    constructor
    · rintro (h | h)
      · exact ⟨_, .inl ⟨x, h, rfl, rfl⟩⟩
      · exact ⟨_, .inr ⟨x, h, rfl, rfl⟩⟩
    · rintro ⟨_, ⟨y, h, rfl, -⟩ | ⟨y, h, rfl, -⟩⟩
      · exact .inl h
      · exact .inr h
  · simp only [App.startable, App.startSteps, hlt, ite_false, List.append_nil, List.mem_map,
      Prod.mk.injEq, Label.start.injEq]
    constructor
    · exact fun h => ⟨_, x, h, rfl, rfl⟩
    · rintro ⟨_, y, h, rfl, -⟩
      exact h

omit [BEq X] in
/-- An event whose tasks leave the tasks in flight at most `tasks_max` is taken. -/
theorem eventSteps_fits {s : State X S A R D} {e : OE} {xs : List X} {d : D}
    (hmem : (e, xs) ∈ app.events s.outside) (hfit : s.tasks.length + xs.length ≤ app.tasks_max)
    (hd : app.outside.event s.outside e = some d) :
    (Label.event e, { s with outside := d, tasks := s.tasks ++ xs.map ({ start := · }) })
      ∈ app.eventSteps s := by
  simp only [App.eventSteps, List.mem_filterMap]
  exact ⟨(e, xs), hmem, by simp [hfit, hd]⟩

omit [BEq X] in
/-- The clock moves to each later time the application gives, and only so. -/
theorem tickSteps_iff {s s' : State X S A R D} {t : Nat} :
    (Label.tick t, s') ∈ app.tickSteps s
      ↔ t ∈ app.clock s.db s.now_ms ∧ s.now_ms < t ∧ s' = { s with now_ms := t } := by
  simp only [App.tickSteps, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq,
    Label.tick.injEq]
  constructor
  · rintro ⟨_, ⟨hmem, hlt⟩, rfl, rfl⟩
    exact ⟨hmem, hlt, rfl⟩
  · rintro ⟨hmem, hlt, rfl⟩
    exact ⟨t, ⟨hmem, hlt⟩, rfl, rfl⟩

section Routes

open Lanes.Http Lanes.Http.Effect

universe u v w

/-- A route program folded to a task keeps what every command and query of the application
preserves, finished by programs that keep it. -/
theorem Routes.fold_keeps {Q' : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type}
    {OQ OA : Type} (rt : Routes Q' Cmd Ext S E OQ OA)
    (hcmd : ∀ {β : Type} (c : Cmd β), (rt.cmd c).Preserves I) {α : Type w}
    (finish : α → Program S E OQ OA R) (hfinish : ∀ a, Keeps I (finish a)) :
    ∀ p : RouteProgram Q' Cmd Ext E α, Keeps I (p.fold finish rt.answer) := by
  intro p
  induction p with
  | done a => exact hfinish a
  | query _ _ ih => exact fun o => ih o
  | watch _ _ ih => exact fun o => ih o
  | txn c _ ih => exact ⟨hcmd c, fun o => ih o⟩
  | call request => exact nomatch request
  | offload op _ ih =>
    cases op with
    | hashPassword _ | verifyPassword _ _ | randomBytes _ | liveToken _ _ _ | ext _ => exact ih _
    | httpCall req =>
      simp only [Program.Of.fold, Routes.answer]
      split
      · exact fun reply => ih _
      · exact ih _

/-- A route's task keeps what every command and query of the application preserves. -/
theorem Routes.task_keeps {Q' : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type}
    {OQ OA : Type} (rt : Routes Q' Cmd Ext S E OQ OA) (observe : Response → R)
    (hcmd : ∀ {β : Type} (c : Cmd β), (rt.cmd c).Preserves I) {upgrade : Bool} :
    ∀ e : RouteProgram Q' Cmd Ext E (RouteResult Q' Cmd Ext E), Keeps I (rt.task observe e upgrade) := by
  intro e
  simp only [Routes.task, Program.Of.fold_bind]
  exact rt.fold_keeps hcmd _ (fun r => rt.fold_keeps hcmd (fun resp => .done (observe resp)) (fun _ => trivial) _) e

/-- A route program folded to a task by routes that map no outbound request to an outside call
calls nothing outside, and each of its transactions is a command of the application. -/
theorem Routes.fold_front {Q' : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type}
    {OQ OA : Type} (rt : Routes Q' Cmd Ext S E OQ OA) (hhttp : ∀ req, rt.http req = none)
    {α : Type w} (finish : α → Program S E OQ OA R)
    (hfinish : ∀ a, Front (fun {β} t => ∃ c : Cmd β, t = rt.cmd c) (finish a)) :
    ∀ p : RouteProgram Q' Cmd Ext E α,
      Front (fun {β} t => ∃ c : Cmd β, t = rt.cmd c) (p.fold finish rt.answer) := by
  intro p
  induction p with
  | done a => exact hfinish a
  | query _ _ ih => exact fun o => ih o
  | watch _ _ ih => exact fun o => ih o
  | txn c _ ih => exact ⟨⟨c, rfl⟩, fun o => ih o⟩
  | call request => exact nomatch request
  | offload op _ ih =>
    cases op with
    | hashPassword _ | verifyPassword _ _ | randomBytes _ | liveToken _ _ _ | ext _ => exact ih _
    | httpCall req =>
      simp only [Program.Of.fold, Routes.answer, hhttp]
      exact ih _

/-- A route's task that maps no outbound request to an outside call is the application's own:
it calls nothing outside, and each of its transactions is a command of the application. -/
theorem Routes.task_front {Q' : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type}
    {OQ OA : Type} (rt : Routes Q' Cmd Ext S E OQ OA) (observe : Response → R)
    (hhttp : ∀ req, rt.http req = none) {upgrade : Bool} :
    ∀ e : RouteProgram Q' Cmd Ext E (RouteResult Q' Cmd Ext E),
      Front (fun {β} t => ∃ c : Cmd β, t = rt.cmd c) (rt.task observe e upgrade) := by
  intro e
  simp only [Routes.task, Program.Of.fold_bind]
  exact rt.fold_front hhttp _ (fun r => rt.fold_front hhttp (fun resp => .done (observe resp)) (fun _ => trivial) _) e

/-- Routes as served mint a live query's token as the server does. -/
theorem Routes.serving_mint {Q' : Type → Type u} {Cmd : Type → Type v} {Ext : Type → Type}
    {OQ OA : Type} (rt : Routes Q' Cmd Ext S E OQ OA) (opts : Live.Options) (keys : Auth.Keys)
    (now_s : Nat) (request : Request) :
    (rt.serving opts keys now_s request).mint = Live.Runner.mint opts keys now_s request := rfl

end Routes

end Lanes.Check.Service
