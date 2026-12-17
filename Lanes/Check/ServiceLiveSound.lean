/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.ServiceLive
public import Lanes.Check.ServiceSound

/-! A step of the live model is a step of the service or leaves it as it was, a subscriber's version never goes back, and every live query read the database the store held at its version. -/

@[expose] public section

namespace Lanes.Check.Service

open Lanes.Db

variable {X S E Q A R D OE : Type} [DbState S]

/-- A computation whose run reaches no write leaves the database as it was. -/
theorem run_of_not_wrote {eff : Effect} {β : Type} (t : DbM eff S E β) (m : Moment)
    (ids : Nat → Int64) (i : Nat) (db : S) {a : β} {db' : S} {i' : Nat}
    (h : t.run m ids i db = .ok (a, db', i'))
    (hw : wrote t m ids i db = false) : db' = db := by
  induction t generalizing i db db' i' with
  | pure x =>
    simp only [DbM.run, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2.1.symm
  | abort _ => cases h
  | moment k ih => exact ih m i db h hw
  | freshIdK _ k ih => exact ih (ids i) (i + 1) db h hw
  | read op k ih => exact ih (op.eval db) i db h hw
  | readPure _ _ =>
    simp only [DbM.run, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2.1.symm
  | write _ _ _ => simp [wrote, DbM.wrote] at hw
  | writePure _ _ => simp [wrote, DbM.wrote] at hw
  | bothK l r k ihl ihr ihk =>
    simp only [DbM.run] at h
    simp only [wrote, DbM.wrote, Bool.or_eq_false_iff] at hw
    obtain ⟨hwl, hwrest⟩ := hw
    cases hl : l.run m ids i db with
    | error _ => simp [hl] at h
    | ok rl =>
      rcases rl with ⟨al, db₁, i₁⟩
      simp only [hl, Bool.or_eq_false_iff] at h hwrest
      obtain ⟨hwr, hwk⟩ := hwrest
      cases hr : r.run m ids i₁ db₁ with
      | error _ => simp [hr] at h
      | ok rr =>
        rcases rr with ⟨ar, db₂, i₂⟩
        simp only [hr] at h hwk
        exact (ihk (al, ar) i₂ db₂ h hwk).trans ((ihr i₁ db₁ hr hwr).trans (ihl i db hl hwl))
  | bothPure l r f ihl ihr =>
    simp only [DbM.run] at h
    simp only [wrote, DbM.wrote, Bool.or_eq_false_iff] at hw
    obtain ⟨hwl, hwrest⟩ := hw
    cases hl : l.run m ids i db with
    | error _ => simp [hl] at h
    | ok rl =>
      rcases rl with ⟨al, db₁, i₁⟩
      simp only [hl] at h hwrest
      cases hr : r.run m ids i₁ db₁ with
      | error _ => simp [hr] at h
      | ok rr =>
        rcases rr with ⟨ar, db₂, i₂⟩
        simp only [hr, Except.ok.injEq, Prod.mk.injEq] at h
        exact h.2.1.symm.trans ((ihr i₁ db₁ hr hwrest).trans (ihl i db hl hwl))

/-- What a task after a step saw: nothing, or what a task before it saw and at most one thing
more, which if a live query's answer is of the database and the commits before the step. -/
def Grew (s b : State X S A R D) (r' : Running X S A) : Prop :=
  r'.seen = [] ∨ ∃ r ∈ s.tasks, r'.start = r.start ∧ r'.started_ms = r.started_ms ∧
    (r'.seen = r.seen ∨ ∃ saw, r'.seen = r.seen ++ [saw] ∧
      ∀ db m v sp, saw = .watched db m v sp →
        db = s.db ∧ v = .ofCount s.commits ∧ b.commits = s.commits)

/-- A step leaves the database and the count of commits as they were or commits once, and
each task's memory grows by what it saw of the store before the step. -/
def Stepped (s b : State X S A R D) : Prop :=
  ((b.commits = s.commits ∧ b.db = s.db) ∨ b.commits = s.commits + 1) ∧ ∀ r' ∈ b.tasks, Grew s b r'

omit [DbState S] in
theorem Grew.old {s b : State X S A R D} {r : Running X S A} (h : r ∈ s.tasks) : Grew s b r :=
  .inr ⟨r, h, rfl, rfl, .inl rfl⟩

omit [DbState S] in
theorem put_stepped {s b₀ : State X S A R D} {i : Nat} {r r' : Running X S A} (hr : r ∈ s.tasks)
    (saw : Seen S A) (hstart : r'.start = r.start) (hstarted : r'.started_ms = r.started_ms)
    (hseen : r'.seen = r.seen ++ [saw])
    (htasks : b₀.tasks = s.tasks)
    (hstore : (b₀.commits = s.commits ∧ b₀.db = s.db) ∨ b₀.commits = s.commits + 1)
    (hsaw : ∀ db m v sp, saw = .watched db m v sp →
      db = s.db ∧ v = .ofCount s.commits ∧ b₀.commits = s.commits) :
    Stepped s (Setup.put b₀ i r') := by
  refine ⟨hstore, fun r₁ h₁ => ?_⟩
  simp only [Setup.put, htasks] at h₁
  rcases List.mem_or_eq_of_mem_set h₁ with h₁ | rfl
  · exact .old h₁
  · exact .inr ⟨r, hr, hstart, hstarted, .inr ⟨saw, hseen, hsaw⟩⟩

variable (app : Setup X S E Q A R D OE)

omit [DbState S] in
theorem storeFaults_stepped {s b : State X S A R D} {i : Nat} {r : Running X S A}
    {lose : State X S A R D → State X S A R D} {l : Label X A OE} (hr : r ∈ s.tasks)
    (hlose : ∀ s, (lose s).tasks = s.tasks ∧ (lose s).commits = s.commits ∧ (lose s).db = s.db)
    (h : (l, b) ∈ Setup.storeFaults s i r lose) : Stepped s b := by
  simp only [Setup.storeFaults, List.mem_append] at h
  rcases h with h | h <;> split at h <;> simp only [List.mem_singleton, Prod.mk.injEq,
    List.not_mem_nil] at h
  · obtain ⟨-, rfl⟩ := h
    exact put_stepped hr .failed rfl rfl rfl rfl (.inl ⟨rfl, rfl⟩) (fun _ _ _ _ h => nomatch h)
  · obtain ⟨-, rfl⟩ := h
    exact put_stepped hr .unknown rfl rfl rfl (hlose _).1 (.inl ⟨(hlose _).2.1, (hlose _).2.2⟩)
      (fun _ _ _ _ h => nomatch h)

theorem commit_store {β : Type} (c : TxnM S E β) (s : State X S A R D) :
    (app.commit c s).tasks = s.tasks ∧ (((app.commit c s).commits = s.commits ∧
      (app.commit c s).db = s.db) ∨ (app.commit c s).commits = s.commits + 1) := by
  unfold Setup.commit
  split
  · next heq =>
    refine ⟨rfl, ?_⟩
    simp only [Setup.counted]
    split
    · exact .inr rfl
    · next hquiet =>
      have hw : wrote c (app.moment s) (ids s.nextId) 0 s.db = false := by
        cases hw : wrote c (app.moment s) (ids s.nextId) 0 s.db
        · rfl
        · simp [hw] at hquiet
      exact .inl ⟨rfl, run_of_not_wrote c _ _ _ _ heq hw⟩
  · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩

theorem stepTask_stepped {s b : State X S A R D} {i : Nat} {r : Running X S A} {l : Label X A OE}
    (hr : r ∈ s.tasks) (h : (l, b) ∈ app.stepTask s i r) : Stepped s b := by
  unfold Setup.stepTask at h
  split at h
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    refine ⟨.inl ⟨rfl, rfl⟩, fun r₁ h₁ => ?_⟩
    simp only [Setup.finish, List.mem_append, List.mem_map] at h₁
    rcases h₁ with h₁ | ⟨_, -, rfl⟩
    · exact .old ((List.eraseIdx_sublist ..).subset h₁)
    · exact .inl rfl
  · simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩ | h
    · exact put_stepped hr _ rfl rfl rfl rfl (.inl ⟨rfl, rfl⟩) (fun _ _ _ _ h => nomatch h)
    · exact storeFaults_stepped hr (fun _ => ⟨rfl, rfl, rfl⟩) h
  · next c k heq =>
    simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩ | h
    · exact put_stepped hr _ rfl rfl rfl (commit_store app c s).1 (commit_store app c s).2
        (fun _ _ _ _ h => nomatch h)
    · exact storeFaults_stepped (lose := fun s => { s with lost := s.lost ++ [r] }) hr
        (fun _ => ⟨rfl, rfl, rfl⟩) h
  · simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩ | h
    · refine put_stepped hr _ rfl rfl rfl rfl (.inl ⟨rfl, rfl⟩) (fun _ _ _ _ h => ?_)
      simp only [Setup.watched, Seen.watched.injEq] at h
      exact ⟨h.1.symm, h.2.2.1.symm, rfl⟩
    · exact storeFaults_stepped hr (fun _ => ⟨rfl, rfl, rfl⟩) h
  · split at h
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      refine ⟨.inl ⟨rfl, rfl⟩, fun r₁ h₁ => ?_⟩
      rcases List.mem_or_eq_of_mem_set h₁ with h₁ | rfl
      · exact .old h₁
      · exact .inr ⟨r, hr, rfl, rfl, .inl rfl⟩
    · simp only [List.mem_append, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨_, -, _, -, -, rfl⟩ | h
      · exact put_stepped hr _ rfl rfl rfl rfl (.inl ⟨rfl, rfl⟩) (fun _ _ _ _ h => nomatch h)
      · split at h <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at h
        obtain ⟨-, rfl⟩ := h
        exact put_stepped hr _ rfl rfl rfl rfl (.inl ⟨rfl, rfl⟩) (fun _ _ _ _ h => nomatch h)
  · simp only [List.mem_map, Prod.mk.injEq] at h
    obtain ⟨_, -, -, rfl⟩ := h
    exact put_stepped hr _ rfl rfl rfl rfl (.inl ⟨rfl, rfl⟩) (fun _ _ _ _ h => nomatch h)

variable [BEq X]

/-- Every step of the service model is `Stepped`. -/
theorem next_stepped {s b : State X S A R D} {l : Label X A OE} (h : (l, b) ∈ app.next s) :
    Stepped s b := by
  simp only [Setup.next, List.mem_append] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
  · have hstart : ∀ x, Stepped s { s with tasks := s.tasks ++ [{ start := x, started_ms := s.now_ms }] } :=
      fun x => ⟨.inl ⟨rfl, rfl⟩, fun r₁ h₁ => by
        rcases List.mem_append.mp h₁ with h₁ | h₁
        · exact .old h₁
        · obtain rfl := List.mem_singleton.mp h₁; exact .inl rfl⟩
    simp only [Setup.startSteps, List.mem_append, List.mem_map, Prod.mk.injEq] at h
    rcases h with ⟨x, -, -, rfl⟩ | h
    · exact hstart x
    · split at h <;> simp only [List.mem_map, Prod.mk.injEq, List.not_mem_nil] at h
      obtain ⟨x, -, -, rfl⟩ := h
      exact hstart x
  · simp only [Setup.taskSteps, List.mem_flatMap] at h
    obtain ⟨⟨r, i⟩, hmem, h⟩ := h
    exact stepTask_stepped app (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hmem)) h
  · unfold Setup.crashSteps at h
    split at h <;> simp only [List.mem_map, Prod.mk.injEq, List.not_mem_nil] at h
    obtain ⟨_, -, -, rfl⟩ := h
    exact ⟨.inl ⟨rfl, rfl⟩, fun r₁ h₁ => .old ((List.eraseIdx_sublist ..).subset h₁)⟩
  · simp only [Setup.lateSteps, List.mem_map] at h
    obtain ⟨⟨r, i⟩, -, h⟩ := h
    split at h
    · next c k heq =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj h
      have hc := commit_store app c { s with lost := s.lost.eraseIdx i }
      exact ⟨hc.2, fun r₁ h₁ => .old (hc.1 ▸ h₁)⟩
    all_goals
      obtain ⟨-, rfl⟩ := Prod.mk.inj h
      exact ⟨.inl ⟨rfl, rfl⟩, fun r₁ h₁ => .old h₁⟩
  · simp only [Setup.eventSteps, List.mem_filterMap] at h
    obtain ⟨_, -, h⟩ := h
    split at h
    · obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨-, rfl⟩ := Prod.mk.inj h
      refine ⟨.inl ⟨rfl, rfl⟩, fun r₁ h₁ => ?_⟩
      rcases List.mem_append.mp h₁ with h₁ | h₁
      · exact .old h₁
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h₁; exact .inl rfl
    · simp at h
  · simp only [Setup.tickSteps, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨_, -, -, rfl⟩ := h
    exact ⟨.inl ⟨rfl, rfl⟩, fun r₁ h₁ => .old h₁⟩
  · unfold Setup.restartSteps at h
    split at h <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨.inl ⟨rfl, rfl⟩, fun _ h₁ => nomatch h₁⟩
  · unfold Setup.dbCrashSteps at h
    split at h <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨.inr rfl, fun _ h₁ => nomatch h₁⟩

end Lanes.Check.Service

namespace Lanes.Check.Service.Live

open Lanes.Db Lanes.Http

variable {X S E Q A R D OE : Type} [DbState S] [BEq X]

/-- The versions and responses the subscribers show. -/
def State.shown (s : State X S A R D) : List (Option (Version × R)) := s.clients.map (·.shown)

omit [DbState S] [BEq X] in
theorem setClient_shown (s : State X S A R D) (c : Nat) {f : Client R → Client R}
    (hf : ∀ k, (f k).shown = k.shown) : (s.setClient c f).shown = s.shown := by
  simp only [State.shown, State.setClient]
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map, List.getElem?_modify]
  cases s.clients[i]? with
  | none => rfl
  | some k => by_cases hi : c = i <;> simp [hi, hf]

variable (lv : Served X S E Q A R D OE)

omit [BEq X] in
theorem instanceSteps_same {s s' : State X S A R D} {l : Label X A OE}
    (h : (l, s') ∈ lv.instanceSteps s) :
    s'.base = s.base ∧ s'.history = s.history ∧ s'.shown = s.shown := by
  simp only [Served.instanceSteps, List.mem_flatMap, List.mem_append] at h
  obtain ⟨⟨k, i⟩, -, h⟩ := h
  rcases h with (((h | h) | h) | h) | h
  · split at h
    · simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨-, rfl⟩ | h
      · exact ⟨rfl, rfl, rfl⟩
      · split at h <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨rfl, rfl, rfl⟩
    · simp at h
  · split at h <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  · split at h <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  · split at h <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  · split at h <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at h
    obtain ⟨-, rfl⟩ := h
    refine ⟨rfl, rfl, ?_⟩
    simp only [State.shown]
    apply List.ext_getElem?
    intro n
    simp only [List.getElem?_map, List.getElem?_mapIdx]
    cases s.clients[n]? with
    | none => rfl
    | some c => simp only [Option.map_some]; split <;> rfl

omit [BEq X] in
theorem watch_same (s : State X S A R D) (c : Nat) (k : Client R) :
    (lv.watch s c k).base = s.base ∧ (lv.watch s c k).history = s.history ∧
      (lv.watch s c k).shown = s.shown := by
  unfold Served.watch
  repeat' split
  all_goals exact ⟨rfl, rfl, setClient_shown _ _ fun _ => rfl⟩

omit [DbState S] [BEq X] in
theorem told_shown (k : Client R) (event : String) : (k.told event).shown = k.shown := by
  unfold Client.told
  repeat' split
  all_goals rfl

omit [BEq X] in
theorem clientSteps_same {s s' : State X S A R D} {l : Label X A OE}
    (h : (l, s') ∈ lv.clientSteps s) :
    s'.base = s.base ∧ s'.history = s.history ∧ s'.shown = s.shown := by
  simp only [Served.clientSteps, List.mem_flatMap, List.mem_append] at h
  obtain ⟨⟨k, c⟩, -, h⟩ := h
  rcases h with h | h
  · split at h <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at h
    obtain ⟨-, rfl⟩ := h
    exact watch_same lv s c k
  · split at h
    · simp only [List.mem_append, Option.mem_toList, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨s₁, hpull, -, rfl⟩ | h
      · simp only [Served.pull] at hpull
        split at hpull
        · cases hpull
        · obtain rfl := Option.some.inj hpull
          exact ⟨rfl, rfl, setClient_shown _ _ fun k => told_shown k _⟩
      · split at h <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨rfl, rfl, setClient_shown _ _ fun _ => rfl⟩
    · simp at h

omit [DbState S] [BEq X] in
theorem setClient_shown_at (s : State X S A R D) (c c' : Nat) (f : Client R → Client R) :
    (s.setClient c f).shown[c']? =
      if c = c' then (s.clients[c']?).map fun k => (f k).shown else s.shown[c']? := by
  simp only [State.shown, State.setClient, List.getElem?_map, List.getElem?_modify]
  split
  · cases s.clients[c']? <;> rfl
  · cases s.clients[c']? <;> rfl

omit [DbState S] [BEq X] in
/-- A subscriber takes a response only at a version at least the one it shows. -/
theorem Client.take_shown (k : Client R) (got : Option Got) (r : R) :
    (k.take got r).shown = k.shown ∨ ∃ g, got = some g ∧
      Db.Live.accepts Live.footprint (k.shown.map (·.1)) g.version = true ∧
      (k.take got r).shown = some (g.version, r) := by
  unfold Client.take
  split
  · exact .inl rfl
  · next g =>
    split
    · next h => exact .inr ⟨g, rfl, h, rfl⟩
    · exact .inl rfl

omit [BEq X] in
theorem commits_same (s : State X S A R D) (l : Service.Label X A OE) (b : Service.State X S A R D) :
    (lv.commits s l b).base = b ∧ (lv.commits s l b).clients = s.clients ∧
    (lv.commits s l b).history =
      (if b.commits == s.base.commits then s.history else s.history ++ [b.db]) := by
  unfold Served.commits
  split <;> exact ⟨rfl, rfl, rfl⟩

/-- A subscriber shows what it showed or the response its fetch ended with, at a version at
least the one it showed. -/
theorem delivers_same (before : Service.State X S A R D) (l : Service.Label X A OE)
    (s : State X S A R D) :
    (lv.delivers before l s).base = s.base ∧ (lv.delivers before l s).history = s.history ∧
    ∀ c, (lv.delivers before l s).shown[c]? = s.shown[c]? ∨ ∃ (k : Client R) (g : Got) (r : R),
      lv.fetched before l = some (c, some r) ∧ s.clients[c]? = some k ∧
      Db.Live.accepts Live.footprint (k.shown.map (·.1)) g.version = true ∧
      (lv.delivers before l s).shown[c]? = some (some (g.version, r)) := by
  unfold Served.delivers
  split
  · refine ⟨rfl, rfl, fun c => .inl ?_⟩
    have hcut : ∀ k : Client R, k.cutFetch.shown = k.shown := fun k => by
      unfold Client.cutFetch; split <;> rfl
    simp only [State.shown, List.getElem?_map]
    cases s.clients[c]? <;> simp [hcut]
  · split
    · next c₀ r heq =>
      refine ⟨rfl, rfl, fun c => ?_⟩
      rw [setClient_shown_at]
      split
      · next hc =>
        subst hc
        cases hk : s.clients[c₀]? with
        | none => left; simp [State.shown, hk]
        | some k =>
          rcases k.take_shown (lv.got r) r with h | ⟨g, -, hacc, h⟩
          · left; simp [State.shown, hk, h]
          · right; exact ⟨k, g, r, heq, rfl, hacc, by simp [h]⟩
      · exact .inl rfl
    · next c₀ heq =>
      refine ⟨rfl, rfl, fun c => .inl ?_⟩
      rw [setClient_shown_at]
      split
      · next hc => subst hc; simp [State.shown]
      · rfl
    · exact ⟨rfl, rfl, fun _ => .inl rfl⟩

theorem baseSteps_step {s s' : State X S A R D} {l : Label X A OE} (h : (l, s') ∈ lv.baseSteps s) :
    ∃ bl b, (bl, b) ∈ lv.served.next s.base ∧
      (s' = lv.observe s bl b ∨ ∃ c f, (∀ k : Client R, (f k).shown = k.shown) ∧
        s' = (lv.commits s bl b).setClient c f) := by
  simp only [Served.baseSteps, List.mem_filterMap] at h
  obtain ⟨⟨bl, b⟩, hmem, h⟩ := h
  refine ⟨bl, b, hmem, ?_⟩
  dsimp only at h
  split at h
  · split at h
    · split at h
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact .inr ⟨_, ({ · with due := false, fetching := true }), fun _ => rfl, rfl⟩
      · cases h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact .inl rfl
  all_goals
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact .inl rfl

/-- **A step of the live model is a step of the service, or leaves the service as it was.** -/
theorem base_step {s s' : State X S A R D} {l : Label X A OE} (h : (l, s') ∈ lv.next s) :
    s'.base = s.base ∨ ∃ bl, (bl, s'.base) ∈ lv.served.next s.base := by
  simp only [Served.next, List.mem_append] at h
  rcases h with (h | h) | h
  · obtain ⟨bl, b, hmem, rfl | ⟨c, f, -, rfl⟩⟩ := baseSteps_step lv h
    · exact .inr ⟨bl, by rw [Served.observe, (delivers_same lv _ _ _).1, (commits_same lv _ _ _).1]; exact hmem⟩
    · exact .inr ⟨bl, by rw [show ((lv.commits s bl b).setClient c f).base = (lv.commits s bl b).base from rfl,
        (commits_same lv _ _ _).1]; exact hmem⟩
  · exact .inl (instanceSteps_same lv h).1
  · exact .inl (clientSteps_same lv h).1

/-- The service of every state the live model reaches is a state the service model reaches. -/
theorem reachable_base :
    (model lv).toSpec.Invariant fun s => (Service.model lv.served).toSpec.Reachable s.base := by
  refine Lanes.Model.Spec.Invariant.of_inductive ?_ ?_
  · intro s hs
    obtain rfl := List.mem_singleton.mp hs
    exact .init (List.mem_singleton.mpr rfl)
  · intro s l s' hs htr
    rcases base_step lv htr with h | ⟨bl, h⟩
    · exact h ▸ hs
    · exact hs.step h

/-- **What holds of the service holds of it with its live routes.** An invariant of
`Service.model` of the application with its subscribers' fetches holds of the service in every
state `Service.Live.model` reaches: with streams cut, instances started again and announcements
lost. -/
theorem invariant_of_served {P : Service.State X S A R D → Prop}
    (h : (Service.model lv.served).toSpec.Invariant P) :
    (model lv).toSpec.Invariant fun s => P s.base :=
  fun s hs => h _ (reachable_base lv s hs)

/-! ## What a subscriber shows -/

/-- **A subscriber's version never goes back.** After any step of the live model a subscriber
shows what it showed, or a response at a version at least the one it showed
(`Db.Live.accepts`). -/
theorem shown_forward {s s' : State X S A R D} {l : Label X A OE} (h : (l, s') ∈ lv.next s) (c : Nat) :
    s'.shown[c]? = s.shown[c]? ∨ ∃ (k : Client R) (v : Version) (r : R), s.clients[c]? = some k ∧
      s'.shown[c]? = some (some (v, r)) ∧
      Db.Live.accepts Live.footprint (k.shown.map (·.1)) v = true := by
  simp only [Served.next, List.mem_append] at h
  rcases h with (h | h) | h
  · have hcommits : ∀ bl b, (lv.commits s bl b).shown = s.shown := fun bl b => by
      simp only [State.shown, (commits_same lv s bl b).2.1]
    obtain ⟨bl, b, -, rfl | ⟨c₀, f, hf, rfl⟩⟩ := baseSteps_step lv h
    · rcases (delivers_same lv s.base bl (lv.commits s bl b)).2.2 c with h | ⟨k, g, r, -, hk, hacc, h⟩
      · exact .inl (by rw [Served.observe, h, hcommits])
      · exact .inr ⟨k, g.version, r, (commits_same lv s bl b).2.1 ▸ hk, h, hacc⟩
    · exact .inl (by rw [setClient_shown _ _ hf, hcommits])
  · exact .inl (by rw [(instanceSteps_same lv h).2.2])
  · exact .inl (by rw [(clientSteps_same lv h).2.2])

/-- Every live query's answer among `seen` read the database `history` has at its version. -/
def At (history : List S) (seen : List (Seen S A)) : Prop :=
  ∀ db m v spans, Seen.watched db m v spans ∈ seen → ∃ n, v = .ofCount n ∧ history[n]? = some db

omit [DbState S] [BEq X] in
theorem At.mono {history : List S} {seen : List (Seen S A)} (h : At history seen) (more : List S) :
    At (history ++ more) seen := fun db m v spans hmem => by
  obtain ⟨n, hv, hn⟩ := h db m v spans hmem
  exact ⟨n, hv, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hn).1]; exact hn⟩

/-- The history is the store's database after each commit; every live query a task in flight
was answered read the database the store held at the version it was given; and what a
subscriber shows is what its route's program answers to live queries that each did. -/
structure Recorded (s : State X S A R D) : Prop where
  length : s.history.length = s.base.commits + 1
  now : s.history[s.base.commits]? = some s.base.db
  seen : ∀ r ∈ s.base.tasks, At s.history r.seen
  shown : ∀ c v r, s.shown[c]? = some (some (v, r)) → ∃ t x seen,
    lv.sub? x = some c ∧ restProgram seen (lv.app.runProgram t x) = .done r ∧ At s.history seen

theorem fetched_some {s₀ : Service.State X S A R D} {l : Service.Label X A OE} {c : Nat} {r : R}
    (h : lv.fetched s₀ l = some (c, some r)) :
    ∃ r₀ ∈ s₀.tasks, lv.sub? r₀.start = some c ∧
      restProgram r₀.seen (lv.app.runProgram r₀.started_ms r₀.start) = .done r := by
  unfold Served.fetched at h
  split at h
  · next i _ =>
    obtain ⟨r₀, hr₀, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c', hc', h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next result heq =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨r₀, List.mem_of_getElem? hr₀, hc', heq⟩
    all_goals cases h
  · obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.mp h
    cases h
  all_goals cases h

theorem Recorded.commits {s : State X S A R D} (h : Recorded lv s) {bl : Service.Label X A OE}
    {b : Service.State X S A R D} (hmem : (bl, b) ∈ lv.served.next s.base) :
    Recorded lv (lv.commits s bl b) ∧ ∃ more, (lv.commits s bl b).history = s.history ++ more := by
  obtain ⟨hbase, hclients, hhistory⟩ := commits_same lv s bl b
  obtain ⟨hstore, hgrew⟩ := next_stepped lv.served hmem
  have hshown : (lv.commits s bl b).shown = s.shown := by simp only [State.shown, hclients]
  rcases hstore with ⟨hcommits, hdb⟩ | hcommits
  · have hsame : (lv.commits s bl b).history = s.history := by rw [hhistory, hcommits]; simp
    refine ⟨⟨by rw [hsame, hbase, hcommits]; exact h.length,
      by rw [hsame, hbase, hcommits, hdb]; exact h.now, fun r' hr' => ?_, ?_⟩, [], by simp [hsame]⟩
    · rw [hsame]
      rw [hbase] at hr'
      rcases hgrew r' hr' with hnil | ⟨r, hr, -, -, hseen | ⟨saw, hseen, hsaw⟩⟩
      · intro db m v spans hmem; rw [hnil] at hmem; cases hmem
      · rw [hseen]; exact h.seen r hr
      · intro db m v spans hmem
        rw [hseen] at hmem
        rcases List.mem_append.mp hmem with hmem | hmem
        · exact h.seen r hr db m v spans hmem
        · obtain ⟨rfl, rfl, -⟩ := hsaw db m v spans (List.mem_singleton.mp hmem).symm
          exact ⟨_, rfl, h.now⟩
    · rw [hsame, hshown]; exact h.shown
  · have hne : (b.commits == s.base.commits) = false := by simp [hcommits]
    have hmore : (lv.commits s bl b).history = s.history ++ [b.db] := by rw [hhistory, hne]; rfl
    refine ⟨⟨by rw [hmore, hbase, hcommits, List.length_append, h.length]; rfl,
      by rw [hmore, hbase, hcommits, List.getElem?_append_right (by rw [h.length]; exact Nat.le_refl _),
        h.length]; simp, fun r' hr' => ?_, ?_⟩, [b.db], hmore⟩
    · rw [hmore]
      rw [hbase] at hr'
      rcases hgrew r' hr' with hnil | ⟨r, hr, -, -, hseen | ⟨saw, hseen, hsaw⟩⟩
      · intro db m v spans hmem; rw [hnil] at hmem; cases hmem
      · rw [hseen]; exact (h.seen r hr).mono _
      · intro db m v spans hmem
        rw [hseen] at hmem
        rcases List.mem_append.mp hmem with hmem | hmem
        · exact (h.seen r hr).mono _ db m v spans hmem
        · obtain ⟨-, -, hsame⟩ := hsaw db m v spans (List.mem_singleton.mp hmem).symm
          omega
    · intro c v r hc
      rw [hshown] at hc
      obtain ⟨t, x, seen, hx, hrest, hat⟩ := h.shown c v r hc
      exact ⟨t, x, seen, hx, hrest, hmore ▸ hat.mono _⟩

/-- **A subscriber is shown answers read at committed versions.** In every state the live model
reaches, every live query a task in flight was answered, which is every live query of a route
through the router (`Routes.decide`), read the database the store held at the version it was
given; and each subscriber shows what its route's program answers to live queries that each
did. -/
theorem recorded : (model lv).toSpec.Invariant (Recorded lv) := by
  refine Lanes.Model.Spec.Invariant.of_inductive ?_ ?_
  · intro s hs
    obtain rfl := List.mem_singleton.mp hs
    refine ⟨rfl, rfl, (fun r hr => by cases hr), fun c v r hc => ?_⟩
    simp only [State.shown, Served.init, List.map_map, List.getElem?_map] at hc
    cases hsub : lv.subs[c]? <;> simp [hsub] at hc
  · intro s l s' h htr
    have same : ∀ {s' : State X S A R D}, s'.base = s.base → s'.history = s.history →
        s'.shown = s.shown → Recorded lv s' := fun hbase hhistory hshown =>
      ⟨by rw [hhistory, hbase]; exact h.length, by rw [hhistory, hbase]; exact h.now,
        by rw [hhistory, hbase]; exact h.seen, by rw [hhistory, hshown]; exact h.shown⟩
    have htr : (l, s') ∈ lv.next s := htr
    simp only [Served.next, List.mem_append] at htr
    rcases htr with (htr | htr) | htr
    · obtain ⟨bl, b, hmem, rfl | ⟨c₀, f, hf, rfl⟩⟩ := baseSteps_step lv htr
      · obtain ⟨hrec, more, hmore⟩ := h.commits lv hmem
        obtain ⟨hbase, hhistory, hshown⟩ := delivers_same lv s.base bl (lv.commits s bl b)
        refine ⟨by rw [Served.observe, hhistory, hbase]; exact hrec.length,
          by rw [Served.observe, hhistory, hbase]; exact hrec.now,
          by rw [Served.observe, hhistory, hbase]; exact hrec.seen, fun c v r hc => ?_⟩
        rw [Served.observe, hhistory]
        rw [Served.observe] at hc
        rcases hshown c with hsame | ⟨k, g, r', hfetched, -, -, hnew⟩
        · exact hrec.shown c v r (hsame ▸ hc)
        · rw [hnew] at hc
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (Option.some.inj hc))
          obtain ⟨r₀, hr₀, hsub, hrest⟩ := fetched_some lv hfetched
          exact ⟨r₀.started_ms, r₀.start, r₀.seen, hsub, hrest, hmore ▸ (h.seen r₀ hr₀).mono more⟩
      · obtain ⟨hrec, -⟩ := h.commits lv hmem
        exact ⟨hrec.length, hrec.now, hrec.seen, by
          rw [setClient_shown _ _ hf]; exact hrec.shown⟩
    · obtain ⟨hbase, hhistory, hshown⟩ := instanceSteps_same lv htr
      exact same hbase hhistory hshown
    · obtain ⟨hbase, hhistory, hshown⟩ := clientSteps_same lv htr
      exact same hbase hhistory hshown

end Lanes.Check.Service.Live
