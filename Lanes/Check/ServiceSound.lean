/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.Service
public import Lanes.Db.AppWritesSound
public import Lanes.Db.DbMSound

/-! An invariant every transaction of every task preserves holds in every state of `Service.model` (`Service.ofApp_invariant`). -/

@[expose] public section

namespace Lanes.Check.Service

open Lanes.Db

variable {X S E Q A R D OE : Type} [DbState S] {L : Type → Type} {M : Type}

/-- Every transaction the program can come to, whatever it is answered, preserves `I`. -/
def Preserves (I : S → Prop) : Workflow S E Q A R → Prop
  | .done _ => True
  | .query _ k => ∀ o, Preserves I (k o)
  | .txn c k => c.Preserves I ∧ ∀ o, Preserves I (k o)
  | .watch _ k => ∀ o, Preserves I (k o)
  | .call _ _ k => ∀ reply, Preserves I (k reply)

theorem Preserves.rest {I : S → Prop} : ∀ (seen : List (Seen S A M)) {t : Workflow S E Q A R},
    Preserves I t → Preserves I (rest seen t)
  | [], _, h => h
  | saw :: seen, t, h => by
    cases t with
    | offload op => exact nomatch op
    | _ =>
      cases saw <;> simp only [Service.rest] <;>
        first
          | exact h
          | exact Preserves.rest seen (h _)
          | exact Preserves.rest seen (h.2 _)

/-- Every transaction the `Program` can come to, whatever it is answered, whatever bytes it
draws and whatever its instance's memory answers, preserves `I`: a value read from memory reaches
the database only as an argument of a transaction, which preserves `I` for every argument. -/
def PreservesProgram (I : S → Prop) : Program S E Q A R L → Prop
  | .done _ => True
  | .query _ k => ∀ o, PreservesProgram I (k o)
  | .txn c k => c.Preserves I ∧ ∀ o, PreservesProgram I (k o)
  | .watch _ k => ∀ o, PreservesProgram I (k o)
  | .call _ _ k => ∀ reply, PreservesProgram I (k reply)
  | .offload (.bytes _) k => ∀ b, PreservesProgram I (k b)
  | .offload (.mem _) k => ∀ b, PreservesProgram I (k b)

theorem PreservesProgram.ofWorkflow {I : S → Prop} :
    ∀ {t : Workflow S E Q A R}, Preserves I t → PreservesProgram I (Program.ofWorkflow (L := L) t)
  | .done _, _ => trivial
  | .query _ _, h => fun o => ofWorkflow (h o)
  | .txn _ _, h => ⟨h.1, fun o => ofWorkflow (h.2 o)⟩
  | .watch _ _, h => fun o => ofWorkflow (h o)
  | .call _ _ _, h => fun reply => ofWorkflow (h reply)
  | .offload op _, _ => nomatch op

theorem PreservesProgram.restProgram {I : S → Prop} (mem : Mem L M) :
    ∀ (seen : List (Seen S A M)) {t : Program S E Q A R L},
    PreservesProgram I t → PreservesProgram I (Service.restProgram mem seen t)
  | [], _, h => h
  | saw :: seen, t, h => by
    cases t with
    | offload op k =>
      cases op with
      | bytes n =>
        cases saw <;> simp only [Service.restProgram]
        all_goals first
          | exact h
          | exact PreservesProgram.restProgram mem seen (h _)
      | mem op =>
        cases saw <;> simp only [Service.restProgram]
        all_goals first
          | exact h
          | exact PreservesProgram.restProgram mem seen (h _)
    | _ =>
      cases saw <;> simp only [Service.restProgram] <;>
        first
          | exact h
          | exact PreservesProgram.restProgram mem seen (h _)
          | exact PreservesProgram.restProgram mem seen (h.2 _)

theorem restProgram_ofWorkflow (mem : Mem L M) :
    ∀ (seen : List (Seen S A M)) (t : Workflow S E Q A R),
    restProgram mem seen (Program.ofWorkflow t) = Program.ofWorkflow (rest seen t)
  | [], _ => rfl
  | saw :: seen, t => by
    cases t with
    | offload op => exact nomatch op
    | _ =>
      cases saw <;> simp only [Program.ofWorkflow, restProgram, rest]
      all_goals first | rfl | exact restProgram_ofWorkflow mem seen _

/-- A program that calls nothing outside, each of whose transactions `Txn` admits. -/
def NoCalls (Txn : ∀ {β : Type}, TxnM S E β → Prop) : Workflow S E Q A R → Prop
  | .done _ => True
  | .query _ k => ∀ o, NoCalls Txn (k o)
  | .txn t k => Txn t ∧ ∀ o, NoCalls Txn (k o)
  | .watch _ k => ∀ o, NoCalls Txn (k o)
  | .call .. => False

theorem NoCalls.imp {Txn Txn' : ∀ {β : Type}, TxnM S E β → Prop}
    (h : ∀ {β : Type} (t : TxnM S E β), Txn t → Txn' t) :
    ∀ {p : Workflow S E Q A R}, NoCalls Txn p → NoCalls Txn' p
  | .done _, _ => trivial
  | .query _ _, hp => fun o => NoCalls.imp h (hp o)
  | .txn _ _, hp => ⟨h _ hp.1, fun o => NoCalls.imp h (hp.2 o)⟩
  | .watch _ _, hp => fun o => NoCalls.imp h (hp o)
  | .call .., hp => hp

/-! ## The identities of the tasks -/

/-- The least number not held is not held. -/
theorem leastFree_not_mem (held : List Nat) : leastFree held ∉ held := by
  unfold leastFree
  cases h : (List.range (held.length + 1)).find? (· ∉ held) with
  | some n => simpa using List.find?_some h
  | none =>
    have hall : List.range (held.length + 1) ⊆ held := fun n hn => by
      simpa using List.find?_eq_none.mp h n hn
    have := List.Nodup.length_le_of_subset List.nodup_range hall
    simp only [List.length_range] at this
    omega

/-- The identity `fresh` gives a start is held by no other with that start. -/
theorem fresh_not_mem {X : Type} [BEq X] [LawfulBEq X] (held : List (X × Nat)) (x : X) :
    (x, fresh held x) ∉ held := fun h =>
  leastFree_not_mem (idsOf held x) (List.mem_filterMap.mpr ⟨_, h, by simp [fresh]⟩)

omit [DbState S] in
@[simp] theorem length_launch [BEq X] (held : List (X × Nat)) (t k : Nat) :
    ∀ xs : List X, (launch (S := S) (A := A) (M := M) held t k xs).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg (· + 1) (length_launch _ t k xs)

omit [DbState S] in
@[simp] theorem launch_map_start [BEq X] (held : List (X × Nat)) (t k : Nat) :
    ∀ xs : List X, (launch (S := S) (A := A) (M := M) held t k xs).map (·.start) = xs
  | [] => rfl
  | x :: xs => by simp only [launch, List.map_cons, launch_map_start _ t k xs]

omit [DbState S] in
/-- A task just started has seen nothing, waits on no call and runs where and when it started. -/
theorem mem_launch [BEq X] {held : List (X × Nat)} {t k : Nat} :
    ∀ {xs : List X} {r : Running X S A M}, r ∈ launch held t k xs →
      r.start ∈ xs ∧ r.seen = [] ∧ r.call = none ∧ r.inst = k ∧ r.started_ms = t
  | [], _, h => nomatch h
  | x :: xs, r, h => by
    simp only [launch, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨List.mem_cons_self .., rfl, rfl, rfl, rfl⟩
    · obtain ⟨hx, h⟩ := mem_launch h
      exact ⟨List.mem_cons_of_mem _ hx, h⟩

omit [DbState S] in
/-- The tasks started take identities none of `held` holds, each its own. -/
theorem launch_ids [BEq X] [LawfulBEq X] (held : List (X × Nat)) (t k : Nat) :
    ∀ xs : List X,
      ((launch (S := S) (A := A) (M := M) held t k xs).map (·.key)).Nodup ∧
      ∀ r ∈ launch (S := S) (A := A) (M := M) held t k xs, r.key ∉ held
  | [] => ⟨.nil, fun _ h => nomatch h⟩
  | x :: xs => by
    obtain ⟨hnd, hfree⟩ := launch_ids ((x, fresh held x) :: held) t k xs
    refine ⟨List.nodup_cons.mpr ⟨fun h => ?_, hnd⟩, fun r hr => ?_⟩
    · obtain ⟨r, hr, heq⟩ := List.mem_map.mp h
      exact hfree r hr (heq ▸ List.mem_cons_self ..)
    · simp only [launch, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact fresh_not_mem held x
      · exact fun h => hfree r hr (List.mem_cons_of_mem _ h)

variable (app : Setup X S E Q A R D OE L M) {I : S → Prop} [BEq X]

omit [BEq X] in
theorem commit_db {β : Type} {c : TxnM S E β} (hc : c.Preserves I) {s : State X S A R D M}
    (hs : I s.db) : I (app.commit c s).db := by
  unfold Setup.commit
  split
  · next hrun => exact hc.run_ok hs hrun
  · exact hs

omit [DbState S] [BEq X] in
theorem storeFaults_db {s s' : State X S A R D M} {i : Nat} {r : Running X S A M}
    {lose : State X S A R D M → State X S A R D M} {l : Label X A OE}
    (hlose : ∀ s, (lose s).db = s.db) (h : (l, s') ∈ Setup.storeFaults s i r lose) : s'.db = s.db := by
  simp only [Setup.storeFaults, List.mem_append] at h
  rcases h with h | h <;> split at h <;> simp only [List.mem_singleton, Prod.mk.injEq,
    List.not_mem_nil] at h
  · obtain ⟨-, rfl⟩ := h; rfl
  · obtain ⟨-, rfl⟩ := h; simp [Setup.put, hlose]

theorem stepTask_db (hpres : ∀ t x, PreservesProgram I (app.runProgram t x)) {s s' : State X S A R D M}
    {i : Nat} {r : Running X S A M} {l : Label X A OE} (hs : I s.db)
    (h : (l, s') ∈ app.stepTask s i r) : I s'.db := by
  have hleft : PreservesProgram I (app.left r) :=
    PreservesProgram.restProgram app.mem r.seen (hpres r.started_ms r.start)
  unfold Setup.stepTask at h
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
        storeFaults_db (lose := State.lose r) (fun _ => rfl) h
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
  · simp only [List.mem_map, Prod.mk.injEq] at h
    obtain ⟨_, -, -, rfl⟩ := h; exact hs
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; exact hs

omit [BEq X] in
theorem zero_mem_instanceIds : 0 ∈ app.instanceIds :=
  List.mem_range.mpr (by omega)

/-- An event step: an event the outside may have starts its tasks on one instance. -/
theorem mem_eventSteps {s s' : State X S A R D M} {l : Label X A OE} :
    (l, s') ∈ app.eventSteps s ↔ ∃ e xs d k, (e, xs) ∈ app.events s.outside ∧
      s.tasks.length + xs.length ≤ app.tasks_max ∧ app.outside.event s.outside e = some d ∧
      k ∈ app.instanceIds ∧ l = .event e xs k ∧
      s' = { s with outside := d
                    tasks := s.tasks ++ launch s.held s.now_ms k xs } := by
  simp only [Setup.eventSteps, List.mem_flatMap]
  constructor
  · rintro ⟨⟨e, xs⟩, hmem, h⟩
    dsimp only at h
    split at h
    · next hfit =>
      split at h
      · next d hd =>
        simp only [List.mem_map, Prod.mk.injEq] at h
        obtain ⟨k, hk, rfl, rfl⟩ := h
        exact ⟨e, xs, d, k, hmem, hfit, hd, hk, rfl, rfl⟩
      · simp at h
    · simp at h
  · rintro ⟨e, xs, d, k, hmem, hfit, hd, hk, rfl, rfl⟩
    refine ⟨(e, xs), hmem, ?_⟩
    simp only [hfit, ↓reduceIte, hd]
    exact List.mem_map.mpr ⟨k, hk, rfl⟩

omit [BEq X] in
/-- A restart step: an instance with a task in flight or memory it changed restarts, ending its
tasks and forgetting its memory. -/
theorem mem_restartSteps {s s' : State X S A R D M} {l : Label X A OE} :
    (l, s') ∈ app.restartSteps s ↔ ∃ k, 0 < s.faults.restarts ∧ k ∈ app.instanceIds ∧
      (s.tasks.any (·.inst == k) || (s.mems.getD k none).isSome) = true ∧ l = .restart k ∧
      s' = { s with tasks := s.tasks.filter (·.inst != k)
                    mems := s.mems.set k none
                    faults := { s.faults with restarts := s.faults.restarts - 1 } } := by
  unfold Setup.restartSteps
  split
  · next hpos =>
    simp only [List.mem_filterMap]
    constructor
    · rintro ⟨k, hk, h⟩
      split at h
      · next hcond =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨k, hpos, hk, hcond, rfl, rfl⟩
      · simp at h
    · rintro ⟨k, -, hk, hcond, rfl, rfl⟩
      exact ⟨k, hk, by simp only [hcond, ↓reduceIte]⟩
  · next hpos =>
    simp only [List.not_mem_nil, false_iff, not_exists, not_and]
    intro _ h
    exact absurd h hpos

/-- A start step: a task to start, or one the application starts anew, starts on one instance. -/
theorem mem_startSteps {s s' : State X S A R D M} {l : Label X A OE} :
    (l, s') ∈ app.startSteps s ↔ ∃ x k, k ∈ app.instanceIds ∧
      ((l = .start x .todo k ∧ x ∈ s.todo.eraseDups ∧
          s' = { s with todo := s.todo.erase x
                        tasks := s.tasks ++ launch s.held s.now_ms k [x] }) ∨
        (l = .start x .recur k ∧ s.tasks.length < app.tasks_max ∧ x ∈ app.recur s.db s.now_ms (s.tasks.map (·.start)) ∧
          s' = { s with tasks := s.tasks ++ launch s.held s.now_ms k [x] })) := by
  simp only [Setup.startSteps, List.mem_append, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro (⟨x, hx, k, hk, rfl, rfl⟩ | h)
    · exact ⟨x, k, hk, .inl ⟨rfl, hx, rfl⟩⟩
    · split at h
      · next hlt =>
        simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at h
        obtain ⟨x, hx, k, hk, rfl, rfl⟩ := h
        exact ⟨x, k, hk, .inr ⟨rfl, hlt, hx, rfl⟩⟩
      · simp at h
  · rintro ⟨x, k, hk, ⟨rfl, hx, rfl⟩ | ⟨rfl, hlt, hx, rfl⟩⟩
    · exact .inl ⟨x, hx, k, hk, rfl, rfl⟩
    · refine .inr ?_
      simp only [hlt, ite_true, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
      exact ⟨x, hx, k, hk, rfl, rfl⟩

/-- A step of the model keeps what every transaction of every task preserves. -/
theorem next_db (hpres : ∀ t x, PreservesProgram I (app.runProgram t x)) {s s' : State X S A R D M}
    {l : Label X A OE} (hs : I s.db) (h : (l, s') ∈ app.next s)
    (hcrash : ∀ s, I s → I (DbState.clearUnlogged s) := by intro s h; exact h) : I s'.db := by
  simp only [Setup.next, List.mem_append] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
  · obtain ⟨_, _, -, ⟨-, -, rfl⟩ | ⟨-, -, -, rfl⟩⟩ := (mem_startSteps app).mp h <;> exact hs
  · simp only [Setup.taskSteps, List.mem_flatMap] at h
    obtain ⟨_, -, h⟩ := h
    exact stepTask_db app hpres hs h
  · unfold Setup.crashSteps at h
    split at h <;> simp only [List.mem_map, Prod.mk.injEq, List.not_mem_nil] at h
    obtain ⟨_, -, -, rfl⟩ := h; exact hs
  · simp only [Setup.lateSteps, List.mem_map] at h
    obtain ⟨⟨r, i⟩, -, h⟩ := h
    have hleft : PreservesProgram I (app.left r) :=
      PreservesProgram.restProgram app.mem r.seen (hpres r.started_ms r.start)
    split at h
    · next c k heq =>
      rw [heq] at hleft
      obtain ⟨-, rfl⟩ := Prod.mk.inj h
      exact commit_db app hleft.1 hs
    all_goals obtain ⟨-, rfl⟩ := Prod.mk.inj h; exact hs
  · obtain ⟨_, _, _, _, -, -, -, -, -, rfl⟩ := (mem_eventSteps app).mp h; exact hs
  · simp only [Setup.tickSteps, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨_, -, -, rfl⟩ := h; exact hs
  · obtain ⟨_, -, -, -, -, rfl⟩ := (mem_restartSteps app).mp h; exact hs
  · unfold Setup.dbCrashSteps at h
    split at h <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at h
    obtain ⟨-, rfl⟩ := h; exact hcrash s.db hs

/-- **Per-transaction invariants hold of `Program` services (including nondeterministic
`randomBytes` branching).** -/
theorem invariantProgram (hinit : I app.db) (hpres : ∀ t x, PreservesProgram I (app.runProgram t x))
    (hcrash : ∀ s, I s → I (DbState.clearUnlogged s) := by intro s h; exact h) :
    (model app).toSpec.Invariant fun s => I s.db := by
  refine Lanes.Model.Spec.Invariant.of_inductive ?_ ?_
  · intro s hs
    simp only [Machine.toSpec, model, List.mem_singleton] at hs
    subst hs; exact hinit
  · intro s l s' hs htr
    exact next_db app hpres hs htr hcrash

/-- **Per-transaction invariants hold of clock-aware services.** If the database starts in `I`,
every transaction `app.runProgram t x` can issue preserves `I` (`DbM.Preserves`), and `I` survives
`DbState.clearUnlogged`, `I` holds of the database in every reachable state of `Service.model`. -/
theorem invariantAt (hinit : I app.db) (hpres : ∀ t x, PreservesProgram I (app.runProgram t x))
    (hcrash : ∀ s, I s → I (DbState.clearUnlogged s) := by intro s h; exact h) :
    (model app).toSpec.Invariant fun s => I s.db :=
  invariantProgram app hinit hpres hcrash

/-- **Per-transaction invariants hold of the service.** If the database starts in `I` and every
transaction a task can issue preserves `I` (`DbM.Preserves`), `I` holds of the database in every
reachable state of `Service.model`: under every interleaving of the tasks' steps, crash, restart,
database crash, failed or unanswered call, late commit, outside event and move of the clock. -/
theorem invariant (hinit : I app.db) (hpres : ∀ x, Preserves I (app.task x))
    (htaskAt : app.taskAt = none := by rfl)
    (hcrash : ∀ s, I s → I (DbState.clearUnlogged s) := by intro s h; exact h) :
    (model app).toSpec.Invariant fun s => I s.db :=
  invariantProgram app hinit
    (fun _ x => by simp [Setup.runProgram, htaskAt]; exact PreservesProgram.ofWorkflow (hpres x))
    hcrash

/-! ## The memory of each instance -/

omit [BEq X] in
theorem commit_mems {β : Type} (c : TxnM S E β) (s : State X S A R D M) :
    (app.commit c s).mems = s.mems := by
  unfold Setup.commit
  split <;> rfl

omit [DbState S] [BEq X] in
theorem storeFaults_mems {s s' : State X S A R D M} {i : Nat} {r : Running X S A M}
    {lose : State X S A R D M → State X S A R D M} {l : Label X A OE}
    (hlose : ∀ s, (lose s).mems = s.mems) (h : (l, s') ∈ Setup.storeFaults s i r lose) :
    s'.mems = s.mems := by
  simp only [Setup.storeFaults, List.mem_append] at h
  rcases h with h | h <;> split at h <;> simp only [List.mem_singleton, Prod.mk.injEq,
    List.not_mem_nil] at h
  · obtain ⟨-, rfl⟩ := h; rfl
  · obtain ⟨-, rfl⟩ := h; simp [Setup.put, hlose]

/-- A task's step leaves the memory of every instance as it was, or steps the memory of the
task's own instance by one operation. -/
theorem stepTask_mems {s s' : State X S A R D M} {i : Nat} {r : Running X S A M}
    {l : Label X A OE} (h : (l, s') ∈ app.stepTask s i r) :
    s'.mems = s.mems ∨ ∃ (β : Type) (op : L β),
      s'.mems = s.mems.set r.inst (some (app.mem.step (app.memOf s r.inst) op).2) := by
  unfold Setup.stepTask at h
  split at h
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; exact .inl rfl
  · simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩ | h
    · exact .inl rfl
    · exact .inl (storeFaults_mems (fun _ => rfl) h)
  · simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩ | h
    · exact .inl (by simp [Setup.put, commit_mems])
    · exact .inl (storeFaults_mems (lose := State.lose r) (fun _ => rfl) h)
  · simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩ | h
    · exact .inl rfl
    · exact .inl (storeFaults_mems (fun _ => rfl) h)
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
  · next op _ _ =>
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact .inr ⟨_, op, rfl⟩

/-- A step leaves the memory of every instance as it was, steps one instance's memory by one
operation, or restarts one instance, which forgets its memory. -/
theorem next_mems {s s' : State X S A R D M} {l : Label X A OE} (h : (l, s') ∈ app.next s) :
    s'.mems = s.mems ∨ (∃ k, s'.mems = s.mems.set k none) ∨
      ∃ (k : Nat) (β : Type) (op : L β),
        s'.mems = s.mems.set k (some (app.mem.step (app.memOf s k) op).2) := by
  simp only [Setup.next, List.mem_append] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
  · obtain ⟨_, _, -, ⟨-, -, rfl⟩ | ⟨-, -, -, rfl⟩⟩ := (mem_startSteps app).mp h <;> exact .inl rfl
  · simp only [Setup.taskSteps, List.mem_flatMap] at h
    obtain ⟨⟨r, _⟩, -, h⟩ := h
    rcases stepTask_mems app h with h | ⟨β, op, h⟩
    · exact .inl h
    · exact .inr (.inr ⟨r.inst, β, op, h⟩)
  · unfold Setup.crashSteps at h
    split at h <;> simp only [List.mem_map, Prod.mk.injEq, List.not_mem_nil] at h
    obtain ⟨_, -, -, rfl⟩ := h; exact .inl rfl
  · simp only [Setup.lateSteps, List.mem_map] at h
    obtain ⟨⟨r, i⟩, -, h⟩ := h
    split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj h
      exact .inl (commit_mems app _ _)
    all_goals obtain ⟨-, rfl⟩ := Prod.mk.inj h; exact .inl rfl
  · obtain ⟨_, _, _, _, -, -, -, -, -, rfl⟩ := (mem_eventSteps app).mp h; exact .inl rfl
  · simp only [Setup.tickSteps, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨_, -, -, rfl⟩ := h; exact .inl rfl
  · obtain ⟨k, -, -, -, -, rfl⟩ := (mem_restartSteps app).mp h
    exact .inr (.inl ⟨k, rfl⟩)
  · unfold Setup.dbCrashSteps at h
    split at h <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at h
    obtain ⟨-, rfl⟩ := h; exact .inl rfl

/-- Every memory an instance has changed satisfies `J`. -/
def MemsHold (J : M → Prop) (s : State X S A R D M) : Prop :=
  ∀ o ∈ s.mems, ∀ m, o = some m → J m

omit [BEq X] in
theorem MemsHold.memOf {J : M → Prop} (hJ : app.mem.Preserves J) {s : State X S A R D M}
    (h : MemsHold J s) (k : Nat) : J (app.memOf s k) := by
  unfold Setup.memOf
  cases hk : s.mems.getD k none with
  | none => exact hJ.init
  | some m =>
    have hmem : some m ∈ s.mems := by
      rw [List.getD_eq_getElem?_getD] at hk
      cases hget : s.mems[k]? with
      | none => simp [hget] at hk
      | some o => simp only [hget, Option.getD_some] at hk; exact hk ▸ List.mem_of_getElem? hget
    exact h _ hmem m rfl

/-- **An invariant of the memory holds of every instance's memory.** If the memory keeps `J`
(`Mem.Preserves`), the memory of every instance satisfies `J` in every reachable state of
`Service.model`: under every interleaving of the tasks' steps, crash, restart of an instance
(which forgets its memory), database crash, failed or unanswered call, late commit, outside event
and move of the clock. -/
theorem memInvariant {J : M → Prop} (hJ : app.mem.Preserves J) :
    (model app).toSpec.Invariant fun s => ∀ k, J (app.memOf s k) := by
  have hold : (model app).toSpec.Invariant (MemsHold J) := by
    refine Lanes.Model.Spec.Invariant.of_inductive ?_ ?_
    · intro s hs
      simp only [Machine.toSpec, model, List.mem_singleton] at hs
      subst hs
      intro o ho m hm
      simp only [Setup.init, List.mem_map] at ho
      obtain ⟨_, -, rfl⟩ := ho
      cases hm
    · intro s l s' hs htr
      rcases next_mems app htr with h | ⟨k, h⟩ | ⟨k, β, op, h⟩ <;> unfold MemsHold <;> rw [h] <;>
        intro o ho m hm
      · exact hs o ho m hm
      · rcases List.mem_or_eq_of_mem_set ho with ho | rfl
        · exact hs o ho m hm
        · cases hm
      · rcases List.mem_or_eq_of_mem_set ho with ho | rfl
        · exact hs o ho m hm
        · cases hm
          exact hJ.step _ op (MemsHold.memOf app hJ hs k)
  intro s hs k
  exact MemsHold.memOf app hJ (hold s hs) k

/-! ## The bounds of a run: tasks in flight, and faults -/

/-- The tasks still to start are among those the application starts with, and with the tasks in
flight they are at most `tasks_max` more. -/
def Within (s : State X S A R D M) : Prop :=
  s.todo.length ≤ app.todo.length ∧
    s.tasks.length + s.todo.length ≤ app.tasks_max + app.todo.length

/-- What the faults still to come can take: two steps for each fault left, since a transaction
not answered may commit late, and one for each transaction that may yet commit late. -/
def owed (s : State X S A R D M) : Nat :=
  2 * (s.faults.crashes + s.faults.restarts + s.faults.dbCrashes + s.faults.storeFails
    + s.faults.storeUnknowns + s.faults.callUnknowns) + s.lost.length

omit [BEq X] in
theorem commit_sizes {β : Type} (c : TxnM S E β) (s : State X S A R D M) :
    (app.commit c s).tasks = s.tasks ∧ (app.commit c s).todo = s.todo
      ∧ (app.commit c s).faults = s.faults ∧ (app.commit c s).lost = s.lost := by
  unfold Setup.commit
  split <;> simp

/-- What a step leaves of the tasks: as many, or one fewer and those the finished one starts. -/
def Sized (s s' : State X S A R D M) : Prop :=
  s'.todo = s.todo ∧
    (s'.tasks.length = s.tasks.length ∨
      ∃ x r, s'.tasks.length + 1 = s.tasks.length + (app.follow x r).length)

omit [BEq X] in
theorem storeFaults_sized {s s' : State X S A R D M} {i : Nat} {r : Running X S A M}
    {lose : State X S A R D M → State X S A R D M} {l : Label X A OE}
    (hlose : ∀ s, (lose s).tasks = s.tasks ∧ (lose s).todo = s.todo)
    (h : (l, s') ∈ Setup.storeFaults s i r lose) : Sized app s s' := by
  simp only [Setup.storeFaults, List.mem_append] at h
  rcases h with h | h <;> split at h <;> simp only [List.mem_singleton, Prod.mk.injEq,
    List.not_mem_nil] at h
  · obtain ⟨-, rfl⟩ := h; exact ⟨rfl, .inl (by simp [Setup.put])⟩
  · obtain ⟨-, rfl⟩ := h; exact ⟨by simp [Setup.put, hlose], .inl (by simp [Setup.put, hlose])⟩

theorem stepTask_sized {s s' : State X S A R D M} {i : Nat} {r : Running X S A M} {l : Label X A OE}
    (hi : i < s.tasks.length) (h : (l, s') ∈ app.stepTask s i r) : Sized app s s' := by
  unfold Setup.stepTask at h
  split at h
  · next result _ =>
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    refine ⟨rfl, .inr ⟨r.start, result, ?_⟩⟩
    simp only [Setup.finish, List.length_append, List.length_eraseIdx, hi, ite_true, length_launch]
    omega
  · simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩ | h
    · exact ⟨rfl, .inl (by simp [Setup.put])⟩
    · exact storeFaults_sized app (fun _ => ⟨rfl, rfl⟩) h
  · simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩ | h
    · exact ⟨by simp [Setup.put, commit_sizes], .inl (by simp [Setup.put, commit_sizes])⟩
    · exact storeFaults_sized app (lose := State.lose r)
        (fun _ => ⟨rfl, rfl⟩) h
  · simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨-, rfl⟩ | h
    · exact ⟨rfl, .inl (by simp [Setup.put])⟩
    · exact storeFaults_sized app (fun _ => ⟨rfl, rfl⟩) h
  · split at h
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; exact ⟨rfl, .inl (by simp)⟩
    · simp only [List.mem_append, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨_, -, _, -, -, rfl⟩ | h
      · exact ⟨rfl, .inl (by simp [Setup.put])⟩
      · split at h <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at h
        obtain ⟨-, rfl⟩ := h; exact ⟨rfl, .inl (by simp [Setup.put])⟩
  · simp only [List.mem_map, Prod.mk.injEq] at h
    obtain ⟨_, -, -, rfl⟩ := h; exact ⟨rfl, .inl (by simp [Setup.put])⟩
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; exact ⟨rfl, .inl (by simp [Setup.put])⟩

/-- A step keeps the tasks within their bound, where a finished task starts at most one. -/
theorem next_within [LawfulBEq X] (hfollow : ∀ x r, (app.follow x r).length ≤ 1) {s s' : State X S A R D M}
    {l : Label X A OE} (hs : Within app s) (h : (l, s') ∈ app.next s) : Within app s' := by
  unfold Within at hs ⊢
  simp only [Setup.next, List.mem_append] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
  · obtain ⟨x, _, -, ⟨-, hx, rfl⟩ | ⟨-, hlt, -, rfl⟩⟩ := (mem_startSteps app).mp h
    · have hmem : x ∈ s.todo := List.mem_eraseDups.mp hx
      have hpos : 0 < s.todo.length := List.length_pos_of_mem hmem
      simp only [List.length_append, length_launch, List.length_singleton,
        List.length_erase_of_mem hmem]
      omega
    · simp only [List.length_append, length_launch, List.length_singleton]
      omega
  · simp only [Setup.taskSteps, List.mem_flatMap] at h
    obtain ⟨⟨r, i⟩, hmem, h⟩ := h
    have hi : i < s.tasks.length := by
      have := List.mem_zipIdx hmem
      omega
    obtain ⟨htodo, hlen | ⟨x, result, hlen⟩⟩ := stepTask_sized app hi h
    all_goals rw [htodo]
    · omega
    · have := hfollow x result
      omega
  · unfold Setup.crashSteps at h
    split at h <;> simp only [List.mem_map, Prod.mk.injEq, List.not_mem_nil] at h
    obtain ⟨_, -, -, rfl⟩ := h
    have := List.length_eraseIdx_le s.tasks ‹_ × _›.2
    simp only
    omega
  · simp only [Setup.lateSteps, List.mem_map] at h
    obtain ⟨⟨r, i⟩, -, h⟩ := h
    split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj h
      simpa only [commit_sizes] using hs
    all_goals obtain ⟨-, rfl⟩ := Prod.mk.inj h; exact hs
  · obtain ⟨_, _, _, _, -, hfit, -, -, -, rfl⟩ := (mem_eventSteps app).mp h
    simp only [List.length_append, length_launch]
    omega
  · simp only [Setup.tickSteps, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨_, -, -, rfl⟩ := h; exact hs
  · obtain ⟨k, -, -, -, -, rfl⟩ := (mem_restartSteps app).mp h
    have := List.length_filter_le (fun r : Running X S A M => r.inst != k) s.tasks
    dsimp only
    omega
  · unfold Setup.dbCrashSteps at h
    split at h <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at h
    obtain ⟨-, rfl⟩ := h
    simp only [List.length_nil]
    omega

/-- **The tasks stay within their bound.** Where a finished task starts at most one, the tasks in
flight and those still to start are at most `tasks_max` and the tasks the application starts
with, in every reachable state of `Service.model`. -/
theorem within [LawfulBEq X] (hfollow : ∀ x r, (app.follow x r).length ≤ 1) :
    (model app).toSpec.Invariant (Within app) := by
  refine Lanes.Model.Spec.Invariant.of_inductive ?_ ?_
  · intro s hs
    simp only [Machine.toSpec, model, List.mem_singleton] at hs
    subst hs
    simp [Within, Setup.init]
  · intro s l s' hs htr
    exact next_within app hfollow hs htr

/-- An application that starts with no task has at most `tasks_max` in flight. -/
theorem tasks_le [LawfulBEq X] (htodo : app.todo = []) (hfollow : ∀ x r, (app.follow x r).length ≤ 1) :
    (model app).toSpec.Invariant fun s => s.tasks.length ≤ app.tasks_max := by
  intro s hs
  have := (within app hfollow s hs).2
  simp only [htodo, List.length_nil] at this
  omega

omit [DbState S] [BEq X] in
theorem storeFaults_owed {s s' : State X S A R D M} {i : Nat} {r : Running X S A M}
    {lose : State X S A R D M → State X S A R D M} {l : Label X A OE}
    (hlose : ∀ s, (lose s).faults = s.faults ∧ (lose s).lost.length ≤ s.lost.length + 1)
    (h : (l, s') ∈ Setup.storeFaults s i r lose) : owed s' < owed s := by
  simp only [Setup.storeFaults, List.mem_append] at h
  rcases h with h | h <;> split at h <;> simp only [List.mem_singleton, Prod.mk.injEq,
    List.not_mem_nil] at h
  · obtain ⟨-, rfl⟩ := h
    simp only [owed, Setup.put]
    omega
  · obtain ⟨-, rfl⟩ := h
    obtain ⟨hfaults, hlost⟩ :=
      hlose { s with faults := { s.faults with storeUnknowns := s.faults.storeUnknowns - 1 } }
    simp only [owed, Setup.put, hfaults]
    dsimp only at hlost ⊢
    omega

theorem stepTask_owed {s s' : State X S A R D M} {i : Nat} {r : Running X S A M} {l : Label X A OE}
    (h : (l, s') ∈ app.stepTask s i r) : owed s' ≤ owed s ∧ (l.role = .fault → owed s' < owed s) := by
  unfold Setup.stepTask at h
  split at h
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [owed, Setup.finish, Label.role]
  · simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp [owed, Setup.put, Label.role]
    · have := storeFaults_owed (fun _ => ⟨rfl, Nat.le_succ _⟩) h
      exact ⟨Nat.le_of_lt this, fun _ => this⟩
  · simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp [owed, Setup.put, commit_sizes, Label.role]
    · have := storeFaults_owed (lose := State.lose r)
        (fun _ => ⟨rfl, by simp [State.lose]⟩) h
      exact ⟨Nat.le_of_lt this, fun _ => this⟩
  · simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp [owed, Setup.put, Label.role]
    · have := storeFaults_owed (fun _ => ⟨rfl, Nat.le_succ _⟩) h
      exact ⟨Nat.le_of_lt this, fun _ => this⟩
  · split at h
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [owed, Label.role]
    · simp only [List.mem_append, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨_, -, _, -, rfl, rfl⟩ | h
      · simp [owed, Setup.put, Label.role]
      · split at h <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at h
        obtain ⟨-, rfl⟩ := h
        simp only [owed, Setup.put]
        omega
  · simp only [List.mem_map, Prod.mk.injEq] at h
    obtain ⟨_, -, rfl, rfl⟩ := h
    simp [owed, Setup.put, Label.role]
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [owed, Setup.put, Label.role]

/-- **The faults of a run are spent.** No step of the model adds to what its faults can still
take (`owed`), and each fault step, a late commit among them, takes from it: a run has at most
`owed app.init` fault steps. -/
theorem next_owed {s s' : State X S A R D M} {l : Label X A OE} (h : (l, s') ∈ app.next s) :
    owed s' ≤ owed s ∧ (l.role = .fault → owed s' < owed s) := by
  simp only [Setup.next, List.mem_append] at h
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
  · obtain ⟨_, _, -, ⟨rfl, -, rfl⟩ | ⟨rfl, -, -, rfl⟩⟩ := (mem_startSteps app).mp h <;>
      simp [owed, Label.role]
  · simp only [Setup.taskSteps, List.mem_flatMap] at h
    obtain ⟨_, -, h⟩ := h
    exact stepTask_owed app h
  · unfold Setup.crashSteps at h
    split at h <;> simp only [List.mem_map, Prod.mk.injEq, List.not_mem_nil] at h
    obtain ⟨_, -, -, rfl⟩ := h
    refine ⟨?_, fun _ => ?_⟩ <;> simp only [owed] <;> omega
  · simp only [Setup.lateSteps, List.mem_map] at h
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
  · obtain ⟨_, _, _, _, -, -, -, -, rfl, rfl⟩ := (mem_eventSteps app).mp h
    simp [owed, Label.role]
  · simp only [Setup.tickSteps, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨_, -, rfl, rfl⟩ := h
    simp [owed, Label.role]
  · obtain ⟨_, hpos, -, -, -, rfl⟩ := (mem_restartSteps app).mp h
    refine ⟨?_, fun _ => ?_⟩ <;> simp only [owed] <;> omega
  · unfold Setup.dbCrashSteps at h
    split at h
    · next hcond =>
      simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      refine ⟨?_, fun _ => ?_⟩ <;> simp only [owed, List.length_nil] <;> omega
    · simp at h

/-! ## Each task its own identity -/

section Identity

variable [LawfulBEq X]

/-- No two tasks in flight or transactions that may commit late hold one identity
(`State.held`): a label names one of them. -/
def Distinct (s : State X S A R D M) : Prop := s.held.Nodup

omit [DbState S] [BEq X] in
theorem map_id_set {l : List (Running X S A M)} {i : Nat} {r r' : Running X S A M}
    (hi : l[i]? = some r) (hid : r'.key = r.key) :
    (l.set i r').map (·.key) = l.map (·.key) := by
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_map, List.getElem?_set]
  split
  · next hij =>
    subst hij
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi
    simp only [hlt, ↓reduceIte, hi, Option.map_some, hid]
  · rfl

omit [DbState S] [BEq X] in
/-- Tasks and transactions that keep their identities, or end, keep them distinct. -/
theorem Distinct.sub {s s' : State X S A R D M} (h : Distinct s)
    (htasks : (s'.tasks.map (·.key)).Sublist (s.tasks.map (·.key)))
    (hlost : (s'.lost.map (·.key)).Sublist (s.lost.map (·.key))) : Distinct s' :=
  (htasks.append hlost).nodup h

omit [DbState S] [BEq X] in
/-- Tasks started beside those in flight under identities none holds keep them distinct. -/
theorem Distinct.add {s s' : State X S A R D M} {new : List (Running X S A M)} (h : Distinct s)
    (htasks : s'.tasks = s.tasks ++ new) (hlost : s'.lost = s.lost)
    (hnew : (new.map (·.key)).Nodup) (hfree : ∀ r ∈ new, r.key ∉ s.held) : Distinct s' := by
  unfold Distinct State.held at *
  rw [htasks, hlost]
  have hperm : List.Perm ((s.tasks ++ new).map (·.key) ++ s.lost.map (·.key))
      ((s.tasks.map (·.key) ++ s.lost.map (·.key)) ++ new.map (·.key)) := by
    simp only [List.map_append, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  refine hperm.nodup_iff.mpr (List.nodup_append.mpr ⟨h, hnew, fun a ha b hb hab => ?_⟩)
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
  exact hfree r hr (hab ▸ ha)

omit [DbState S] in
theorem Distinct.launch {s s' : State X S A R D M} {t k : Nat} {xs : List X} (h : Distinct s)
    (htasks : s'.tasks = s.tasks ++ launch s.held t k xs) (hlost : s'.lost = s.lost) :
    Distinct s' :=
  h.add htasks hlost (launch_ids _ t k xs).1 (launch_ids _ t k xs).2

omit [DbState S] [BEq X] in
/-- A task that goes on under its identity keeps them distinct. -/
theorem Distinct.set {s s' : State X S A R D M} {i : Nat} {r r' : Running X S A M}
    (h : Distinct s) (hi : s.tasks[i]? = some r) (htasks : s'.tasks = s.tasks.set i r')
    (hlost : s'.lost = s.lost) (hid : r'.key = r.key) : Distinct s' := by
  refine h.sub ?_ (by rw [hlost]; exact List.Sublist.refl _)
  rw [htasks, map_id_set hi hid]
  exact List.Sublist.refl _

omit [DbState S] in
/-- A task that goes on under its identity, its transaction kept under one none holds
(`State.lose`), keeps them distinct. -/
theorem Distinct.lose {s s' : State X S A R D M} {i : Nat} {r r' : Running X S A M}
    (h : Distinct s) (hi : s.tasks[i]? = some r) (htasks : s'.tasks = s.tasks.set i r')
    (hlost : s'.lost = s.lost ++ [{ r with id := fresh s.held r.start }]) (hid : r'.key = r.key) :
    Distinct s' := by
  unfold Distinct State.held at *
  rw [htasks, hlost, map_id_set hi hid, List.map_append, ← List.append_assoc]
  refine List.nodup_append.mpr ⟨h, by simp, fun a ha b hb hab => ?_⟩
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
  subst hb hab
  exact fresh_not_mem s.held r.start ha

omit [DbState S] in
theorem storeFaults_distinct {s s' : State X S A R D M} {i : Nat} {r : Running X S A M}
    {lose : State X S A R D M → State X S A R D M} {l : Label X A OE} (h : Distinct s)
    (hi : s.tasks[i]? = some r)
    (hlose : ∀ s₀ : State X S A R D M, s₀.tasks = s.tasks → s₀.lost = s.lost → s₀.held = s.held →
      (lose s₀).tasks = s.tasks ∧
        ((lose s₀).lost = s.lost ∨ (lose s₀).lost = s.lost ++ [{ r with id := fresh s.held r.start }]))
    (hstep : (l, s') ∈ Setup.storeFaults s i r lose) : Distinct s' := by
  simp only [Setup.storeFaults, List.mem_append] at hstep
  rcases hstep with hstep | hstep <;> split at hstep <;>
    simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at hstep
  · obtain ⟨-, rfl⟩ := hstep
    exact h.set hi rfl rfl rfl
  · obtain ⟨-, rfl⟩ := hstep
    obtain ⟨htasks, hlost | hlost⟩ :=
      hlose { s with faults := { s.faults with storeUnknowns := s.faults.storeUnknowns - 1 } } rfl rfl rfl
    · exact h.set hi (congrArg (List.set · i _) htasks) hlost rfl
    · exact h.lose hi (congrArg (List.set · i _) htasks) hlost rfl

theorem stepTask_distinct {s s' : State X S A R D M} {i : Nat} {r : Running X S A M}
    {l : Label X A OE} (h : Distinct s) (hi : s.tasks[i]? = some r)
    (hstep : (l, s') ∈ app.stepTask s i r) : Distinct s' := by
  have hsame : ∀ s₀ : State X S A R D M, s₀.tasks = s.tasks → s₀.lost = s.lost →
      s₀.held = s.held → (id s₀).tasks = s.tasks ∧
        ((id s₀).lost = s.lost ∨ (id s₀).lost = s.lost ++ [{ r with id := fresh s.held r.start }]) :=
    fun _ ht hl _ => ⟨ht, .inl hl⟩
  unfold Setup.stepTask at hstep
  split at hstep
  · simp only [List.mem_singleton, Prod.mk.injEq] at hstep
    obtain ⟨-, rfl⟩ := hstep
    have herased : Distinct { s with tasks := s.tasks.eraseIdx i } :=
      h.sub ((List.eraseIdx_sublist ..).map _) (List.Sublist.refl _)
    exact herased.launch rfl rfl
  · simp only [List.mem_cons, Prod.mk.injEq] at hstep
    rcases hstep with ⟨-, rfl⟩ | hstep
    · exact h.set hi rfl rfl rfl
    · exact storeFaults_distinct h hi hsame hstep
  · simp only [List.mem_cons, Prod.mk.injEq] at hstep
    rcases hstep with ⟨-, rfl⟩ | hstep
    · next c _ _ =>
      exact h.set hi (congrArg (List.set · i _) (commit_sizes app c s).1)
        (commit_sizes app c s).2.2.2 rfl
    · refine storeFaults_distinct (lose := State.lose r) h hi (fun s₀ ht hl hh => ⟨ht, .inr ?_⟩) hstep
      simp [State.lose, hl, hh]
  · simp only [List.mem_cons, Prod.mk.injEq] at hstep
    rcases hstep with ⟨-, rfl⟩ | hstep
    · exact h.set hi rfl rfl rfl
    · exact storeFaults_distinct h hi hsame hstep
  · split at hstep
    · simp only [List.mem_singleton, Prod.mk.injEq] at hstep
      obtain ⟨-, rfl⟩ := hstep
      exact h.set hi rfl rfl rfl
    · simp only [List.mem_append, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at hstep
      rcases hstep with ⟨_, -, _, -, -, rfl⟩ | hstep
      · exact h.set hi rfl rfl rfl
      · split at hstep <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at hstep
        obtain ⟨-, rfl⟩ := hstep
        exact h.set hi rfl rfl rfl
  · simp only [List.mem_map, Prod.mk.injEq] at hstep
    obtain ⟨_, -, -, rfl⟩ := hstep
    exact h.set hi rfl rfl rfl
  · simp only [List.mem_singleton, Prod.mk.injEq] at hstep
    obtain ⟨-, rfl⟩ := hstep
    exact h.set hi rfl rfl rfl

/-- A step of the model keeps the identities distinct. -/
theorem next_distinct {s s' : State X S A R D M} {l : Label X A OE} (h : Distinct s)
    (hstep : (l, s') ∈ app.next s) : Distinct s' := by
  simp only [Setup.next, List.mem_append] at hstep
  rcases hstep with ((((((hstep | hstep) | hstep) | hstep) | hstep) | hstep) | hstep) | hstep
  · obtain ⟨_, _, -, ⟨-, -, rfl⟩ | ⟨-, -, -, rfl⟩⟩ := (mem_startSteps app).mp hstep <;>
      exact h.launch rfl rfl
  · simp only [Setup.taskSteps, List.mem_flatMap] at hstep
    obtain ⟨⟨r, i⟩, hmem, hstep⟩ := hstep
    exact stepTask_distinct app h (List.mem_zipIdx_iff_getElem?.mp hmem) hstep
  · unfold Setup.crashSteps at hstep
    split at hstep <;> simp only [List.mem_map, Prod.mk.injEq, List.not_mem_nil] at hstep
    obtain ⟨_, -, -, rfl⟩ := hstep
    exact h.sub ((List.eraseIdx_sublist ..).map _) (List.Sublist.refl _)
  · simp only [Setup.lateSteps, List.mem_map] at hstep
    obtain ⟨⟨r, i⟩, -, hstep⟩ := hstep
    have hsub := (List.eraseIdx_sublist s.lost i).map (·.key)
    split at hstep
    · obtain ⟨-, rfl⟩ := Prod.mk.inj hstep
      exact h.sub (by simp [commit_sizes]) (by simpa [commit_sizes] using hsub)
    all_goals obtain ⟨-, rfl⟩ := Prod.mk.inj hstep; exact h.sub (List.Sublist.refl _) hsub
  · obtain ⟨_, _, _, _, -, -, -, -, -, rfl⟩ := (mem_eventSteps app).mp hstep
    exact h.launch rfl rfl
  · simp only [Setup.tickSteps, List.mem_map, Prod.mk.injEq] at hstep
    obtain ⟨_, -, -, rfl⟩ := hstep
    exact h
  · obtain ⟨_, -, -, -, -, rfl⟩ := (mem_restartSteps app).mp hstep
    exact h.sub (List.filter_sublist.map _) (List.Sublist.refl _)
  · unfold Setup.dbCrashSteps at hstep
    split at hstep <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at hstep
    obtain ⟨-, rfl⟩ := hstep
    exact h.sub (by simp) (by simp)

/-- **Each task its own identity.** In every reachable state of `Service.model`, no two tasks in
flight and no two transactions that may commit late hold one identity, nor a task and a
transaction: each step, crash or late commit a label names is of one of them. -/
theorem distinct : (model app).toSpec.Invariant Distinct := by
  refine Lanes.Model.Spec.Invariant.of_inductive ?_ ?_
  · intro s hs
    simp only [Machine.toSpec, model, List.mem_singleton] at hs
    subst hs
    simp [Distinct, State.held, Setup.init]
  · intro s l s' hs htr
    exact next_distinct app hs htr

end Identity

/-! ## Which steps there are -/

/-- What fairness owes a start is what a start step starts, on some instance. -/
theorem startable_iff {s : State X S A R D M} {x : X} :
    x ∈ app.startable s ↔ ∃ o k s', (Label.start x o k, s') ∈ app.startSteps s := by
  constructor
  · intro h
    simp only [Setup.startable, List.mem_append] at h
    rcases h with h | h
    · exact ⟨.todo, 0, _, (mem_startSteps app).mpr ⟨x, 0, zero_mem_instanceIds app, .inl ⟨rfl, h, rfl⟩⟩⟩
    · split at h
      · next hlt =>
        exact ⟨.recur, 0, _, (mem_startSteps app).mpr ⟨x, 0, zero_mem_instanceIds app, .inr ⟨rfl, hlt, h, rfl⟩⟩⟩
      · simp at h
  · rintro ⟨_, _, _, h⟩
    obtain ⟨y, _, -, ⟨hl, hy, -⟩ | ⟨hl, hlt, hy, -⟩⟩ := (mem_startSteps app).mp h
    · injection hl with hl; subst hl
      exact List.mem_append_left _ hy
    · injection hl with hl; subst hl
      simp only [Setup.startable, List.mem_append, hlt, ite_true]
      exact .inr hy

/-- An event whose tasks leave the tasks in flight at most `tasks_max` is taken, on the first
instance among others. -/
theorem eventSteps_fits {s : State X S A R D M} {e : OE} {xs : List X} {d : D}
    (hmem : (e, xs) ∈ app.events s.outside) (hfit : s.tasks.length + xs.length ≤ app.tasks_max)
    (hd : app.outside.event s.outside e = some d) :
    (Label.event e xs 0,
      { s with outside := d, tasks := s.tasks ++ launch s.held s.now_ms 0 xs })
      ∈ app.eventSteps s := by
  exact (mem_eventSteps app).mpr ⟨e, xs, d, 0, hmem, hfit, hd, zero_mem_instanceIds app, rfl, rfl⟩

omit [BEq X] in
/-- The clock moves to each later time the application gives, and only so. -/
theorem tickSteps_iff {s s' : State X S A R D M} {t : Nat} :
    (Label.tick t, s') ∈ app.tickSteps s
      ↔ t ∈ app.clock s.db s.now_ms ∧ s.now_ms < t ∧ s' = { s with now_ms := t } := by
  simp only [Setup.tickSteps, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq,
    Label.tick.injEq]
  constructor
  · rintro ⟨_, ⟨hmem, hlt⟩, rfl, rfl⟩
    exact ⟨hmem, hlt, rfl⟩
  · rintro ⟨hmem, hlt, rfl⟩
    exact ⟨t, ⟨hmem, hlt⟩, rfl, rfl⟩

section Routes

open Lanes.Http

universe v w

/-! ### A route program folded to a task, step by step

What `Routes.foldGo` makes of each step of a program, for `simp`: a proof about one route's task
reads it from these, without unfolding `Db.Workflow.Of.fold`. -/

section FoldGo

variable {Cmd : Type → Type v} {OQ OA C A : Type} {α : Type w} (rt : Routes S E Cmd OQ OA C A)
  (finish : α → List ByteArray → Workflow S E OQ OA R) (ds : List ByteArray)

@[simp] theorem Routes.foldGo_done (a : α) : rt.foldGo finish (.done a) ds = finish a ds := rfl

@[simp] theorem Routes.foldGo_query {β : Type} (q : Db.QueryM S E β)
    (k : Db.Outcome E β → RouteM.Of S E Cmd C A Mem.None α) :
    rt.foldGo finish (.query q k) ds = .query q fun o => rt.foldGo finish (k o) ds := rfl

@[simp] theorem Routes.foldGo_txn {β : Type} (c : Cmd β)
    (k : Db.Outcome E β → RouteM.Of S E Cmd C A Mem.None α) :
    rt.foldGo finish (.txn c k) ds = .txn (rt.cmd c) fun o => rt.foldGo finish (k o) ds := rfl

@[simp] theorem Routes.foldGo_watch {β : Type} (q : Db.QueryM S E β)
    (k : Db.Outcome E (β × Db.Version × List Db.Span) → RouteM.Of S E Cmd C A Mem.None α) :
    rt.foldGo finish (.watch q k) ds = .watch q fun o => rt.foldGo finish (k o) ds := rfl

@[simp] theorem Routes.foldGo_randomBytes (n : Nat)
    (k : { b : ByteArray // b.size = n } → RouteM.Of S E Cmd C A Mem.None α) :
    rt.foldGo finish (.offload (.randomBytes n) k) ds =
      rt.foldGo finish (k (Routes.drawNext n ds).1) (Routes.drawNext n ds).2 := rfl

@[simp] theorem Routes.foldGo_compute {β : Type} (f : Unit → β) (k : β → RouteM.Of S E Cmd C A Mem.None α) :
    rt.foldGo finish (.offload (.compute f) k) ds = rt.foldGo finish (k (f ())) ds := rfl

/-- A route's program as a task is its fold, finished by its result. -/
theorem Routes.task_eq (observe : Response → R) (p : RouteM.Of S E Cmd C A Mem.None (RouteResult S E Cmd C A)) :
    rt.task observe p = rt.foldGo (fun res _ => rt.finishResult observe res) p rt.draws := rfl

theorem Routes.decide_eq (router : Router S E Cmd C A) (observe : Response → R) (request : Request) :
    rt.decide router observe request =
      rt.task observe (router.decide (Router.prepareRequest { request with
        arrived_ms := if request.arrived_ms == 0 then rt.now_ms else request.arrived_ms })) := rfl

@[simp] theorem Routes.finishResult_response (observe : Response → R) (resp : Response) :
    rt.finishResult observe (.response resp) = .done (observe resp) := rfl

end FoldGo

section Evidence

variable {Cmd : Type → Type v} {C OQ OA H : Type}

/-- Every command has the evidence it requires. Only a call and its actual reply
can change the evidence. A terminal pull or WebSocket could run more commands,
so this rule accepts only responses and already produced chunks. -/
def CommandsAfter (allowed : ∀ {β : Type}, H → Cmd β → Prop)
    (advance : H → C → Model.Rpc.Reply A → H) (h : H) :
    RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L) → Prop
  | .done (.response _) | .done (.stream ..) => True
  | .done (.streamPull ..) | .done (.ws ..) => False
  | .query _ k => ∀ o, CommandsAfter allowed advance h (k o)
  | .watch _ k => ∀ o, CommandsAfter allowed advance h (k o)
  | .txn c k => allowed h c ∧ ∀ o, CommandsAfter allowed advance h (k o)
  | .call q _ k => ∀ r, CommandsAfter allowed advance (advance h q r) (k r)
  | .offload (.liveToken ..) k => ∀ tok, CommandsAfter allowed advance h (k tok)
  | .offload (.randomBytes _) k => ∀ b, CommandsAfter allowed advance h (k b)
  | .offload (.compute f) k => CommandsAfter allowed advance h (k (f ()))
  | .offload (.mem _) k => ∀ b, CommandsAfter allowed advance h (k b)

/-- The corresponding condition on the transactions the service model runs. -/
def TransactionsAfter (keeps : ∀ {β : Type}, H → TxnM S E β → Prop)
    (step : H → OQ → Model.Rpc.Reply OA → H) (h : H) : Workflow S E OQ OA R → Prop
  | .done _ => True
  | .query _ k => ∀ o, TransactionsAfter keeps step h (k o)
  | .watch _ k => ∀ o, TransactionsAfter keeps step h (k o)
  | .txn c k => keeps h c ∧ ∀ o, TransactionsAfter keeps step h (k o)
  | .call q _ k => ∀ r, TransactionsAfter keeps step (step h q r) (k r)
  | .offload op _ => nomatch op

variable {allowed : ∀ {β : Type}, H → Cmd β → Prop} {advance : H → C → Model.Rpc.Reply A → H}
    {h : H}

theorem CommandsAfter.offload {β : Type} (op : OffloadOp L β)
    {k : β → RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)}
    (hk : ∀ x, CommandsAfter allowed advance h (k x)) :
    CommandsAfter allowed advance h (.offload op k) := by
  cases op with
  | compute f => exact hk (f ())
  | _ => exact hk

theorem CommandsAfter.mapResponse (f : Http.Cache.Part → Response → Response)
    {p : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L)}
    (hp : CommandsAfter allowed advance h p) :
    CommandsAfter allowed advance h (p.mapResponse f) := by
  induction p generalizing h with
  | done res => cases res <;> exact hp
  | query _ _ ih | watch _ _ ih => exact fun o => ih o (hp o)
  | txn _ _ ih => exact ⟨hp.1, fun o => ih o (hp.2 o)⟩
  | call _ _ _ ih => exact fun reply => ih reply (hp reply)
  | offload op _ ih =>
    cases op with
    | compute _ => exact ih _ hp
    | _ => exact fun x => ih x (hp x)

theorem CommandsAfter.of_read (fmt : Request → Nat → String → Response) (req : Request)
    (m : ReadHandlerM.Of S E C A L Response) :
    CommandsAfter allowed advance h
      ((HandlerM.answer (Cmd := Cmd) fmt req m).mapCmd (fun c => nomatch c)) := by
  rw [HandlerM.answer_eq]
  suffices ∀ (e : Effects) (h : H)
      (p : RouteM.Of S E NoCmd C A L (Except StoreFault Response)),
      CommandsAfter (Cmd := Cmd) allowed advance h
        ((HandlerM.bindFrom e p fun e' r => .done (HandlerM.answered fmt req e' r)).mapCmd
          (fun c => nomatch c)) from
    this .clean h (HandlerM.run m)
  intro e h p
  induction p generalizing e h with
  | done a => cases a <;> trivial
  | query _ _ ih | watch _ _ ih => exact fun o => ih o e h
  | txn c _ => exact nomatch c
  | call _ _ _ ih => exact fun reply => ih reply _ _
  | offload op _ ih => exact CommandsAfter.offload op fun x => ih x e h

/-- Transfer through the actual interpreter. The command and reply diagrams must
commute for every command and every outside reply, including unknown replies. -/
theorem CommandsAfter.toWorkflow (rt : Routes S E Cmd OQ OA C A) (observe : Response → R)
    {keeps : ∀ {β : Type}, H → TxnM S E β → Prop} {step : H → OQ → Model.Rpc.Reply OA → H}
    (command : ∀ {β : Type} (h : H) (c : Cmd β), allowed h c → keeps h (rt.cmd c))
    (reply : ∀ h q r, advance h q (rt.projectReply r) = step h (rt.liftCall q) r)
    {p : RouteM.Of S E Cmd C A Mem.None (RouteResult S E Cmd C A)}
    (hp : CommandsAfter allowed advance h p) :
    TransactionsAfter keeps step h (rt.task observe p) := by
  rw [Routes.task_eq]
  generalize rt.draws = ds
  induction p generalizing h ds with
  | done res => cases res with
    | response | stream => trivial
    | streamPull | ws => exact False.elim hp
  | query _ _ ih | watch _ _ ih => exact fun o => ih o (hp o) ds
  | txn c _ ih => exact ⟨command h c hp.1, fun o => ih o (hp.2 o) ds⟩
  | call q _ _ ih =>
    intro r
    have hr := ih (rt.projectReply r) (hp (rt.projectReply r)) ds
    rw [reply] at hr
    exact hr
  | offload op _ ih =>
    cases op with
    | liveToken r v s => exact ih _ (hp (rt.mint r v s)) ds
    | randomBytes n => exact ih _ (hp (Routes.drawNext n ds).1) (Routes.drawNext n ds).2
    | compute f => exact ih (f ()) hp ds
    | mem op => exact nomatch op

end Evidence


@[simp] theorem NoCalls.done_iff {Txn : ∀ {β : Type}, TxnM S E β → Prop} (r : R) :
    NoCalls (Q := Q) (A := A) Txn (.done r) ↔ True := .rfl

@[simp] theorem NoCalls.txn_iff {Txn : ∀ {β : Type}, TxnM S E β → Prop} {β : Type}
    (t : TxnM S E β) (k : Db.Outcome E β → Workflow S E Q A R) :
    NoCalls Txn (.txn t k) ↔ Txn t ∧ ∀ o, NoCalls Txn (k o) := .rfl

@[simp] theorem NoCalls.query_iff {Txn : ∀ {β : Type}, TxnM S E β → Prop} {β : Type}
    (q : Db.QueryM S E β) (k : Db.Outcome E β → Workflow S E Q A R) :
    NoCalls Txn (.query q k) ↔ ∀ o, NoCalls Txn (k o) := .rfl

/-- Every transaction `p` can reach preserves `I`, universally quantifying over every query, watch,
and transaction outcome, every `.call` reply, every minted live token, AND every `n`-byte
`randomBytes` draw `∀ (b : { b : ByteArray // b.size = n })`, AND every answer of the process
memory. -/
def Handler.Preserves {Cmd : Type → Type v} {C A : Type} {L : Type → Type} {α : Type w}
    (cmd : ∀ {β : Type}, Cmd β → TxnM S E β) (I : S → Prop) :
    RouteM.Of S E Cmd C A L α → Prop
  | .done _ => True
  | .query _ k => ∀ o, Handler.Preserves cmd I (k o)
  | .txn c k => (cmd c).Preserves I ∧ ∀ o, Handler.Preserves cmd I (k o)
  | .watch _ k => ∀ o, Handler.Preserves cmd I (k o)
  | .call _ _ k => ∀ reply, Handler.Preserves cmd I (k reply)
  | .offload (.liveToken ..) k => ∀ tok, Handler.Preserves cmd I (k tok)
  | .offload (.randomBytes n) k => ∀ (b : { b : ByteArray // b.size = n }), Handler.Preserves cmd I (k b)
  | .offload (.compute f) k => Handler.Preserves cmd I (k (f ()))
  | .offload (.mem _) k => ∀ b, Handler.Preserves cmd I (k b)

/-- When every command of `cmd` preserves `I`, every `Handler` preserves `I` across all
possible `randomBytes` draws and outside replies. -/
theorem Handler.preserves_of_cmd {Cmd : Type → Type v} {C A : Type} {L : Type → Type} {α : Type w}
    {cmd : ∀ {β : Type}, Cmd β → TxnM S E β}
    (hcmd : ∀ {β : Type} (c : Cmd β), (cmd c).Preserves I) :
    ∀ p : RouteM.Of S E Cmd C A L α, Handler.Preserves cmd I p := by
  intro p
  induction p with
  | done _ => trivial
  | query _ _ ih => exact fun o => ih o
  | watch _ _ ih => exact fun o => ih o
  | txn c _ ih => exact ⟨hcmd c, fun o => ih o⟩
  | call _ _ _ ih => exact fun reply => ih reply
  | offload op _ ih =>
    cases op with
    | liveToken _ _ _ => exact fun tok => ih tok
    | randomBytes _ => exact fun b => ih b
    | compute f => exact ih (f ())
    | mem _ => exact fun b => ih b

private theorem Preserves.map {OQ OA R R' : Type} (f : R → R') :
    ∀ {p : Workflow S E OQ OA R}, Preserves I p → Preserves I (p.map f)
  | .done _, _ => trivial
  | .query _ _, h => fun o => Preserves.map f (h o)
  | .txn _ _, h => ⟨h.1, fun o => Preserves.map f (h.2 o)⟩
  | .watch _ _, h => fun o => Preserves.map f (h o)
  | .call _ _ _, h => fun reply => Preserves.map f (h reply)
  | .offload op _, _ => nomatch op

private theorem Preserves.mapCall {OQ OA OQ' OA' R : Type}
    (toCall : OQ → OQ') (fromReply : Rpc.Reply OA' → Rpc.Reply OA) :
    ∀ {p : Workflow S E OQ OA R}, Preserves I p → Preserves I (p.mapCall toCall fromReply)
  | .done _, _ => trivial
  | .query _ _, h => fun o => Preserves.mapCall toCall fromReply (h o)
  | .txn _ _, h => ⟨h.1, fun o => Preserves.mapCall toCall fromReply (h.2 o)⟩
  | .watch _ _, h => fun o => Preserves.mapCall toCall fromReply (h o)
  | .call _ _ _, h => fun reply => Preserves.mapCall toCall fromReply (h (fromReply reply))
  | .offload op _, _ => nomatch op

/-- A route program satisfying `Handler.Preserves` (quantified over all `randomBytes` draws) folds
to a `Service` task that preserves `I` for every `draws` sequence. -/
theorem Routes.fold_preserves {Cmd : Type → Type v} {OQ OA C A : Type}
    (rt : Routes S E Cmd OQ OA C A)
    (hcmd : ∀ {β : Type} (c : Cmd β), (rt.cmd c).Preserves I) {α : Type w}
    (finish : α → List ByteArray → Workflow S E OQ OA R)
    (hfinish : ∀ a ds, Preserves I (finish a ds)) :
    ∀ (p : RouteM.Of S E Cmd C A Mem.None α) (ds : List ByteArray),
      Preserves I (rt.foldGo finish p ds) := by
  intro p
  have hp : Handler.Preserves rt.cmd I p := Handler.preserves_of_cmd hcmd p
  induction p with
  | done a => intro ds; exact hfinish a ds
  | query _ _ ih => intro ds; exact fun o => ih o (hp o) ds
  | watch _ _ ih => intro ds; exact fun o => ih o (hp o) ds
  | txn _ _ ih => intro ds; exact ⟨hp.1, fun o => ih o (hp.2 o) ds⟩
  | call _ _ _ ih => intro ds; exact fun reply => ih _ (hp (rt.projectReply reply)) ds
  | offload op _ ih =>
    intro ds
    cases op with
    | liveToken route v spans => exact ih _ (hp (rt.mint route v spans)) ds
    | randomBytes n =>
      exact ih (Routes.drawNext n ds).1 (hp (Routes.drawNext n ds).1) (Routes.drawNext n ds).2
    | compute f => exact ih (f ()) hp ds
    | mem op => exact nomatch op

private theorem Routes.runWs_preserves {Cmd : Type → Type v} {OQ OA C A : Type}
    (rt : Routes S E Cmd OQ OA C A) (observe : Response → R)
    (hcmd : ∀ {β : Type} (c : Cmd β), (rt.cmd c).Preserves I)
    (prog : WsProgram S E Cmd C A) :
    ∀ (msgs : List WebSocket.Message) (st : prog.State) (ds : List ByteArray),
      Preserves I (rt.runWs observe prog msgs st ds)
  | [], _, _ => trivial
  | msg :: rest, st, ds =>
    rt.fold_preserves hcmd _
      (fun step ds' => by
        cases step with
        | reply st' _ => exact rt.runWs_preserves observe hcmd prog rest st' ds'
        | close _ _ _ => trivial)
      (prog.onMessage st msg) ds

private theorem Routes.finishResult_preserves {Cmd : Type → Type v} {OQ OA C A : Type}
    (rt : Routes S E Cmd OQ OA C A) (observe : Response → R)
    (hcmd : ∀ {β : Type} (c : Cmd β), (rt.cmd c).Preserves I) :
    ∀ res : RouteResult S E Cmd C A, Preserves I (rt.finishResult observe res)
  | .response _ => trivial
  | .stream .. => trivial
  | .streamPull status headers src =>
    rt.fold_preserves hcmd (fun body _ => .done (observe { status, headers, body }))
      (fun _ _ => trivial) (src.drainRouteM (S := S) (E := E) (Cmd := Cmd) rt.streamChunks_max) []
  | .ws prog => rt.runWs_preserves observe hcmd prog rt.wsMessages prog.init rt.draws

/-- A route's task preserves what every command of the application preserves, across all `randomBytes`
draws, WebSocket `onMessage` frames, and modelled `.call` replies. -/
theorem Routes.task_preserves {Cmd : Type → Type v} {OQ OA C A : Type}
    (rt : Routes S E Cmd OQ OA C A) (observe : Response → R)
    (hcmd : ∀ {β : Type} (c : Cmd β), (rt.cmd c).Preserves I) :
    ∀ e : RouteM.Of S E Cmd C A Mem.None (RouteResult S E Cmd C A), Preserves I (rt.task observe e) := by
  intro e
  exact rt.fold_preserves hcmd _ (fun res _ => rt.finishResult_preserves observe hcmd res) e rt.draws

/-- A route program with `C = Empty` folded to a task calls nothing outside, and each of its
transactions is a command of the application. -/
theorem Routes.fold_noCalls {Cmd : Type → Type v} {OQ OA A : Type}
    (rt : Routes S E Cmd OQ OA Empty A)
    {α : Type w} (finish : α → List ByteArray → Workflow S E OQ OA R)
    (hfinish : ∀ a ds, NoCalls (fun {β} t => ∃ c : Cmd β, t = rt.cmd c) (finish a ds)) :
    ∀ (p : RouteM.Of S E Cmd Empty A Mem.None α) (ds : List ByteArray),
      NoCalls (fun {β} t => ∃ c : Cmd β, t = rt.cmd c) (rt.foldGo finish p ds) := by
  intro p
  induction p with
  | done a => intro ds; exact hfinish a ds
  | query _ _ ih => intro ds; exact fun o => ih o ds
  | watch _ _ ih => intro ds; exact fun o => ih o ds
  | txn c _ ih => intro ds; exact ⟨⟨c, rfl⟩, fun o => ih o ds⟩
  | call request => exact nomatch request
  | offload op _ ih =>
    intro ds
    cases op with
    | liveToken _ _ _ => exact ih _ ds
    | randomBytes _ => exact ih _ _
    | compute _ => exact ih _ ds
    | mem op => exact nomatch op

private theorem Routes.runWs_noCalls {Cmd : Type → Type v} {OQ OA A : Type}
    (rt : Routes S E Cmd OQ OA Empty A) (observe : Response → R)
    (prog : WsProgram S E Cmd Empty A) :
    ∀ (msgs : List WebSocket.Message) (st : prog.State) (ds : List ByteArray),
      NoCalls (fun {β} t => ∃ c : Cmd β, t = rt.cmd c) (rt.runWs observe prog msgs st ds)
  | [], _, _ => trivial
  | msg :: rest, st, ds =>
    rt.fold_noCalls _
      (fun step ds' => by
        cases step with
        | reply st' _ => exact rt.runWs_noCalls observe prog rest st' ds'
        | close _ _ _ => trivial)
      (prog.onMessage st msg) ds

/-- A route's task with `C = Empty` calls nothing outside, and each of its transactions is a command
of the application. -/
theorem Routes.task_noCalls {Cmd : Type → Type v} {OQ OA A : Type}
    (rt : Routes S E Cmd OQ OA Empty A) (observe : Response → R) :
    ∀ e : RouteM.Of S E Cmd Empty A Mem.None (RouteResult S E Cmd Empty A),
      NoCalls (fun {β} t => ∃ c : Cmd β, t = rt.cmd c) (rt.task observe e) := by
  intro e
  refine rt.fold_noCalls _ (fun res _ => ?_) e rt.draws
  cases res with
  | response _ => trivial
  | stream _ _ _ => trivial
  | streamPull status headers src =>
    exact rt.fold_noCalls (fun body _ => .done (observe { status, headers, body }))
      (fun _ _ => trivial) (src.drainRouteM (S := S) (E := E) (Cmd := Cmd) rt.streamChunks_max) []
  | ws prog => exact rt.runWs_noCalls observe prog rt.wsMessages prog.init rt.draws

/-- Routes as served mint a live query's token as the server does. -/
theorem Routes.serving_mint {Cmd : Type → Type v} {OQ OA C A : Type} {L : Type → Type}
    (rt : Routes S E Cmd OQ OA C A L) (opts : Live.Options) (keys : Auth.Keys)
    (now_s : Nat) (request : Request) :
    (rt.serving opts keys now_s request).mint = Live.Shell.mint opts keys now_s request := rfl

private theorem PreservesProgram.map {OQ OA R R' : Type} (f : R → R') :
    ∀ {p : Program S E OQ OA R L}, PreservesProgram I p → PreservesProgram I (p.map f)
  | .done _, _ => trivial
  | .query _ _, h => fun o => PreservesProgram.map f (h o)
  | .txn _ _, h => ⟨h.1, fun o => PreservesProgram.map f (h.2 o)⟩
  | .watch _ _, h => fun o => PreservesProgram.map f (h o)
  | .call _ _ _, h => fun reply => PreservesProgram.map f (h reply)
  | .offload (.bytes _) _, h => fun b => PreservesProgram.map f (h b)
  | .offload (.mem _) _, h => fun b => PreservesProgram.map f (h b)

/-- A route program satisfying `Handler.Preserves` folds to a `Service.Program` that preserves `I`
for every `LocalOp.bytes` draw. -/
theorem Routes.foldProgram_preserves {Cmd : Type → Type v} {OQ OA C A : Type} {L : Type → Type}
    (rt : Routes S E Cmd OQ OA C A L)
    (hcmd : ∀ {β : Type} (c : Cmd β), (rt.cmd c).Preserves I) {α : Type w}
    (finish : α → Program S E OQ OA R L)
    (hfinish : ∀ a, PreservesProgram I (finish a)) :
    ∀ p : RouteM.Of S E Cmd C A L α, PreservesProgram I (rt.foldProgram finish p) := by
  intro p
  have hp : Handler.Preserves rt.cmd I p := Handler.preserves_of_cmd hcmd p
  induction p with
  | done a => exact hfinish a
  | query _ _ ih => exact fun o => ih o (hp o)
  | watch _ _ ih => exact fun o => ih o (hp o)
  | txn _ _ ih => exact ⟨hp.1, fun o => ih o (hp.2 o)⟩
  | call _ _ _ ih => exact fun reply => ih _ (hp (rt.projectReply reply))
  | offload op _ ih =>
    cases op with
    | liveToken route v spans => exact ih _ (hp (rt.mint route v spans))
    | randomBytes n => exact fun b => ih b (hp b)
    | compute f => exact ih (f ()) hp
    | mem op => exact fun b => ih b (hp b)

private theorem Routes.runWsProgram_preserves {Cmd : Type → Type v} {OQ OA C A : Type} {L : Type → Type}
    (rt : Routes S E Cmd OQ OA C A L) (observe : Response → R)
    (hcmd : ∀ {β : Type} (c : Cmd β), (rt.cmd c).Preserves I)
    (prog : WsProgram S E Cmd C A L) :
    ∀ (msgs : List WebSocket.Message) (st : prog.State),
      PreservesProgram I (rt.runWsProgram observe prog msgs st)
  | [], _ => trivial
  | msg :: rest, st =>
    rt.foldProgram_preserves hcmd _
      (fun step => by
        cases step with
        | reply st' _ => exact rt.runWsProgram_preserves observe hcmd prog rest st'
        | close _ _ _ => trivial)
      (prog.onMessage st msg)

private theorem Routes.finishResultProgram_preserves {Cmd : Type → Type v} {OQ OA C A : Type} {L : Type → Type}
    (rt : Routes S E Cmd OQ OA C A L) (observe : Response → R)
    (hcmd : ∀ {β : Type} (c : Cmd β), (rt.cmd c).Preserves I) :
    ∀ res : RouteResult S E Cmd C A L, PreservesProgram I (rt.finishResultProgram observe res)
  | .response _ => trivial
  | .stream .. => trivial
  | .streamPull status headers src =>
    rt.foldProgram_preserves hcmd (fun body => .done (observe { status, headers, body }))
      (fun _ => trivial) (src.drainRouteM (S := S) (E := E) (Cmd := Cmd) rt.streamChunks_max)
  | .ws prog => rt.runWsProgram_preserves observe hcmd prog rt.wsMessages prog.init

/-- A route's `Service.Program` preserves what every command of the application preserves, across
all `randomBytes` draws (streamed or nondeterministically branched), WebSocket frames, and modelled
`.call` replies. -/
theorem Routes.program_preserves {Cmd : Type → Type v} {OQ OA C A : Type} {L : Type → Type}
    (rt : Routes S E Cmd OQ OA C A L) (observe : Response → R)
    (hcmd : ∀ {β : Type} (c : Cmd β), (rt.cmd c).Preserves I) :
    ∀ e : RouteM.Of S E Cmd C A L (RouteResult S E Cmd C A L), PreservesProgram I (rt.program observe e) :=
  fun e => rt.foldProgram_preserves hcmd _ (rt.finishResultProgram_preserves observe hcmd) e

private theorem leaseRecord_preserves (w : App.Worker S E) (hw : w.Preserves I)
    (job : Jobs.Job w.W) (verdict : Jobs.Verdict) (answer : Option w.A) :
    ∀ tries : Nat,
      Preserves I (Lease.record w.queue w.lease w.onEnd job verdict tries answer w.onAnswer)
  | 0 => trivial
  | tries + 1 =>
    ⟨hw (.finish job verdict answer), fun o => by
      dsimp only
      cases Lease.again (W := w.W) o with
      | some _ => trivial
      | none => exact leaseRecord_preserves w hw job verdict answer tries⟩

private theorem workerProgram_preserves (w : App.Worker S E) (hw : w.Preserves I) :
    ∀ start : Lease.Start w.W, Preserves I (w.workflow start)
  | .round limit =>
    ⟨hw (.claim limit), fun o => by cases o <;> trivial⟩
  | .attempt job => fun
    | .answer a => leaseRecord_preserves w hw job (w.lease.classify a) (some a) (w.lease.finish_retries_max + 1)
    | .unknown => leaseRecord_preserves w hw job (.retry "no answer") none (w.lease.finish_retries_max + 1)

/-- **Single-obligation service invariant (`Service.ofApp_invariant`).**
From `writes.Preserves I`, `I initDb`, and `I` surviving `DbState.clearUnlogged`, `I` holds in every
database state `Service.model` reaches running `ofApp writes router initDb requests observe ...`
across all interleaved HTTP request steps (with live `s.now_ms`), background `writes.workers`
claim/attempt/finish rounds, `writes.prunes` passes, arbitrary `randomBytes` draws (streamed or
branched), every answer of each instance's process memory, outside `.call` replies, crashes,
restarts of an instance, database crashes, store failures, and late `COMMIT`s, whatever `memory`
the setup keeps (read off the goal). -/
theorem ofApp_invariant {Cmd : Type → Type} {C : Type}
    (writes : App.Writes S E Cmd) (router : Router S E Cmd C A L)
    (initDb : S) (requests : List Request) (observe : Response → R)
    (scenario : Scenario S := {})
    (outside : Model.Rpc.Server D (AppCall writes C) (AppReply writes A) OE :=
      by exact Model.Rpc.Server.any _ _)
    (answers : D → Nat → List (AppReply writes A) := fun _ _ => [])
    (hinit : I initDb) (hpres : writes.Preserves I)
    (hcrash : ∀ s, I s → I (DbState.clearUnlogged s) := by intro s h; exact h)
    {memory : Mem L M} :
    (model (ofApp writes router initDb requests observe scenario outside answers memory)).toSpec.Invariant
      (fun s => I s.db) := by
  refine invariantProgram _ hinit (fun t x => ?_) hcrash
  cases x with
  | request req =>
    dsimp only [ofApp, Setup.runProgram, ofAppProgramAt]
    exact PreservesProgram.map (AppResult.response (writes := writes))
      (Routes.program_preserves _ observe (fun c => hpres.commands c) _)
  | worker i wid start =>
    dsimp only [ofApp, Setup.runProgram, ofAppProgramAt]
    exact PreservesProgram.ofWorkflow <|
      Preserves.map (AppResult.worker (writes := writes) (R := R) i)
        (Preserves.mapCall _ _
          (workerProgram_preserves writes.workers[i] (hpres.workers _ (List.getElem_mem i.isLt)) start))
  | prune i cutoff_ms =>
    dsimp only [ofApp, Setup.runProgram, ofAppProgramAt]
    exact ⟨hpres.prunes _ (List.getElem_mem i.isLt) cutoff_ms, fun o => by cases o <;> trivial⟩

end Routes

end Lanes.Check.Service
