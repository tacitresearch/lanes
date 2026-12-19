/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.ServiceSound

/-! A proof about `Service.model` task by task: what holds of the world, of each task in flight and of each two, kept by every step. -/

@[expose] public section

namespace Lanes.Check.Service

open Lanes.Db

variable {X S E Q A R D OE : Type} [DbState S] {L : Type → Type} {M : Type}

/-- Each entry of what a task saw answers the step its program was at. -/
def Fed : List (Seen S A M) → Workflow S E Q A R → Prop
  | [], _ => True
  | saw :: seen, t =>
    match t, saw with
    | .query q k, .ran db moment firstId => Fed seen (k (said q db moment firstId))
    | .query _ k, .failed => Fed seen (k (.failed .conflict))
    | .query _ k, .unknown => Fed seen (k (.unknown Outcome.lostCommit))
    | .txn c k, .ran db moment firstId => Fed seen (k (said c db moment firstId))
    | .txn _ k, .failed => Fed seen (k (.failed .conflict))
    | .txn _ k, .unknown => Fed seen (k (.unknown Outcome.lostCommit))
    | .watch q k, .watched db moment version spans =>
      Fed seen (k (watchSaid q db moment version spans))
    | .watch _ k, .failed => Fed seen (k (.failed .conflict))
    | .watch _ k, .unknown => Fed seen (k (.unknown Outcome.lostCommit))
    | .call _ _ k, .replied reply => Fed seen (k reply)
    | .done _, _ | .query .., .replied _ | .txn .., .replied _ | .call .., .ran ..
    | .call .., .failed | .call .., .unknown | .query .., .watched .. | .txn .., .watched ..
    | .watch .., .replied _ | .watch .., .ran .. | .call .., .watched ..
    | .query .., .drew _ | .txn .., .drew _ | .watch .., .drew _ | .call .., .drew _
    | .query .., .stepped _ | .txn .., .stepped _ | .watch .., .stepped _ | .call .., .stepped _ => False

theorem rest_append : ∀ (seen more : List (Seen S A M)) {t : Workflow S E Q A R}, Fed seen t →
    rest (seen ++ more) t = rest more (rest seen t)
  | [], _, _, _ => rfl
  | saw :: seen, more, t, h => by
    cases t with
    | offload op => exact nomatch op
    | _ =>
      cases saw <;> simp only [Fed] at h <;>
        simp only [List.cons_append, rest] <;> exact rest_append seen more h

theorem Fed.append : ∀ (seen more : List (Seen S A M)) {t : Workflow S E Q A R}, Fed seen t →
    Fed more (rest seen t) → Fed (seen ++ more) t
  | [], _, _, _, h => h
  | saw :: seen, more, t, h, hmore => by
    cases t with
    | offload op => exact nomatch op
    | _ =>
      cases saw <;> simp only [Fed] at h <;>
        simp only [List.cons_append, Fed, rest] at hmore ⊢ <;> exact Fed.append seen more h hmore

/-- A task in flight as a proof reads it. -/
structure Seat (X S E Q A R : Type) [DbState S] where
  start : X
  /-- The outside call it waits on. -/
  call : Option Nat
  left : Workflow S E Q A R

/-- Remaining `Workflow` of a task in a `taskAt = none` setup (`app.left r = Program.ofWorkflow (app.leftWorkflow r)`). -/
def Setup.leftWorkflow (app : Setup X S E Q A R D OE L M) (r : Running X S A M) : Workflow S E Q A R :=
  rest r.seen (app.task r.start)

def Setup.seat (app : Setup X S E Q A R D OE L M) (r : Running X S A M) : Seat X S E Q A R :=
  ⟨r.start, r.call, app.leftWorkflow r⟩

/-- A proof by tasks. `World` is of the database, the outside and the next call's number; `Task`
of a task in flight, given those; `Apart` of each two tasks in flight; `Txn` of a transaction
that may commit, now or late, given the database and the outside. The fields after them are what
each step of the model must keep; a step of the outside keeps `Txn` of every transaction. -/
structure Tasks (app : Setup X S E Q A R D OE L M) where
  World : S → D → Nat → Prop
  Task : S → D → Nat → Seat X S E Q A R → Prop
  Apart : Seat X S E Q A R → Seat X S E Q A R → Prop := fun _ _ => True
  Txn : S → D → ∀ {β : Type}, TxnM S E β → Prop
  /-- The runs the proof is of: those whose databases all fit. -/
  fits : S → Bool := fun _ => true
  taskAt_none : app.taskAt = none := by rfl
  symm : ∀ {a b}, Apart a b → Apart b a
  init : World app.db app.outside.init 0
  begin : ∀ {db d n x}, World db d n →
    (x ∈ app.todo ∨ ∃ t inFlight, x ∈ app.recur db t inFlight) →
    Task db d n ⟨x, none, app.task x⟩ ∧
      ∀ z, Task db d n z → Apart ⟨x, none, app.task x⟩ z
  done : ∀ {db d n x c result}, World db d n → Task db d n ⟨x, c, .done result⟩ →
    (∀ y ∈ app.follow x result, Task db d n ⟨y, none, app.task y⟩ ∧
      ∀ z, Task db d n z → Apart ⟨x, c, .done result⟩ z → Apart ⟨y, none, app.task y⟩ z) ∧
    (app.follow x result).Pairwise fun y y' =>
      Apart ⟨y, none, app.task y⟩ ⟨y', none, app.task y'⟩
  query : ∀ {db d n x c β} {q : QueryM S E β} {k}, World db d n → Task db d n ⟨x, c, .query q k⟩ →
    ∀ o, Task db d n ⟨x, c, k o⟩ ∧ ∀ z, Apart ⟨x, c, .query q k⟩ z → Apart ⟨x, c, k o⟩ z
  watch : ∀ {db d n x c β} {q : QueryM S E β} {k}, World db d n → Task db d n ⟨x, c, .watch q k⟩ →
    ∀ o, Task db d n ⟨x, c, k o⟩ ∧ ∀ z, Apart ⟨x, c, .watch q k⟩ z → Apart ⟨x, c, k o⟩ z
  txn : ∀ {db d n x c β} {t : TxnM S E β} {k}, World db d n → Task db d n ⟨x, c, .txn t k⟩ →
    Txn db d t ∧
    (∀ o, (∀ a, o ≠ .ok a) → Task db d n ⟨x, c, k o⟩ ∧
      ∀ z, Apart ⟨x, c, .txn t k⟩ z → Apart ⟨x, c, k o⟩ z) ∧
    ∀ moment firstId a db' used, t.run moment (ids firstId) 0 db = .ok (a, db', used) →
      fits db' = true → Task db' d n ⟨x, c, k (.ok a)⟩ ∧
        ∀ z, Task db d n z → Apart ⟨x, c, .txn t k⟩ z → Apart ⟨x, c, k (.ok a)⟩ z
  commit : ∀ {db d n β} {t : TxnM S E β} {moment firstId a db' used}, Txn db d t → World db d n →
    t.run moment (ids firstId) 0 db = .ok (a, db', used) → fits db' = true →
    World db' d n ∧ (∀ z, Task db d n z → Task db' d n z) ∧
    ∀ {γ : Type} (t' : TxnM S E γ), Txn db d t' → Txn db' d t'
  send : ∀ {db d n x q deadline_ms k}, World db d n → Task db d n ⟨x, none, .call q deadline_ms k⟩ →
    World db (app.outside.receive d ⟨n, deadline_ms, q⟩) (n + 1) ∧
    Task db (app.outside.receive d ⟨n, deadline_ms, q⟩) (n + 1) ⟨x, some n, .call q deadline_ms k⟩ ∧
    (∀ z, Task db d n z → Task db (app.outside.receive d ⟨n, deadline_ms, q⟩) (n + 1) z) ∧
    (∀ z, Apart ⟨x, none, .call q deadline_ms k⟩ z → Apart ⟨x, some n, .call q deadline_ms k⟩ z) ∧
    ∀ {γ : Type} (t : TxnM S E γ), Txn db d t →
      Txn db (app.outside.receive d ⟨n, deadline_ms, q⟩) t
  answer : ∀ {db d n x id q deadline_ms k a d'}, World db d n →
    Task db d n ⟨x, some id, .call q deadline_ms k⟩ → app.outside.answer d id a = some d' →
    World db d' n ∧ Task db d' n ⟨x, none, k (.answer a)⟩ ∧ (∀ z, Task db d n z → Task db d' n z) ∧
    (∀ z, Apart ⟨x, some id, .call q deadline_ms k⟩ z → Apart ⟨x, none, k (.answer a)⟩ z) ∧
    ∀ {γ : Type} (t : TxnM S E γ), Txn db d t → Txn db d' t
  unanswered : ∀ {db d n x id q deadline_ms k}, World db d n →
    Task db d n ⟨x, some id, .call q deadline_ms k⟩ →
    Task db d n ⟨x, none, k .unknown⟩ ∧
    ∀ z, Apart ⟨x, some id, .call q deadline_ms k⟩ z → Apart ⟨x, none, k .unknown⟩ z
  event : ∀ {db d n e xs d'}, World db d n → (e, xs) ∈ app.events d →
    app.outside.event d e = some d' →
    World db d' n ∧ (∀ z, Task db d n z → Task db d' n z) ∧
    (∀ x ∈ xs, Task db d' n ⟨x, none, app.task x⟩ ∧
      ∀ z, Task db d n z → Apart ⟨x, none, app.task x⟩ z) ∧
    (xs.Pairwise fun y y' => Apart ⟨y, none, app.task y⟩ ⟨y', none, app.task y'⟩) ∧
    ∀ {γ : Type} (t : TxnM S E γ), Txn db d t → Txn db d' t
  dbCrash : ∀ {db d n}, World db d n → World (DbState.clearUnlogged db) d n

namespace Tasks

variable {app : Setup X S E Q A R D OE L M} (p : Tasks app) [BEq X]

/-- What the proof gives of a state of the model. -/
structure Holds (s : State X S A R D M) : Prop where
  world : p.World s.db s.outside s.nextCall
  task : ∀ r ∈ s.tasks, p.Task s.db s.outside s.nextCall (app.seat r)
  apart : s.tasks.Pairwise fun r r' => p.Apart (app.seat r) (app.seat r')
  fed : ∀ r ∈ s.tasks, Fed r.seen (app.task r.start)
  lost : ∀ r ∈ s.lost, ∀ {β : Type} (t : TxnM S E β) k, app.leftWorkflow r = .txn t k →
    p.Txn s.db s.outside t
  todo : ∀ x ∈ s.todo, x ∈ app.todo

theorem pairwise_getElem? {α : Type} {rel : α → α → Prop} (hsymm : ∀ {a b}, rel a b → rel b a)
    {l : List α} (h : l.Pairwise rel) {i j : Nat} {a b : α} (hi : l[i]? = some a)
    (hj : l[j]? = some b) (hne : i ≠ j) : rel a b := by
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
  rw [List.pairwise_iff_getElem] at h
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact h i j hi' hj' hlt
  · exact hsymm (h j i hj' hi' hgt)

theorem pairwise_set {α : Type} {rel : α → α → Prop} (hsymm : ∀ {a b}, rel a b → rel b a)
    {l : List α} {i : Nat} {b : α} (h : l.Pairwise rel)
    (hb : ∀ j z, j ≠ i → l[j]? = some z → rel b z) : (l.set i b).Pairwise rel := by
  rw [List.pairwise_iff_getElem] at h ⊢
  intro j k hj hk hjk
  rw [List.length_set] at hj hk
  simp only [List.getElem_set]
  split
  · next hij =>
    have hik : ¬ i = k := by omega
    simp only [hik, ↓reduceIte]
    exact hb k _ (by omega) (List.getElem?_eq_getElem hk)
  · split
    · exact hsymm (hb j _ (by omega) (List.getElem?_eq_getElem hj))
    · exact h j k hj hk hjk

variable {s s' : State X S A R D M}

omit [BEq X] in
/-- Task `i` goes on as `r'`, and the world as that of `s'`. -/
theorem Holds.replace (h : p.Holds s) {i : Nat} {r r' : Running X S A M} (hi : s.tasks[i]? = some r)
    (htasks : s'.tasks = s.tasks.set i r')
    (hworld : p.World s'.db s'.outside s'.nextCall)
    (hstable : ∀ z, p.Task s.db s.outside s.nextCall z → p.Task s'.db s'.outside s'.nextCall z)
    (htask : p.Task s'.db s'.outside s'.nextCall (app.seat r'))
    (hapart : ∀ z, p.Task s.db s.outside s.nextCall z → p.Apart (app.seat r) z →
      p.Apart (app.seat r') z)
    (hfed : Fed r'.seen (app.task r'.start))
    (hlost : ∀ r ∈ s'.lost, ∀ {β : Type} (t : TxnM S E β) k, app.leftWorkflow r = .txn t k →
      p.Txn s'.db s'.outside t)
    (htodo : s'.todo = s.todo) : p.Holds s' where
  world := hworld
  task r₀ hr₀ := by
    rw [htasks] at hr₀
    rcases List.mem_or_eq_of_mem_set hr₀ with hmem | rfl
    · exact hstable _ (h.task _ hmem)
    · exact htask
  apart := by
    rw [htasks]
    refine pairwise_set p.symm h.apart fun j z hne hj => ?_
    exact hapart _ (h.task _ (List.mem_of_getElem? hj))
      (pairwise_getElem? p.symm h.apart hi hj (Ne.symm hne))
  fed r₀ hr₀ := by
    rw [htasks] at hr₀
    rcases List.mem_or_eq_of_mem_set hr₀ with hmem | rfl
    · exact h.fed _ hmem
    · exact hfed
  lost := hlost
  todo := htodo ▸ h.todo

omit [BEq X] in
/-- A task that has seen nothing and waits on no call is at the start of its program. -/
theorem seat_fresh {r : Running X S A M} (hseen : r.seen = []) (hcall : r.call = none) :
    app.seat r = ⟨r.start, none, app.task r.start⟩ := by
  unfold Setup.seat Setup.leftWorkflow
  rw [hseen, hcall]
  rfl

omit [DbState S] in
/-- Tasks just started (`launch`) have seen nothing and wait on no call. -/
theorem launch_fresh {held : List (X × Nat)} {t k : Nat} {xs : List X} :
    ∀ r ∈ launch (S := S) (A := A) (M := M) held t k xs, r.seen = [] ∧ r.call = none :=
  fun _ hr => ⟨(mem_launch hr).2.1, (mem_launch hr).2.2.1⟩

omit [BEq X] in
theorem pairwise_fresh {new : List (Running X S A M)} {xs : List X}
    (hnew : ∀ r ∈ new, r.seen = [] ∧ r.call = none) (hstart : new.map (·.start) = xs)
    (hpair : xs.Pairwise fun y y' => p.Apart ⟨y, none, app.task y⟩ ⟨y', none, app.task y'⟩) :
    new.Pairwise fun r r' => p.Apart (app.seat r) (app.seat r') := by
  subst hstart
  rw [List.pairwise_map] at hpair
  refine hpair.imp_of_mem fun ha hb hab => ?_
  rw [seat_fresh (hnew _ ha).1 (hnew _ ha).2, seat_fresh (hnew _ hb).1 (hnew _ hb).2]
  exact hab

omit [BEq X] in
/-- Task `i` ends, and tasks `new`, of starts `xs`, start. -/
theorem Holds.swap (h : p.Holds s) {i : Nat} {r : Running X S A M} (hi : s.tasks[i]? = some r)
    {xs : List X} {new : List (Running X S A M)}
    (htasks : s'.tasks = s.tasks.eraseIdx i ++ new)
    (hnew : ∀ r ∈ new, r.seen = [] ∧ r.call = none) (hstart : new.map (·.start) = xs)
    (hdb : s'.db = s.db) (hout : s'.outside = s.outside) (hcall : s'.nextCall = s.nextCall)
    (hxs : ∀ x ∈ xs, p.Task s.db s.outside s.nextCall ⟨x, none, app.task x⟩ ∧
      ∀ z, p.Task s.db s.outside s.nextCall z → p.Apart (app.seat r) z →
        p.Apart ⟨x, none, app.task x⟩ z)
    (hpair : xs.Pairwise fun y y' =>
      p.Apart ⟨y, none, app.task y⟩ ⟨y', none, app.task y'⟩)
    (hlost : s'.lost = s.lost) (htodo : s'.todo = s.todo) : p.Holds s' where
  world := by rw [hdb, hout, hcall]; exact h.world
  task r₀ hr₀ := by
    rw [hdb, hout, hcall]
    rw [htasks, List.mem_append] at hr₀
    rcases hr₀ with hmem | hmem
    · exact h.task _ ((List.eraseIdx_sublist ..).subset hmem)
    · rw [seat_fresh (hnew _ hmem).1 (hnew _ hmem).2]
      exact (hxs _ (hstart ▸ List.mem_map_of_mem hmem)).1
  apart := by
    rw [htasks, List.pairwise_append]
    refine ⟨h.apart.sublist (List.eraseIdx_sublist ..), pairwise_fresh p hnew hstart hpair, ?_⟩
    intro a ha b hb
    obtain ⟨j, hne, hj⟩ := List.mem_eraseIdx_iff_getElem?.mp ha
    rw [seat_fresh (hnew _ hb).1 (hnew _ hb).2]
    exact p.symm ((hxs _ (hstart ▸ List.mem_map_of_mem hb)).2 _ (h.task _ (List.mem_of_getElem? hj))
      (pairwise_getElem? p.symm h.apart hi hj (Ne.symm hne)))
  fed r₀ hr₀ := by
    rw [htasks, List.mem_append] at hr₀
    rcases hr₀ with hmem | hmem
    · exact h.fed _ ((List.eraseIdx_sublist ..).subset hmem)
    · rw [(hnew _ hmem).1]; trivial
  lost := by rw [hlost, hdb, hout]; exact h.lost
  todo := htodo ▸ h.todo

omit [BEq X] in
/-- Tasks `new`, of starts `xs`, start beside those in flight. -/
theorem Holds.add (h : p.Holds s) {xs : List X} {new : List (Running X S A M)}
    (htasks : s'.tasks = s.tasks ++ new)
    (hnew : ∀ r ∈ new, r.seen = [] ∧ r.call = none) (hstart : new.map (·.start) = xs)
    (hworld : p.World s'.db s'.outside s'.nextCall)
    (hstable : ∀ z, p.Task s.db s.outside s.nextCall z → p.Task s'.db s'.outside s'.nextCall z)
    (hxs : ∀ x ∈ xs, p.Task s'.db s'.outside s'.nextCall ⟨x, none, app.task x⟩ ∧
      ∀ z, p.Task s.db s.outside s.nextCall z → p.Apart ⟨x, none, app.task x⟩ z)
    (hpair : xs.Pairwise fun y y' =>
      p.Apart ⟨y, none, app.task y⟩ ⟨y', none, app.task y'⟩)
    (hlost : s'.lost = s.lost)
    (hlate : ∀ {γ : Type} (t : TxnM S E γ), p.Txn s.db s.outside t → p.Txn s'.db s'.outside t)
    (htodo : ∀ x ∈ s'.todo, x ∈ s.todo) : p.Holds s' where
  world := hworld
  task r₀ hr₀ := by
    rw [htasks, List.mem_append] at hr₀
    rcases hr₀ with hmem | hmem
    · exact hstable _ (h.task _ hmem)
    · rw [seat_fresh (hnew _ hmem).1 (hnew _ hmem).2]
      exact (hxs _ (hstart ▸ List.mem_map_of_mem hmem)).1
  apart := by
    rw [htasks, List.pairwise_append]
    refine ⟨h.apart, pairwise_fresh p hnew hstart hpair, ?_⟩
    intro a ha b hb
    rw [seat_fresh (hnew _ hb).1 (hnew _ hb).2]
    exact p.symm ((hxs _ (hstart ▸ List.mem_map_of_mem hb)).2 _ (h.task _ ha))
  fed r₀ hr₀ := by
    rw [htasks, List.mem_append] at hr₀
    rcases hr₀ with hmem | hmem
    · exact h.fed _ hmem
    · rw [(hnew _ hmem).1]; trivial
  lost r hr _ t k hleft := hlate t (h.lost r (hlost ▸ hr) t k hleft)
  todo x hx := h.todo x (htodo x hx)

omit [BEq X] in
theorem left_saw {r : Running X S A M} {saw : Seen S A M}
    (hfed : Fed r.seen (app.task r.start)) :
    app.leftWorkflow { r with seen := r.seen ++ [saw] } = rest [saw] (app.leftWorkflow r) :=
  rest_append r.seen [saw] hfed

theorem Holds.stepTask (h : p.Holds s) {i : Nat} {r : Running X S A M} {l : Label X A OE}
    (hi : s.tasks[i]? = some r) (hstep : (l, s') ∈ app.stepTask s i r) (hfits : p.fits s'.db = true) :
    p.Holds s' := by
  have hr : r ∈ s.tasks := List.mem_of_getElem? hi
  have hT := h.task r hr
  have hfed := h.fed r hr
  unfold Setup.seat at hT
  unfold Setup.stepTask at hstep
  have hlp : app.left r = Program.ofWorkflow (app.leftWorkflow r) := by
    simp [Setup.left, Setup.runProgram, p.taskAt_none, restProgram_ofWorkflow, Setup.leftWorkflow]
  rw [hlp] at hstep
  cases heq : app.leftWorkflow r with
  | offload op => exact nomatch op
  | done result =>
    simp only [heq, Program.ofWorkflow] at hstep
    rw [heq] at hT
    simp only [List.mem_singleton, Prod.mk.injEq] at hstep
    obtain ⟨-, rfl⟩ := hstep
    obtain ⟨hys, hpair⟩ := p.done h.world hT
    refine h.swap p hi rfl launch_fresh (launch_map_start ..) rfl rfl rfl (fun y hy => ⟨(hys y hy).1, fun z hz hz' => ?_⟩) hpair rfl rfl
    exact (hys y hy).2 z hz (by simpa [Setup.seat, heq] using hz')
  | @query β q k =>
    simp only [heq, Program.ofWorkflow] at hstep
    rw [heq] at hT
    have hsaw : ∀ (saw : Seen S A M) (o : Outcome E β), rest [saw] (app.leftWorkflow r) = k o →
        Fed [saw] (app.leftWorkflow r) → ∀ {s₁ : State X S A R D M}, s₁.db = s.db → s₁.outside = s.outside →
        s₁.nextCall = s.nextCall → s₁.tasks = s.tasks.set i { r with seen := r.seen ++ [saw] } →
        s₁.lost = s.lost → s₁.todo = s.todo → p.Holds s₁ := by
      intro saw o hrest hfed' s₁ hdb hout hcall htasks hlost htodo
      have hleft : app.leftWorkflow { r with seen := r.seen ++ [saw] } = k o := (left_saw hfed).trans hrest
      obtain ⟨hT', hA⟩ := p.query h.world hT o
      refine h.replace p hi htasks (by rw [hdb, hout, hcall]; exact h.world)
        (fun z hz => by rw [hdb, hout, hcall]; exact hz) ?_ (fun z _ hz => ?_)
        (Fed.append _ _ hfed hfed') (by rw [hlost, hdb, hout]; exact h.lost) htodo
      · rw [hdb, hout, hcall]; simpa [Setup.seat, Setup.put, hleft] using hT'
      · simpa [Setup.seat, Setup.put, hleft] using hA z (by simpa [Setup.seat, heq] using hz)
    simp only [List.mem_cons, Prod.mk.injEq] at hstep
    rcases hstep with ⟨-, rfl⟩ | hstep
    · exact hsaw _ _ (by rw [heq]; rfl) (by rw [heq]; trivial) rfl rfl rfl rfl rfl rfl
    · simp only [Setup.storeFaults, List.mem_append] at hstep
      rcases hstep with hstep | hstep <;> split at hstep <;>
        simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at hstep
      · obtain ⟨-, rfl⟩ := hstep
        exact hsaw .failed _ (by rw [heq]; rfl) (by rw [heq]; trivial) rfl rfl rfl rfl rfl rfl
      · obtain ⟨-, rfl⟩ := hstep
        exact hsaw .unknown _ (by rw [heq]; rfl) (by rw [heq]; trivial) rfl rfl rfl rfl rfl rfl
  | @txn β c k =>
    simp only [heq, Program.ofWorkflow] at hstep
    rw [heq] at hT
    obtain ⟨htxn, hother, hok⟩ := p.txn h.world hT
    have hsaw : ∀ (saw : Seen S A M) (o : Outcome E β), (∀ a, o ≠ .ok a) →
        rest [saw] (app.leftWorkflow r) = k o → Fed [saw] (app.leftWorkflow r) → ∀ {s₁ : State X S A R D M},
        s₁.db = s.db → s₁.outside = s.outside → s₁.nextCall = s.nextCall →
        s₁.tasks = s.tasks.set i { r with seen := r.seen ++ [saw] } →
        (s₁.lost = s.lost ∨ ∃ n, s₁.lost = s.lost ++ [{ r with id := n }]) → s₁.todo = s.todo →
        p.Holds s₁ := by
      intro saw o hne hrest hfed' s₁ hdb hout hcall htasks hlost htodo
      have hleft : app.leftWorkflow { r with seen := r.seen ++ [saw] } = k o := (left_saw hfed).trans hrest
      obtain ⟨hT', hA⟩ := hother o hne
      refine h.replace p hi htasks (by rw [hdb, hout, hcall]; exact h.world)
        (fun z hz => by rw [hdb, hout, hcall]; exact hz) ?_ (fun z _ hz => ?_)
        (Fed.append _ _ hfed hfed') ?_ htodo
      · rw [hdb, hout, hcall]; simpa [Setup.seat, Setup.put, hleft] using hT'
      · simpa [Setup.seat, Setup.put, hleft] using hA z (by simpa [Setup.seat, heq] using hz)
      · intro r₀ hr₀ β' t k' hleft₀
        rw [hdb, hout]
        rcases hlost with hlost | ⟨n, hlost⟩ <;> rw [hlost] at hr₀
        · exact h.lost r₀ hr₀ t k' hleft₀
        · rcases List.mem_append.mp hr₀ with hr₀ | hr₀
          · exact h.lost r₀ hr₀ t k' hleft₀
          · obtain rfl := List.mem_singleton.mp hr₀
            change app.leftWorkflow r = _ at hleft₀
            rw [heq] at hleft₀
            cases hleft₀
            exact htxn
    simp only [List.mem_cons, Prod.mk.injEq] at hstep
    rcases hstep with ⟨-, rfl⟩ | hstep
    · cases hrun : c.run (app.moment s) (ids s.nextId) 0 s.db with
      | error e =>
        have hcommit : app.commit c s = s := by simp [Setup.commit, hrun]
        rw [hcommit]
        exact hsaw _ (.aborted e) (fun _ h => by cases h) (by rw [heq]; simp [rest, said, hrun])
          (by rw [heq]; trivial) rfl rfl rfl rfl (.inl rfl) rfl
      | ok res =>
        obtain ⟨a, db', used⟩ := res
        have hcommit : app.commit c s =
            { s with db := db', nextId := s.nextId + Int64.ofNat used
                     commits := app.counted c s } := by
          simp [Setup.commit, hrun]
        rw [hcommit] at hfits ⊢
        have hleft : app.leftWorkflow { r with seen := r.seen ++ [.ran s.db (app.moment s) s.nextId] } = k (.ok a) :=
          (left_saw hfed).trans (by rw [heq]; simp [rest, said, hrun])
        obtain ⟨hworld, hstable, hlate⟩ := p.commit htxn h.world hrun hfits
        obtain ⟨hT', hA⟩ := hok _ _ a db' used hrun hfits
        refine h.replace p hi rfl hworld hstable ?_ (fun z hz hz' => ?_)
          (Fed.append _ _ hfed (by show Fed _ (app.leftWorkflow r); rw [heq]; trivial))
          (fun r₀ hr₀ _ t k' hl => hlate t (h.lost r₀ hr₀ t k' hl)) rfl
        · simpa [Setup.seat, Setup.put, hleft] using hT'
        · simpa [Setup.seat, Setup.put, hleft] using hA z hz (by simpa [Setup.seat, heq] using hz')
    · simp only [Setup.storeFaults, List.mem_append] at hstep
      rcases hstep with hstep | hstep <;> split at hstep <;>
        simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at hstep
      · obtain ⟨-, rfl⟩ := hstep
        exact hsaw .failed (.failed .conflict) (fun _ h => by cases h) (by rw [heq]; rfl)
          (by rw [heq]; trivial) rfl rfl rfl rfl (.inl rfl) rfl
      · obtain ⟨-, rfl⟩ := hstep
        exact hsaw .unknown (.unknown Outcome.lostCommit) (fun _ h => by cases h) (by rw [heq]; rfl)
          (by rw [heq]; trivial) rfl rfl rfl rfl (.inr ⟨_, rfl⟩) rfl
  | @watch β q k =>
    simp only [heq, Program.ofWorkflow] at hstep
    rw [heq] at hT
    have hsaw : ∀ (saw : Seen S A M) (o : Outcome E (β × Version × List Span)),
        rest [saw] (app.leftWorkflow r) = k o →
        Fed [saw] (app.leftWorkflow r) → ∀ {s₁ : State X S A R D M}, s₁.db = s.db → s₁.outside = s.outside →
        s₁.nextCall = s.nextCall → s₁.tasks = s.tasks.set i { r with seen := r.seen ++ [saw] } →
        s₁.lost = s.lost → s₁.todo = s.todo → p.Holds s₁ := by
      intro saw o hrest hfed' s₁ hdb hout hcall htasks hlost htodo
      have hleft : app.leftWorkflow { r with seen := r.seen ++ [saw] } = k o := (left_saw hfed).trans hrest
      obtain ⟨hT', hA⟩ := p.watch h.world hT o
      refine h.replace p hi htasks (by rw [hdb, hout, hcall]; exact h.world)
        (fun z hz => by rw [hdb, hout, hcall]; exact hz) ?_ (fun z _ hz => ?_)
        (Fed.append _ _ hfed hfed') (by rw [hlost, hdb, hout]; exact h.lost) htodo
      · rw [hdb, hout, hcall]; simpa [Setup.seat, Setup.put, hleft] using hT'
      · simpa [Setup.seat, Setup.put, hleft] using hA z (by simpa [Setup.seat, heq] using hz)
    simp only [List.mem_cons, Prod.mk.injEq] at hstep
    rcases hstep with ⟨-, rfl⟩ | hstep
    · exact hsaw _ _ (by rw [heq]; rfl) (by rw [heq]; trivial) rfl rfl rfl rfl rfl rfl
    · simp only [Setup.storeFaults, List.mem_append] at hstep
      rcases hstep with hstep | hstep <;> split at hstep <;>
        simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at hstep
      · obtain ⟨-, rfl⟩ := hstep
        exact hsaw .failed _ (by rw [heq]; rfl) (by rw [heq]; trivial) rfl rfl rfl rfl rfl rfl
      · obtain ⟨-, rfl⟩ := hstep
        exact hsaw .unknown _ (by rw [heq]; rfl) (by rw [heq]; trivial) rfl rfl rfl rfl rfl rfl
  | call request deadline_ms k =>
    simp only [heq, Program.ofWorkflow] at hstep
    rw [heq] at hT
    split at hstep
    · next hcall =>
      rw [hcall] at hT
      simp only [List.mem_singleton, Prod.mk.injEq] at hstep
      obtain ⟨-, rfl⟩ := hstep
      obtain ⟨hworld, hT', hstable, hA, hlate⟩ := p.send h.world hT
      have heq' : rest r.seen (app.task r.start) = .call request deadline_ms k := heq
      refine h.replace p hi rfl hworld hstable ?_ (fun z _ hz => ?_) hfed
        (fun r₀ hr₀ _ t k' hl => hlate t (h.lost r₀ hr₀ t k' hl)) rfl
      · simpa [Setup.seat, Setup.leftWorkflow, heq'] using hT'
      · have := hA z (by simpa [Setup.seat, heq, hcall] using hz)
        simpa [Setup.seat, Setup.leftWorkflow, heq'] using this
    · next id hcall =>
      rw [hcall] at hT
      simp only [List.mem_append, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at hstep
      rcases hstep with ⟨a, -, d', hanswer, -, rfl⟩ | hstep
      · have hleft : app.leftWorkflow { r with seen := r.seen ++ [.replied (.answer a)], call := none } =
            k (.answer a) := (left_saw (r := { r with call := none }) hfed).trans (by
              show rest _ (app.leftWorkflow r) = _; rw [heq]; rfl)
        obtain ⟨hworld, hT', hstable, hA, hlate⟩ := p.answer h.world hT hanswer
        refine h.replace p hi rfl hworld hstable ?_ (fun z _ hz => ?_)
          (Fed.append _ _ hfed (by show Fed _ (app.leftWorkflow r); rw [heq]; trivial))
          (fun r₀ hr₀ _ t k' hl => hlate t (h.lost r₀ hr₀ t k' hl)) rfl
        · simpa [Setup.seat, Setup.put, hleft] using hT'
        · simpa [Setup.seat, Setup.put, hleft] using hA z (by simpa [Setup.seat, heq, hcall] using hz)
      · split at hstep <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at hstep
        obtain ⟨-, rfl⟩ := hstep
        have hleft : app.leftWorkflow { r with seen := r.seen ++ [.replied .unknown], call := none } =
            k .unknown := (left_saw (r := { r with call := none }) hfed).trans (by
              show rest _ (app.leftWorkflow r) = _; rw [heq]; rfl)
        obtain ⟨hT', hA⟩ := p.unanswered h.world hT
        refine h.replace p hi rfl h.world (fun _ hz => hz) ?_ (fun z _ hz => ?_)
          (Fed.append _ _ hfed (by show Fed _ (app.leftWorkflow r); rw [heq]; trivial)) h.lost rfl
        · simpa [Setup.seat, Setup.put, hleft] using hT'
        · simpa [Setup.seat, Setup.put, hleft] using hA z (by simpa [Setup.seat, heq, hcall] using hz)

variable [LawfulBEq X]

theorem Holds.next (h : p.Holds s) {l : Label X A OE} (hstep : (l, s') ∈ app.next s)
    (hfits : p.fits s'.db = true) : p.Holds s' := by
  simp only [Setup.next, List.mem_append] at hstep
  rcases hstep with ((((((hstep | hstep) | hstep) | hstep) | hstep) | hstep) | hstep) | hstep
  · obtain ⟨x, k, -, ⟨-, hx, rfl⟩ | ⟨-, -, hx, rfl⟩⟩ := (mem_startSteps app).mp hstep
    · have hx' : x ∈ app.todo := h.todo x (List.mem_eraseDups.mp hx)
      refine h.add p (xs := [x]) rfl launch_fresh (launch_map_start ..) h.world (fun _ hz => hz) (fun y hy => ?_)
        (List.pairwise_singleton ..) rfl (fun _ ht => ht) fun y hy => (List.erase_subset ..) hy
      obtain rfl := List.mem_singleton.mp hy
      exact p.begin h.world (.inl hx')
    · refine h.add p (xs := [x]) rfl launch_fresh (launch_map_start ..) h.world (fun _ hz => hz) (fun y hy => ?_)
        (List.pairwise_singleton ..) rfl (fun _ ht => ht) fun _ hy => hy
      obtain rfl := List.mem_singleton.mp hy
      exact p.begin h.world (.inr ⟨_, _, hx⟩)
  · simp only [Setup.taskSteps, List.mem_flatMap] at hstep
    obtain ⟨⟨r, i⟩, hmem, hstep⟩ := hstep
    exact h.stepTask p (List.mem_zipIdx_iff_getElem?.mp hmem) hstep hfits
  · unfold Setup.crashSteps at hstep
    split at hstep <;> simp only [List.mem_map, Prod.mk.injEq, List.not_mem_nil] at hstep
    obtain ⟨⟨r, i⟩, hmem, -, rfl⟩ := hstep
    exact h.swap p (xs := []) (new := []) (List.mem_zipIdx_iff_getElem?.mp hmem) (by simp)
      (fun _ h => nomatch h) rfl rfl rfl rfl
      (fun _ hx => by cases hx) .nil rfl rfl
  · simp only [Setup.lateSteps, List.mem_map] at hstep
    obtain ⟨⟨r, i⟩, hmem, hstep⟩ := hstep
    have hr : r ∈ s.lost := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hmem)
    have hless : ∀ r₀ ∈ s.lost.eraseIdx i, r₀ ∈ s.lost := fun _ hr₀ =>
      (List.eraseIdx_sublist ..).subset hr₀
    have hsame : p.Holds { s with lost := s.lost.eraseIdx i } :=
      { h with lost := fun r₀ hr₀ => h.lost r₀ (hless r₀ hr₀) }
    have hlp : app.left r = Program.ofWorkflow (app.leftWorkflow r) := by
      simp [Setup.left, Setup.runProgram, p.taskAt_none, restProgram_ofWorkflow, Setup.leftWorkflow]
    rw [hlp] at hstep
    cases heq : app.leftWorkflow r with
    | offload op => exact nomatch op
    | @txn β c k =>
      simp only [heq, Program.ofWorkflow] at hstep
      obtain ⟨-, rfl⟩ := Prod.mk.inj hstep
      have htxn := h.lost r hr c k heq
      cases hrun : c.run (app.moment s) (ids s.nextId) 0 s.db with
      | error e =>
        have hcommit : app.commit c { s with lost := s.lost.eraseIdx i } =
            { s with lost := s.lost.eraseIdx i } := by
          simp only [Setup.commit]; rw [show app.moment { s with lost := s.lost.eraseIdx i } = app.moment s from rfl, hrun]
        rw [hcommit]; exact hsame
      | ok res =>
        obtain ⟨a, db', used⟩ := res
        have hcommit : app.commit c { s with lost := s.lost.eraseIdx i } =
            { s with lost := s.lost.eraseIdx i, db := db', nextId := s.nextId + Int64.ofNat used
                     commits := app.counted c { s with lost := s.lost.eraseIdx i } } := by
          simp only [Setup.commit]; rw [show app.moment { s with lost := s.lost.eraseIdx i } = app.moment s from rfl, hrun]
        rw [hcommit] at hfits ⊢
        obtain ⟨hworld, hstable, hlate⟩ := p.commit htxn h.world hrun hfits
        exact { world := hworld, task := fun r₀ hr₀ => hstable _ (h.task r₀ hr₀), apart := h.apart,
                fed := h.fed, todo := h.todo
                lost := fun r₀ hr₀ _ t k' hl => hlate t (h.lost r₀ (hless r₀ hr₀) t k' hl) }
    | done _ | query _ _ | watch _ _ | call _ _ _ =>
      simp only [heq, Program.ofWorkflow] at hstep
      obtain ⟨-, rfl⟩ := Prod.mk.inj hstep; exact hsame
  · obtain ⟨e, xs, d', k, hmem, -, hevent, -, -, rfl⟩ := (mem_eventSteps app).mp hstep
    obtain ⟨hworld, hstable, hxs, hpair, hlate⟩ := p.event h.world hmem hevent
    exact h.add p rfl launch_fresh (launch_map_start ..) hworld hstable hxs hpair rfl hlate fun _ hy => hy
  · simp only [Setup.tickSteps, List.mem_map, Prod.mk.injEq] at hstep
    obtain ⟨_, -, -, rfl⟩ := hstep
    exact { h with }
  · obtain ⟨k, -, -, -, -, rfl⟩ := (mem_restartSteps app).mp hstep
    exact { world := h.world, task := fun r hr => h.task r ((List.mem_filter.mp hr).1)
            apart := h.apart.sublist List.filter_sublist
            fed := fun r hr => h.fed r ((List.mem_filter.mp hr).1), lost := h.lost, todo := h.todo }
  · unfold Setup.dbCrashSteps at hstep
    split at hstep <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at hstep
    obtain ⟨-, rfl⟩ := hstep
    exact { world := p.dbCrash h.world, task := (fun _ hr => nomatch hr), apart := .nil,
            fed := (fun _ hr => nomatch hr), lost := (fun _ hr => nomatch hr), todo := h.todo }

/-- **A proof by tasks holds of the service.** In every state `Service.model` reaches by runs
whose databases all fit, the world, each task in flight and each two are as the proof says. -/
theorem invariant :
    ((model app).constrainedSpec fun s => p.fits s.db).Invariant p.Holds := by
  refine Lanes.Model.Spec.Invariant.of_inductive ?_ ?_
  · intro s hs
    simp only [Machine.constrainedSpec, model, List.mem_singleton] at hs
    obtain ⟨rfl, -⟩ := hs
    exact { world := p.init, task := (fun _ hr => nomatch hr), apart := .nil,
            fed := (fun _ hr => nomatch hr), lost := (fun _ hr => nomatch hr),
            todo := fun _ hx => hx }
  · intro s l s' hs htr
    exact hs.next p htr.1 htr.2

/-- A proof whose every database fits holds in every state `Service.model` reaches. -/
theorem invariant_all (hfits : ∀ db, p.fits db = true) : (model app).toSpec.Invariant p.Holds := by
  refine Lanes.Model.Spec.Invariant.of_inductive ?_ ?_
  · intro s hs
    simp only [Machine.toSpec, model, List.mem_singleton] at hs
    subst hs
    exact { world := p.init, task := (fun _ hr => nomatch hr), apart := .nil,
            fed := (fun _ hr => nomatch hr), lost := (fun _ hr => nomatch hr),
            todo := fun _ hx => hx }
  · intro s l s' hs htr
    exact hs.next p htr (hfits _)

end Tasks

end Lanes.Check.Service
