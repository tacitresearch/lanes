/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Proofs

/-!
Which records the contract of a store (`Lanes/Db/Contract.lean`) takes and refuses, each refusal
beside a record a little apart that it takes. Every process here numbers its calls from 0.
`kept_iff` says that what is computed of a record is whether it keeps the contract.
-/

namespace LanesTests.Contract

open Lanes Lanes.Db

lanes_data structure Count where
  name : String
  value : Int64
  deriving DecidableEq, Repr, Hashable
  table counts key name

inductive Ask where
  | add
  | read
  | fail
  deriving DecidableEq, Repr, Hashable

def current : Query Int64 := do
  return ((← counts.query.get [.text "main"]).map (·.value)).getD 0

def handler : Handler Ask Int64 where
  txn
    | .add => do
      let n := (← current.txn) + 1
      let _ ← counts.upsert ⟨"main", n⟩
      return n
    | .read => current.txn
    | .fail => do
      let _ ← counts.upsert ⟨"main", 100⟩
      Txn.abort "no"

def start : Db := Db.empty [counts.table]

abbrev Part := Flat Ask Int64

def call (id : Nat) (q : Ask) : Call Ask ⊕ Reply Int64 := .inl ⟨id, q⟩
def gave (id : Nat) (a : Int64) : Call Ask ⊕ Reply Int64 := .inr ⟨id, .committed a⟩
def failed (id : Nat) : Call Ask ⊕ Reply Int64 := .inr ⟨id, .failed .unavailable⟩
def unknown (id : Nat) : Call Ask ⊕ Reply Int64 := .inr ⟨id, .unknown⟩

/-- The parts of one caller in each of the processes, one process after another. -/
def lives (parts : List Part) : Record Ask Int64 :=
  parts.zipIdx.flatMap fun (part, process) => part.map (⟨process, 0⟩, ·)

/-- A record of callers at once: each event with its caller's process and index. -/
def atOnce (events : List ((Nat × Nat) × (Call Ask ⊕ Reply Int64))) : Record Ask Int64 :=
  events.map fun ((process, index), e) => (⟨process, index⟩, e)

def allowed (r : Part) : Bool :=
  ((State.mk [{ db := start }]).run { calls_max := r.calls.length } handler (fun _ => [{}]) r).isSome

/-- The processes that a record has, and one it does not. -/
def processes (r : Record Ask Int64) : List Nat := List.range ((r.map (·.1.process)).foldl max 0 + 2)

def kept (lifetime : Lifetime) (r : Record Ask Int64) : Bool :=
  decide (r.flat.calls.map (·.id)).Nodup && match lifetime with
    | .durable => allowed r.flat
    | .process => (processes r).all fun process => allowed (r.ofProcess process).flat

theorem effects_ctx (ctx : Call Ask → Handler.Ctx handler.ids) (w : World Ask Int64) :
    w.effects handler (fun c => [ctx c]) = w.effects handler (fun _ => [{}]) := rfl

theorem expand_ctx (ctx : Call Ask → Handler.Ctx handler.ids) : ∀ (fuel : Nat) (w : World Ask Int64),
    w.expand handler (fun c => [ctx c]) fuel = w.expand handler (fun _ => [{}]) fuel
  | 0, _ => rfl
  | fuel + 1, w => by
    simp only [World.expand, effects_ctx ctx, funext (expand_ctx ctx fuel)]

theorem run_ctx (cfg : Config) (ctx : Call Ask → Handler.Ctx handler.ids) : ∀ (r : Part)
    (s : State Ask Int64), s.run cfg handler (fun c => [ctx c]) r = s.run cfg handler (fun _ => [{}]) r
  | [], _ => rfl
  | .inl c :: r, s => run_ctx cfg ctx r _
  | .inr p :: r, s => by
    simp only [State.run, State.allow, expand_ctx ctx, run_ctx cfg ctx r]

theorem runs_allowed {ctx : Call Ask → Handler.Ctx handler.ids} {r : Part} {w : World Ask Int64}
    {seen : List (Nat × String)} (hr : Runs handler ctx start r w seen) : allowed r = true := by
  obtain ⟨s, hs, -⟩ := hr.allowed (cfg := { calls_max := r.calls.length }) (Nat.le_refl _)
  rw [run_ctx] at hs
  simp [allowed, hs]

theorem allowed_runs {r : Part} (hno : ∀ id why, .inr ⟨id, .failed (.aborted why)⟩ ∉ r)
    (h : allowed r = true) : ∃ w seen, Runs handler (fun _ => {}) start r w seen := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h
  have hall := Runs.of_allowed (h := handler) (ctx := fun _ => {}) (start := start) r [] hno
    (Nat.le_refl _) (s := ⟨[{ db := start }]⟩)
    (fun w hw => by rw [List.mem_singleton.mp hw]; exact .start) hs
  have hne : s.worlds ≠ [] := State.run_ne_nil _ (by simp) hs
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
  exact ⟨w, [], hall w hw⟩

theorem process_mem {r : Record Ask Int64} {process : Nat} (h : process ∉ processes r) :
    r.ofProcess process = [] := by
  refine List.filter_eq_nil_iff.mpr fun e he hp => h ?_
  have hp : e.1.process = process := by simpa using hp
  have key : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih =>
      intro a
      obtain ⟨h₁, h₂⟩ := ih (max a y)
      simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by omega, by omega, h₂⟩
  have := (key (r.map (·.1.process)) 0).2 process (List.mem_map.mpr ⟨e, he, hp⟩)
  simp only [processes, List.mem_range]
  omega

/-- What is computed is the contract, of a record no reply of which is an abort. -/
theorem kept_iff {lifetime : Lifetime} {r : Record Ask Int64}
    (hno : ∀ who id why, (who, .inr ⟨id, .failed (.aborted why)⟩) ∉ r) :
    kept lifetime r = true ↔ Keeps lifetime handler start r := by
  have hflat : ∀ {part : Record Ask Int64}, (∀ e ∈ part, e ∈ r) →
      ∀ id why, .inr ⟨id, .failed (.aborted why)⟩ ∉ part.flat := by
    intro part hsub id why hm
    obtain ⟨who, e, he, hn⟩ := Record.mem_flat.mp hm
    cases e with
    | inl c => cases hn
    | inr p =>
      obtain ⟨pid, result⟩ := p
      simp only [Record.number, Sum.inr.injEq, Reply.mk.injEq] at hn
      obtain ⟨-, rfl⟩ := hn
      exact hno who pid why (hsub _ he)
  have fresh : FreshIds handler (fun _ => {}) r := by
    have : (r.flat.calls.flatMap fun _ => (({} : Handler.Ctx handler.ids)).block.toList) = [] :=
      List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
    simp only [FreshIds, this, List.nodup_nil]
  simp only [kept, Bool.and_eq_true, decide_eq_true_eq, Keeps, Record.Numbered]
  refine and_congr_right fun _ => ⟨fun h => ⟨fun _ => {}, fresh, ?_⟩, fun ⟨ctx, _, h⟩ => ?_⟩
  · cases lifetime with
    | durable => exact allowed_runs (hflat fun _ he => he) h
    | process =>
      intro process
      by_cases hp : process ∈ processes r
      · exact allowed_runs (hflat fun _ he => (List.mem_filter.mp he).1) (List.all_eq_true.mp h _ hp)
      · rw [process_mem hp]
        exact ⟨_, _, .start⟩
  · cases lifetime with
    | durable =>
      obtain ⟨w, seen, hr⟩ := h
      exact runs_allowed hr
    | process =>
      refine List.all_eq_true.mpr fun process _ => ?_
      obtain ⟨w, seen, hr⟩ := h process
      exact runs_allowed hr

/-! ## Ids and aborts -/

def giving : Handler Unit Unit where
  ids := 1
  txnAt _ _ := return

/-- Two processes, each with its first call, numbered 0. -/
def first : Record Unit Unit := [(⟨0, 0⟩, .inl ⟨0, ()⟩), (⟨1, 0⟩, .inl ⟨0, ()⟩)]

/-- A first call of each process can be given an id of its own. -/
theorem first_keeps (lifetime : Lifetime) : Keeps lifetime giving {} first := by
  refine ⟨by unfold Record.Numbered; decide, fun c => { block := #v[.ofNat c.id] }, by unfold FreshIds; decide, ?_⟩
  cases lifetime with
  | durable => exact ⟨_, _, .call _ (.call _ .start)⟩
  | process =>
    intro process
    by_cases h0 : process = 0
    · subst h0; exact ⟨_, _, .call _ .start⟩
    by_cases h1 : process = 1
    · subst h1; exact ⟨_, _, .call _ .start⟩
    · have : first.ofProcess process = [] := by
        simp [first, Record.ofProcess, Ne.symm h0, Ne.symm h1]
      rw [this]
      exact ⟨_, _, .start⟩

/-- An id is given to one call, whichever processes the calls are of, in every lifetime. -/
theorem id_once (ctx : Call Unit → Handler.Ctx giving.ids) (h : FreshIds giving ctx first) :
    (ctx ⟨Caller.number ⟨0, 0⟩ 0, ()⟩).block[0] ≠ (ctx ⟨Caller.number ⟨1, 0⟩ 0, ()⟩).block[0] := by
  intro heq
  simp only [FreshIds, first, Record.flat, Flat.calls, List.map_cons, List.map_nil, Record.number,
    List.filterMap_cons, List.filterMap_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
  refine (List.nodup_append.mp h).2.2 _ ?_ _ ?_ heq <;> simp

/-- A transaction that cannot abort is not answered aborted. -/
theorem no_made_up_abort (lifetime : Lifetime) (why : String) :
    ¬ Keeps lifetime giving {} [(⟨0, 0⟩, .inl ⟨0, ()⟩), (⟨0, 0⟩, .inr ⟨0, .failed (.aborted why)⟩)] := by
  intro hk
  obtain ⟨part, -, hall, ctx, order, db, -, ho⟩ := hk.orders 0
  have hm : Sum.inr ⟨Caller.number ⟨0, 0⟩ 0, .failed (.aborted why)⟩ ∈ part.flat :=
    Record.mem_flat.mpr ⟨_, _, hall (⟨0, 0⟩, .inr ⟨0, .failed (.aborted why)⟩) (by simp) rfl, rfl⟩
  obtain ⟨c, _, db, -, -, -, -, hrun⟩ := ho.aborted _ _ hm
  cases hrun


/-! ## A made-up abort, on a database of before the call

`Runs.abort` takes the database of a moment the call was outstanding, which `Keeps.orders` does
not say: there an abort is the transaction's on a database some first part of the order leaves,
which may be before the call was sent. -/
lanes_data structure Flag where
  name : String
  value : Int64
  deriving DecidableEq, Repr, Hashable
  table flags key name

inductive Gate where
  | mark
  | check
  deriving DecidableEq, Repr, Hashable

/-- `check` aborts until `mark` has committed. -/
def gate : Handler Gate Unit where
  txn
    | .mark => do let _ ← flags.upsert ⟨"main", 1⟩; return
    | .check => do
      match ← flags.get [.text "main"] with
      | some _ => return
      | none => Txn.abort "unmarked"

def unmarked : Db := Db.empty [flags.table]
def marked : Db := ((gate.txnAt {} .mark).run unmarked |>.toOption.map (·.2)).getD unmarked

/-- Every transaction that commits from either database leaves the marked one. -/
theorem gate_marks (x : Handler.Ctx gate.ids) (q : Gate) {db db' : Db} {a : Unit}
    (hdb : db = unmarked ∨ db = marked) (hrun : (gate.txnAt x q).run db = .ok (a, db')) : db' = marked := by
  rcases hdb with rfl | rfl <;> cases q <;>
    first
    | (have : (gate.txnAt x .mark).run unmarked = .ok ((), marked) := rfl; rw [this] at hrun; cases hrun; rfl)
    | (have : (gate.txnAt x .mark).run marked = .ok ((), marked) := rfl; rw [this] at hrun; cases hrun; rfl)
    | (have : (gate.txnAt x .check).run unmarked = .error "unmarked" := rfl; rw [this] at hrun; cases hrun)
    | (have : (gate.txnAt x .check).run marked = .ok ((), marked) := rfl; rw [this] at hrun; cases hrun; rfl)

/-- A check sent after a mark committed, answered aborted. -/
def checkedLate : Flat Gate Unit :=
  [.inl ⟨0, .mark⟩, .inr ⟨0, .committed ()⟩, .inl ⟨1, .check⟩, .inr ⟨1, .failed (.aborted "unmarked")⟩]

def checkedLateRecord : Record Gate Unit := checkedLate.map (⟨0, 0⟩, ·)

theorem checkedLate_prefix {r : Flat Gate Unit} (hp : r <+: checkedLate) :
    r = [] ∨ r = checkedLate.take 1 ∨ r = checkedLate.take 2 ∨ r = checkedLate.take 3 ∨ r = checkedLate := by
  have heq := List.prefix_iff_eq_take.mp hp
  have hlen : r.length ≤ 4 := hp.length_le
  generalize r.length = n at heq hlen
  subst heq
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl | rfl | rfl <;> simp [checkedLate]

/-- What every run of a first part of `checkedLate` keeps. -/
def LateInv (r : Flat Gate Unit) (w : World Gate Unit) (aborted : List (Nat × String)) : Prop :=
  (w.db = marked ∨ (w.db = unmarked ∧ w.done = [] ∧ ∀ x ∈ r, x.isLeft)) ∧ (∀ why, (1, why) ∉ aborted) ∧
    r ≠ checkedLate

theorem late_inv {ctx : Call Gate → Handler.Ctx gate.ids} {r : Flat Gate Unit} {w : World Gate Unit}
    {aborted : List (Nat × String)} (hr : Runs gate ctx unmarked r w aborted) (hp : r <+: checkedLate) :
    LateInv r w aborted := by
  induction hr with
  | start => exact ⟨.inr ⟨rfl, rfl, by simp⟩, by simp, by simp [checkedLate]⟩
  | call c hr ih =>
    obtain ⟨hdb, hab, -⟩ := ih ((List.prefix_append _ _).trans hp)
    refine ⟨?_, hab, fun heq => by simpa [checkedLate] using congrArg List.getLast? heq⟩
    rcases hdb with hdb | ⟨hdb, hdone, hleft⟩
    · exact .inl hdb
    · exact .inr ⟨hdb, hdone, fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact hleft x hx
        · simp at hx; subst hx; rfl⟩
  | @effect r w w' aborted hr hw ih =>
    obtain ⟨hdb, hab, hne⟩ := ih hp
    refine ⟨.inl ?_, hab, hne⟩
    have hdb' : w.db = unmarked ∨ w.db = marked := hdb.elim .inr fun h => .inl h.1
    rcases World.mem_effects hw with ⟨c, -, x, -, a, hrun, -⟩ | ⟨c, -, x, -, a, hrun, -⟩ <;>
      exact gate_marks x c.request hdb' hrun
  | @abort r w aborted c why hr hc hrun ih =>
    obtain ⟨hdb, hab, hne⟩ := ih hp
    refine ⟨hdb, fun why' hm => ?_, hne⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact hab why' hm
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨hid, -⟩ := hm
    have hnum : (r.calls.map (·.id)).Nodup := by
      rcases checkedLate_prefix hp with rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨order, e⟩ := hr.explains hnum
    have hsent : .inl c ∈ r := e.sent c (by simp [hc])
    have hlate : c = ⟨1, .check⟩ ∧ .inr ⟨0, .committed ()⟩ ∈ r := by
      rcases checkedLate_prefix hp with rfl | rfl | rfl | rfl | rfl <;>
        simp [checkedLate] at hsent hne ⊢ <;>
        rcases hsent with rfl | rfl <;> simp at hid ⊢
    obtain ⟨rfl, hgave⟩ := hlate
    rcases hdb with hdb | ⟨-, -, hleft⟩
    · rw [hdb] at hrun
      have : (gate.txnAt (ctx ⟨1, .check⟩) .check).run marked = .ok ((), marked) := rfl
      rw [this] at hrun
      cases hrun
    · exact absurd (hleft _ hgave) (by decide)
  | @reply r w w' aborted p hr hw hab' ih =>
    have hpr := (List.prefix_append _ _).trans hp
    obtain ⟨hdb, hab, -⟩ := ih hpr
    have hsame := World.answer_db w p w' hw
    refine ⟨?_, hab, fun heq => ?_⟩
    · rcases hdb with hdb | ⟨hdb, hdone, hleft⟩
      · exact .inl (hsame.trans hdb)
      · exfalso
        rcases checkedLate_prefix hp with h | h | h | h | h <;>
          have h1 := congrArg List.dropLast h <;> have h2 := congrArg List.getLast? h <;>
          simp [checkedLate] at h1 h2 <;> subst h1 h2
        · exact absurd (World.answer_committed hw).1 (by simp [hdone])
        all_goals exact absurd (hleft (.inr ⟨0, .committed ()⟩) (by simp)) (by decide)
    · have h2 := congrArg List.getLast? heq
      simp [checkedLate] at h2
      subst h2
      exact hab _ (hab' _ rfl)

/-- **A made-up abort**: a check sent after the mark committed is not answered aborted, though it
aborted on the database before the mark. -/
theorem no_stale_abort (lifetime : Lifetime) : ¬ Keeps lifetime gate unmarked checkedLateRecord := by
  intro ⟨_, ctx, _, hruns⟩
  have hflat : checkedLateRecord.flat = checkedLate := by decide
  have hproc : checkedLateRecord.ofProcess 0 = checkedLateRecord := by decide
  cases lifetime with
  | durable =>
    obtain ⟨w, aborted, hr⟩ := hruns
    rw [hflat] at hr
    exact (late_inv hr (List.prefix_refl _)).2.2 rfl
  | process =>
    obtain ⟨w, aborted, hr⟩ := hruns 0
    rw [hproc, hflat] at hr
    exact (late_inv hr (List.prefix_refl _)).2.2 rfl

/-- The same check, sent while the mark is outstanding, may abort: it may run first. -/
def checkedEarly : Record Gate Unit := List.map (⟨0, 0⟩, ·)
  [.inl ⟨0, .mark⟩, .inl ⟨1, .check⟩, .inr ⟨1, .failed (.aborted "unmarked")⟩, .inr ⟨0, .committed ()⟩]

theorem checkedEarly_keeps (lifetime : Lifetime) : Keeps lifetime gate unmarked checkedEarly := by
  have hrun : ∃ w aborted, Runs gate (fun _ => {}) unmarked checkedEarly.flat w aborted := by
    have h₂ := Runs.call ⟨1, .check⟩ (Runs.call ⟨0, .mark⟩ (.start (h := gate) (ctx := fun _ => {})
      (start := unmarked)))
    have h₃ := Runs.abort (c := ⟨1, .check⟩) (why := "unmarked") h₂ (by decide) rfl
    have h₄ := Runs.reply ⟨1, .failed (.aborted "unmarked")⟩ h₃
      (w' := { db := unmarked, pending := [⟨0, .mark⟩] }) (by decide) (by simp)
    have h₅ := Runs.effect h₄ (w' := { db := marked, done := [(0, ())] }) (by decide)
    have h₆ := Runs.reply ⟨0, .committed ()⟩ h₅ (w' := { db := marked }) (by decide) (by simp)
    exact ⟨_, _, h₆⟩
  refine ⟨by unfold Record.Numbered; decide, fun _ => {}, by unfold FreshIds; decide, ?_⟩
  cases lifetime with
  | durable => exact hrun
  | process =>
    intro process
    by_cases h0 : process = 0
    · subst h0
      have : checkedEarly.ofProcess 0 = checkedEarly := by decide
      rw [this]; exact hrun
    · have : checkedEarly.ofProcess process = [] := by
        simp [checkedEarly, Record.ofProcess, Ne.symm h0]
      rw [this]
      exact ⟨_, _, .start⟩

/-! ## An id repeated across processes -/

/-- A call answers the id it was given. -/
def stamp : Handler Unit Int64 where
  ids := 1
  txnAt x _ := return x.id 0

/-- A first call of each of two processes, answered `a` and `b`. -/
def stamped (a b : Int64) : Record Unit Int64 :=
  [(⟨0, 0⟩, .inl ⟨0, ()⟩), (⟨0, 0⟩, .inr ⟨0, .committed a⟩), (⟨1, 0⟩, .inl ⟨0, ()⟩), (⟨1, 0⟩, .inr ⟨0, .committed b⟩)]

/-- The id a run's order gave a call answered committed. -/
theorem stamp_given {ctx : Call Unit → Handler.Ctx stamp.ids} {r : Flat Unit Int64} {w : World Unit Int64}
    {aborted : List (Nat × String)} (hr : Runs stamp ctx {} r w aborted) (hnum : (r.calls.map (·.id)).Nodup)
    {id : Nat} {a : Int64} (ha : .inr ⟨id, .committed a⟩ ∈ r) : (ctx ⟨id, ()⟩).block[0] = a := by
  obtain ⟨order, ho⟩ := hr.orders hnum
  obtain ⟨part, hpart, -, hcom⟩ := ho.time r (List.prefix_refl _)
  obtain ⟨c, hc, rfl⟩ := hcom id a ha
  obtain ⟨db₁, db₂, -, hrun, -⟩ := ho.serial.ran (I := fun _ => True) trivial (fun _ _ _ _ _ _ _ => trivial)
    (hpart.subset hc)
  simp only [stamp, Handler.Ctx.id] at hrun
  cases hrun
  rfl

theorem stamped_flat (a b : Int64) : (stamped a b).flat =
    [.inl ⟨0, ()⟩, .inr ⟨0, .committed a⟩, .inl ⟨6, ()⟩, .inr ⟨6, .committed b⟩] := by
  simp [stamped, Record.flat, Record.number, Caller.number, pair]

theorem stamped_first (a b : Int64) : ((stamped a b).ofProcess 0).flat =
    [.inl ⟨0, ()⟩, .inr ⟨0, .committed a⟩] := by
  simp [stamped, Record.ofProcess, Record.flat, Record.number, Caller.number, pair]

theorem stamped_second (a b : Int64) : ((stamped a b).ofProcess 1).flat =
    [.inl ⟨6, ()⟩, .inr ⟨6, .committed b⟩] := by
  simp [stamped, Record.ofProcess, Record.flat, Record.number, Caller.number, pair]

theorem stamped_other (a b : Int64) {process : Nat} (h0 : process ≠ 0) (h1 : process ≠ 1) :
    (stamped a b).ofProcess process = [] := by
  simp [stamped, Record.ofProcess, Ne.symm h0, Ne.symm h1]

/-- **An id given twice**, to the first calls of two processes, is refused in every lifetime. -/
theorem no_id_twice (lifetime : Lifetime) (a : Int64) : ¬ Keeps lifetime stamp {} (stamped a a) := by
  intro ⟨_, ctx, hfresh, hruns⟩
  have h₀ : (ctx ⟨0, ()⟩).block[0] = a ∧ (ctx ⟨6, ()⟩).block[0] = a := by
    cases lifetime with
    | durable =>
      obtain ⟨w, aborted, hr⟩ := hruns
      rw [stamped_flat] at hr
      exact ⟨stamp_given hr (by simp [Flat.calls]) (by simp), stamp_given hr (by simp [Flat.calls]) (by simp)⟩
    | process =>
      obtain ⟨w₀, ab₀, hr₀⟩ := hruns 0
      obtain ⟨w₁, ab₁, hr₁⟩ := hruns 1
      rw [stamped_first] at hr₀
      rw [stamped_second] at hr₁
      exact ⟨stamp_given hr₀ (by simp [Flat.calls]) (by simp), stamp_given hr₁ (by simp [Flat.calls]) (by simp)⟩
  simp only [FreshIds, stamped_flat, Flat.calls, List.filterMap_cons, List.filterMap_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil] at hfresh
  refine (List.nodup_append.mp hfresh).2.2 _ ?_ _ ?_ (h₀.1.trans h₀.2.symm) <;> simp

/-- One call, which takes effect and is answered the id it was given. -/
theorem stamp_once {ctx : Call Unit → Handler.Ctx stamp.ids} {r : Flat Unit Int64}
    {aborted : List (Nat × String)} (hr : Runs stamp ctx {} r { db := {} } aborted) (c : Call Unit) :
    Runs stamp ctx {} (r ++ [.inl c] ++ [.inr ⟨c.id, .committed (ctx c).block[0]⟩]) { db := {} } aborted := by
  have h₁ := Runs.call c hr
  have h₂ := Runs.effect h₁ (w' := { db := {}, done := [(c.id, (ctx c).block[0])] })
    (by simp [World.effects, stamp, Handler.Ctx.id, Except.toOption]; exact ⟨_, List.mem_singleton_self _, rfl⟩)
  exact Runs.reply _ h₂ (by simp [World.answer]) (by simp)

/-- Ids apart are kept, in every lifetime. -/
theorem stamped_keeps (lifetime : Lifetime) : Keeps lifetime stamp {} (stamped 7 11) := by
  let ctx : Call Unit → Handler.Ctx stamp.ids := fun c => { block := #v[if c.id = 0 then 7 else 11] }
  refine ⟨by unfold Record.Numbered; decide, ctx, by unfold FreshIds; decide, ?_⟩
  cases lifetime with
  | durable =>
    rw [stamped_flat]
    exact ⟨_, _, stamp_once (stamp_once (ctx := ctx) .start ⟨0, ()⟩) ⟨6, ()⟩⟩
  | process =>
    intro process
    by_cases h0 : process = 0
    · subst h0
      rw [stamped_first]
      exact ⟨_, _, stamp_once (ctx := ctx) .start ⟨0, ()⟩⟩
    by_cases h1 : process = 1
    · subst h1
      rw [stamped_second]
      exact ⟨_, _, stamp_once (ctx := ctx) .start ⟨6, ()⟩⟩
    · rw [stamped_other _ _ h0 h1]
      exact ⟨_, _, .start⟩

set_option compiler.extract_closed false in
def tests (_ : Unit) : List (String × Bool) :=
  let one := fun part => (kept .durable (lives [part]), kept .process (lives [part]))
  let both := fun parts => (kept .durable (lives parts), kept .process (lives parts))
  let all := (true, true)
  let none := (false, false)
  let adds := fun n => [call 0 .add, call 1 .add, gave 1 2, gave 0 1, call 2 .read, gave 2 n]
  [ ("contract: calls at once take effect one at a time, and a read after them sees both",
      one (adds 2) == all && one (adds 1) == none),
    ("contract: an update is not lost: two adds at once do not both answer 1",
      one [call 0 .add, call 1 .add, gave 0 1, gave 1 1] == none),
    ("contract: a call that failed did nothing, then or later",
      one [call 0 .add, failed 0, call 1 .read, gave 1 0] == all
        && one [call 0 .add, failed 0, call 1 .read, gave 1 1] == none),
    ("contract: a transaction that aborts leaves nothing, and has no answer",
      one [call 0 .fail, failed 0, call 1 .read, gave 1 0] == all
        && one [call 0 .fail, failed 0, call 1 .read, gave 1 100] == none
        && one [call 0 .fail, gave 0 100] == none),
    ("contract: a commit that cannot be confirmed took effect, or takes effect later, or never",
      one [call 0 .add, unknown 0, call 1 .read, gave 1 1] == all
        && one [call 0 .add, unknown 0, call 1 .read, gave 1 0, call 2 .read, gave 2 1] == all
        && one [call 0 .add, unknown 0, call 1 .read, gave 1 0] == all
        && one [call 0 .add, unknown 0, call 1 .read, gave 1 1, call 2 .read, gave 2 0] == none),
    ("contract: a reply answers one call of its caller, once",
      one [gave 0 1] == none && one [call 0 .add, gave 0 1, gave 0 1] == none
        && kept .durable (atOnce [((0, 0), call 0 .add), ((0, 0), gave 0 1)])
        && !kept .durable (atOnce [((0, 0), call 0 .add), ((0, 1), gave 0 1)])),
    ("contract: a caller numbers its calls apart",
      one [call 0 .add, gave 0 1, call 0 .add, gave 0 2] == none),
    ("contract: two callers of one process, as a server and its worker, may both begin at 0",
      kept .process (atOnce [((0, 0), call 0 .add), ((0, 1), call 0 .add), ((0, 1), gave 0 1),
        ((0, 0), gave 0 2)])),
    ("contract: what was committed survives the process in a durable store, and in no other",
      both [[call 0 .add, gave 0 1], [call 0 .read, gave 0 1]] == (true, false)
        && both [[call 0 .add, gave 0 1], [call 0 .read, gave 0 0]] == (false, true)),
    ("contract: a lost COMMIT lands after a restart, whose calls begin at 0 again, in a durable store only",
      both [[call 0 .add], [call 0 .read, failed 0, call 1 .read, gave 1 0, call 2 .read, gave 2 1]]
        == (true, false)),
    ("contract: a COMMIT answered unknown lands after a restart in a durable store only",
      both [[call 0 .add, unknown 0], [call 0 .read, gave 0 0, call 1 .read, gave 1 1]] == (true, false)
        && both [[call 0 .add, unknown 0], [call 0 .read, gave 0 1, call 1 .read, gave 1 0]] == none),
    ("contract: a read sent after another caller's commit sees it",
      kept .process (atOnce [((0, 0), call 0 .add), ((0, 0), gave 0 1), ((0, 1), call 0 .read),
        ((0, 1), gave 0 1)])
        && !kept .process (atOnce [((0, 0), call 0 .add), ((0, 0), gave 0 1), ((0, 1), call 0 .read),
          ((0, 1), gave 0 0)])),
    ("contract: a read sent after a committed 2 does not answer 1, whatever is outstanding from before a restart",
      both [[call 0 .add], [call 5 .add, gave 5 2, call 0 .read, gave 0 1, call 1 .read, gave 1 2]] == none
        && both [[call 0 .add], [call 5 .add, gave 5 2, call 0 .read, gave 0 2, call 1 .read, gave 1 2]]
          == (true, false)),
    ("contract: instances at once share a durable store, in real time",
      kept .durable (atOnce [((0, 0), call 0 .add), ((1, 0), call 0 .add), ((1, 0), gave 0 1),
        ((0, 0), gave 0 2), ((1, 0), call 1 .read), ((1, 0), gave 1 2)])
        && !kept .durable (atOnce [((0, 0), call 0 .add), ((0, 0), gave 0 1), ((1, 0), call 0 .read),
          ((1, 0), gave 0 0)])) ]

end LanesTests.Contract
