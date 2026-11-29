/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.ContractSound
public import Lanes.Db.Memory
public import Lanes.Db.ReadOnlySound
public import Lanes.Proof.List

/-! The store in memory keeps the contract, and commits what its model would. -/

@[expose] public section

namespace Lanes.Db

variable {Q A : Type}

namespace Memory

/-- **A step is the model's call**, a query's included, at ids no other step is given: it
commits with what the transaction answers, or fails as the transaction aborts. -/
theorem step_eq (h : Handler Q A) (queries : Queries h) (moment : Moment) (q : Q) (s : State) :
    step h queries moment q s =
      ((h.call (context moment s.drawn h.ids) q s.db).1,
        { db := (h.call (context moment s.drawn h.ids) q s.db).2, drawn := s.drawn + 1 }) := by
  unfold step
  split
  · next r _ =>
    simp only [Handler.call, r.property, Query.run_txn]
    cases r.val.run s.db <;> rfl
  · rfl

/-! ## Ids -/

theorem slot_inj {m n : Nat} (h : slot m = slot n) : m = n := by
  simp only [slot] at h
  omega

theorem slot_lt (n : Nat) : slot n < n + 8 := by
  simp only [slot]
  omega

theorem context_block (moment : Moment) (n ids : Nat) :
    (context moment n ids).block.toList
      = (List.range ids).map fun i => Int64.ofNat (1 + slot n * 1024 + i) := by
  apply List.ext_getElem <;> simp [context, Ids.context, first, block]

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) (h : a ≠ b) :
    Int64.ofNat a ≠ Int64.ofNat b := by
  intro he
  have := congrArg Int64.toInt he
  rw [Int64.toInt_ofNat_of_lt ha, Int64.toInt_ofNat_of_lt hb] at this
  omega

theorem id_lt {n ids i : Nat} (hids : ids ≤ block) (hi : i < ids) (hn : (n + 8) * block < 2 ^ 63) :
    1 + slot n * 1024 + i < 2 ^ 63 := by
  have := slot_lt n
  simp only [block] at *
  omega

/-- The ids of contexts numbered apart are all different. -/
theorem contexts_nodup {ids : Nat} (hids : ids ≤ block) : ∀ (l : List (Moment × Nat)),
    (l.map (·.2)).Nodup → (∀ p ∈ l, (p.2 + 8) * block < 2 ^ 63) →
    (l.flatMap fun p => (context p.1 p.2 ids).block.toList).Nodup := by
  intro l hl hbound
  refine List.pairwise_flatMap.mpr ⟨fun p hp => ?_, ?_⟩
  · rw [context_block]
    refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range)
    intro a b ha hb hab
    exact ofNat_ne (id_lt hids (List.mem_range.mp ha) (hbound p hp))
      (id_lt hids (List.mem_range.mp hb) (hbound p hp)) (by omega)
  · refine List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp hl)
    intro p q hp hq hpq x hx y hy
    rw [context_block] at hx hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    have hne : slot p.2 ≠ slot q.2 := fun h => hpq (slot_inj h)
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    refine ofNat_ne (id_lt hids hi' (hbound p hp)) (id_lt hids hj' (hbound q hq)) ?_
    simp only [block] at hids
    omega

/-! ## Calls at once -/

/-- The store with the calls of every task and every core: those sent and not yet run, and
those run and not yet answered. -/
structure Busy (Q A : Type) where
  state : State
  sent : List (Call Q) := []
  ran : List (Call Q × Result A) := []

inductive Event (Q A : Type) where
  | call (c : Call Q)
  /-- The call's step, on whichever thread it is. -/
  | run (c : Call Q) (moment : Moment)
  | reply (c : Call Q) (result : Result A)

variable [DecidableEq Q] [DecidableEq A] (h : Handler Q A) (queries : Queries h)

namespace Busy

def next (b : Busy Q A) : Event Q A → Option (Busy Q A)
  | .call c => some { b with sent := b.sent ++ [c] }
  | .run c moment =>
    if c ∈ b.sent then
      let (result, state) := step h queries moment c.request b.state
      some { state, sent := b.sent.erase c, ran := b.ran ++ [(c, result)] }
    else none
  | .reply c result =>
    if (c, result) ∈ b.ran then some { b with ran := b.ran.erase (c, result) } else none

def run (b : Busy Q A) : List (Event Q A) → Option (Busy Q A)
  | [] => some b
  | e :: es => (b.next h queries e).bind (run · es)

end Busy

def record (es : List (Event Q A)) : Record Q A := es.filterMap fun
  | .call c => some (.inl c)
  | .run .. => none
  | .reply c result => some (.inr ⟨c.id, result⟩)

/-- The calls run, each with its moment, in the order they ran. -/
def runs (es : List (Event Q A)) : List (Call Q × Moment) := es.filterMap fun
  | .run c moment => some (c, moment)
  | _ => none

/-! ## The worlds of the model -/

/-- `m` is `v` after some of its calls took effect. -/
inductive Later (h : Handler Q A) (ctxs : Call Q → List (Handler.Ctx h.ids)) :
    World Q A → World Q A → Prop where
  | refl (v : World Q A) : Later h ctxs v v
  | head {v u m : World Q A} : u ∈ v.effects h ctxs → Later h ctxs u m → Later h ctxs v m

variable {h queries} {ctxs : Call Q → List (Handler.Ctx h.ids)}

omit [DecidableEq A] in
theorem Later.tail {v m m' : World Q A} (hl : Later h ctxs v m) (hm : m' ∈ m.effects h ctxs) :
    Later h ctxs v m' := by
  induction hl with
  | refl v => exact .head hm (.refl _)
  | head hu _ ih => exact .head hu (ih hm)

omit [DecidableEq A] in
theorem effects_fuel {v u : World Q A} (hu : u ∈ v.effects h ctxs) : u.fuel + 1 = v.fuel := by
  simp only [World.effects, List.mem_append, List.mem_flatMap, List.mem_filterMap,
    Option.map_eq_some_iff] at hu
  rcases hu with ⟨c, hc, x, hx, ⟨a, db⟩, hrun, rfl⟩ | ⟨c, hc, x, hx, ⟨a, db⟩, hrun, rfl⟩ <;>
  · have := List.length_pos_of_mem hc
    simp only [World.fuel, List.length_erase_of_mem hc]
    omega

omit [DecidableEq A] in
theorem Later.expand {v m : World Q A} (hl : Later h ctxs v m) : m ∈ v.expand h ctxs v.fuel := by
  induction hl with
  | refl v => exact expand_self v _
  | head hu _ ih =>
    rw [← effects_fuel hu]
    simp only [World.expand, List.mem_cons, List.mem_flatMap]
    exact .inr ⟨_, hu, ih⟩

def sentMore (c : Call Q) (w : World Q A) : World Q A := { w with pending := w.pending ++ [c] }

omit [DecidableEq A] in
theorem effects_more (c : Call Q) {v u : World Q A} (hu : u ∈ v.effects h ctxs) :
    sentMore c u ∈ (sentMore c v).effects h ctxs := by
  simp only [World.effects, List.mem_append, List.mem_flatMap, List.mem_filterMap,
    Option.map_eq_some_iff] at hu ⊢
  rcases hu with ⟨d, hd, x, hx, ⟨a, db⟩, hrun, rfl⟩ | ⟨d, hd, x, hx, ⟨a, db⟩, hrun, rfl⟩
  · exact .inl ⟨d, List.mem_append_left _ hd, x, hx, (a, db), hrun,
      by simp [sentMore, List.erase_append_left _ hd]⟩
  · exact .inr ⟨d, hd, x, hx, (a, db), hrun, rfl⟩

omit [DecidableEq A] in
theorem Later.more (c : Call Q) {v m : World Q A} (hl : Later h ctxs v m) :
    Later h ctxs (sentMore c v) (sentMore c m) := by
  induction hl with
  | refl v => exact .refl _
  | head hu _ ih => exact .head (effects_more c hu) ih

def committedOf : Call Q × Result A → Option (Nat × A)
  | (c, .committed a) => some (c.id, a)
  | (_, .failed _) | (_, .unknown) => none

def failedOf : Call Q × Result A → Option (Call Q)
  | (c, .failed _) => some c
  | (_, .committed _) | (_, .unknown) => none

/-- A world of the model, of at most `k` calls, that the store is at. -/
structure At (h : Handler Q A) (ctxs : Call Q → List (Handler.Ctx h.ids)) (k : Nat) (v : World Q A)
    (b : Busy Q A) (m : World Q A) : Prop where
  later : Later h ctxs v m
  fuel : v.fuel ≤ k
  db : m.db = b.state.db
  refused : m.refused = []
  done : m.done.Perm (b.ran.filterMap committedOf)
  pending : m.pending.Perm (b.sent ++ b.ran.filterMap failedOf)
  once : ((b.sent ++ b.ran.map (·.1)).map (·.id)).Nodup
  known : ∀ p ∈ b.ran, p.2 ≠ .unknown

omit [DecidableEq A] in
theorem At.call {k : Nat} {v m : World Q A} {b : Busy Q A} (e : At h ctxs k v b m) {c : Call Q}
    (hc : c.id ∉ (b.sent ++ b.ran.map (·.1)).map (·.id)) :
    At h ctxs (k + 1) (sentMore c v) { b with sent := b.sent ++ [c] } (sentMore c m) := by
  refine ⟨e.later.more c, ?_, e.db, e.refused, e.done, ?_, ?_, e.known⟩
  · have := e.fuel
    simp only [World.fuel, sentMore, List.length_append, List.length_singleton] at this ⊢
    omega
  · refine (e.pending.append_right [c]).trans ?_
    simp only [List.append_assoc]
    exact List.perm_append_comm.append_left b.sent
  · have hperm : ((b.sent ++ [c]) ++ b.ran.map (·.1)).Perm (c :: (b.sent ++ b.ran.map (·.1))) := by
      simp only [List.append_assoc]
      exact List.perm_middle
    exact (hperm.map _).nodup_iff.mpr (List.nodup_cons.mpr ⟨hc, e.once⟩)

omit [DecidableEq A] in
theorem At.run {k : Nat} {v m : World Q A} {b : Busy Q A} (e : At h ctxs k v b m) {c : Call Q}
    (hc : c ∈ b.sent) {moment : Moment} (hx : context moment b.state.drawn h.ids ∈ ctxs c) :
    ∃ m', At h ctxs k v
      { state := (step h queries moment c.request b.state).2, sent := b.sent.erase c
        ran := b.ran ++ [(c, (step h queries moment c.request b.state).1)] } m' := by
  have hmem : c ∈ m.pending := e.pending.mem_iff.mpr (List.mem_append_left _ hc)
  have honce : ((b.sent.erase c ++ (b.ran.map (·.1) ++ [c])).map (·.id)).Nodup := by
    refine (List.Perm.map _ ?_).nodup_iff.mp e.once
    refine ((List.perm_cons_erase hc).append_right _).trans ?_
    exact List.perm_middle.symm.trans (List.perm_append_comm (l₁ := [c]) |>.append_left _)
  rw [step_eq]
  cases hrun : (h.txnAt (context moment b.state.drawn h.ids) c.request).run b.state.db with
  | ok p =>
    obtain ⟨a, db⟩ := p
    have hcall : h.call (context moment b.state.drawn h.ids) c.request b.state.db
        = (.committed a, db) := by simp [Handler.call, hrun]
    simp only [hcall]
    refine ⟨{ m with db, pending := m.pending.erase c, done := m.done ++ [(c.id, a)] },
      e.later.tail ?_, e.fuel, rfl, e.refused, ?_, ?_, ?_, ?_⟩
    · simp only [World.effects, List.mem_append, List.mem_flatMap, List.mem_filterMap,
        Option.map_eq_some_iff]
      exact .inl ⟨c, hmem, _, hx, (a, db), by rw [e.db, hrun]; rfl, rfl⟩
    · simpa [List.filterMap_append, committedOf] using e.done.append_right [(c.id, a)]
    · have := e.pending.erase c
      rw [List.erase_append_left _ hc] at this
      simpa [List.filterMap_append, List.filterMap_cons, failedOf] using this
    · simpa using honce
    · simp only [List.mem_append, List.mem_singleton]
      rintro p (hp | rfl)
      · exact e.known p hp
      · simp
  | error why =>
    have hcall : h.call (context moment b.state.drawn h.ids) c.request b.state.db
        = (.failed (.aborted why), b.state.db) := by simp [Handler.call, hrun]
    simp only [hcall]
    refine ⟨m, e.later, e.fuel, e.db, e.refused, ?_, ?_, ?_, ?_⟩
    · simpa [List.filterMap_append, List.filterMap_cons, committedOf] using e.done
    · refine e.pending.trans (((List.perm_cons_erase hc).append_right _).trans ?_)
      rw [List.filterMap_append, ← List.append_assoc]
      exact (List.perm_append_comm (l₁ := [c]))
    · simpa using honce
    · simp only [List.mem_append, List.mem_singleton]
      rintro p (hp | rfl)
      · exact e.known p hp
      · simp

theorem At.reply {k : Nat} {v m : World Q A} {b : Busy Q A} (e : At h ctxs k v b m) {c : Call Q}
    {result : Result A} (hr : (c, result) ∈ b.ran) :
    ∃ m' ∈ m.answer ⟨c.id, result⟩,
      At h ctxs k m' { b with ran := b.ran.erase (c, result) } m' := by
  have hfuel : m.fuel ≤ k := by
    have : ∀ v m : World Q A, Later h ctxs v m → m.fuel ≤ v.fuel := by
      intro v m hl
      induction hl with
      | refl v => exact Nat.le_refl _
      | head hu _ ih => have := effects_fuel hu; omega
    exact Nat.le_trans (this _ _ e.later) e.fuel
  have hsub : ((b.sent ++ (b.ran.erase (c, result)).map (·.1)).map (·.id)).Nodup :=
    (((List.erase_sublist.map _).append_left _).map _).nodup e.once
  have hknown : ∀ p ∈ b.ran.erase (c, result), p.2 ≠ .unknown :=
    fun p hp => e.known p (List.mem_of_mem_erase hp)
  have hran := List.perm_cons_erase hr
  cases result with
  | committed a =>
    have hd := e.done.trans (hran.filterMap committedOf)
    simp only [List.filterMap_cons, committedOf] at hd
    have hmem : (c.id, a) ∈ m.done := hd.mem_iff.mpr List.mem_cons_self
    refine ⟨{ m with done := m.done.erase (c.id, a) },
      by simp [World.answer, hmem], .refl _, hfuel, e.db, e.refused, ?_, ?_, hsub, hknown⟩
    · simpa using hd.erase (c.id, a)
    · have := e.pending.trans ((hran.filterMap failedOf).append_left b.sent)
      simpa [List.filterMap_cons, failedOf] using this
  | failed why =>
    have hp := e.pending.trans ((hran.filterMap failedOf).append_left b.sent)
    simp only [List.filterMap_cons, failedOf] at hp
    have hmem : c ∈ m.pending := hp.mem_iff.mpr (by simp)
    have hids : (m.pending.map (·.id)).Nodup := by
      refine (e.pending.map _).nodup_iff.mpr (((List.Sublist.append_left ?_ _).map _).nodup e.once)
      generalize b.ran = l
      induction l with
      | nil => exact List.Sublist.refl _
      | cons p l ih =>
        obtain ⟨d, r⟩ := p
        cases r <;> simp only [List.filterMap_cons, failedOf, List.map_cons]
        · exact ih.cons _
        · exact ih.cons_cons _
        · exact ih.cons _
    obtain ⟨d, hd⟩ : ∃ d, m.pending.find? (·.id == c.id) = some d :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨c, hmem, by simp⟩)
    have hdc : d = c := Lanes.eq_of_mem_of_nodup_map hids (List.mem_of_find?_eq_some hd) hmem
      (by simpa using List.find?_some hd)
    subst hdc
    refine ⟨{ m with pending := m.pending.erase d }, by simp [World.answer, e.refused, hd], .refl _,
      Nat.le_trans ?_ hfuel, e.db, e.refused, ?_, ?_, hsub, hknown⟩
    · simp only [World.fuel, List.length_erase_of_mem hmem]
      omega
    · have := e.done.trans (hran.filterMap committedOf)
      simpa [List.filterMap_cons, committedOf] using this
    · have := hp.trans List.perm_middle |>.erase d
      simpa using this
  | unknown => exact absurd rfl (e.known _ hr)

/-! ## The contract -/

theorem run_kept {cfg : Config} {ctx : Call Q → Handler.Ctx h.ids} : ∀ (es : List (Event Q A))
    {b b' : Busy Q A} {s : Db.State Q A} {k : Nat}, b.run h queries es = some b' →
    (∀ p ∈ (runs es).zipIdx b.state.drawn, ctx p.1.1 = context p.1.2 p.2 h.ids) →
    ((b.sent ++ b.ran.map (·.1)).map (·.id) ++ (record es).calls.map (·.id)).Nodup →
    k + (record es).calls.length ≤ cfg.calls_max →
    (∃ v ∈ s.worlds, ∃ m, At h (fun c => [ctx c]) k v b m) →
    (s.run cfg h (fun c => [ctx c]) (record es)).isSome := by
  intro es
  induction es with
  | nil => intros; rfl
  | cons ev es ih =>
    intro b b' s k hrun hctx hnum hmax ⟨v, hv, m, e⟩
    simp only [Busy.run] at hrun
    obtain ⟨b₁, hnext, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    cases ev with
    | call c =>
      simp only [Busy.next, Option.some.injEq] at hnext
      subst hnext
      simp only [record, List.filterMap_cons, Record.calls, List.map_cons, List.length_cons] at hnum hmax
      have hc : c.id ∉ (b.sent ++ b.ran.map (·.1)).map (·.id) := fun hm =>
        (List.nodup_append.mp hnum).2.2 _ hm _ List.mem_cons_self rfl
      refine ih (s := s.observe cfg c) (k := k + 1) hrun hctx ?_ ?_
        ⟨v.send cfg c, List.mem_map.mpr ⟨v, hv, rfl⟩, sentMore c m, ?_⟩
      · refine List.Perm.nodup_iff ?_ |>.mp hnum
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
        refine List.Perm.append_left _ ?_
        exact List.perm_middle
      · simp only [record, Record.calls]
        omega
      · have hsend : v.send cfg c = sentMore c v := by
          have := e.fuel
          simp only [World.fuel] at this
          simp only [World.send, sentMore, show v.pending.length + v.lost.length < cfg.calls_max by omega,
            ↓reduceIte]
        rw [hsend]
        exact e.call hc
    | run c moment =>
      simp only [Busy.next] at hnext
      split at hnext
      · next hc =>
        simp only [Option.some.injEq] at hnext
        subst hnext
        simp only [runs, List.filterMap_cons, List.zipIdx_cons, List.mem_cons, forall_eq_or_imp] at hctx
        obtain ⟨m', e'⟩ := e.run (queries := queries) hc (moment := moment)
          (by simp [hctx.1])
        refine ih hrun ?_ ?_ hmax ⟨v, hv, m', e'⟩
        · rw [step_eq]
          exact hctx.2
        · refine List.Perm.nodup_iff (List.Perm.append_right _ (List.Perm.map _ ?_)) |>.mp hnum
          simp only [List.map_append, List.map_cons, List.map_nil]
          refine ((List.perm_cons_erase hc).append_right _).trans ?_
          exact List.perm_middle.symm.trans (List.perm_append_comm (l₁ := [c]) |>.append_left _)
      · cases hnext
    | reply c result =>
      simp only [Busy.next] at hnext
      split at hnext
      · next hr =>
        simp only [Option.some.injEq] at hnext
        subst hnext
        obtain ⟨m', hm', e'⟩ := e.reply hr
        have hin : m' ∈ List.eraseDups (s.worlds.flatMap fun w =>
            (w.expand h (fun c => [ctx c]) w.fuel).flatMap (·.answer ⟨c.id, result⟩)) :=
          List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨v, hv,
            List.mem_flatMap.mpr ⟨m, e.later.expand, hm'⟩⟩)
        simp only [record, List.filterMap_cons, State.run, State.allow]
        rw [ite_eq_right (by simpa using List.ne_nil_of_mem hin)]
        refine ih hrun hctx ?_ hmax ⟨m', hin, m', e'⟩
        exact (((((List.erase_sublist.map _).append_left _).map _).append_right _)).nodup hnum
      · cases hnext

omit [DecidableEq A] in
/-- The calls run, and those not, are the calls sent. -/
theorem runs_sent [DecidableEq A] : ∀ (es : List (Event Q A)) {b b' : Busy Q A},
    b.run h queries es = some b' →
    ∃ rest, ((runs es).map (·.1) ++ rest).Perm (b.sent ++ (record es).calls) := by
  intro es
  induction es with
  | nil => intro b b' _; exact ⟨b.sent, by simp [runs, record, Record.calls]⟩
  | cons ev es ih =>
    intro b b' hrun
    simp only [Busy.run] at hrun
    obtain ⟨b₁, hnext, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨rest, hrest⟩ := ih hrun
    cases ev with
    | call c =>
      simp only [Busy.next, Option.some.injEq] at hnext
      subst hnext
      exact ⟨rest, by simpa [runs, record, Record.calls] using hrest⟩
    | run c moment =>
      simp only [Busy.next] at hnext
      split at hnext
      · next hc =>
        simp only [Option.some.injEq] at hnext
        subst hnext
        refine ⟨rest, ?_⟩
        simp only [runs, List.filterMap_cons, List.map_cons, List.cons_append]
        exact (hrest.cons c).trans ((List.perm_cons_erase hc).symm.append_right _)
      · cases hnext
    | reply c result =>
      simp only [Busy.next] at hnext
      split at hnext
      · simp only [Option.some.injEq] at hnext
        subst hnext
        exact ⟨rest, by simpa [runs, record, Record.calls] using hrest⟩
      · cases hnext

/-- The context of the call in the list of calls with their numbers. -/
def ctxOf (ids : Nat) (l : List ((Call Q × Moment) × Nat)) (c : Call Q) : Handler.Ctx ids :=
  match l.find? (·.1.1 = c) with
  | some p => context p.1.2 p.2 ids
  | none => {}

omit [DecidableEq A] in
theorem ctxOf_mem {ids : Nat} {l : List ((Call Q × Moment) × Nat)} (hl : (l.map (·.1.1)).Nodup)
    {p : (Call Q × Moment) × Nat} (hp : p ∈ l) : ctxOf ids l p.1.1 = context p.1.2 p.2 ids := by
  obtain ⟨q, hq⟩ : ∃ q, l.find? (·.1.1 = p.1.1) = some q :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨p, hp, by simp⟩)
  have : q = p := Lanes.eq_of_mem_of_nodup_map hl (List.mem_of_find?_eq_some hq) hp
    (by simpa using List.find?_some hq)
  simp [ctxOf, hq, this]

/-- **The store in memory keeps the contract.** Every record of calls sent, run and answered by
any number of tasks and cores at once, numbered apart and few enough for ids of 64 bits, keeps
it from the database the store began with. -/
theorem keeps {start : Db} {es : List (Event Q A)} {b : Busy Q A} (hids : h.ids ≤ block)
    (hrun : ({ state := { db := start } } : Busy Q A).run h queries es = some b)
    (hnum : (record es).Numbered) (hfew : ((record es).calls.length + 8) * block < 2 ^ 63) :
    Keeps h start (record es) := by
  obtain ⟨rest, hperm⟩ := runs_sent es hrun
  simp only [List.nil_append] at hperm
  let l := (runs es ++ rest.map (·, ({} : Moment))).zipIdx
  have hfst : l.map (·.1.1) = (runs es).map (·.1) ++ rest := by
    show ((runs es ++ rest.map (·, ({} : Moment))).zipIdx).map _ = _
    rw [show (fun p : (Call Q × Moment) × Nat => p.1.1) = (·.1) ∘ Prod.fst from rfl, ← List.map_map,
      List.zipIdx_map_fst]
    simp [Function.comp_def]
  have hcalls : (record es).calls.Nodup := 
    (List.pairwise_map.mp hnum).imp fun hne heq => hne (congrArg _ heq)
  have hnodup : (l.map (·.1.1)).Nodup := hfst ▸ hperm.nodup_iff.mpr hcalls
  have hlen : l.length = (record es).calls.length := by
    have := congrArg List.length hfst
    rw [List.length_map] at this
    rw [this, hperm.length_eq]
  refine ⟨ctxOf h.ids l, { calls_max := (record es).calls.length }, ?_, ?_⟩
  · have hflat : (l.map (·.1.1)).flatMap (fun c => (ctxOf h.ids l c).block.toList)
        = (l.map fun p => (p.1.2, p.2)).flatMap fun p => (context p.1 p.2 h.ids).block.toList := by
      rw [List.flatMap_map, List.flatMap_map]
      simp only [List.flatMap_def]
      exact congrArg _ (List.map_congr_left fun p hp => by rw [ctxOf_mem hnodup hp])
    refine ((hfst ▸ hperm).flatMap_right _).nodup_iff.mp ?_
    rw [hflat]
    refine contexts_nodup hids _ ?_ ?_
    · rw [List.map_map]
      show (l.map (·.2)).Nodup
      rw [List.zipIdx_map_snd]
      exact List.nodup_range'
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      have hlt : q.2 < l.length := by
        have := (List.mem_zipIdx hq).2.1
        simpa [l] using this
      refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) hfew
      simp only
      omega
  · refine run_kept (k := 0) es hrun ?_ ?_ (by simp) ⟨_, List.mem_singleton.mpr rfl, { db := start },
      .refl _, by simp [World.fuel], rfl, rfl, by simp, by simp, by simp, by simp⟩
    · intro p hp
      refine ctxOf_mem hnodup ?_
      show p ∈ (runs es ++ rest.map (·, ({} : Moment))).zipIdx
      rw [List.zipIdx_append]
      exact List.mem_append_left _ hp
    · simpa [Record.Numbered] using hnum

/-- **It answers.** A call that was sent can run whenever it is next, and is then answered with
what the model's call gives: committed, unless its transaction aborts. -/
theorem runs_next {b : Busy Q A} {c : Call Q} (hc : c ∈ b.sent) (moment : Moment) :
    ∃ b', b.next h queries (.run c moment) = some b' ∧
      (c, (h.call (context moment b.state.drawn h.ids) c.request b.state.db).1) ∈ b'.ran ∧
      b'.state.db = (h.call (context moment b.state.drawn h.ids) c.request b.state.db).2 := by
  simp only [Busy.next, hc, ↓reduceIte, Option.some.injEq, exists_eq_left']
  exact ⟨by simp [step_eq], by simp [step_eq]⟩

end Memory

end Lanes.Db
