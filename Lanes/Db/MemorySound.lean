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
theorem step_eq (h : Handler Q A) (fits : h.ids ≤ block) (queries : Queries h) (moment : Moment)
    (q : Q) {s : State} (hn : s.next < next_max) :
    step h fits queries moment q s =
      ((h.call (context moment s.next h.ids) q s.db).1,
        { db := (h.call (context moment s.next h.ids) q s.db).2, next := s.next + 1 }) := by
  unfold step
  simp only [hn, ↓reduceIte]
  split
  · next r _ =>
    simp only [Handler.call, r.property, Query.run_txn]
    cases r.val.run s.db <;> rfl
  · rfl

/-- **Past the last number, a call is refused**: answered `unavailable`, with the database as it
was. -/
theorem step_past (h : Handler Q A) (fits : h.ids ≤ block) (queries : Queries h) (moment : Moment)
    (q : Q) {s : State} (hn : ¬ s.next < next_max) :
    step h fits queries moment q s = (.failed .unavailable, { s with next := s.next + 1 }) := by
  unfold step
  simp only [hn, ↓reduceIte]

theorem step_next (h : Handler Q A) (fits : h.ids ≤ block) (queries : Queries h) (moment : Moment)
    (q : Q) (s : State) : (step h fits queries moment q s).2.next = s.next + 1 := by
  by_cases hn : s.next < next_max
  · rw [step_eq _ _ _ _ _ hn]
  · rw [step_past _ _ _ _ _ hn]

/-! ## Ids -/

theorem slot_inj {m n : Nat} (h : slot m = slot n) : m = n := by
  simp only [slot] at h
  omega

theorem slot_lt (n : Nat) : slot n < n + 8 := by
  simp only [slot]
  omega

theorem context_block (moment : Moment) (n ids : Nat) :
    (context moment n ids).block.toList
      = (List.range ids).map fun i => Int64.ofNat (1 + slot n * 256 + i) := by
  apply List.ext_getElem <;> simp [context, Ids.context, first, block]

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) (h : a ≠ b) :
    Int64.ofNat a ≠ Int64.ofNat b := by
  intro he
  have := congrArg Int64.toInt he
  rw [Int64.toInt_ofNat_of_lt ha, Int64.toInt_ofNat_of_lt hb] at this
  omega

theorem id_lt {n ids i : Nat} (hids : ids ≤ block) (hi : i < ids) (hn : n < next_max) :
    1 + slot n * 256 + i < 2 ^ 63 := by
  have := slot_lt n
  simp only [block, next_max] at *
  omega

/-- The ids of contexts numbered apart are all different. -/
theorem contexts_nodup {ids : Nat} (hids : ids ≤ block) : ∀ (l : List (Moment × Nat)),
    (l.map (·.2)).Nodup → (∀ p ∈ l, p.2 < next_max) →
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

variable [DecidableEq Q] [DecidableEq A] (h : Handler Q A) (fits : h.ids ≤ block) (queries : Queries h)

namespace Busy

def next (b : Busy Q A) : Event Q A → Option (Busy Q A)
  | .call c => some { b with sent := b.sent ++ [c] }
  | .run c moment =>
    if c ∈ b.sent then
      let (result, state) := step h fits queries moment c.request b.state
      some { state, sent := b.sent.erase c, ran := b.ran ++ [(c, result)] }
    else none
  | .reply c result =>
    if (c, result) ∈ b.ran then some { b with ran := b.ran.erase (c, result) } else none

def run (b : Busy Q A) : List (Event Q A) → Option (Busy Q A)
  | [] => some b
  | e :: es => (b.next h fits queries e).bind (run · es)

end Busy

def record (es : List (Event Q A)) : Flat Q A := es.filterMap fun
  | .call c => some (.inl c)
  | .run .. => none
  | .reply c result => some (.inr ⟨c.id, result⟩)

/-- The calls run, each with its moment, in the order they ran. -/
def runs (es : List (Event Q A)) : List (Call Q × Moment) := es.filterMap fun
  | .run c moment => some (c, moment)
  | _ => none

/-! ## The run of the contract -/

variable {h fits queries} {ctx : Call Q → Handler.Ctx h.ids}

def committedOf : Call Q × Result A → Option (Nat × A)
  | (c, .committed a) => some (c.id, a)
  | (_, .failed _) | (_, .unknown) => none

def failedOf : Call Q × Result A → Option (Call Q)
  | (c, .failed _) => some c
  | (_, .committed _) | (_, .unknown) => none

/-- The world of the model the store is at, and the aborts so far. -/
structure At (b : Busy Q A) (w : World Q A) (aborts : List (Nat × String)) : Prop where
  db : w.db = b.state.db
  refused : w.refused = []
  done : w.done.Perm (b.ran.filterMap committedOf)
  pending : w.pending.Perm (b.sent ++ b.ran.filterMap failedOf)
  once : ((b.sent ++ b.ran.map (·.1)).map (·.id)).Nodup
  known : ∀ p ∈ b.ran, (∃ a, p.2 = .committed a) ∨ p.2 = .failed .unavailable ∨
    ∃ why, p.2 = .failed (.aborted why) ∧ (p.1.id, why) ∈ aborts

omit [DecidableEq Q] [DecidableEq A] in
theorem At.call {w : World Q A} {aborts : List (Nat × String)} {b : Busy Q A} (e : At b w aborts)
    {c : Call Q} (hc : c.id ∉ (b.sent ++ b.ran.map (·.1)).map (·.id)) :
    At { b with sent := b.sent ++ [c] } { w with pending := w.pending ++ [c] } aborts := by
  refine ⟨e.db, e.refused, e.done, ?_, ?_, e.known⟩
  · refine (e.pending.append_right [c]).trans ?_
    simp only [List.append_assoc]
    exact List.perm_append_comm.append_left b.sent
  · have hperm : ((b.sent ++ [c]) ++ b.ran.map (·.1)).Perm (c :: (b.sent ++ b.ran.map (·.1))) := by
      simp only [List.append_assoc]
      exact List.perm_middle
    exact (hperm.map _).nodup_iff.mpr (List.nodup_cons.mpr ⟨hc, e.once⟩)

theorem At.run {start : Db} {r : Flat Q A} {w : World Q A} {aborts : List (Nat × String)} {b : Busy Q A}
    (hr : Runs h ctx start r w aborts) (e : At b w aborts) {c : Call Q} (hc : c ∈ b.sent)
    {moment : Moment} (hx : ctx c = context moment b.state.next h.ids) :
    ∃ w' aborts', Runs h ctx start r w' aborts' ∧ At
      { state := (step h fits queries moment c.request b.state).2, sent := b.sent.erase c
        ran := b.ran ++ [(c, (step h fits queries moment c.request b.state).1)] } w' aborts' := by
  have hmem : c ∈ w.pending := e.pending.mem_iff.mpr (List.mem_append_left _ hc)
  have honce : ((b.sent.erase c ++ (b.ran.map (·.1) ++ [c])).map (·.id)).Nodup := by
    refine (List.Perm.map _ ?_).nodup_iff.mp e.once
    refine ((List.perm_cons_erase hc).append_right _).trans ?_
    exact List.perm_middle.symm.trans (List.perm_append_comm (l₁ := [c]) |>.append_left _)
  by_cases hn : b.state.next < next_max
  case neg =>
    rw [step_past _ _ _ _ _ hn]
    refine ⟨w, aborts, hr, e.db, e.refused, ?_, ?_, ?_, ?_⟩
    · simpa [List.filterMap_append, List.filterMap_cons, committedOf] using e.done
    · refine e.pending.trans (((List.perm_cons_erase hc).append_right _).trans ?_)
      rw [List.filterMap_append, ← List.append_assoc]
      exact (List.perm_append_comm (l₁ := [c]))
    · simpa using honce
    · simp only [List.mem_append, List.mem_singleton]
      rintro p (hp | rfl)
      · exact e.known p hp
      · exact .inr (.inl rfl)
  rw [step_eq _ _ _ _ _ hn]
  cases hrun : (h.txnAt (context moment b.state.next h.ids) c.request).run b.state.db with
  | ok p =>
    obtain ⟨a, db⟩ := p
    have hcall : h.call (context moment b.state.next h.ids) c.request b.state.db
        = (.committed a, db) := by simp [Handler.call, hrun]
    simp only [hcall]
    refine ⟨{ w with db, pending := w.pending.erase c, done := w.done ++ [(c.id, a)] }, aborts,
      hr.effect ?_, rfl, e.refused, ?_, ?_, ?_, ?_⟩
    · simp only [World.effects, List.mem_append, List.mem_flatMap, List.mem_filterMap,
        Option.map_eq_some_iff]
      exact .inl ⟨c, hmem, _, List.mem_singleton.mpr rfl, (a, db), by rw [hx, e.db, hrun]; rfl, rfl⟩
    · simpa [List.filterMap_append, committedOf] using e.done.append_right [(c.id, a)]
    · have := e.pending.erase c
      rw [List.erase_append_left _ hc] at this
      simpa [List.filterMap_append, List.filterMap_cons, failedOf] using this
    · simpa using honce
    · simp only [List.mem_append, List.mem_singleton]
      rintro p (hp | rfl)
      · exact e.known p hp
      · exact .inl ⟨a, rfl⟩
  | error why =>
    have hcall : h.call (context moment b.state.next h.ids) c.request b.state.db
        = (.failed (.aborted why), b.state.db) := by simp [Handler.call, hrun]
    simp only [hcall]
    refine ⟨w, aborts ++ [(c.id, why)], hr.abort hmem (by rw [hx, e.db]; exact hrun),
      e.db, e.refused, ?_, ?_, ?_, ?_⟩
    · simpa [List.filterMap_append, List.filterMap_cons, committedOf] using e.done
    · refine e.pending.trans (((List.perm_cons_erase hc).append_right _).trans ?_)
      rw [List.filterMap_append, ← List.append_assoc]
      exact (List.perm_append_comm (l₁ := [c]))
    · simpa using honce
    · simp only [List.mem_append, List.mem_singleton]
      rintro p (hp | rfl)
      · exact (e.known p hp).imp_right (Or.imp_right fun ⟨b, hb, hm⟩ => ⟨b, hb, .inl hm⟩)
      · exact .inr (.inr ⟨why, rfl, .inr rfl⟩)

theorem At.reply {w : World Q A} {aborts : List (Nat × String)} {b : Busy Q A} (e : At b w aborts)
    {c : Call Q} {result : Result A} (hr : (c, result) ∈ b.ran) :
    ∃ w' ∈ w.answer ⟨c.id, result⟩, At { b with ran := b.ran.erase (c, result) } w' aborts := by
  have hsub : ((b.sent ++ (b.ran.erase (c, result)).map (·.1)).map (·.id)).Nodup :=
    (((List.erase_sublist.map _).append_left _).map _).nodup e.once
  have hknown := fun p hp => e.known p (List.mem_of_mem_erase (b := (c, result)) hp)
  have hran := List.perm_cons_erase hr
  cases result with
  | committed a =>
    have hd := e.done.trans (hran.filterMap committedOf)
    simp only [List.filterMap_cons, committedOf] at hd
    have hmem : (c.id, a) ∈ w.done := hd.mem_iff.mpr List.mem_cons_self
    refine ⟨{ w with done := w.done.erase (c.id, a) }, by simp [World.answer, hmem],
      e.db, e.refused, ?_, ?_, hsub, hknown⟩
    · simpa using hd.erase (c.id, a)
    · have := e.pending.trans ((hran.filterMap failedOf).append_left b.sent)
      simpa [List.filterMap_cons, failedOf] using this
  | failed why =>
    have hp := e.pending.trans ((hran.filterMap failedOf).append_left b.sent)
    simp only [List.filterMap_cons, failedOf] at hp
    have hmem : c ∈ w.pending := hp.mem_iff.mpr (by simp)
    have hids : (w.pending.map (·.id)).Nodup := by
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
    obtain ⟨d, hd⟩ : ∃ d, w.pending.find? (·.id == c.id) = some d :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨c, hmem, by simp⟩)
    have hdc : d = c := Lanes.eq_of_mem_of_nodup_map hids (List.mem_of_find?_eq_some hd) hmem
      (by simpa using List.find?_some hd)
    subst hdc
    refine ⟨{ w with pending := w.pending.erase d }, by simp [World.answer, e.refused, hd],
      e.db, e.refused, ?_, ?_, hsub, hknown⟩
    · have := e.done.trans (hran.filterMap committedOf)
      simpa [List.filterMap_cons, committedOf] using this
    · have := hp.trans List.perm_middle |>.erase d
      simpa using this
  | unknown => rcases e.known _ hr with ⟨a, ha⟩ | hu | ⟨why, hw, -⟩ <;> contradiction

/-! ## The contract -/

theorem run_kept {start : Db} : ∀ (es : List (Event Q A)) (pre : Flat Q A) {b b' : Busy Q A}
    {w : World Q A} {aborts : List (Nat × String)}, b.run h fits queries es = some b' →
    (∀ p ∈ (runs es).zipIdx b.state.next, ctx p.1.1 = context p.1.2 p.2 h.ids) →
    ((b.sent ++ b.ran.map (·.1)).map (·.id) ++ (record es).calls.map (·.id)).Nodup →
    Runs h ctx start pre w aborts → At b w aborts →
    ∃ w' aborts', Runs h ctx start (pre ++ record es) w' aborts' := by
  intro es
  induction es with
  | nil => intro pre b b' w aborts _ _ _ hr _; exact ⟨w, aborts, by simpa [record] using hr⟩
  | cons ev es ih =>
    intro pre b b' w aborts hrun hctx hnum hr e
    simp only [Busy.run] at hrun
    obtain ⟨b₁, hnext, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    cases ev with
    | call c =>
      simp only [Busy.next, Option.some.injEq] at hnext
      subst hnext
      simp only [record, List.filterMap_cons, Flat.calls, List.map_cons] at hnum
      have hc : c.id ∉ (b.sent ++ b.ran.map (·.1)).map (·.id) := fun hm =>
        (List.nodup_append.mp hnum).2.2 _ hm _ List.mem_cons_self rfl
      have := ih (pre ++ [.inl c]) hrun hctx ?_ (hr.call c) (e.call hc)
      · simpa [record] using this
      · refine List.Perm.nodup_iff ?_ |>.mp hnum
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
        exact List.Perm.append_left _ List.perm_middle
    | run c moment =>
      simp only [Busy.next] at hnext
      split at hnext
      · next hc =>
        simp only [Option.some.injEq] at hnext
        subst hnext
        simp only [runs, List.filterMap_cons, List.zipIdx_cons, List.mem_cons, forall_eq_or_imp] at hctx
        obtain ⟨w', aborts', hr', e'⟩ := e.run (queries := queries) hr hc hctx.1
        refine ih pre hrun ?_ ?_ hr' e'
        · rw [step_next]
          exact hctx.2
        · refine List.Perm.nodup_iff (List.Perm.append_right _ (List.Perm.map _ ?_)) |>.mp hnum
          simp only [List.map_append, List.map_cons, List.map_nil]
          refine ((List.perm_cons_erase hc).append_right _).trans ?_
          exact List.perm_middle.symm.trans (List.perm_append_comm (l₁ := [c]) |>.append_left _)
      · cases hnext
    | reply c result =>
      simp only [Busy.next] at hnext
      split at hnext
      · next hm =>
        simp only [Option.some.injEq] at hnext
        subst hnext
        obtain ⟨w', hw, e'⟩ := e.reply hm
        have := ih (pre ++ [.inr ⟨c.id, result⟩]) hrun hctx ?_ (hr.reply ⟨c.id, result⟩ hw ?_) e'
        · simpa [record] using this
        · exact (((List.erase_sublist.map _).append_left _).map _ |>.append_right _).nodup hnum
        · intro why hwhy
          rcases e.known _ hm with ⟨a, ha⟩ | hu | ⟨v, hv, hin⟩
          · simp only at ha hwhy
            rw [ha] at hwhy
            cases hwhy
          · simp only at hu hwhy
            rw [hu] at hwhy
            cases hwhy
          · simp only at hv hwhy
            rw [hv] at hwhy
            cases hwhy
            exact hin
      · cases hnext

/-- The calls run, and those not, are the calls sent. -/
theorem runs_sent : ∀ (es : List (Event Q A)) {b b' : Busy Q A},
    b.run h fits queries es = some b' →
    ∃ rest, ((runs es).map (·.1) ++ rest).Perm (b.sent ++ (record es).calls) := by
  intro es
  induction es with
  | nil => intro b b' _; exact ⟨b.sent, by simp [runs, record, Flat.calls]⟩
  | cons ev es ih =>
    intro b b' hrun
    simp only [Busy.run] at hrun
    obtain ⟨b₁, hnext, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨rest, hrest⟩ := ih hrun
    cases ev with
    | call c =>
      simp only [Busy.next, Option.some.injEq] at hnext
      subst hnext
      exact ⟨rest, by simpa [runs, record, Flat.calls] using hrest⟩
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
        exact ⟨rest, by simpa [runs, record, Flat.calls] using hrest⟩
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

/-- The calls of a process that begins at `begin` can be numbered from there, so that its contexts
are those of their numbers. -/
theorem process_kept {start : Db} {begin : Nat} {es : List (Event Q A)} {b : Busy Q A}
    (hrun : ({ state := { db := start, next := begin } } : Busy Q A).run h fits queries es = some b)
    (hnum : ((record es).calls.map (·.id)).Nodup) :
    ∃ (number : Call Q → Nat) (moment : Call Q → Moment),
      (∀ c ∈ (record es).calls, begin ≤ number c ∧ number c < begin + (record es).calls.length) ∧
      (∀ c ∈ (record es).calls, ∀ d ∈ (record es).calls, number c = number d → c = d) ∧
      ∀ ctx : Call Q → Handler.Ctx h.ids,
        (∀ c ∈ (record es).calls, ctx c = context (moment c) (number c) h.ids) →
        ∃ w aborts, Runs h ctx start (record es) w aborts := by
  obtain ⟨rest, hperm⟩ := runs_sent es hrun
  simp only [List.nil_append] at hperm
  have hcalls : (record es).calls.Nodup :=
    (List.pairwise_map.mp hnum).imp fun hne heq => hne (congrArg _ heq)
  generalize hl : (runs es ++ rest.map (·, ({} : Moment))).zipIdx begin = l
  have hfst : l.map (·.1.1) = (runs es).map (·.1) ++ rest := by
    rw [← hl, show (fun p : (Call Q × Moment) × Nat => p.1.1) = (·.1) ∘ Prod.fst from rfl, ← List.map_map,
      List.zipIdx_map_fst]
    simp [Function.comp_def]
  have hnodup : (l.map (·.1.1)).Nodup := hfst ▸ hperm.nodup_iff.mpr hcalls
  have hlen : l.length = (record es).calls.length := by
    have := congrArg List.length hfst
    rw [List.length_map] at this
    rw [this, hperm.length_eq]
  have hfind : ∀ p ∈ l, l.find? (·.1.1 = p.1.1) = some p := by
    intro p hp
    obtain ⟨q, hq⟩ : ∃ q, l.find? (·.1.1 = p.1.1) = some q :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨p, hp, by simp⟩)
    rw [hq, Lanes.eq_of_mem_of_nodup_map hnodup (List.mem_of_find?_eq_some hq) hp
      (by simpa using List.find?_some hq)]
  have hin : ∀ c ∈ (record es).calls, ∃ p ∈ l, p.1.1 = c := fun c hc =>
    List.mem_map.mp (hfst ▸ hperm.mem_iff.mpr hc)
  have hsnd : l.map (·.2) = List.range' begin l.length := by
    rw [← hl, List.zipIdx_map_snd]
    simp
  refine ⟨fun c => ((l.find? (·.1.1 = c)).map (·.2)).getD 0,
    fun c => ((l.find? (·.1.1 = c)).map (·.1.2)).getD {}, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨p, hp, rfl⟩ := hin c hc
    have : p.2 ∈ List.range' begin l.length := hsnd ▸ List.mem_map_of_mem hp
    simp only [hfind p hp, Option.map_some, Option.getD_some, ← hlen]
    have := List.mem_range'_1.mp this
    omega
  · intro c hc d hd heq
    obtain ⟨p, hp, rfl⟩ := hin c hc
    obtain ⟨q, hq, rfl⟩ := hin d hd
    simp only [hfind p hp, hfind q hq, Option.map_some, Option.getD_some] at heq
    have hs : (l.map (·.2)).Nodup := hsnd ▸ List.nodup_range'
    rw [Lanes.eq_of_mem_of_nodup_map hs hp hq heq]
  · intro ctx hctx
    refine run_kept (queries := queries) es [] (b := { state := { db := start, next := begin } }) hrun ?_
      (by simpa using hnum) .start ⟨rfl, rfl, by simp, by simp, by simp, by simp⟩
    intro p hp
    have hp' : p ∈ l := by
      rw [← hl, List.zipIdx_append]
      exact List.mem_append_left _ hp
    have hc : p.1.1 ∈ (record es).calls :=
      hperm.mem_iff.mp (hfst ▸ List.mem_map_of_mem (f := fun p => p.1.1) hp')
    rw [hctx _ hc]
    simp only [hfind p hp', Option.map_some, Option.getD_some]

/-- **The store in memory keeps the contract.** A record keeps it when each process's part is one
of calls sent, run and answered by any number of tasks and cores at once, by a handler a block
holds the ids of, from a beginning such that no two processes have numbers in common and each
ends by `next_max`. The contract gives every call ids, one refused past `next_max` too, so the
record must end there. -/
theorem keeps {start : Db} {r : Record Q A} (hnum : r.Numbered)
    (begin : Nat → Nat)
    (hruns : ∀ process, ∃ es b, ({ state := { db := start, next := begin process } } : Busy Q A).run
      h fits queries es = some b ∧ record es = (r.ofProcess process).flat)
    (hapart : ∀ p q, p ≠ q → begin p + (r.ofProcess p).flat.calls.length ≤ begin q ∨
      begin q + (r.ofProcess q).flat.calls.length ≤ begin p)
    (hfew : ∀ p, begin p + (r.ofProcess p).flat.calls.length ≤ next_max) :
    Keeps .process h start r := by
  have hpart : ∀ p, ((r.ofProcess p).flat.calls.map (·.id)).Nodup := fun p =>
    (((List.filter_sublist.map _).filterMap _).map _).nodup hnum
  have hall : ∀ process, ∃ (number : Call Q → Nat) (moment : Call Q → Moment),
      (∀ c ∈ (r.ofProcess process).flat.calls, begin process ≤ number c ∧
        number c < begin process + (r.ofProcess process).flat.calls.length) ∧
      (∀ c ∈ (r.ofProcess process).flat.calls, ∀ d ∈ (r.ofProcess process).flat.calls,
        number c = number d → c = d) ∧
      ∀ ctx : Call Q → Handler.Ctx h.ids,
        (∀ c ∈ (r.ofProcess process).flat.calls, ctx c = context (moment c) (number c) h.ids) →
        ∃ w aborts, Runs h ctx start (r.ofProcess process).flat w aborts := by
    intro process
    obtain ⟨es, b, hrun, hes⟩ := hruns process
    have := process_kept hrun (hes ▸ hpart process)
    rwa [hes] at this
  let number := fun process => (hall process).choose
  let moment := fun process => (hall process).choose_spec.choose
  have spec := fun process => (hall process).choose_spec.choose_spec
  let owner : Call Q → Nat := fun c =>
    ((r.find? fun e => Record.number e.1 e.2 = .inl c).map (·.1.process)).getD 0
  have howner : ∀ c ∈ r.flat.calls, c ∈ (r.ofProcess (owner c)).flat.calls := by
    intro c hc
    obtain ⟨who, e, he, hn⟩ := Record.mem_flat.mp (Flat.mem_calls.mp hc)
    obtain ⟨x, hx⟩ : ∃ x, (r.find? fun e => Record.number e.1 e.2 = .inl c) = some x :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨_, he, by simpa using hn⟩)
    refine Flat.mem_calls.mpr (Record.mem_flat.mpr ⟨x.1, x.2, List.mem_filter.mpr
      ⟨List.mem_of_find?_eq_some hx, ?_⟩, by simpa using List.find?_some hx⟩)
    simp [owner, hx]
  have hunique : ∀ p c, c ∈ (r.ofProcess p).flat.calls → owner c = p := by
    intro p c hc
    obtain ⟨who, e, he, hn⟩ := Record.mem_flat.mp (Flat.mem_calls.mp hc)
    obtain ⟨he, hp⟩ := List.mem_filter.mp he
    have hin : c ∈ r.flat.calls := Flat.mem_calls.mpr (Record.mem_flat.mpr ⟨who, e, he, hn⟩)
    obtain ⟨v, f, hf, hm⟩ := Record.mem_flat.mp (Flat.mem_calls.mp (howner c hin))
    obtain ⟨-, hq⟩ := List.mem_filter.mp hf
    cases e with
    | inr _ => cases hn
    | inl d =>
      cases f with
      | inr _ => cases hm
      | inl g =>
        simp only [Record.number, Sum.inl.injEq] at hn hm
        obtain ⟨hw, -⟩ := Caller.number_inj (congrArg Call.id (hn.trans hm.symm))
        subst hw
        simp only [decide_eq_true_eq] at hp hq
        exact hq.symm.trans hp
  let num : Call Q → Nat := fun c => number (owner c) c
  let ctx : Call Q → Handler.Ctx h.ids := fun c => context (moment (owner c) c) (num c) h.ids
  refine ⟨hnum, ctx, ?_, fun process => ?_⟩
  · have hcalls : r.flat.calls.Nodup :=
      (List.pairwise_map.mp hnum).imp fun hne heq => hne (congrArg _ heq)
    have := contexts_nodup fits (r.flat.calls.map fun c => (moment (owner c) c, num c)) ?_ ?_
    · rw [List.flatMap_map] at this
      exact this
    · rw [List.map_map]
      refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ hcalls)
      intro c d hc hd hne heq
      have hc' := howner c hc
      have hd' := howner d hd
      simp only [Function.comp_apply, num] at heq
      by_cases hp : owner c = owner d
      · rw [← hp] at heq hd'
        exact hne ((spec (owner c)).2.1 c hc' d hd' heq)
      · have h₁ := (spec (owner c)).1 c hc'
        have h₂ := (spec (owner d)).1 d hd'
        have := hapart _ _ hp
        simp only [number] at heq
        omega
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      have := (spec (owner c)).1 c (howner c hc)
      have := hfew (owner c)
      simp only [num, number]
      omega
  · refine (spec process).2.2 ctx fun c hc => ?_
    simp only [ctx, num, hunique process c hc]
    rfl

/-- **It answers.** A call that was sent can run whenever it is next, and, below the last
number, is then answered with what the model's call gives: committed, unless its transaction
aborts. -/
theorem runs_next {b : Busy Q A} {c : Call Q} (hc : c ∈ b.sent) (moment : Moment)
    (hn : b.state.next < next_max) :
    ∃ b', b.next h fits queries (.run c moment) = some b' ∧
      (c, (h.call (context moment b.state.next h.ids) c.request b.state.db).1) ∈ b'.ran ∧
      b'.state.db = (h.call (context moment b.state.next h.ids) c.request b.state.db).2 := by
  simp only [Busy.next, hc, ↓reduceIte, Option.some.injEq, exists_eq_left']
  exact ⟨by simp [step_eq _ _ _ _ _ hn], by simp [step_eq _ _ _ _ _ hn]⟩

end Memory

namespace Memory

/-! ## The tables of the programs started -/

theorem holds_append (db : Db) (more : List (String × List Row)) (name : String) :
    ({ tables := db.tables ++ more } : Db).holds name = (db.holds name || more.any (·.1 == name)) := by
  simp [Db.holds, List.any_append]

theorem rows_append (db : Db) (names : List String) (name : String) :
    ({ tables := db.tables ++ names.map (·, []) } : Db).rows name = db.rows name := by
  unfold Db.rows
  rw [List.lookup_append]
  cases h : db.tables.lookup name with
  | some _ => rfl
  | none =>
    simp only [Option.none_or]
    induction names with
    | nil => rfl
    | cons n names ih =>
      simp only [List.map_cons, List.lookup_cons]
      split <;> simp_all

theorem step_holds (h : Handler Q A) (fits : h.ids ≤ block) (queries : Queries h) (moment : Moment)
    (q : Q) (s : State) (name : String) :
    (step h fits queries moment q s).2.db.holds name = s.db.holds name := by
  by_cases hn : s.next < next_max
  · rw [step_eq _ _ _ _ _ hn]
    simp only [Handler.call]
    split
    · next hrun => exact Txn.run_holds _ hrun name
    · rfl
  · rw [step_past _ _ _ _ _ hn]

namespace Held

/-- Every table the store has taken is one its database holds. -/
def Tabled (held : Held) : Prop := ∀ u ∈ held.tables, held.state.db.holds u.name = true

/-- **A program's tables are taken, or it is refused.** When `declare` finds no problem, the
database holds every table of the program, those it held hold the rows they held, and the
numbers of calls go on as they were. -/
theorem declare_holds {schema : Schema} {held held' : Held} (htab : held.Tabled)
    (h : declare schema held = ([], held')) :
    held'.Tabled ∧ (∀ t ∈ schema, held'.state.db.holds t.name = true) ∧
      (∀ name, held'.state.db.rows name = held.state.db.rows name) ∧
      held'.state.next = held.state.next := by
  unfold declare at h
  dsimp only at h
  split at h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have hmem : ∀ t ∈ schema, ({ tables := held.state.db.tables ++ ((schema.filter fun t =>
        !held.tables.any (·.name == t.name)).map (·.name)).eraseDups.map (·, []) } : Db).holds
        t.name = true := by
      intro t ht
      rw [holds_append]
      by_cases hin : held.tables.any (·.name == t.name) = true
      · obtain ⟨u, hu, hname⟩ := List.any_eq_true.mp hin
        have := htab u hu
        rw [beq_iff_eq] at hname
        rw [← hname, this, Bool.true_or]
      · refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨(t.name, []), ?_, by simp⟩))
        refine List.mem_map.mpr ⟨t.name, List.mem_eraseDups.mpr ?_, rfl⟩
        exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, by simpa using hin⟩, rfl⟩
    refine ⟨fun u hu => ?_, hmem, fun name => rows_append _ _ name, rfl⟩
    rcases List.mem_append.mp hu with hu | hu
    · rw [holds_append, htab u hu, Bool.true_or]
    · exact hmem u (List.mem_filter.mp hu).1
  · rename_i hne
    simp only [Prod.mk.injEq] at h
    exact absurd (by rw [h.1]; rfl) hne

/-- **A table held otherwise is refused**, and the store is left as it was. -/
theorem declare_refuses {schema : Schema} {t : Table} (ht : t ∈ schema) (held : Held) {why : String}
    (hwhy : refusal held.tables t = some why) :
    why ∈ (declare schema held).1 ∧ (declare schema held).2 = held := by
  have hin : why ∈ schema.filterMap (refusal held.tables) := List.mem_filterMap.mpr ⟨t, ht, hwhy⟩
  have hne : (schema.filterMap (refusal held.tables)).isEmpty = false := by
    cases hl : schema.filterMap (refusal held.tables) with
    | nil => simp [hl] at hin
    | cons _ _ => rfl
  unfold declare
  dsimp only
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  exact ⟨hin, trivial⟩

/-- A table of a name the store holds is refused exactly when its columns or its key differ. -/
theorem refusal_none {held : Schema} {t u : Table} (hu : held.find? (·.name == t.name) = some u) :
    refusal held t = none ↔ u.columns = t.columns ∧ u.columns.take u.key = t.columns.take t.key := by
  unfold refusal
  rw [hu]
  dsimp only
  split
  · next hc =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨fun _ => hc, fun _ => rfl⟩
  · next hc =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨fun h => (nomatch h), fun h => absurd h hc⟩

/-- **A call is a step**, and leaves the tables taken as they were. -/
theorem call_eq (handler : Handler Q A) (fits : handler.ids ≤ block) (queries : Queries handler)
    (moment : Moment) (q : Q) (held : Held) :
    held.call handler fits queries moment q =
      ((step handler fits queries moment q held.state).1,
        { held with state := (step handler fits queries moment q held.state).2 }) := by
  unfold call
  rfl

theorem call_tabled (handler : Handler Q A) (fits : handler.ids ≤ block) (queries : Queries handler)
    (moment : Moment) (q : Q) {held : Held} (htab : held.Tabled) :
    (held.call handler fits queries moment q).2.Tabled := by
  intro u hu
  rw [call_eq] at hu ⊢
  rw [step_holds]
  exact htab u hu

end Held

end Memory

end Lanes.Db
