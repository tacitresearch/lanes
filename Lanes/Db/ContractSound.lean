/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Contract
public import Lanes.Db.Sound

/-! What the contract of a store gives an application, and that it is the model's. -/

@[expose] public section

namespace Lanes.Db

variable {Q A : Type}

/-! ## Numbers -/

theorem pair_inj {a b c d : Nat} (h : pair a b = pair c d) : a = c ∧ b = d := by
  simp only [pair] at h
  have key : ∀ {s t x y : Nat}, x ≤ s → s < t → s * s + x ≠ t * t + y := by
    intro s t x y hx hst he
    have := Nat.mul_le_mul (Nat.succ_le_of_lt hst) (Nat.succ_le_of_lt hst)
    simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at this
    omega
  have hsum : a + b = c + d := by
    rcases Nat.lt_trichotomy (a + b) (c + d) with hlt | heq | hlt
    · exact absurd h (key (Nat.le_add_right a b) hlt)
    · exact heq
    · exact absurd h.symm (key (Nat.le_add_right c d) hlt)
  rw [hsum] at h
  omega

theorem Caller.number_inj {w v : Caller} {a b : Nat} (h : w.number a = v.number b) : w = v ∧ a = b := by
  obtain ⟨hw, hid⟩ := pair_inj h
  obtain ⟨hp, hi⟩ := pair_inj hw
  cases w; cases v
  simp_all

theorem Flat.mem_calls {r : Flat Q A} {c : Call Q} : c ∈ r.calls ↔ .inl c ∈ r := by
  simp only [Flat.calls, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hc⟩
    cases e with
    | inl d => simp only [Option.some.injEq] at hc; exact hc ▸ he
    | inr _ => cases hc
  · exact fun h => ⟨_, h, rfl⟩

theorem Flat.calls_append (r r' : Flat Q A) : Flat.calls (r ++ r') = r.calls ++ r'.calls :=
  List.filterMap_append

/-- **Callers are put together**: however the parts of a record interleave, its calls are numbered
apart once each caller numbers its own apart. -/
theorem Record.numbered (r : Record Q A) (h : ∀ who, ((r.ofCaller who).calls.map (·.id)).Nodup) :
    r.Numbered := by
  induction r with
  | nil => simp [Record.Numbered, Record.flat, Flat.calls]
  | cons e r ih =>
    obtain ⟨who, e⟩ := e
    have hr : Record.Numbered r := ih fun v => by
      refine List.Nodup.sublist (List.Sublist.map _ ?_) (h v)
      simp only [Record.ofCaller, Flat.calls]
      exact (((List.sublist_cons_self ..).filter _).map _).filterMap _
    cases e with
    | inr p => simpa [Record.Numbered, Record.flat, Flat.calls, Record.number] using hr
    | inl c =>
      simp only [Record.Numbered, Record.flat, Flat.calls, List.map_cons, Record.number,
        List.filterMap_cons, List.nodup_cons] at hr ⊢
      refine ⟨fun hm => ?_, hr⟩
      obtain ⟨d, hd, hid⟩ := List.mem_map.mp hm
      obtain ⟨⟨v, e⟩, he, hed⟩ := List.mem_map.mp (Flat.mem_calls.mp hd)
      cases e with
      | inr p => cases hed
      | inl f =>
        simp only [Sum.inl.injEq] at hed
        subst hed
        obtain ⟨rfl, hfc⟩ := Caller.number_inj hid
        have := h v
        simp only [Record.ofCaller, List.filter_cons, decide_true, ↓reduceIte, List.map_cons, Flat.calls,
          List.filterMap_cons, List.nodup_cons] at this
        refine this.1 (List.mem_map.mpr ⟨f, ?_, hfc⟩)
        exact Flat.mem_calls.mpr (List.mem_map.mpr ⟨(v, .inl f), List.mem_filter.mpr ⟨he, by simp⟩, rfl⟩)

/-! ## One at a time -/

/-- One transaction after another, each a call's at its context: from `db`, with these answers,
to the last database. -/
inductive Serial (h : Handler Q A) (ctx : Call Q → Handler.Ctx h.ids) (db : Db) :
    List (Call Q × A) → Db → Prop where
  | nil : Serial h ctx db [] db
  | snoc {order : List (Call Q × A)} {db₁ db₂ : Db} (c : Call Q) (a : A) :
      Serial h ctx db order db₁ → (h.txnAt (ctx c) c.request).run db₁ = .ok (a, db₂) →
      Serial h ctx db (order ++ [(c, a)]) db₂

theorem Serial.invariant {h : Handler Q A} {ctx : Call Q → Handler.Ctx h.ids} {start db : Db}
    {order : List (Call Q × A)} {I : Db → Prop} (hs : Serial h ctx start order db) (hstart : I start)
    (hI : Preserves h I) : I db := by
  induction hs with
  | nil => exact hstart
  | snoc c a _ hrun ih => exact hI _ _ _ _ _ ih hrun

theorem Serial.ran {h : Handler Q A} {ctx : Call Q → Handler.Ctx h.ids} {start db : Db}
    {order : List (Call Q × A)} {I : Db → Prop} (hs : Serial h ctx start order db) (hstart : I start)
    (hI : Preserves h I) {c : Call Q} {a : A} (hc : (c, a) ∈ order) :
    ∃ db₁ db₂, I db₁ ∧ (h.txnAt (ctx c) c.request).run db₁ = .ok (a, db₂) ∧ I db₂ := by
  induction hs with
  | nil => cases hc
  | snoc d b hs hrun ih =>
    rcases List.mem_append.mp hc with hc | hc
    · exact ih hc
    · cases List.mem_singleton.mp hc
      exact ⟨_, _, hs.invariant hstart hI, hrun, hI _ _ _ _ _ (hs.invariant hstart hI) hrun⟩

/-- What an order of some of a record's calls, from `start` to `db`, is to the record. -/
structure Orders (h : Handler Q A) (ctx : Call Q → Handler.Ctx h.ids) (start : Db) (r : Flat Q A)
    (order : List (Call Q × A)) (db : Db) : Prop where
  serial : Serial h ctx start order db
  once : (order.map (·.1.id)).Nodup
  /-- In real time: whatever had been sent and answered at some point, some first part of the
  order has only calls sent by then, and every call answered committed by then. -/
  time : ∀ r₁, r₁ <+: r → ∃ part, part <+: order ∧ (∀ c ∈ part.map (·.1), .inl c ∈ r₁) ∧
    ∀ id a, .inr ⟨id, .committed a⟩ ∈ r₁ → ∃ c, (c, a) ∈ part ∧ c.id = id
  failed : ∀ id why, .inr ⟨id, .failed why⟩ ∈ r → id ∉ order.map (·.1.id)
  /-- A call answered aborted aborts so on the database some first part of the order leaves. -/
  aborted : ∀ id why, .inr ⟨id, .failed (.aborted why)⟩ ∈ r → ∃ c part db₁, .inl c ∈ r ∧ c.id = id ∧
    part <+: order ∧ Serial h ctx start part db₁ ∧ (h.txnAt (ctx c) c.request).run db₁ = .error why

variable [DecidableEq Q] [DecidableEq A] {h : Handler Q A} {ctx : Call Q → Handler.Ctx h.ids} {start : Db}

/-- What the run knows: each call is in one place, and those that took effect are in `order`. -/
structure Explains (h : Handler Q A) (ctx : Call Q → Handler.Ctx h.ids) (start : Db)
    (r : Flat Q A) (w : World Q A) (aborts : List (Nat × String)) (order : List (Call Q × A)) : Prop where
  serial : Serial h ctx start order w.db
  refused : w.refused = []
  sent : ∀ c, c ∈ order.map (·.1) ++ (w.pending ++ w.lost) → .inl c ∈ r
  once : ((order.map (·.1) ++ (w.pending ++ w.lost)).map (·.id)).Nodup
  done : ∀ id a, (id, a) ∈ w.done → ∃ c, (c, a) ∈ order ∧ c.id = id
  time : ∀ r₁, r₁ <+: r → ∃ part, part <+: order ∧ (∀ c ∈ part.map (·.1), .inl c ∈ r₁) ∧
    ∀ id a, .inr ⟨id, .committed a⟩ ∈ r₁ → ∃ c, (c, a) ∈ part ∧ c.id = id
  failed : ∀ id why, .inr ⟨id, .failed why⟩ ∈ r →
    id ∉ (order.map (·.1) ++ (w.pending ++ w.lost)).map (·.id) ∧ ∃ c, .inl c ∈ r ∧ c.id = id
  seen : ∀ id why, (id, why) ∈ aborts → ∃ c part db₁, .inl c ∈ r ∧ c.id = id ∧
    part <+: order ∧ Serial h ctx start part db₁ ∧ (h.txnAt (ctx c) c.request).run db₁ = .error why
  aborted : ∀ id why, .inr ⟨id, .failed (.aborted why)⟩ ∈ r → (id, why) ∈ aborts

namespace Explains

variable {r : Flat Q A} {w : World Q A} {seen : List (Nat × String)} {order : List (Call Q × A)}

omit [DecidableEq Q] [DecidableEq A] in
/-- After one more event, what is said of every first part of the record. -/
theorem time_snoc (e : Explains h ctx start r w seen order) {x : Call Q ⊕ Reply A}
    (hx : ∀ id a, x = .inr ⟨id, .committed a⟩ → ∃ c, (c, a) ∈ order ∧ c.id = id) :
    ∀ r₁, r₁ <+: r ++ [x] → ∃ part, part <+: order ∧ (∀ c ∈ part.map (·.1), .inl c ∈ r₁) ∧
      ∀ id a, .inr ⟨id, .committed a⟩ ∈ r₁ → ∃ c, (c, a) ∈ part ∧ c.id = id := by
  intro r₁ hr
  rcases List.prefix_concat_iff.mp hr with rfl | hr
  · obtain ⟨part, hpart, -, hcom⟩ := e.time r (List.prefix_refl r)
    refine ⟨order, List.prefix_refl _, fun c hc =>
      List.mem_append_left _ (e.sent c (List.mem_append_left _ hc)), fun id a hm => ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨c, hc, hid⟩ := hcom id a hm
      exact ⟨c, hpart.subset hc, hid⟩
    · exact hx id a (List.mem_singleton.mp hm).symm
  · exact e.time r₁ hr

omit [DecidableEq Q] [DecidableEq A] in
theorem call (e : Explains h ctx start r w seen order) {c : Call Q} (hc : c.id ∉ r.calls.map (·.id)) :
    Explains h ctx start (r ++ [.inl c]) { w with pending := w.pending ++ [c] } seen order := by
  have hnew : ∀ d, .inl d ∈ r → d.id ≠ c.id := fun d hd heq =>
    hc (List.mem_map.mpr ⟨d, Flat.mem_calls.mpr hd, heq⟩)
  have hperm : (order.map (·.1) ++ ((w.pending ++ [c]) ++ w.lost)).Perm
      (c :: (order.map (·.1) ++ (w.pending ++ w.lost))) := by
    rw [List.append_assoc]
    exact (List.perm_middle.append_left _).trans List.perm_middle
  have hmem : ∀ id, id ∈ (order.map (·.1) ++ ((w.pending ++ [c]) ++ w.lost)).map (·.id) →
      id = c.id ∨ id ∈ (order.map (·.1) ++ (w.pending ++ w.lost)).map (·.id) := fun id hm =>
    List.mem_cons.mp ((hperm.map _).mem_iff.mp hm)
  refine ⟨e.serial, e.refused, ?_, ?_, e.done, e.time_snoc (by simp), ?_, ?_, ?_⟩
  · intro d hd
    rcases List.mem_cons.mp (hperm.mem_iff.mp hd) with rfl | hd
    · simp
    · exact List.mem_append_left _ (e.sent d hd)
  · refine (hperm.map _).nodup_iff.mpr (List.nodup_cons.mpr ⟨fun hm => ?_, e.once⟩)
    obtain ⟨d, hd, hid⟩ := List.mem_map.mp hm
    exact hnew d (e.sent d hd) hid
  · intro id why hf
    obtain ⟨hn, d, hd, hid⟩ := e.failed id why (by simpa using hf)
    refine ⟨fun hm => ?_, d, List.mem_append_left _ hd, hid⟩
    rcases hmem id hm with heq | hm
    · exact hnew d hd (hid.trans heq)
    · exact hn hm
  · intro id why hm
    obtain ⟨d, part, db, hd, hrest⟩ := e.seen id why hm
    exact ⟨d, part, db, List.mem_append_left _ hd, hrest⟩
  · exact fun id why hm => e.aborted id why (by simpa using hm)

omit [DecidableEq Q] [DecidableEq A] in
theorem took (e : Explains h ctx start r w seen order) {w' : World Q A} {c : Call Q} {a : A}
    (hrun : (h.txnAt (ctx c) c.request).run w.db = .ok (a, w'.db))
    (hcalls : (c :: (w'.pending ++ w'.lost)).Perm (w.pending ++ w.lost))
    (hdone : w'.done = w.done ++ [(c.id, a)] ∨ w'.done = w.done) (hrefused : w'.refused = w.refused) :
    Explains h ctx start r w' seen (order ++ [(c, a)]) := by
  have hperm : ((order ++ [(c, a)]).map (·.1) ++ (w'.pending ++ w'.lost)).Perm
      (order.map (·.1) ++ (w.pending ++ w.lost)) := by
    rw [List.map_append, List.append_assoc]
    exact hcalls.append_left _
  have hmore : order <+: order ++ [(c, a)] := List.prefix_append ..
  refine ⟨.snoc c a e.serial hrun, hrefused ▸ e.refused, fun d hd => e.sent d (hperm.mem_iff.mp hd),
    (hperm.map _).nodup_iff.mpr e.once, ?_, ?_, ?_, ?_, e.aborted⟩
  · intro id b hm
    have : (id, b) ∈ w.done ∨ (id, b) = (c.id, a) := by
      rcases hdone with hd | hd <;> rw [hd] at hm
      · simpa using hm
      · exact .inl hm
    rcases this with hm | heq
    · obtain ⟨d, hd, hid⟩ := e.done id b hm
      exact ⟨d, List.mem_append_left _ hd, hid⟩
    · cases heq
      exact ⟨c, by simp, rfl⟩
  · intro r₁ hr
    obtain ⟨part, hpart, hrest⟩ := e.time r₁ hr
    exact ⟨part, hpart.trans hmore, hrest⟩
  · exact fun id why hf => ⟨fun hm => (e.failed id why hf).1 ((hperm.map _).mem_iff.mp hm),
      (e.failed id why hf).2⟩
  · intro id why hm
    obtain ⟨d, part, db, hd, hid, hpart, hrest⟩ := e.seen id why hm
    exact ⟨d, part, db, hd, hid, hpart.trans hmore, hrest⟩

omit [DecidableEq A] in
theorem effect (e : Explains h ctx start r w seen order) {w' : World Q A}
    (hw : w' ∈ w.effects h (fun c => [ctx c])) : ∃ order', Explains h ctx start r w' seen order' := by
  simp only [World.effects, List.mem_append, List.mem_flatMap, List.mem_filterMap, List.mem_singleton,
    Option.map_eq_some_iff] at hw
  rcases hw with ⟨c, hc, x, rfl, ⟨a, db⟩, hrun, rfl⟩ | ⟨c, hc, x, rfl, ⟨a, db⟩, hrun, rfl⟩
  · refine ⟨_, e.took (c := c) (a := a) ?_ ?_ (.inl rfl) rfl⟩
    · cases hr : (h.txnAt (ctx c) c.request).run w.db <;> simp_all [Except.toOption]
    · exact (List.perm_cons_erase hc).symm.append_right w.lost
  · refine ⟨_, e.took (c := c) (a := a) ?_ ?_ (.inr rfl) rfl⟩
    · cases hr : (h.txnAt (ctx c) c.request).run w.db <;> simp_all [Except.toOption]
    · exact List.perm_middle.symm.trans ((List.perm_cons_erase hc).symm.append_left w.pending)

omit [DecidableEq Q] [DecidableEq A] in
theorem abort (e : Explains h ctx start r w seen order) {c : Call Q} {why : String}
    (hc : c ∈ w.pending) (hrun : (h.txnAt (ctx c) c.request).run w.db = .error why) :
    Explains h ctx start r w (seen ++ [(c.id, why)]) order := by
  refine ⟨e.serial, e.refused, e.sent, e.once, e.done, e.time, e.failed, ?_,
    fun id b hm => List.mem_append_left _ (e.aborted id b hm)⟩
  intro id b hm
  rcases List.mem_append.mp hm with hm | hm
  · exact e.seen id b hm
  · cases List.mem_singleton.mp hm
    exact ⟨c, order, w.db, e.sent c (by simp [hc]), rfl, List.prefix_refl _, e.serial, hrun⟩

omit [DecidableEq Q] [DecidableEq A] in
/-- A reply that leaves the calls outstanding, but for `gone`. -/
theorem replied (e : Explains h ctx start r w seen order) {w' : World Q A} {p : Reply A}
    (hdb : w'.db = w.db) (gone : List (Call Q))
    (hcalls : (w'.pending ++ w'.lost ++ gone).Perm (w.pending ++ w.lost))
    (hdone : ∀ d ∈ w'.done, d ∈ w.done) (hrefused : w'.refused = w.refused)
    (hcommitted : ∀ a, p.result = .committed a → (p.id, a) ∈ w.done)
    (hfailed : ∀ why, p.result = .failed why → ∃ c ∈ gone, c.id = p.id)
    (haborted : ∀ why, p.result = .failed (.aborted why) → (p.id, why) ∈ seen) :
    Explains h ctx start (r ++ [.inr p]) w' seen order := by
  have hall := (hcalls.append_left (order.map (·.1)))
  rw [← List.append_assoc] at hall
  have hids : ∀ id, id ∈ (order.map (·.1) ++ (w'.pending ++ w'.lost)).map (·.id) →
      id ∈ (order.map (·.1) ++ (w.pending ++ w.lost)).map (·.id) := fun id hm =>
    (hall.map _).mem_iff.mp (by rw [List.map_append]; exact List.mem_append_left _ hm)
  refine ⟨hdb ▸ e.serial, hrefused ▸ e.refused, ?_, ?_, fun id a hm => e.done id a (hdone _ hm),
    e.time_snoc ?_, ?_, ?_, ?_⟩
  · exact fun d hd => List.mem_append_left _ (e.sent d (hall.mem_iff.mp (List.mem_append_left _ hd)))
  · exact ((List.sublist_append_left _ gone).map _).nodup ((hall.map _).nodup_iff.mpr e.once)
  · intro id a hx
    cases hx
    exact e.done _ a (hcommitted a rfl)
  · intro id why hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨hn, c, hc, hid⟩ := e.failed id why hm
      exact ⟨fun hin => hn (hids id hin), c, List.mem_append_left _ hc, hid⟩
    · simp only [List.mem_singleton, Sum.inr.injEq] at hm
      subst hm
      obtain ⟨c, hc, hid⟩ := hfailed why rfl
      refine ⟨fun hin => ?_, c, List.mem_append_left _
        (e.sent c (hall.mem_iff.mp (List.mem_append_right _ hc))), hid⟩
      have hnd := (hall.map (·.id)).nodup_iff.mpr e.once
      rw [List.map_append] at hnd
      exact (List.nodup_append.mp hnd).2.2 _ hin _ (List.mem_map.mpr ⟨c, hc, rfl⟩) hid.symm
  · intro id why hm
    obtain ⟨d, part, db, hd, hrest⟩ := e.seen id why hm
    exact ⟨d, part, db, List.mem_append_left _ hd, hrest⟩
  · intro id why hm
    rcases List.mem_append.mp hm with hm | hm
    · exact e.aborted id why hm
    · simp only [List.mem_singleton, Sum.inr.injEq] at hm
      subst hm
      exact haborted why rfl

theorem reply (e : Explains h ctx start r w seen order) {w' : World Q A} {p : Reply A}
    (hw : w' ∈ w.answer p) (haborted : ∀ why, p.result = .failed (.aborted why) → (p.id, why) ∈ seen) :
    Explains h ctx start (r ++ [.inr p]) w' seen order := by
  obtain ⟨id, result⟩ := p
  have hsame : (w.pending ++ w.lost ++ []).Perm (w.pending ++ w.lost) := by simp
  have hgone : ∀ c ∈ w.pending, (w.pending.erase c ++ w.lost ++ [c]).Perm (w.pending ++ w.lost) :=
    fun c hc => List.perm_append_comm.trans ((List.perm_cons_erase hc).symm.append_right w.lost)
  cases result with
  | committed a =>
    obtain ⟨hdone, -⟩ := World.answer_committed hw
    simp only [World.answer, List.contains_iff_mem.mpr hdone, ↓reduceIte, List.mem_singleton] at hw
    subst hw
    refine e.replied rfl [] hsame (fun _ => List.mem_of_mem_erase) rfl ?_ (by simp) (by simp)
    intro b hb
    cases hb
    exact hdone
  | failed why =>
    simp only [World.answer, e.refused, List.contains_nil, Bool.false_eq_true, ↓reduceIte] at hw
    split at hw
    · next c hf =>
      have hcid : c.id = id := by simpa using List.find?_some hf
      simp only [List.mem_singleton] at hw
      subst hw
      exact e.replied rfl [c] (hgone c (List.mem_of_find?_eq_some hf)) (fun _ hm => hm) e.refused.symm (by simp)
        (fun _ _ => ⟨c, List.mem_singleton.mpr rfl, hcid⟩) haborted
    · cases hw
  | unknown =>
    simp only [World.answer, e.refused] at hw
    split at hw
    · next c hf =>
      simp only [List.mem_singleton] at hw
      subst hw
      refine e.replied rfl [] ?_ (fun _ hm => hm) e.refused.symm (by simp) (by simp) (by simp)
      rw [List.append_nil, ← List.append_assoc]
      exact hgone c (List.mem_of_find?_eq_some hf)
    · simp only [List.mem_singleton] at hw
      subst hw
      exact e.replied rfl [] hsame (fun _ => List.mem_of_mem_erase) e.refused.symm (by simp) (by simp)
        (by simp)
    · simp at hw

end Explains

theorem Runs.explains {r : Flat Q A} {w : World Q A} {seen : List (Nat × String)}
    (hr : Runs h ctx start r w seen) (hnum : (r.calls.map (·.id)).Nodup) :
    ∃ order, Explains h ctx start r w seen order := by
  induction hr with
  | start =>
    refine ⟨[], .nil, rfl, by simp, by simp, by simp, ?_, by simp, by simp, by simp⟩
    intro r₁ hr₁
    obtain rfl := List.prefix_nil.mp hr₁
    exact ⟨[], List.prefix_refl _, by simp, by simp⟩
  | call c _ ih =>
    rw [Flat.calls_append, List.map_append] at hnum
    obtain ⟨hn, -, hdis⟩ := List.nodup_append.mp hnum
    obtain ⟨order, e⟩ := ih hn
    exact ⟨order, e.call fun hc => hdis _ hc c.id (by simp [Flat.calls]) rfl⟩
  | effect _ hw ih =>
    obtain ⟨_, e⟩ := ih hnum
    exact e.effect hw
  | abort _ hc hrun ih =>
    obtain ⟨order, e⟩ := ih hnum
    exact ⟨order, e.abort hc hrun⟩
  | reply p _ hw ha ih =>
    rw [Flat.calls_append, List.map_append] at hnum
    obtain ⟨order, e⟩ := ih (List.nodup_append.mp hnum).1
    exact ⟨order, e.reply hw ha⟩

/-- **Serializable, in real time, and all or nothing.** -/
theorem Runs.orders {r : Flat Q A} {w : World Q A} {seen : List (Nat × String)}
    (hr : Runs h ctx start r w seen) (hnum : (r.calls.map (·.id)).Nodup) :
    ∃ order, Orders h ctx start r order w.db := by
  obtain ⟨order, e⟩ := hr.explains hnum
  have hids : ∀ id, id ∈ order.map (·.1.id) →
      id ∈ (order.map (·.1) ++ (w.pending ++ w.lost)).map (·.id) := by
    intro id hid
    rw [List.map_append, List.map_map]
    exact List.mem_append_left _ hid
  refine ⟨order, e.serial, ?_, e.time, fun id why hf hid => (e.failed id why hf).1 (hids id hid),
    fun id why hm => e.seen id why (e.aborted id why hm)⟩
  have := e.once
  rw [List.map_append, List.map_map] at this
  exact (List.nodup_append.mp this).1

/-- **An invariant every transaction keeps holds in every database the store may come to**, of any
record of any callers: a call that takes effect later is a run too. -/
theorem Runs.invariant {r : Flat Q A} {w : World Q A} {seen : List (Nat × String)} {I : Db → Prop}
    (hr : Runs h ctx start r w seen) (hstart : I start) (hI : Preserves h I) : I w.db := by
  induction hr with
  | start => exact hstart
  | call _ _ ih | abort _ _ _ ih => exact ih
  | effect _ hw ih => exact World.effects_inv hI _ ih _ hw
  | reply p _ hw _ ih => exact World.answer_db _ p _ hw ▸ ih

/-! ## A whole record -/

omit [DecidableEq Q] [DecidableEq A] in
theorem Record.mem_flat {r : Record Q A} {x : Call Q ⊕ Reply A} :
    x ∈ r.flat ↔ ∃ who e, (who, e) ∈ r ∧ Record.number who e = x := by
  simp [Record.flat]

/-- The one run of a durable store, or of the process of a caller. -/
theorem Keeps.runs {lifetime : Lifetime} {r : Record Q A} (hk : Keeps lifetime h start r)
    (process : Nat) : ∃ part : Record Q A, part.Sublist r ∧ (∀ e ∈ r, e.1.process = process → e ∈ part) ∧
      ∃ ctx w seen, FreshIds h ctx r ∧ Runs h ctx start part.flat w seen ∧
        (part.flat.calls.map (·.id)).Nodup := by
  obtain ⟨hnum, ctx, hfresh, hruns⟩ := hk
  cases lifetime with
  | durable =>
    obtain ⟨w, seen, hr⟩ := hruns
    exact ⟨r, List.Sublist.refl _, fun _ he _ => he, ctx, w, seen, hfresh, hr, hnum⟩
  | process =>
    obtain ⟨w, seen, hr⟩ := hruns process
    have hsub : (r.ofProcess process).Sublist r := List.filter_sublist
    refine ⟨_, hsub, fun e he hp => List.mem_filter.mpr ⟨he, by simpa using hp⟩, ctx, w, seen, hfresh, hr, ?_⟩
    exact (((hsub.map _).filterMap _).map _).nodup hnum

/-- **The contract serializes a record**: of a durable store every caller's calls, in one order
from the start, and of a store that ends with its process those of each process. -/
theorem Keeps.orders {lifetime : Lifetime} {r : Record Q A} (hk : Keeps lifetime h start r)
    (process : Nat) : ∃ part : Record Q A, part.Sublist r ∧ (∀ e ∈ r, e.1.process = process → e ∈ part) ∧
      ∃ ctx order db, FreshIds h ctx r ∧ Orders h ctx start part.flat order db := by
  obtain ⟨part, hsub, hall, ctx, w, seen, hfresh, hr, hnum⟩ := hk.runs process
  obtain ⟨order, ho⟩ := hr.orders hnum
  exact ⟨part, hsub, hall, ctx, order, w.db, hfresh, ho⟩

/-- **What an application's caller is told is of databases that keep its invariant**, whoever
else calls the store: a call answered committed has the answer its transaction gave on a
database that satisfies `I`, and left one that does. -/
theorem Keeps.answered {lifetime : Lifetime} {r : Record Q A} (hk : Keeps lifetime h start r)
    {I : Db → Prop} (hstart : I start) (hI : Preserves h I) {who : Caller} {id : Nat} {a : A}
    (ha : (who, .inr ⟨id, .committed a⟩) ∈ r) :
    ∃ q x db db', (who, .inl ⟨id, q⟩) ∈ r ∧ I db ∧ (h.txnAt x q).run db = .ok (a, db') ∧ I db' := by
  obtain ⟨part, hsub, hall, ctx, order, db, -, ho⟩ := hk.orders who.process
  have hflat : Sum.inr ⟨who.number id, .committed a⟩ ∈ part.flat :=
    Record.mem_flat.mpr ⟨who, _, hall _ ha rfl, rfl⟩
  obtain ⟨ord, hord, hsent, hcom⟩ := ho.time _ (List.prefix_refl _)
  obtain ⟨c, hc, hid⟩ := hcom _ _ hflat
  obtain ⟨db₁, db₂, h₁, hrun, h₂⟩ := ho.serial.ran hstart hI (hord.subset hc)
  obtain ⟨v, e, he, hnum⟩ := Record.mem_flat.mp (hsent c (List.mem_map.mpr ⟨_, hc, rfl⟩))
  cases e with
  | inr p => cases hnum
  | inl d =>
    simp only [Record.number, Sum.inl.injEq] at hnum
    subst hnum
    obtain ⟨rfl, rfl⟩ := Caller.number_inj hid
    exact ⟨_, _, db₁, db₂, hsub.subset he, h₁, hrun, h₂⟩

/-! ## The model -/

/-- `m` is `v` after some of its calls took effect. -/
inductive Later (h : Handler Q A) (ctx : Call Q → Handler.Ctx h.ids) : World Q A → World Q A → Prop where
  | refl (v : World Q A) : Later h ctx v v
  | head {v u m : World Q A} : u ∈ v.effects h (fun c => [ctx c]) → Later h ctx u m → Later h ctx v m

omit [DecidableEq A] in
theorem Later.tail {v m m' : World Q A} (hl : Later h ctx v m)
    (hm : m' ∈ m.effects h (fun c => [ctx c])) : Later h ctx v m' := by
  induction hl with
  | refl v => exact .head hm (.refl _)
  | head hu _ ih => exact .head hu (ih hm)

omit [DecidableEq A] in
theorem World.effects_fuel {v u : World Q A} (hu : u ∈ v.effects h (fun c => [ctx c])) :
    u.fuel + 1 = v.fuel := by
  simp only [World.effects, List.mem_append, List.mem_flatMap, List.mem_filterMap,
    Option.map_eq_some_iff] at hu
  rcases hu with ⟨c, hc, x, hx, ⟨a, db⟩, hrun, rfl⟩ | ⟨c, hc, x, hx, ⟨a, db⟩, hrun, rfl⟩ <;>
  · have := List.length_pos_of_mem hc
    simp only [World.fuel, List.length_erase_of_mem hc]
    omega

omit [DecidableEq A] in
theorem Later.fuel {v m : World Q A} (hl : Later h ctx v m) : m.fuel ≤ v.fuel := by
  induction hl with
  | refl v => exact Nat.le_refl _
  | head hu _ ih => have := World.effects_fuel hu; omega

omit [DecidableEq A] in
theorem Later.expand {v m : World Q A} (hl : Later h ctx v m) :
    m ∈ v.expand h (fun c => [ctx c]) v.fuel := by
  induction hl with
  | refl v => exact expand_self v _
  | head hu _ ih =>
    rw [← World.effects_fuel hu]
    simp only [World.expand, List.mem_cons, List.mem_flatMap]
    exact .inr ⟨_, hu, ih⟩

omit [DecidableEq A] in
theorem Later.more (c : Call Q) {v m : World Q A} (hl : Later h ctx v m) :
    Later h ctx { v with pending := v.pending ++ [c] } { m with pending := m.pending ++ [c] } := by
  induction hl with
  | refl v => exact .refl _
  | head hu _ ih =>
    refine .head ?_ ih
    simp only [World.effects, List.mem_append, List.mem_flatMap, List.mem_filterMap,
      Option.map_eq_some_iff] at hu ⊢
    rcases hu with ⟨d, hd, x, hx, ⟨a, db⟩, hrun, rfl⟩ | ⟨d, hd, x, hx, ⟨a, db⟩, hrun, rfl⟩
    · exact .inl ⟨d, by simp [hd], x, hx, (a, db), hrun,
        by simp [List.erase_append_left _ hd]⟩
    · exact .inr ⟨d, hd, x, hx, (a, db), hrun, rfl⟩

theorem State.run_append (cfg : Config) (ctxs : Call Q → List (Handler.Ctx h.ids)) :
    ∀ (r r' : Flat Q A) (s : State Q A), s.run cfg h ctxs (r ++ r') = (s.run cfg h ctxs r).bind
      (·.run cfg h ctxs r') := by
  intro r
  induction r with
  | nil => intro r' s; rfl
  | cons x r ih =>
    intro r' s
    cases x with
    | inl c => exact ih r' _
    | inr p =>
      simp only [List.cons_append, State.run]
      cases s.allow h ctxs p with
      | none => rfl
      | some s' => exact ih r' s'

theorem World.answer_fuel {w w' : World Q A} {p : Reply A} (hw : w' ∈ w.answer p) : w'.fuel ≤ w.fuel := by
  simp only [World.answer] at hw
  split at hw <;> (try split at hw) <;> (try split at hw) <;> simp at hw <;> subst hw <;>
    simp only [World.fuel, Nat.le_refl]
  · rw [List.length_erase_of_mem (List.mem_of_find?_eq_some ‹_›)]
    omega
  · have hc := List.mem_of_find?_eq_some ‹_›
    have := List.length_pos_of_mem hc
    rw [List.length_erase_of_mem hc, List.length_append, List.length_singleton]
    omega

theorem State.run_ne_nil (cfg : Config) {ctxs : Call Q → List (Handler.Ctx h.ids)} : ∀ {r : Flat Q A}
    {s s' : State Q A}, s.worlds ≠ [] → s.run cfg h ctxs r = some s' → s'.worlds ≠ [] := by
  intro r
  induction r with
  | nil => intro s s' hs hrun; simp only [State.run, Option.some.injEq] at hrun; exact hrun ▸ hs
  | cons x r ih =>
    intro s s' hs hrun
    cases x with
    | inl c => exact ih (by simpa [State.observe] using hs) hrun
    | inr p =>
      simp only [State.run] at hrun
      split at hrun
      · next s₁ ha =>
        refine ih ?_ hrun
        simp only [State.allow] at ha
        split at ha
        · cases ha
        · next hne => simp only [Option.some.injEq] at ha; subst ha; simpa using hne
      · cases hrun

/-- **The contract is the model's**: what a run leaves, the model the checker explores allows. So
whatever the checker finds of every record the model allows holds of every record kept. -/
theorem Runs.allowed {r : Flat Q A} {w : World Q A} {seen : List (Nat × String)}
    (hr : Runs h ctx start r w seen) {cfg : Config} (hcfg : r.calls.length ≤ cfg.calls_max) :
    ∃ s, ({ worlds := [{ db := start }] } : State Q A).run cfg h (fun c => [ctx c]) r = some s ∧
      ∃ v ∈ s.worlds, Later h ctx v w ∧ v.fuel ≤ r.calls.length := by
  induction hr with
  | start => exact ⟨_, rfl, _, List.mem_singleton.mpr rfl, .refl _, by simp [World.fuel]⟩
  | @call r w seen c _ ih =>
    simp only [Flat.calls_append, List.length_append] at hcfg ⊢
    have hone : (Flat.calls ([.inl c] : Flat Q A)).length = 1 := rfl
    obtain ⟨s, hs, v, hv, hl, hf⟩ := ih (by omega)
    refine ⟨s.observe cfg c, by simp [State.run_append, hs, State.run], v.send cfg c,
      List.mem_map.mpr ⟨v, hv, rfl⟩, ?_, ?_⟩ <;>
    · have hsend : v.send cfg c = { v with pending := v.pending ++ [c] } := by
        simp only [World.fuel] at hf
        simp only [World.send, show v.pending.length + v.lost.length < cfg.calls_max by omega, ↓reduceIte]
      rw [hsend]
      first
        | exact hl.more c
        | (simp only [World.fuel, List.length_append, List.length_singleton] at hf ⊢; omega)
  | effect _ hw ih =>
    obtain ⟨s, hs, v, hv, hl, hf⟩ := ih hcfg
    exact ⟨s, hs, v, hv, hl.tail hw, hf⟩
  | abort _ _ _ ih => exact ih hcfg
  | @reply r w w' seen p _ hw _ ih =>
    simp only [Flat.calls_append, List.length_append] at hcfg ⊢
    obtain ⟨s, hs, v, hv, hl, hf⟩ := ih (by omega)
    have hin : w' ∈ List.eraseDups (s.worlds.flatMap fun w =>
        (w.expand h (fun c => [ctx c]) w.fuel).flatMap (·.answer p)) :=
      List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨v, hv, List.mem_flatMap.mpr ⟨w, hl.expand, hw⟩⟩)
    refine ⟨{ worlds := List.eraseDups (s.worlds.flatMap fun w =>
        (w.expand h (fun c => [ctx c]) w.fuel).flatMap (·.answer p)) }, ?_, w', hin, .refl _,
      Nat.le_trans (World.answer_fuel hw) (Nat.le_trans hl.fuel (Nat.le_trans hf (Nat.le_add_right ..)))⟩
    simp only [State.run_append, hs, Option.bind_some, State.run, State.allow]
    rw [ite_eq_right (by simpa using List.ne_nil_of_mem hin)]

omit [DecidableEq Q] [DecidableEq A] in
theorem Flat.calls_snoc (r : Flat Q A) (c : Call Q) :
    (Flat.calls (r ++ [.inl c])).length = r.calls.length + 1 := by
  simp [Flat.calls]

theorem Runs.fuel {r : Flat Q A} {w : World Q A} {seen : List (Nat × String)}
    (hr : Runs h ctx start r w seen) : w.fuel ≤ r.calls.length := by
  induction hr with
  | start => simp [World.fuel]
  | call c _ ih =>
    rw [Flat.calls_snoc]
    simp only [World.fuel, List.length_append, List.length_singleton] at ih ⊢
    omega
  | effect _ hw ih => have := World.effects_fuel hw; omega
  | abort _ _ _ ih => exact ih
  | reply p _ hw _ ih =>
    have := World.answer_fuel hw
    rw [Flat.calls_append, List.length_append]
    omega

theorem Runs.expand : ∀ (fuel : Nat) {r : Flat Q A} {w : World Q A} {seen : List (Nat × String)},
    Runs h ctx start r w seen → ∀ w' ∈ w.expand h (fun c => [ctx c]) fuel, Runs h ctx start r w' seen := by
  intro fuel
  induction fuel with
  | zero => intro r w seen hr w' hw'; simp only [World.expand, List.mem_singleton] at hw'; exact hw' ▸ hr
  | succ fuel ih =>
    intro r w seen hr w' hw'
    simp only [World.expand, List.mem_cons, List.mem_flatMap] at hw'
    rcases hw' with rfl | ⟨v, hv, hw'⟩
    · exact hr
    · exact ih (hr.effect hv) w' hw'

/-- The contract asks no more than the model, but that an abort be the transaction's: what the
model allows of a record no reply of which is an abort, some run leaves. -/
theorem Runs.of_allowed {cfg : Config} : ∀ (r pre : Flat Q A) {s s' : State Q A},
    (∀ id why, .inr ⟨id, .failed (.aborted why)⟩ ∉ r) → (pre ++ r).calls.length ≤ cfg.calls_max →
    (∀ w ∈ s.worlds, Runs h ctx start pre w []) → s.run cfg h (fun c => [ctx c]) r = some s' →
    ∀ w ∈ s'.worlds, Runs h ctx start (pre ++ r) w [] := by
  intro r
  induction r with
  | nil =>
    intro pre s s' _ _ hs hrun
    simp only [State.run, Option.some.injEq] at hrun
    simpa [← hrun] using hs
  | cons x r ih =>
    intro pre s s' hno hmax hs hrun
    have hsplit : pre ++ x :: r = (pre ++ [x]) ++ r := by simp
    rw [hsplit] at hmax ⊢
    have hno' := fun id why hm => hno id why (List.mem_cons_of_mem x hm)
    cases x with
    | inl c =>
      refine ih _ hno' hmax ?_ hrun
      intro w hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      have hr := hs v hv
      have hf := hr.fuel
      rw [Flat.calls_append, List.length_append, Flat.calls_snoc] at hmax
      simp only [World.fuel] at hf
      have hsend : v.send cfg c = { v with pending := v.pending ++ [c] } := by
        simp only [World.send, show v.pending.length + v.lost.length < cfg.calls_max by omega, ↓reduceIte]
      exact hsend ▸ hr.call c
    | inr p =>
      simp only [State.run] at hrun
      split at hrun
      · next s₁ ha =>
        refine ih _ hno' hmax ?_ hrun
        intro w hw
        simp only [State.allow] at ha
        split at ha
        · cases ha
        · simp only [Option.some.injEq] at ha
          subst ha
          have hw := List.mem_eraseDups.mp hw
          simp only [List.mem_flatMap] at hw
          obtain ⟨v, hv, u, hu, hw⟩ := hw
          refine ((hs v hv).expand _ u hu).reply p hw fun why hp => ?_
          exact absurd (by simp [← hp]) (hno p.id why)
      · cases hrun

end Lanes.Db
