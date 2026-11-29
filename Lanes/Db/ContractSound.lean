/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Contract
public import Lanes.Db.Sound

/-! What the contract of a store gives an application. -/

@[expose] public section

namespace Lanes.Db

variable {Q A : Type}

/-- One transaction after another, each a call's at one of its contexts: from `db`, with these
answers, to the last database. -/
inductive Serial (h : Handler Q A) (ctxs : Call Q → List (Handler.Ctx h.ids)) (db : Db) :
    List (Call Q × A) → Db → Prop where
  | nil : Serial h ctxs db [] db
  | snoc {order : List (Call Q × A)} {db₁ db₂ : Db} (c : Call Q) (x : Handler.Ctx h.ids) (a : A) :
      Serial h ctxs db order db₁ → x ∈ ctxs c → (h.txnAt x c.request).run db₁ = .ok (a, db₂) →
      Serial h ctxs db (order ++ [(c, a)]) db₂

namespace Record

theorem mem_calls {r : Record Q A} {c : Call Q} : c ∈ r.calls ↔ .inl c ∈ r := by
  simp only [calls, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hc⟩
    cases e with
    | inl d => simp only [Option.some.injEq] at hc; exact hc ▸ he
    | inr _ => cases hc
  · exact fun h => ⟨_, h, rfl⟩

theorem calls_append (r r' : Record Q A) : Record.calls (r ++ r') = r.calls ++ r'.calls :=
  List.filterMap_append

end Record

variable [DecidableEq Q] [DecidableEq A] {h : Handler Q A} {ctxs : Call Q → List (Handler.Ctx h.ids)}

/-! ## The record of a system's run -/

/-- The events of a run a store sees: all but the inputs that are no reply. -/
def Port.mine {σ : Signature} (port : Port σ Q A) : Event σ → Bool :=
  Outside.mine (fun x => (port.replied x).isSome) true

/-- **The contract speaks of every system that calls the store.** On the events of a run the
model of the store (`outside`) is the model on the run's record. So whatever is proved of a
system beside that model holds beside a store that keeps the contract, be it the relay on
tasks or on a loop, whose runs show the same calls and replies (`Http.Direct.World.refines`). -/
theorem outside_after {σ : Signature} (cfg : Config) (port : Port σ Q A) (start : Db)
    (events : List (Event σ)) :
    (outside cfg h start port ctxs).after (events.filter port.mine)
      = ({ worlds := [{ db := start }] } : State Q A).run cfg h ctxs
          (port.record (events.filterMap Event.visible)) := by
  suffices ∀ s : State Q A, (events.filter port.mine).foldlM (outside cfg h start port ctxs).see s
      = s.run cfg h ctxs (port.record (events.filterMap Event.visible)) from this _
  induction events with
  | nil => intro s; rfl
  | cons ev events ih =>
    intro s
    cases ev with
    | input x =>
      cases hx : port.replied x with
      | none => simpa [Port.mine, Outside.mine, hx, Event.visible, Event.timed, Port.record,
          Port.seen] using ih s
      | some r =>
        simp only [List.filter_cons, Port.mine, Outside.mine, hx, Option.isSome_some, beq_self_eq_true,
          ↓reduceIte, List.foldlM_cons, Outside.see, outside, Option.bind_some, List.filterMap_cons,
          Event.visible, Event.timed, Port.record, Port.seen, Option.map_some, State.run]
        cases s.allow h ctxs r with
        | none => rfl
        | some s' => exact ih s'
    | output out =>
      simp only [List.filter_cons, Port.mine, Outside.mine, ↓reduceIte, List.foldlM_cons, Outside.see,
        outside, List.filterMap_cons, Event.visible, Event.timed, Port.record, Port.seen]
      cases hc : port.call out with
      | none => exact ih s
      | some c => exact ih (s.observe cfg c)
    | _ => exact ih s

/-! ## What the contract gives -/

theorem State.run_ne_nil (cfg : Config) : ∀ {r : Record Q A} {s s' : State Q A}, s.worlds ≠ [] →
    s.run cfg h ctxs r = some s' → s'.worlds ≠ [] := by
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

/-- What one world knows of the record so far: the calls that took effect in `order` led to its
database, and each call is in one place. -/
structure World.Explains (h : Handler Q A) (ctxs : Call Q → List (Handler.Ctx h.ids)) (start : Db)
    (r : Record Q A) (w : World Q A) (order : List (Call Q × A)) : Prop where
  serial : Serial h ctxs start order w.db
  sent : ∀ c, c ∈ order.map (·.1) ++ (w.pending ++ w.lost) → .inl c ∈ r
  once : ((order.map (·.1) ++ (w.pending ++ w.lost)).map (·.id)).Nodup
  done : ∀ id a, (id, a) ∈ w.done → ∃ c, (c, a) ∈ order ∧ c.id = id
  committed : ∀ id a, .inr ⟨id, .committed a⟩ ∈ r → ∃ c, (c, a) ∈ order ∧ c.id = id
  refused : ∀ id ∈ w.refused, id ∉ (order.map (·.1) ++ (w.pending ++ w.lost)).map (·.id)
  failed : ∀ id why, .inr ⟨id, .failed why⟩ ∈ r →
    id ∉ (order.map (·.1) ++ (w.pending ++ w.lost)).map (·.id)
  known : ∀ id, id ∈ w.refused ∨ (∃ why, .inr ⟨id, .failed why⟩ ∈ r) → ∃ c, .inl c ∈ r ∧ c.id = id

namespace World.Explains

variable {start : Db} {r : Record Q A} {w : World Q A} {order : List (Call Q × A)}

omit [DecidableEq Q] [DecidableEq A] in
/-- A call that is in none of the three places may be put in one. -/
theorem fresh (e : w.Explains h ctxs start r order) {c : Call Q} (hc : c.id ∉ r.calls.map (·.id)) :
    c.id ∉ (order.map (·.1) ++ (w.pending ++ w.lost)).map (·.id) := by
  intro hm
  obtain ⟨d, hd, hid⟩ := List.mem_map.mp hm
  exact hc (List.mem_map.mpr ⟨d, Record.mem_calls.mpr (e.sent d hd), hid⟩)

omit [DecidableEq A] in
theorem send (e : w.Explains h ctxs start r order) (cfg : Config) {c : Call Q}
    (hc : c.id ∉ r.calls.map (·.id)) :
    (w.send cfg c).Explains h ctxs start (r ++ [.inl c]) order := by
  have hnew := e.fresh hc
  have hknown : ∀ id, id ∈ w.refused ∨ (∃ why, .inr ⟨id, .failed why⟩ ∈ r) → id ≠ c.id := by
    intro id hid heq
    obtain ⟨d, hd, hdid⟩ := e.known id hid
    exact hc (List.mem_map.mpr ⟨d, Record.mem_calls.mpr hd, hdid.trans heq⟩)
  unfold World.send
  split
  · have hperm : (order.map (·.1) ++ ((w.pending ++ [c]) ++ w.lost)).Perm
        (c :: (order.map (·.1) ++ (w.pending ++ w.lost))) := by
      grind
    refine ⟨e.serial, ?_, ?_, e.done, ?_, ?_, ?_, ?_⟩
    · intro d hd
      rcases List.mem_cons.mp (hperm.mem_iff.mp hd) with rfl | hd
      · simp
      · exact List.mem_append_left _ (e.sent d hd)
    · exact (hperm.map _).nodup_iff.mpr (List.nodup_cons.mpr ⟨hnew, e.once⟩)
    · intro id a hm
      exact e.committed id a (by simpa using hm)
    · intro id hid hm
      rcases List.mem_cons.mp ((hperm.map _).mem_iff.mp hm) with heq | hm
      · exact hknown id (.inl hid) heq
      · exact e.refused id hid hm
    · intro id why hf hm
      have hf : .inr ⟨id, .failed why⟩ ∈ r := by simpa using hf
      rcases List.mem_cons.mp ((hperm.map _).mem_iff.mp hm) with heq | hm
      · exact hknown id (.inr ⟨why, hf⟩) heq
      · exact e.failed id why hf hm
    · intro id hid
      obtain ⟨d, hd, hdid⟩ := e.known id (hid.imp (fun hm => hm) fun ⟨why, hf⟩ => ⟨why, by simpa using hf⟩)
      exact ⟨d, List.mem_append_left _ hd, hdid⟩
  · refine ⟨e.serial, fun d hd => List.mem_append_left _ (e.sent d hd), e.once, e.done,
      fun id a hm => e.committed id a (by simpa using hm), ?_, ?_, ?_⟩
    · intro id hid
      rcases List.mem_append.mp hid with hid | hid
      · exact e.refused id hid
      · exact List.mem_singleton.mp hid ▸ hnew
    · exact fun id why hf => e.failed id why (by simpa using hf)
    · intro id hid
      rcases hid with hid | ⟨why, hf⟩
      · rcases List.mem_append.mp hid with hid | hid
        · obtain ⟨d, hd, hdid⟩ := e.known id (.inl hid)
          exact ⟨d, List.mem_append_left _ hd, hdid⟩
        · exact ⟨c, by simp, (List.mem_singleton.mp hid).symm⟩
      · obtain ⟨d, hd, hdid⟩ := e.known id (.inr ⟨why, by simpa using hf⟩)
        exact ⟨d, List.mem_append_left _ hd, hdid⟩

omit [DecidableEq Q] [DecidableEq A] in
/-- A world whose calls are those of `w`, one of them having taken effect. -/
theorem effect (e : w.Explains h ctxs start r order) {w' : World Q A} {c : Call Q}
    {x : Handler.Ctx h.ids} {a : A} (hx : x ∈ ctxs c)
    (hrun : (h.txnAt x c.request).run w.db = .ok (a, w'.db))
    (hcalls : (c :: (w'.pending ++ w'.lost)).Perm (w.pending ++ w.lost))
    (hdone : w'.done = w.done ++ [(c.id, a)] ∨ w'.done = w.done) (hrefused : w'.refused = w.refused) :
    w'.Explains h ctxs start r (order ++ [(c, a)]) := by
  have hperm : ((order ++ [(c, a)]).map (·.1) ++ (w'.pending ++ w'.lost)).Perm
      (order.map (·.1) ++ (w.pending ++ w.lost)) := by
    rw [List.map_append, List.append_assoc]
    exact hcalls.append_left _
  refine ⟨.snoc c x a e.serial hx hrun, fun d hd => e.sent d (hperm.mem_iff.mp hd),
    (hperm.map _).nodup_iff.mpr e.once, ?_, ?_, ?_, ?_, hrefused ▸ e.known⟩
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
  · intro id b hm
    obtain ⟨d, hd, hid⟩ := e.committed id b hm
    exact ⟨d, List.mem_append_left _ hd, hid⟩
  · exact fun id hid hm => e.refused id (hrefused ▸ hid) ((hperm.map _).mem_iff.mp hm)
  · exact fun id why hf hm => e.failed id why hf ((hperm.map _).mem_iff.mp hm)

omit [DecidableEq A] in
theorem effects (e : w.Explains h ctxs start r order) {w' : World Q A} (hw : w' ∈ w.effects h ctxs) :
    ∃ order', w'.Explains h ctxs start r order' := by
  simp only [World.effects, List.mem_append, List.mem_flatMap, List.mem_filterMap,
    Option.map_eq_some_iff] at hw
  rcases hw with ⟨c, hc, x, hx, ⟨a, db⟩, hrun, rfl⟩ | ⟨c, hc, x, hx, ⟨a, db⟩, hrun, rfl⟩
  · refine ⟨_, e.effect (c := c) (x := x) (a := a) hx ?_ ?_ (.inl rfl) rfl⟩
    · cases hr : (h.txnAt x c.request).run w.db <;> simp_all [Except.toOption]
    · exact (List.perm_cons_erase hc).symm.append_right w.lost
  · refine ⟨_, e.effect (c := c) (x := x) (a := a) hx ?_ ?_ (.inr rfl) rfl⟩
    · cases hr : (h.txnAt x c.request).run w.db <;> simp_all [Except.toOption]
    · exact (List.perm_middle.symm.trans ((List.perm_cons_erase hc).symm.append_left w.pending))

omit [DecidableEq A] in
theorem expand : ∀ (fuel : Nat) {w : World Q A} {order : List (Call Q × A)},
    w.Explains h ctxs start r order → ∀ w' ∈ w.expand h ctxs fuel,
      ∃ order', w'.Explains h ctxs start r order' := by
  intro fuel
  induction fuel with
  | zero => intro w order e w' hw'; simp only [World.expand, List.mem_singleton] at hw'; exact ⟨_, hw' ▸ e⟩
  | succ fuel ih =>
    intro w order e w' hw'
    simp only [World.expand, List.mem_cons, List.mem_flatMap] at hw'
    rcases hw' with rfl | ⟨v, hv, hw'⟩
    · exact ⟨_, e⟩
    · obtain ⟨_, e'⟩ := e.effects hv
      exact ih e' w' hw'

omit [DecidableEq Q] [DecidableEq A] in
/-- A reply that is neither a commit nor a failure, or whose effect `order` has, keeps what a
world knows while the calls outstanding stay among those there were. -/
theorem replied (e : w.Explains h ctxs start r order) {w' : World Q A} {p : Reply A}
    (hdb : w'.db = w.db) (gone : List (Call Q))
    (hcalls : (w'.pending ++ w'.lost ++ gone).Perm (w.pending ++ w.lost))
    (hdone : ∀ d ∈ w'.done, d ∈ w.done) (hrefused : ∀ id ∈ w'.refused, id ∈ w.refused)
    (hcommitted : ∀ a, p.result = .committed a → (p.id, a) ∈ w.done)
    (hfailed : ∀ why, p.result = .failed why →
      p.id ∉ (order.map (·.1) ++ (w'.pending ++ w'.lost)).map (·.id)
        ∧ ∃ c, .inl c ∈ r ∧ c.id = p.id) :
    w'.Explains h ctxs start (r ++ [.inr p]) order := by
  have hsub : ∀ d ∈ w'.pending ++ w'.lost, d ∈ w.pending ++ w.lost :=
    fun d hd => hcalls.subset (List.mem_append_left _ hd)
  have hids : ∀ id, id ∈ (order.map (·.1) ++ (w'.pending ++ w'.lost)).map (·.id) →
      id ∈ (order.map (·.1) ++ (w.pending ++ w.lost)).map (·.id) := by
    intro id hm
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
    refine List.mem_map.mpr ⟨d, ?_, rfl⟩
    rcases List.mem_append.mp hd with hd | hd
    · exact List.mem_append_left _ hd
    · exact List.mem_append_right _ (hsub d hd)
  refine ⟨hdb ▸ e.serial, ?_, ?_, fun id a hm => e.done id a (hdone _ hm), ?_,
    fun id hid hm => e.refused id (hrefused id hid) (hids id hm), ?_, ?_⟩
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact List.mem_append_left _ (e.sent d (List.mem_append_left _ hd))
    · exact List.mem_append_left _ (e.sent d (List.mem_append_right _ (hsub d hd)))
  · refine (((List.sublist_append_left _ gone).append_left _).map _).nodup
      (((hcalls.append_left _).map _).nodup_iff.mpr e.once)
  · intro id a hm
    rcases List.mem_append.mp hm with hm | hm
    · exact e.committed id a hm
    · simp only [List.mem_singleton, Sum.inr.injEq] at hm
      exact e.done id a (by simpa [← hm] using hcommitted a (by simp [← hm]))
  · intro id why hm
    rcases List.mem_append.mp hm with hm | hm
    · exact fun hin => e.failed id why hm (hids id hin)
    · simp only [List.mem_singleton, Sum.inr.injEq] at hm
      simpa [← hm] using (hfailed why (by simp [← hm])).1
  · intro id hid
    rcases hid with hid | ⟨why, hm⟩
    · obtain ⟨c, hc, hcid⟩ := e.known id (.inl (hrefused id hid))
      exact ⟨c, List.mem_append_left _ hc, hcid⟩
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨c, hc, hcid⟩ := e.known id (.inr ⟨why, hm⟩)
        exact ⟨c, List.mem_append_left _ hc, hcid⟩
      · simp only [List.mem_singleton, Sum.inr.injEq] at hm
        obtain ⟨c, hc, hcid⟩ := (hfailed why (by simp [← hm])).2
        exact ⟨c, List.mem_append_left _ hc, by simpa [← hm] using hcid⟩

omit [DecidableEq A] in
/-- A call outstanding that is no longer, in no other place. -/
theorem gone (e : w.Explains h ctxs start r order) {c : Call Q} (hc : c ∈ w.pending) :
    c.id ∉ (order.map (·.1) ++ (w.pending.erase c ++ w.lost)).map (·.id) := by
  have hperm : (order.map (·.1) ++ (w.pending ++ w.lost)).Perm
      (c :: (order.map (·.1) ++ (w.pending.erase c ++ w.lost))) :=
    (((List.perm_cons_erase hc).append_right w.lost).append_left _).trans List.perm_middle
  exact (List.nodup_cons.mp ((hperm.map _).nodup_iff.mp e.once)).1

theorem answer (e : w.Explains h ctxs start r order) {w' : World Q A} {p : Reply A}
    (hw : w' ∈ w.answer p) : w'.Explains h ctxs start (r ++ [.inr p]) order := by
  obtain ⟨id, result⟩ := p
  have hsame : (w.pending ++ w.lost ++ []).Perm (w.pending ++ w.lost) := by simp
  have hgone : ∀ c ∈ w.pending, (w.pending.erase c ++ w.lost ++ [c]).Perm (w.pending ++ w.lost) :=
    fun c hc => List.perm_append_comm.trans ((List.perm_cons_erase hc).symm.append_right w.lost)
  cases result with
  | committed a =>
    obtain ⟨hdone, -⟩ := World.answer_committed hw
    simp only [World.answer, List.contains_iff_mem.mpr hdone, ↓reduceIte, List.mem_singleton] at hw
    subst hw
    refine e.replied rfl [] hsame (fun _ => List.mem_of_mem_erase) (fun _ hm => hm) ?_ (by simp)
    intro b hb
    cases hb
    exact hdone
  | failed why =>
    simp only [World.answer] at hw
    split at hw
    · next hc =>
      have hid := List.contains_iff_mem.mp hc
      simp only [List.mem_singleton] at hw
      subst hw
      exact e.replied rfl [] hsame (fun _ hm => hm) (fun _ => List.mem_of_mem_erase) (by simp)
        fun _ _ => ⟨e.refused id hid, e.known id (.inl hid)⟩
    · split at hw
      · next c hf =>
        have hc := List.mem_of_find?_eq_some hf
        have hcid : c.id = id := by simpa using List.find?_some hf
        simp only [List.mem_singleton] at hw
        subst hw
        exact e.replied rfl [c] (hgone c hc) (fun _ hm => hm) (fun _ hm => hm)
          (by simp) fun _ _ => ⟨hcid ▸ e.gone hc, c, e.sent c (by simp [hc]), hcid⟩
      · cases hw
  | unknown =>
    simp only [World.answer] at hw
    split at hw
    · next c hf =>
      have hc := List.mem_of_find?_eq_some hf
      simp only [List.mem_singleton] at hw
      subst hw
      refine e.replied rfl [] ?_ (fun _ hm => hm) (fun _ hm => hm) (by simp) (by simp)
      rw [List.append_nil, ← List.append_assoc]
      exact hgone c hc
    · simp only [List.mem_singleton] at hw
      subst hw
      exact e.replied rfl [] hsame (fun _ => List.mem_of_mem_erase) (fun _ hm => hm) (by simp) (by simp)
    · split at hw
      · simp only [List.mem_singleton] at hw
        subst hw
        exact e.replied rfl [] hsame (fun _ hm => hm) (fun _ => List.mem_of_mem_erase) (by simp) (by simp)
      · cases hw

end World.Explains

theorem State.run_explains (cfg : Config) {start : Db} : ∀ (rest pre : Record Q A) {s s' : State Q A},
    Record.Numbered (pre ++ rest) →
    (∀ w ∈ s.worlds, ∃ order, w.Explains h ctxs start pre order) → s.run cfg h ctxs rest = some s' →
    ∀ w ∈ s'.worlds, ∃ order, w.Explains h ctxs start (pre ++ rest) order := by
  intro rest
  induction rest with
  | nil =>
    intro pre s s' _ hs hrun
    simp only [State.run, Option.some.injEq] at hrun
    simpa [← hrun] using hs
  | cons x rest ih =>
    intro pre s s' hnum hs hrun
    have hsplit : pre ++ x :: rest = (pre ++ [x]) ++ rest := by simp
    rw [hsplit] at hnum ⊢
    cases x with
    | inl c =>
      refine ih _ hnum ?_ hrun
      intro w hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      obtain ⟨order, e⟩ := hs v hv
      refine ⟨order, e.send cfg fun hc => ?_⟩
      simp only [Record.Numbered, Record.calls_append, List.map_append] at hnum
      have := (List.nodup_append.mp (List.nodup_append.mp hnum).1).2.2 _ hc c.id (by simp [Record.calls])
      exact this rfl
    | inr p =>
      simp only [State.run] at hrun
      split at hrun
      · next s₁ ha =>
        refine ih _ hnum ?_ hrun
        intro w hw
        simp only [State.allow] at ha
        split at ha
        · cases ha
        · simp only [Option.some.injEq] at ha
          subst ha
          have hw := List.mem_eraseDups.mp hw
          simp only [List.mem_flatMap] at hw
          obtain ⟨v, hv, u, hu, hw⟩ := hw
          obtain ⟨order, e⟩ := hs v hv
          obtain ⟨order', e'⟩ := e.expand _ u hu
          exact ⟨order', e'.answer hw⟩
      · cases hrun

/-- **Serializable, and all or nothing.** Of a record that keeps the contract, whose calls are
numbered apart, there are contexts with fresh ids and an order of some of the calls, each once,
such that running their transactions one after another from `start` gives each the answer the
order has. Every call answered committed is in it with its answer, and none answered failed. -/
theorem Keeps.serial {start : Db} {r : Record Q A} (hk : Keeps h start r) (hnum : r.Numbered) :
    ∃ (ctx : Call Q → Handler.Ctx h.ids) (order : List (Call Q × A)) (db : Db), FreshIds h ctx r ∧
      Serial h (fun c => [ctx c]) start order db ∧
      (order.map (·.1.id)).Nodup ∧
      (∀ c ∈ order.map (·.1), .inl c ∈ r) ∧
      (∀ id a, .inr ⟨id, .committed a⟩ ∈ r → ∃ c, (c, a) ∈ order ∧ c.id = id) ∧
      (∀ id why, .inr ⟨id, .failed why⟩ ∈ r → id ∉ order.map (·.1.id)) := by
  obtain ⟨ctx, cfg, hfresh, hrun⟩ := hk
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hrun
  have hinit : ∀ w ∈ ({ worlds := [{ db := start }] } : State Q A).worlds,
      ∃ order, w.Explains h (fun c => [ctx c]) start [] order := by
    intro w hw
    simp only [List.mem_singleton] at hw
    subst hw
    exact ⟨[], .nil, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  have hexp := State.run_explains cfg r [] (by simpa using hnum) hinit hs
  have hne : s.worlds ≠ [] := State.run_ne_nil cfg (by simp) hs
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨order, e⟩ := hexp w hw
  have hsub : ∀ id, id ∈ order.map (·.1.id) →
      id ∈ (order.map (·.1) ++ (w.pending ++ w.lost)).map (·.id) := by
    intro id hid
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hid
    exact List.mem_map.mpr ⟨p.1, List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩), rfl⟩
  refine ⟨ctx, order, w.db, hfresh, e.serial, ?_, fun c hc => e.sent c (List.mem_append_left _ hc),
    by simpa using e.committed, fun id why hf hid => e.failed id why (by simpa using hf) (hsub id hid)⟩
  have := e.once
  rw [List.map_append, List.map_map] at this
  exact (List.nodup_append.mp this).1

end Lanes.Db
