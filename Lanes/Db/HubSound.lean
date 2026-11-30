/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Hub

/-! # The hub keeps its bounds: at most `conns_max` connections, at most `queue_max` events waiting for each -/

@[expose] public section

namespace Lanes.Db.Hub

variable {C W : Type} (cfg : Config)

/-- Every connection has at most `queue_max` events waiting. -/
def QueuesBounded (conns : List (C × Conn W)) : Prop :=
  ∀ p ∈ conns, p.2.queue.length ≤ cfg.queue

/-- The hub holds at most `conns_max` connections, each with at most `queue_max` events waiting. -/
def Bounded (s : State C W) : Prop :=
  s.conns.length ≤ cfg.conns_max ∧ QueuesBounded cfg s.conns

theorem Conn.offer_bound {c : C} {k k' : Conn W} {i : Item W} {o : List (Out C W)}
    (hk : k.queue.length ≤ cfg.queue) (h : k.offer cfg c i = (some k', o)) :
    k'.queue.length ≤ cfg.queue := by
  unfold Conn.offer at h
  split at h
  · cases h; exact hk
  · split at h
    · split at h
      · cases h; exact hk
      · split at h
        · next hlt => cases h; simp only [List.length_append, List.length_singleton]; omega
        · cases h
    · cases h; exact hk

theorem offerAll_bound (i : Item W) :
    ∀ conns : List (C × Conn W), QueuesBounded cfg conns →
      QueuesBounded cfg (offerAll cfg i conns).1 ∧ (offerAll cfg i conns).1.length ≤ conns.length
  | [], _ => ⟨fun _ h => by simp [offerAll] at h, by simp [offerAll]⟩
  | (c, k) :: rest, h => by
    have hrest := offerAll_bound i rest fun p hp => h p (List.mem_cons_of_mem _ hp)
    have hk : k.queue.length ≤ cfg.queue := h (c, k) List.mem_cons_self
    simp only [offerAll]
    split
    · next k' o heq =>
      refine ⟨fun p hp => ?_, by simp; exact hrest.2⟩
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact Conn.offer_bound cfg hk heq
      · exact hrest.1 p hp
    · exact ⟨hrest.1, by simp; omega⟩

theorem deliver_bound (items : List (Item W)) :
    ∀ (conns : List (C × Conn W)) (outs : List (Out C W)), QueuesBounded cfg conns →
      QueuesBounded cfg (items.foldl (fun (conns, outs) i => let (conns, closed) := offerAll cfg i conns
        (conns, outs ++ closed)) (conns, outs)).1 ∧
      (items.foldl (fun (conns, outs) i => let (conns, closed) := offerAll cfg i conns
        (conns, outs ++ closed)) (conns, outs)).1.length ≤ conns.length := by
  induction items with
  | nil => intro conns outs h; exact ⟨h, Nat.le_refl _⟩
  | cons i is ih =>
    intro conns outs h
    have h1 := offerAll_bound cfg i conns h
    have h2 := ih (offerAll cfg i conns).1 (outs ++ (offerAll cfg i conns).2) h1.1
    exact ⟨h2.1, Nat.le_trans h2.2 h1.2⟩

theorem Conn.sendNext_queue (c : C) (k : Conn W) : (k.sendNext c).1.queue.length ≤ k.queue.length := by
  unfold Conn.sendNext
  split
  · next rest _ hq => simp [hq]
  · exact Nat.le_refl _

theorem Conn.refill_queue (seen : Option Nat) (c : C) (k : Conn W) : (k.refill cfg seen c).1.queue = k.queue := by
  unfold Conn.refill
  split
  · split <;> rfl
  · rfl

theorem Conn.settle_queue (seen : Option Nat) (c : C) (k : Conn W) :
    (k.settle cfg seen c).1.queue.length ≤ k.queue.length := by
  simp only [Conn.settle, Conn.refill_queue]
  exact Conn.sendNext_queue c k

theorem settleAll_bound (s : State C W) (h : QueuesBounded cfg s.conns) :
    QueuesBounded cfg (settleAll cfg s).1.conns ∧ (settleAll cfg s).1.conns.length = s.conns.length := by
  refine ⟨fun p hp => ?_, by simp [settleAll]⟩
  simp only [settleAll, List.map_map, List.mem_map, Function.comp] at hp
  obtain ⟨⟨d, k⟩, hk, rfl⟩ := hp
  exact Nat.le_trans (Conn.settle_queue cfg _ _ _) (h _ hk)

theorem touch_bound [DecidableEq C] (s : State C W) (c : C) (f : Conn W → Conn W)
    (hf : ∀ k, k.queue.length ≤ cfg.queue → (f k).queue.length ≤ cfg.queue)
    (h : QueuesBounded cfg s.conns) :
    QueuesBounded cfg (touch cfg s c f).1.conns ∧ (touch cfg s c f).1.conns.length = s.conns.length := by
  unfold touch
  split
  · refine ⟨fun p hp => ?_, by simp⟩
    simp only [List.map_map, List.mem_map, Function.comp] at hp
    obtain ⟨⟨d, k⟩, hk, rfl⟩ := hp
    dsimp only
    split
    · exact Nat.le_trans (Conn.settle_queue cfg _ _ _) (hf k (h _ hk))
    · exact h _ hk
  · exact ⟨h, rfl⟩

theorem Conn.fill_bound (items : List (Item W)) (k : Conn W) (h : k.queue.length ≤ cfg.queue) :
    (k.fill cfg items).queue.length ≤ cfg.queue := by
  unfold Conn.fill
  split
  · simp only [List.length_append, List.length_take]; omega
  · exact h

theorem filter_bound [DecidableEq C] (conns : List (C × Conn W)) (c : C) (h : QueuesBounded cfg conns) :
    QueuesBounded cfg (conns.filter (·.1 != c)) := fun p hp => h p (List.mem_filter.mp hp).1

theorem connect_bound [DecidableEq C] (s : State C W) (c : C) (after : Nat) (h : Bounded cfg s) :
    Bounded cfg (connect cfg s c after).1 := by
  have hf := filter_bound cfg s.conns c h.2
  have hl : (s.conns.filter (·.1 != c)).length ≤ cfg.conns_max :=
    Nat.le_trans (List.length_filter_le _ _) h.1
  have hadd : ∀ k : Conn W, k.queue = [] →
      QueuesBounded cfg (s.conns.filter (·.1 != c) ++ [(c, k)]) := fun k hk p hp => by
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact hf p hp
    · simp [hk]
  unfold connect
  dsimp only
  split
  · exact ⟨hl, hf⟩
  · next hroom =>
    split
    · next n _ =>
      split
      · exact ⟨hl, hf⟩
      · have hb := touch_bound cfg { s with conns := s.conns.filter (·.1 != c) ++
            [(c, { cursor := after, queue := [], ready := true,
                   mode := if n ≤ after then Mode.live else .catching none })] } c id (fun _ h => h) (hadd _ rfl)
        refine ⟨?_, hb.1⟩
        rw [hb.2]; simp only [List.length_append, List.length_singleton]; omega
    · exact ⟨by simp only [List.length_append, List.length_singleton]; omega, hadd _ rfl⟩

theorem read_bound (s : State C W) (items : List (Item W)) (h : Bounded cfg s) :
    Bounded cfg (read cfg s items).1 := by
  unfold read
  split
  · exact h
  · next n _ =>
    dsimp only
    have hd := deliver_bound cfg (contiguous n items) s.conns [] h.2
    have hs := settleAll_bound cfg
      { s with seen := some (n + (contiguous n items).length),
               reading := if (cfg.batch ≤ (contiguous n items).length || s.again) then some 0 else none,
               again := false, conns := (deliver cfg s.conns (contiguous n items)).1 } hd.1
    exact ⟨by rw [hs.2]; exact Nat.le_trans hd.2 h.1, hs.1⟩

theorem Conn.age_queue (k : Conn W) : (k.age cfg).queue = k.queue := by
  unfold Conn.age; split <;> rfl

theorem wake_bound (s : State C W) (h : Bounded cfg s) : Bounded cfg (wake cfg s).1 := by
  have hq : QueuesBounded cfg (s.conns.map fun (c, k) => (c, k.age cfg)) := fun p hp => by
    simp only [List.mem_map] at hp
    obtain ⟨⟨d, k⟩, hk, rfl⟩ := hp
    simp only [Conn.age_queue]; exact h.2 _ hk
  unfold wake
  dsimp only
  split <;> (try split) <;>
    (refine ⟨?_, (settleAll_bound cfg _ hq).1⟩; rw [(settleAll_bound cfg _ hq).2]; simpa using h.1)

theorem headSeen_bound (s : State C W) (n : Nat) (h : Bounded cfg s) : Bounded cfg (headSeen cfg s n).1 := by
  unfold headSeen
  split
  · exact h
  · dsimp only
    have hq : QueuesBounded cfg (s.conns.filter fun (_, k) => !k.behind cfg n) :=
      fun p hp => h.2 p (List.mem_filter.mp hp).1
    have hb := settleAll_bound cfg
      { s with seen := some n, conns := s.conns.filter (fun (_, k) => !k.behind cfg n) } hq
    exact ⟨by rw [hb.2]; exact Nat.le_trans (List.length_filter_le _ _) h.1, hb.1⟩

theorem head_bound (s : State C W) (n : Nat) (h : Bounded cfg s) : Bounded cfg (head cfg s n).1 := by
  have hs := headSeen_bound cfg s n h
  unfold head
  generalize headSeen cfg s n = r at hs ⊢
  obtain ⟨t, outs⟩ := r
  dsimp only
  split <;> exact hs

/-- Every step keeps the hub within its bounds. -/
theorem step_bound [DecidableEq C] (s : State C W) (x : In C W) (h : Bounded cfg s) : Bounded cfg (step cfg s x).1 := by
  cases x with
  | wake => exact wake_bound cfg s h
  | hint => cases hr : s.reading <;> simp only [step, hint, hr] <;> exact h
  | head n => exact head_bound cfg s n h
  | read items => exact read_bound cfg s items h
  | connect c after => exact connect_bound cfg s c after h
  | fetched c items =>
    have hb := touch_bound cfg s c (Conn.fill cfg items) (Conn.fill_bound cfg items) h.2
    exact ⟨by simp only [step]; rw [hb.2]; exact h.1, hb.1⟩
  | pull c =>
    have hb := touch_bound cfg s c (fun k => { k with ready := true }) (fun _ h => h) h.2
    exact ⟨by simp only [step]; rw [hb.2]; exact h.1, hb.1⟩
  | gone c =>
    exact ⟨Nat.le_trans (List.length_filter_le _ _) h.1, filter_bound cfg s.conns c h.2⟩

theorem init_bound [DecidableEq C] : Bounded cfg ((service cfg).init : State C W) :=
  ⟨Nat.zero_le _, fun _ h => by simp [service] at h⟩

end Lanes.Db.Hub
