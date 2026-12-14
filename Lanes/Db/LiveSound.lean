/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Live

/-! # Live watches keep their bounds: at most `conns_max` connections, `watches_max` watches, `watches_per_conn_max` of a connection, its share of connections and of watches of a client (`Config.connsShare`, `Config.watchesShare`), and `log_max` commits -/

@[expose] public section

namespace Lanes.Db.Live

variable (cfg : Config) (fp : Matcher)

/-- At most `watches_max` watches, at most `watches_per_conn_max` of each connection, at most
`log_max` commits in the log, at most `conns_max` connections, and of each client with a share
(`Config.connsShare`, `Config.watchesShare`) at most its share of connections and of watches; every
watch is of an open connection, so a connection opened later counts none it did not make. -/
structure Bounded (s : State) : Prop where
  watches_le : s.watches.length ≤ cfg.watches_max
  held_le : ∀ c, held s c ≤ cfg.watches_per_conn_max
  log_le : s.log.length ≤ cfg.log_max
  conns_le : s.conns.length ≤ cfg.conns_max
  connsOf_le : ∀ k cap why, cfg.connsShare k = some (cap, why) → connsOf s k ≤ cap
  watchesOf_le : ∀ k cap, cfg.watchesShare k = some cap → watchesOf s k ≤ cap
  owned : ∀ w ∈ s.watches, (clientOf s w.conn).isSome

theorem log_bound (log : List (Version × List Change)) :
    (log.drop (log.length - cfg.log_max)).length ≤ cfg.log_max := by
  simp only [List.length_drop]
  omega

theorem count_map (l : List Watch) (f : Watch → Watch) (p : Watch → Bool)
    (hf : ∀ w, p (f w) = p w) :
    ((l.map f).filter p).length = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons w l ih => by_cases hc : p w = true <;> simp_all

theorem count_split (l : List Watch) (p : Watch → Bool) (f : Watch → Watch) (q : Watch → Bool)
    (hf : ∀ w, q (f w) = q w) :
    ((l.filter (!p ·) ++ (l.filter p).map f).filter q).length = (l.filter q).length := by
  rw [List.filter_append, List.length_append, count_map _ f q hf, List.filter_filter, List.filter_filter]
  induction l with
  | nil => rfl
  | cons w l ih => by_cases hp : p w <;> by_cases hc : q w = true <;> simp_all <;> omega

theorem length_split (l : List Watch) (p : Watch → Bool) (f : Watch → Watch) :
    (l.filter (!p ·) ++ (l.filter p).map f).length = l.length := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    simp only [List.length_append, List.length_map] at ih ⊢
    by_cases hp : p w <;> simp_all <;> omega

theorem recheck_count (ws : List Watch) (q : Watch → Bool)
    (hq : ∀ w : Watch, q { w with dirty := true } = q w) :
    ((recheck cfg ws).filter q).length = (ws.filter q).length := by
  rw [recheck, List.filter_append, List.length_append, count_map _ (fun w => { w with dirty := true }) q hq,
    ← List.length_append,
    ← List.filter_append, List.take_append_drop]

theorem recheck_length (ws : List Watch) : (recheck cfg ws).length = ws.length := by
  simp only [recheck, List.length_append, List.length_map]
  rw [← List.length_append, List.take_append_drop]

theorem mem_recheck {ws : List Watch} {w' : Watch} (h : w' ∈ recheck cfg ws) :
    ∃ w ∈ ws, w.conn = w'.conn := by
  simp only [recheck, List.mem_append, List.mem_map] at h
  rcases h with ⟨w, hw, rfl⟩ | hw
  · exact ⟨w, List.mem_of_mem_take hw, rfl⟩
  · exact ⟨w', List.mem_of_mem_drop hw, rfl⟩

/-- What a step that changes only the watches' order and what they are told keeps: the
connections, and the number of watches of any set that depends only on their connection. -/
structure Kept (r r' : State) : Prop where
  conns : r'.conns = r.conns
  count : ∀ q : Watch → Bool, (∀ w w' : Watch, w.conn = w'.conn → q w = q w') →
    (r'.watches.filter q).length = (r.watches.filter q).length
  mem : ∀ w' ∈ r'.watches, ∃ w ∈ r.watches, w.conn = w'.conn

theorem Kept.length {r r' : State} (k : Kept r r') : r'.watches.length = r.watches.length := by
  have := k.count (fun _ => true) (fun _ _ _ => rfl)
  rwa [List.filter_eq_self.mpr (fun _ _ => rfl), List.filter_eq_self.mpr (fun _ _ => rfl)] at this

theorem Kept.held {r r' : State} (k : Kept r r') (c : Nat) : held r' c = held r c :=
  k.count _ (fun _ _ h => by rw [h])

theorem Kept.watchesOf {r r' : State} (k : Kept r r') (cl : Client) : watchesOf r' cl = watchesOf r cl := by
  simp only [Live.watchesOf, clientOf, k.conns]
  exact k.count _ (fun _ _ h => by rw [h])

theorem Kept.owned {r r' : State} (k : Kept r r') (h : ∀ w ∈ r.watches, (clientOf r w.conn).isSome) :
    ∀ w ∈ r'.watches, (clientOf r' w.conn).isSome := fun w' hw' => by
  obtain ⟨w, hw, hc⟩ := k.mem w' hw'
  simpa [clientOf, k.conns, ← hc] using h w hw

theorem Bounded.of_kept {s s' : State} (h : Bounded cfg s) (k : Kept s s')
    (hlog : s'.log.length ≤ cfg.log_max) : Bounded cfg s' :=
  ⟨by rw [k.length]; exact h.watches_le, fun c => by rw [k.held]; exact h.held_le c, hlog,
    by rw [k.conns]; exact h.conns_le, fun cl cap why hcl => by simp only [connsOf, k.conns]; exact h.connsOf_le cl cap why hcl,
    fun cl cap hcl => by rw [k.watchesOf]; exact h.watchesOf_le cl cap hcl, k.owned h.owned⟩

theorem tick_kept (s : State) : Kept s (tick s).1 := by
  dsimp only [tick]
  split
  · exact ⟨rfl, fun _ _ => rfl, fun w hw => ⟨w, hw, rfl⟩⟩
  · refine ⟨rfl, fun q hq => count_split _ _ (fun w => { w with dirty := false }) q (fun w => hq _ _ rfl), ?_⟩
    intro w' hw'
    simp only [List.mem_append, List.mem_filter, List.mem_map] at hw'
    rcases hw' with ⟨hw, _⟩ | ⟨w, ⟨hw, _⟩, rfl⟩
    · exact ⟨w', hw, rfl⟩
    · exact ⟨w, hw, rfl⟩

theorem map_kept (s : State) (f : Watch → Watch) (hf : ∀ w, (f w).conn = w.conn) :
    Kept s { s with watches := s.watches.map f } :=
  ⟨rfl, fun q hq => count_map _ _ q (fun w => hq _ _ (hf w)),
    fun w' hw' => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'; exact ⟨w, hw, (hf w).symm⟩⟩

theorem recheck_kept (s : State) : Kept s { s with watches := recheck cfg s.watches } :=
  ⟨rfl, fun q hq => recheck_count cfg _ q (fun _ => hq _ _ rfl), fun _ hw => mem_recheck cfg hw⟩

theorem tick_bound {s : State} (h : Bounded cfg s) : Bounded cfg (tick s).1 :=
  h.of_kept cfg (tick_kept s) (by dsimp only [tick]; split <;> exact h.log_le)

theorem watch_bound {s : State} (h : Bounded cfg s) (c : Nat) (q : Nat) (reads : List Span) (v : Version) :
    Bounded cfg (watch cfg fp s c q reads v).1 := by
  unfold watch
  split
  · exact h.of_kept cfg (map_kept s _ fun w => by split <;> rfl) h.log_le
  · split
    · exact h
    · next k hk =>
      split
      · exact h
      · next hroom =>
      split
      · exact h
      · next hshare =>
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at hroom
        refine ⟨by simp; omega, fun d => ?_, h.log_le, h.conns_le, h.connsOf_le, fun k' cap hk' => ?_, ?_⟩
        · have := h.held_le d
          simp only [held, List.filter_append, List.length_append] at this hroom ⊢
          by_cases hd : c = d
          · subst hd; simp; omega
          · simp [hd]; exact this
        · have := h.watchesOf_le k' cap hk'
          have hlt : k = k' → watchesOf s k' < cap := fun e => by
            subst e; rw [hk'] at hshare; simpa using hshare
          simp only [watchesOf, clientOf, List.filter_append, List.length_append] at this hlt hk ⊢
          by_cases hkk : k = k'
          · subst hkk; simp [hk]; have := hlt rfl; omega
          · simp [hk, hkk]; exact this
        · intro w hw
          simp only [List.mem_append, List.mem_singleton] at hw
          rcases hw with hw | rfl
          · exact h.owned w hw
          · change (clientOf s c).isSome = true; rw [hk]; rfl

theorem find?_filter_ne (l : List Conn) {x c : Nat} (h : x ≠ c) :
    (l.filter (·.id != c)).find? (·.id == x) = l.find? (·.id == x) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    by_cases hy : y.id = c
    · subst hy; simp [beq_false_of_ne (Ne.symm h), ih]
    · simp [hy, List.find?_cons, ih]

theorem unwatch_bound {s : State} (h : Bounded cfg s) (p : Watch → Bool) :
    Bounded cfg { s with watches := s.watches.filter p } :=
  ⟨Nat.le_trans List.filter_sublist.length_le h.watches_le,
    fun c => Nat.le_trans (List.filter_sublist.filter _).length_le (h.held_le c), h.log_le, h.conns_le,
    h.connsOf_le,
    fun k cap hk => Nat.le_trans (List.filter_sublist.filter _).length_le (h.watchesOf_le k cap hk),
    fun w hw => h.owned w (List.mem_filter.mp hw).1⟩

theorem gone_bound {s : State} (h : Bounded cfg s) (c : Nat) :
    Bounded cfg { s with conns := s.conns.filter (·.id != c), watches := s.watches.filter (·.conn != c) } := by
  have hof : ∀ w ∈ s.watches.filter (·.conn != c),
      ((s.conns.filter (·.id != c)).find? (·.id == w.conn)).map (·.client) = clientOf s w.conn := by
    intro w hw
    have hne : w.conn ≠ c := by simpa using (List.mem_filter.mp hw).2
    simp only [clientOf]; rw [find?_filter_ne _ hne]
  refine ⟨Nat.le_trans List.filter_sublist.length_le h.watches_le,
    fun d => Nat.le_trans (List.filter_sublist.filter _).length_le (h.held_le d), h.log_le,
    Nat.le_trans List.filter_sublist.length_le h.conns_le,
    fun k cap why hk => Nat.le_trans (List.filter_sublist.filter _).length_le (h.connsOf_le k cap why hk),
    fun k cap hk => ?_, fun w hw => ?_⟩
  · refine Nat.le_trans ?_ (h.watchesOf_le k cap hk)
    simp only [watchesOf]
    rw [List.filter_congr (fun w hw => by simp only [clientOf]; rw [hof w hw])]
    exact (List.filter_sublist.filter _).length_le
  · simp only [clientOf]; rw [hof w hw]; exact h.owned w (List.mem_filter.mp hw).1

theorem clientOf_cons {s : State} {c x : Nat} {k : Client} :
    clientOf { s with conns := ⟨c, k⟩ :: s.conns } x = if c = x then some k else clientOf s x := by
  by_cases hc : c = x <;> simp [clientOf, hc]

theorem watchesOf_append {s : State} {nw : Watch} {k k' : Client} (hk : clientOf s nw.conn = some k) :
    watchesOf { s with watches := s.watches ++ [nw] } k' = watchesOf s k' + if k = k' then 1 else 0 := by
  simp only [clientOf] at hk
  simp only [watchesOf, clientOf, List.filter_append, List.length_append]
  by_cases hkk : k = k' <;> simp [hk, hkk]

theorem owned_append {s : State} {nw : Watch} {k : Client}
    (hown : ∀ w ∈ s.watches, (clientOf s w.conn).isSome) (hk : clientOf s nw.conn = some k) :
    ∀ w ∈ (s.watches ++ [nw]), (clientOf { s with watches := s.watches ++ [nw] } w.conn).isSome := by
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · exact hown w hw
  · rw [List.mem_singleton.mp hw]; change (clientOf s nw.conn).isSome = true; rw [hk]; rfl

/-- A connection opened that was not counts no watch made before it, while every watch is of an
open connection. -/
theorem opened_clientOf {s : State} {c : Nat} {k : Client} (hnew : clientOf s c = none)
    (hown : ∀ w ∈ s.watches, (clientOf s w.conn).isSome) :
    ∀ w ∈ s.watches, clientOf { s with conns := ⟨c, k⟩ :: s.conns } w.conn = clientOf s w.conn := by
  intro w hw
  rw [clientOf_cons]
  split
  · next hcw => have := hown w hw; rw [← hcw, hnew] at this; cases this
  · rfl

theorem opened_watchesOf {s : State} {c : Nat} {k : Client} (hnew : clientOf s c = none)
    (hown : ∀ w ∈ s.watches, (clientOf s w.conn).isSome) (k' : Client) :
    watchesOf { s with conns := ⟨c, k⟩ :: s.conns } k' = watchesOf s k' := by
  have hof := opened_clientOf (k := k) hnew hown
  simp only [watchesOf]
  rw [List.filter_congr (fun w hw => by
    rw [show clientOf { s with conns := ⟨c, k⟩ :: s.conns, watches := s.watches } w.conn = _ from hof w hw])]

theorem opened_owned {s : State} {c : Nat} {k : Client} (hnew : clientOf s c = none)
    (hown : ∀ w ∈ s.watches, (clientOf s w.conn).isSome) :
    ∀ w ∈ s.watches, (clientOf { s with conns := ⟨c, k⟩ :: s.conns } w.conn).isSome :=
  fun w hw => by rw [opened_clientOf hnew hown w hw]; exact hown w hw

theorem connsOf_cons {s : State} {c : Nat} {k k' : Client} :
    connsOf { s with conns := ⟨c, k⟩ :: s.conns } k' = connsOf s k' + if k = k' then 1 else 0 := by
  by_cases hk : k = k' <;> simp [connsOf, hk]

/-- A connection opened while under `conns_max` and its client's share keeps the bounds. -/
theorem opened_new {s : State} (h : Bounded cfg s) {c : Nat} {k : Client} (hnew : clientOf s c = none)
    (hlen : s.conns.length < cfg.conns_max)
    (hshare : ∀ cap why, cfg.connsShare k = some (cap, why) → connsOf s k < cap) :
    Bounded cfg { s with conns := ⟨c, k⟩ :: s.conns } := by
  refine ⟨h.watches_le, h.held_le, h.log_le, by simp; omega, fun k' cap why hk' => ?_, fun k' cap hk' => ?_,
    opened_owned hnew h.owned⟩
  · have := h.connsOf_le k' cap why hk'
    rw [connsOf_cons]
    by_cases hk : k = k'
    · subst hk; have := hshare cap why hk'; simp; omega
    · simp [hk]; exact this
  · rw [opened_watchesOf hnew h.owned]; exact h.watchesOf_le k' cap hk'

theorem opened_bound {s : State} (h : Bounded cfg s) (c : Nat) (k : Client) :
    Bounded cfg (opened cfg s c k).1 := by
  unfold opened
  split
  · exact h
  · next hnew =>
    have hnew : clientOf s c = none := by simpa using hnew
    split
    · exact h
    · next hlen =>
      have hlen : s.conns.length < cfg.conns_max := by omega
      cases hs : cfg.connsShare k with
      | none => exact opened_new cfg h hnew hlen fun _ _ e => by rw [hs] at e; cases e
      | some p =>
        obtain ⟨cap, why⟩ := p
        dsimp only
        split
        · exact h
        · next hcap =>
          exact opened_new cfg h hnew hlen fun cap' why' e => by
            rw [hs] at e; cases e; omega

/-- Every step keeps the bounds. -/
theorem step_bound {s : State} (h : Bounded cfg s) (x : In) :
    Bounded cfg (step cfg fp s x).1 := by
  cases x with
  | opened c k => exact opened_bound cfg h c k
  | watch c q reads v => exact watch_bound cfg fp h c q reads v
  | unwatch c q => exact unwatch_bound cfg h _
  | gone c => exact gone_bound cfg h c
  | commit k writes =>
    have k := map_kept s (fun w => { w with dirty := w.dirty || fp.touches writes w.reads }) fun _ => rfl
    exact h.of_kept cfg ⟨rfl, k.count, k.mem⟩ (log_bound cfg _)
  | lost v => exact ⟨h.watches_le, h.held_le, h.log_le, h.conns_le, h.connsOf_le, h.watchesOf_le, h.owned⟩
  | tick => exact tick_bound cfg h
  | recheck => exact h.of_kept cfg (recheck_kept cfg s) h.log_le

theorem init_bound : Bounded cfg {} :=
  ⟨Nat.zero_le _, fun _ => Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, fun _ _ _ _ => Nat.zero_le _,
    fun _ _ _ => Nat.zero_le _, fun _ h => by simp at h⟩

/-- **One client cannot stop another**: connection `c` of client `k` is opened whatever other
clients hold, while `k` is under its share and the instance under `conns_max`. -/
theorem opened_of_room {s : State} {c : Nat} {k : Client} (hc : clientOf s c = none)
    (hconns : s.conns.length < cfg.conns_max)
    (hk : ∀ cap why, cfg.connsShare k = some (cap, why) → connsOf s k < cap) :
    opened cfg s c k = ({ s with conns := ⟨c, k⟩ :: s.conns }, []) := by
  unfold opened
  simp only [hc, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.not_le.mpr hconns]
  cases hs : cfg.connsShare k with
  | none => rfl
  | some p =>
    obtain ⟨cap, why⟩ := p
    have := hk cap why hs
    simp [Nat.not_le.mpr this]

/-- **One client cannot stop another's watch**: a new watch on an open connection of client `k` is
held (the post-state holds the watch for `(c, q)`, and nothing is answered) whatever other clients hold, while the connection and `k` are under their shares and the
instance under `watches_max`. -/
theorem watch_of_room {s : State} {c q : Nat} {k : Client} {reads : List Span} {v : Version}
    (hnew : s.watches.any (Watch.is c q) = false) (hc : clientOf s c = some k)
    (hheld : held s c < cfg.watches_per_conn_max)
    (hk : ∀ cap, cfg.watchesShare k = some cap → watchesOf s k < cap)
    (hall : s.watches.length < cfg.watches_max) :
    watch cfg fp s c q reads v =
      ({ s with watches := s.watches ++ [⟨c, q, reads, missed fp s reads v⟩] }, []) := by
  have hany : (cfg.watchesShare k).any (· ≤ watchesOf s k) = false := by
    cases hs : cfg.watchesShare k with
    | none => rfl
    | some cap => have := hk cap hs; simp [Nat.not_le.mpr this]
  simp [watch, hnew, hc, Nat.not_le.mpr hheld, Nat.not_le.mpr hall, hany]

/-! ## Bounded re-check liveness (`Config.interval`) -/

/-- Watch `(c, q)` is notified in `outs`, either individually (`changed`) or via `resync`. -/
def Notified (c : Nat) (q : Nat) (outs : List Out) : Prop :=
  (∃ qs, Out.changed c qs ∈ outs ∧ q ∈ qs) ∨ Out.resync c ∈ outs

/-- One re-check followed by one tick, as the periodic timer drives `Live`. -/
def recheckTick (s : State) :
    State × List Out :=
  let s1 := (step cfg fp s .recheck).1
  step cfg fp s1 .tick

/-- Run `n` consecutive `(recheck; tick)` cycles, returning the state after `n` cycles. -/
def recheckTicks (s : State) : Nat → State
  | 0 => s
  | n + 1 => recheckTicks (recheckTick cfg fp s).1 n

private theorem foldl_resync_inv
    (ws : List Watch) (seen : Std.HashSet Nat) (acc : List Out)
    (hinv : ∀ c, seen.contains c = true → Out.resync c ∈ acc) :
    let res := ws.foldl (init := (seen, acc)) fun (seen, acc) w =>
      if seen.contains w.conn then (seen, acc)
      else (seen.insert w.conn, .resync w.conn :: acc)
    (∀ c, res.1.contains c = true → Out.resync c ∈ res.2) ∧
      (∀ c, seen.contains c = true → res.1.contains c = true) ∧
      (∀ w ∈ ws, Out.resync w.conn ∈ res.2) := by
  induction ws generalizing seen acc with
  | nil => exact ⟨hinv, fun _ h => h, fun _ hw => by cases hw⟩
  | cons w rest ih =>
    simp only [List.foldl_cons]
    by_cases hc : seen.contains w.conn = true
    · simp only [hc, ite_true]
      obtain ⟨h1, h2, h3⟩ := ih seen acc hinv
      refine ⟨h1, h2, fun w' hw' => ?_⟩
      rcases List.mem_cons.mp hw' with rfl | hmem
      · exact h1 _ (h2 _ hc)
      · exact h3 w' hmem
    · simp only [hc, Bool.false_eq_true, ite_false]
      have hinv' : ∀ c, (seen.insert w.conn).contains c = true →
          Out.resync c ∈ Out.resync w.conn :: acc := by
        intro c hci
        rw [Std.HashSet.contains_insert] at hci
        simp only [Bool.or_eq_true, beq_iff_eq] at hci
        rcases hci with rfl | hprev
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hinv c hprev)
      obtain ⟨h1, h2, h3⟩ := ih (seen.insert w.conn) (.resync w.conn :: acc) hinv'
      refine ⟨h1, fun c hcs => h2 c (by rw [Std.HashSet.contains_insert]; simp [hcs]), fun w' hw' => ?_⟩
      rcases List.mem_cons.mp hw' with rfl | hmem
      · exact h1 _ (h2 _ (by rw [Std.HashSet.contains_insert]; simp))
      · exact h3 w' hmem

private theorem foldl_changed_inv
    (ws : List Watch) (order : List Nat) (map : Std.HashMap Nat (List Nat))
    (hdom : ∀ (c : Nat), map[c]?.isSome = true → c ∈ order) :
    let res := ws.foldl (init := (order, map)) fun (order, map) w =>
      match map[w.conn]? with
      | some qs => (order, map.insert w.conn (w.query :: qs))
      | none => (w.conn :: order, map.insert w.conn [w.query])
    (∀ (c : Nat), res.2[c]?.isSome = true → c ∈ res.1) ∧
      (∀ (c : Nat) qs, map[c]? = some qs → ∃ qs', res.2[c]? = some qs' ∧ ∀ q ∈ qs, q ∈ qs') ∧
      (∀ w ∈ ws, ∃ qs, res.2[w.conn]? = some qs ∧ w.query ∈ qs) := by
  induction ws generalizing order map with
  | nil =>
    exact ⟨hdom, fun _ qs h => ⟨qs, h, fun _ hq => hq⟩, fun _ hw => by cases hw⟩
  | cons w rest ih =>
    simp only [List.foldl_cons]
    cases hm : map[w.conn]? with
    | some qs =>
      have hdom' : ∀ (c : Nat), (map.insert w.conn (w.query :: qs))[c]?.isSome = true → c ∈ order := by
        intro c hci
        by_cases heq : w.conn = c
        · subst heq; exact hdom _ (by simp [hm])
        · rw [Std.HashMap.getElem?_insert] at hci; simp only [beq_iff_eq, heq, ↓reduceIte] at hci
          exact hdom c hci
      obtain ⟨h1, h2, h3⟩ := ih order (map.insert w.conn (w.query :: qs)) hdom'
      refine ⟨h1, fun c qs0 h0 => ?_, fun w' hw' => ?_⟩
      · by_cases heq : w.conn = c
        · subst heq
          rw [hm] at h0; cases h0
          obtain ⟨qs', hqs', hsub⟩ := h2 w.conn (w.query :: qs) (by rw [Std.HashMap.getElem?_insert]; simp)
          exact ⟨qs', hqs', fun q hq => hsub q (List.mem_cons_of_mem _ hq)⟩
        · exact h2 c qs0 (by rw [Std.HashMap.getElem?_insert]; simp only [beq_iff_eq, heq, ↓reduceIte]; exact h0)
      · rcases List.mem_cons.mp hw' with rfl | hmem
        · obtain ⟨qs', hqs', hsub⟩ := h2 w'.conn (w'.query :: qs) (by rw [Std.HashMap.getElem?_insert]; simp)
          exact ⟨qs', hqs', hsub w'.query List.mem_cons_self⟩
        · exact h3 w' hmem
    | none =>
      have hdom' : ∀ (c : Nat), (map.insert w.conn [w.query])[c]?.isSome = true → c ∈ w.conn :: order := by
        intro c hci
        by_cases heq : w.conn = c
        · subst heq; exact List.mem_cons_self
        · rw [Std.HashMap.getElem?_insert] at hci; simp only [beq_iff_eq, heq, ↓reduceIte] at hci
          exact List.mem_cons_of_mem _ (hdom c hci)
      obtain ⟨h1, h2, h3⟩ := ih (w.conn :: order) (map.insert w.conn [w.query]) hdom'
      refine ⟨h1, fun c qs0 h0 => ?_, fun w' hw' => ?_⟩
      · by_cases heq : w.conn = c
        · subst heq; rw [hm] at h0; cases h0
        · exact h2 c qs0 (by rw [Std.HashMap.getElem?_insert]; simp only [beq_iff_eq, heq, ↓reduceIte]; exact h0)
      · rcases List.mem_cons.mp hw' with rfl | hmem
        · obtain ⟨qs', hqs', hsub⟩ := h2 w'.conn [w'.query] (by rw [Std.HashMap.getElem?_insert]; simp)
          exact ⟨qs', hqs', hsub w'.query List.mem_cons_self⟩
        · exact h3 w' hmem

/-- Every watch in `ws` is notified by `tell s ws`. -/
theorem tell_notifies (s : State)
    (ws : List Watch) {w : Watch} (hw : w ∈ ws) :
    Notified w.conn w.query (tell s ws) := by
  unfold tell
  split
  · right
    have h := foldl_resync_inv ws ∅ [] (fun c hc => by simp at hc)
    exact List.mem_reverse.mpr (h.2.2 w hw)
  · left
    have h := foldl_changed_inv ws [] ∅ (fun c hc => by simp at hc)
    obtain ⟨qs, hqs, hmem⟩ := h.2.2 w hw
    have hc : w.conn ∈ (ws.foldl (init := ([], (∅ : Std.HashMap Nat (List Nat)))) fun (order, map) w =>
        match map[w.conn]? with
        | some qs => (order, map.insert w.conn (w.query :: qs))
        | none => (w.conn :: order, map.insert w.conn [w.query])).1 :=
      h.1 w.conn (by simp [hqs])
    refine ⟨qs.reverse, ?_, List.mem_reverse.mpr hmem⟩
    have hgetD : (ws.foldl (init := ([], (∅ : Std.HashMap Nat (List Nat)))) fun (order, map) w =>
        match map[w.conn]? with
        | some qs => (order, map.insert w.conn (w.query :: qs))
        | none => (w.conn :: order, map.insert w.conn [w.query])).2.getD w.conn [] = qs := by
      rw [Std.HashMap.getD_eq_getD_getElem?, hqs]; rfl
    rw [← hgetD]
    exact List.mem_map.mpr ⟨w.conn, List.mem_reverse.mpr hc, rfl⟩

private theorem filter_index_le {α : Type} (p : α → Bool) :
    ∀ (l : List α) {i : Nat} (hi : i < l.length), p l[i] = true →
      ∃ j, ∃ hj : j < (l.filter p).length, j ≤ i ∧ (l.filter p)[j] = l[i]
  | [], _, hi, _ => absurd hi (by simp)
  | x :: rest, 0, _, hp => by
    simp only [List.getElem_cons_zero] at hp
    refine ⟨0, ?_, Nat.le_refl _, ?_⟩
    · simp [hp]
    · simp [hp]
  | x :: rest, i + 1, hi, hp => by
    simp only [List.getElem_cons_succ] at hp
    have hi' : i < rest.length := by simpa using hi
    obtain ⟨j, hj, hle, heq⟩ := filter_index_le p rest hi' hp
    cases hx : p x with
    | false =>
      refine ⟨j, ?_, by omega, ?_⟩
      · simpa [hx] using hj
      · simpa [hx] using heq
    | true =>
      refine ⟨j + 1, ?_, by omega, ?_⟩
      · simpa [hx] using Nat.succ_lt_succ hj
      · simpa [hx] using heq

private theorem told_watches_irrel (s : State) (ws' : List Watch) :
    told { s with watches := ws' } = told s := rfl

private theorem recheck_any_dirty {ws : List Watch} (hne : ws ≠ []) :
    (recheck cfg ws).any (·.dirty) = true := by
  cases ws with
  | nil => exact absurd rfl hne
  | cons w rest =>
    have hr : 0 < cfg.recheck := by unfold Config.recheck; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
    simp [recheck, hk]

/-- In one `(recheck; tick)` cycle, a watch at index `i` is either notified immediately, or
strictly advances toward the front by at least `cfg.recheck` positions. -/
theorem recheckTick_advances (s : State)
    {i : Nat} (hi : i < s.watches.length) :
    let w := s.watches[i]
    let (s', outs) := recheckTick cfg fp s
    Notified w.conn w.query outs ∨
      (cfg.recheck ≤ i ∧ ∃ j, ∃ hj : j < s'.watches.length,
        j ≤ i - cfg.recheck ∧ s'.watches[j].conn = w.conn ∧ s'.watches[j].query = w.query) := by
  have hdirty : (recheck cfg s.watches).any (·.dirty) = true :=
    recheck_any_dirty cfg (List.ne_nil_of_length_pos (by omega))
  dsimp only [recheckTick, step, tick]
  simp only [hdirty, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rw [told_watches_irrel]
  have hrecheck : recheck cfg s.watches =
      (s.watches.take cfg.recheck).map ({ · with dirty := true }) ++ s.watches.drop cfg.recheck := rfl
  by_cases hlt : i < cfg.recheck
  · left
    have hw_take : s.watches[i] ∈ s.watches.take cfg.recheck := by
      have hlen : i < (s.watches.take cfg.recheck).length := by simp only [List.length_take]; omega
      have hget : (s.watches.take cfg.recheck)[i] = s.watches[i] := by simp [List.getElem_take]
      rw [← hget]
      exact List.getElem_mem hlen
    have hmem : { s.watches[i] with dirty := true } ∈
        (recheck cfg s.watches).filter (told s) := by
      rw [List.mem_filter]
      refine ⟨?_, by simp [told]⟩
      rw [hrecheck]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨s.watches[i], hw_take, rfl⟩)
    exact tell_notifies (w := { s.watches[i] with dirty := true })
      { s with watches := recheck cfg s.watches } _ hmem
  · have hge : cfg.recheck ≤ i := Nat.le_of_not_lt hlt
    by_cases htold : told s s.watches[i] = true
    · left
      have hw_drop : s.watches[i] ∈ s.watches.drop cfg.recheck := by
        have hlen : i - cfg.recheck < (s.watches.drop cfg.recheck).length := by
          simp only [List.length_drop]; omega
        have hget : (s.watches.drop cfg.recheck)[i - cfg.recheck] = s.watches[i] := by
          simp only [List.getElem_drop, show cfg.recheck + (i - cfg.recheck) = i by omega]
        rw [← hget]
        exact List.getElem_mem hlen
      have hmem : s.watches[i] ∈ (recheck cfg s.watches).filter (told s) := by
        rw [List.mem_filter]
        refine ⟨?_, htold⟩
        rw [hrecheck]
        exact List.mem_append_right _ hw_drop
      exact tell_notifies { s with watches := recheck cfg s.watches } _ hmem
    · right
      refine ⟨hge, ?_⟩
      have htake_empty : ((s.watches.take cfg.recheck).map ({ · with dirty := true })).filter
          (!told s ·) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        simp [told]
      have hfilt : (recheck cfg s.watches).filter (!told s ·) =
          (s.watches.drop cfg.recheck).filter (!told s ·) := by
        rw [hrecheck, List.filter_append, htake_empty, List.nil_append]
      have hdrop_len : i - cfg.recheck < (s.watches.drop cfg.recheck).length := by
        simp only [List.length_drop]; omega
      have hdrop_eq : (s.watches.drop cfg.recheck)[i - cfg.recheck] = s.watches[i] := by
        simp only [List.getElem_drop, show cfg.recheck + (i - cfg.recheck) = i by omega]
      have hnot_told : (!told s (s.watches.drop cfg.recheck)[i - cfg.recheck]) = true := by
        rw [hdrop_eq]; simp [Bool.eq_false_iff.mpr htold]
      obtain ⟨j, hj, hle, hjeq⟩ := filter_index_le
        (!told s ·) (s.watches.drop cfg.recheck) hdrop_len hnot_told
      have hj_filt : j < ((recheck cfg s.watches).filter (!told s ·)).length := by
        rw [hfilt]; exact hj
      have hj' : j < ((recheck cfg s.watches).filter (!told s ·) ++
          ((recheck cfg s.watches).filter (told s)).map
            (fun x : Watch => { x with dirty := false })).length := by
        rw [List.length_append]; omega
      have hget : ((recheck cfg s.watches).filter (!told s ·) ++
          ((recheck cfg s.watches).filter (told s)).map
            (fun x : Watch => { x with dirty := false }))[j]'hj' = s.watches[i] := by
        rw [List.getElem_append_left hj_filt]
        simpa [hfilt, hdrop_eq] using hjeq
      exact ⟨j, hj', hle, congrArg Watch.conn hget, congrArg Watch.query hget⟩

private theorem recheck_notifies_aux :
    ∀ (k : Nat) (s : State) {i : Nat} (hi : i < s.watches.length),
      i < k * cfg.recheck →
      ∃ n < k, Notified s.watches[i].conn s.watches[i].query
        (recheckTick cfg fp (recheckTicks cfg fp s n)).2
  | 0, _, _, _, hlt => by simp at hlt
  | k + 1, s, i, hi, hlt => by
    rcases recheckTick_advances cfg fp s hi with hnow | ⟨hge, j, hj, hle, hc, hq⟩
    · exact ⟨0, Nat.zero_lt_succ k, hnow⟩
    · have hjlt : j < k * cfg.recheck := by
        have hr : 0 < cfg.recheck := by unfold Config.recheck; omega
        have : (k + 1) * cfg.recheck = k * cfg.recheck + cfg.recheck := Nat.succ_mul k cfg.recheck
        omega
      obtain ⟨n, hn, hnot⟩ := recheck_notifies_aux k (recheckTick cfg fp s).1 hj hjlt
      refine ⟨n + 1, Nat.succ_lt_succ hn, ?_⟩
      rw [← hc, ← hq]
      exact hnot

/-- **Every watch is notified within `cfg.interval` re-check cycles**, regardless of whether any
commit notification was heard. -/
theorem recheck_notifies_within_interval
    {s : State} (hb : Bounded cfg s) {w : Watch} (hw : w ∈ s.watches) :
    ∃ n < cfg.interval, Notified w.conn w.query
      (recheckTick cfg fp (recheckTicks cfg fp s n)).2 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  have hlen : s.watches.length ≤ cfg.watches_max := hb.watches_le
  have hr : 0 < cfg.recheck := by unfold Config.recheck; omega
  have hbound : cfg.watches_max ≤ cfg.interval * cfg.recheck := by
    unfold Config.interval
    have hdiv := Nat.div_add_mod (cfg.watches_max + cfg.recheck - 1) cfg.recheck
    have hmod := Nat.mod_lt (cfg.watches_max + cfg.recheck - 1) hr
    rw [Nat.mul_comm]
    omega
  exact recheck_notifies_aux cfg fp cfg.interval s hi (by omega)

/-! ## Functional equivalence of `Indexed` (`HashMap`/`HashSet`) to the list reference `State` -/

namespace Indexed

/-- Functional refinement invariant relating `IndexedState` to the list reference `State`. -/
structure Refines (spec : IndexSpec) (s : IndexedState)
    (r : State) : Prop where
  conns_nodup : (r.conns.map (·.id)).Nodup
  conns_get : ∀ c, s.conns[c]? = clientOf r c
  connsOf_eq : ∀ k, s.connsOf.getD k 0 = connsOf r k
  watchesOf_eq : ∀ k, s.watchesOf.getD k 0 = watchesOf r k
  owned : ∀ w ∈ r.watches, (clientOf r w.conn).isSome
  watches_nodup : (r.watches.map fun w => (w.conn, w.query)).Nodup
  watches_none : ∀ c q, s.watches[(c, q)]? = none ↔ ∀ w ∈ r.watches, ¬(w.conn = c ∧ w.query = q)
  watches_some : ∀ c q e, s.watches[(c, q)]? = some e →
    ∃ w ∈ r.watches, w.conn = c ∧ w.query = q ∧ e.reads = w.reads ∧ e.dirty = w.dirty ∧
      e.buckets = spec.readBuckets w.reads ∧ e.seq < s.nextSeq
  lru_eq : (liveLru s.watches s.lruFront s.lruBack).map (fun x => (x.2.1, x.2.2)) =
    r.watches.map (fun w => (w.conn, w.query))
  lru_sorted : (liveLru s.watches s.lruFront s.lruBack).Pairwise (fun a b => a.1 < b.1)
  lru_bound : ∀ item ∈ s.lruFront ++ s.lruBack, item.1 < s.nextSeq
  byConn_ok : ∀ c q, (s.byConn[c]?.any (·.contains q)) = s.watches.contains (c, q)
  byBucket_ok : ∀ (b : SpanBucket) (k : Nat × Nat), (s.byBucket[b]?.any (·.contains k)) =
    (s.watches[k]?.any fun e => e.buckets.contains b)
  dirty_ok : ∀ (k : Nat × Nat), s.dirtySet.contains k = (s.watches[k]?.any (·.dirty))
  lost_eq : s.lost = r.lost
  log_eq : s.log = r.log
  heardSince_eq : s.heardSince = r.heardSince
  dropped_eq : s.dropped = r.dropped

/-! ### Generic list & map helper lemmas -/

private theorem nodup_length_eq {α : Type} [DecidableEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 ↔ x ∈ l2) → l1.length = l2.length
  | [], l2, _, _, hmem => by
    cases l2 with
    | nil => rfl
    | cons y _ => exfalso; exact absurd ((hmem y).mpr List.mem_cons_self) (by simp)
  | x :: xs, l2, h1, h2, hmem => by
    have ⟨hx_not, hxs⟩ := List.nodup_cons.mp h1
    have hx_in : x ∈ l2 := (hmem x).mp List.mem_cons_self
    have h2' : (l2.erase x).Nodup := h2.erase x
    have hmem' : ∀ y, y ∈ xs ↔ y ∈ l2.erase x := by
      intro y
      rw [h2.mem_erase_iff]
      constructor
      · intro hy
        refine ⟨fun heq => hx_not (heq ▸ hy), (hmem y).mp (List.mem_cons_of_mem _ hy)⟩
      · rintro ⟨hne, hy⟩
        rcases List.mem_cons.mp ((hmem y).mpr hy) with rfl | hrest
        · exact absurd rfl hne
        · exact hrest
    have ih := nodup_length_eq hxs h2' hmem'
    have hlen := List.length_erase_of_mem hx_in
    have hpos : 0 < l2.length := List.length_pos_of_mem hx_in
    simp only [List.length_cons]
    omega

private theorem pairwise_lt_eq_of_mem_iff {α : Type} (key : α → Nat)
    (hinj : ∀ a b, key a = key b → a = b) :
    ∀ {l1 l2 : List α}, l1.Pairwise (fun a b => key a < key b) →
      l2.Pairwise (fun a b => key a < key b) → (∀ x, x ∈ l1 ↔ x ∈ l2) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, hmem => by
    exfalso; exact absurd ((hmem y).mpr List.mem_cons_self) (by simp)
  | x :: _, [], _, _, hmem => by
    exfalso; exact absurd ((hmem x).mp List.mem_cons_self) (by simp)
  | x :: xs, y :: ys, h1, h2, hmem => by
    have ⟨hx, hxs⟩ := List.pairwise_cons.mp h1
    have ⟨hy, hys⟩ := List.pairwise_cons.mp h2
    have hxy : x = y := by
      have hx_in : x ∈ y :: ys := (hmem x).mp List.mem_cons_self
      have hy_in : y ∈ x :: xs := (hmem y).mpr List.mem_cons_self
      rcases List.mem_cons.mp hx_in with rfl | hx_ys
      · rfl
      · rcases List.mem_cons.mp hy_in with rfl | hy_xs
        · rfl
        · have hlt1 := hx y hy_xs
          have hlt2 := hy x hx_ys
          omega
    subst hxy
    congr 1
    refine pairwise_lt_eq_of_mem_iff key hinj hxs hys fun z => ?_
    constructor
    · intro hz
      rcases List.mem_cons.mp ((hmem z).mp (List.mem_cons_of_mem _ hz)) with rfl | hz_ys
      · have := hx z hz; omega
      · exact hz_ys
    · intro hz
      rcases List.mem_cons.mp ((hmem z).mpr (List.mem_cons_of_mem _ hz)) with rfl | hz_xs
      · have := hy z hz; omega
      · exact hz_xs

private theorem pairwise_strict_of_mergeSort {α : Type} (key : α → Nat) {l : List α}
    (hinj : ∀ a ∈ l, ∀ b ∈ l, key a = key b → a = b) (hnodup : l.Nodup) :
    (l.mergeSort (fun a b => decide (key a ≤ key b))).Pairwise (fun a b => key a < key b) := by
  have hle : (l.mergeSort (fun a b => decide (key a ≤ key b))).Pairwise
      (fun a b => decide (key a ≤ key b) = true) :=
    List.pairwise_mergeSort (le := fun a b => decide (key a ≤ key b))
      (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; omega) l
  have hperm := List.mergeSort_perm l (fun a b => decide (key a ≤ key b))
  have hnd : (l.mergeSort (fun a b => decide (key a ≤ key b))).Nodup := hperm.nodup_iff.mpr hnodup
  have aux : ∀ {m : List α}, m.Nodup → m.Pairwise (fun a b => decide (key a ≤ key b) = true) →
      (∀ a ∈ m, ∀ b ∈ m, key a = key b → a = b) → m.Pairwise (fun a b => key a < key b) := by
    intro m hm hpw hinj'
    induction m with
    | nil => exact .nil
    | cons a rest ih =>
      have ⟨ha_not, hrest_nd⟩ := List.nodup_cons.mp hm
      have ⟨ha_le, hrest_le⟩ := List.pairwise_cons.mp hpw
      refine List.pairwise_cons.mpr ⟨fun b hb => ?_, ih hrest_nd hrest_le
        (fun x hx y hy => hinj' x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
      have h1 : key a ≤ key b := by simpa using ha_le b hb
      have hne : key a ≠ key b := fun heq => by
        have hab := hinj' a List.mem_cons_self b (List.mem_cons_of_mem _ hb) heq
        subst hab; exact ha_not hb
      omega
  exact aux hnd hle fun a ha b hb => hinj a (hperm.mem_iff.mp ha) b (hperm.mem_iff.mp hb)

private theorem nodup_of_distinct {α : Type} [DecidableEq α] {l : List α}
    (h : l.Pairwise (fun a b => (a == b) = false)) : l.Nodup :=
  h.imp fun hne heq => by subst heq; simp at hne

private theorem mem_watch_unique {ws : List Watch}
    (hnd : (ws.map fun w => (w.conn, w.query)).Nodup) {w1 w2 : Watch}
    (h1 : w1 ∈ ws) (h2 : w2 ∈ ws) (hc : w1.conn = w2.conn) (hq : w1.query = w2.query) :
    w1 = w2 := by
  induction ws with
  | nil => cases h1
  | cons w rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hw_not, hrest⟩ := hnd
    rcases List.mem_cons.mp h1 with rfl | h1'
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · rfl
      · exfalso
        exact hw_not (List.mem_map.mpr ⟨w2, h2', Prod.ext hc.symm hq.symm⟩)
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exfalso
        exact hw_not (List.mem_map.mpr ⟨w1, h1', Prod.ext hc hq⟩)
      · exact ih hrest h1' h2'

/-! ### Index helper lemmas (`addConn`, `removeConn`, `addBuckets`, `removeBuckets`, `popLive`) -/

private theorem contains_addConn (byC : Std.HashMap Nat (Std.HashSet Nat)) (c : Nat) (q : Nat)
    (c' : Nat) (q' : Nat) :
    ((addConn byC c q)[c']?.any (·.contains q')) =
      ((byC[c']?.any (·.contains q')) || (c' == c && q' == q)) := by
  unfold addConn
  rw [Std.HashMap.getElem?_insert]
  by_cases hc : c = c'
  · subst hc
    simp only [beq_self_eq_true, ↓reduceIte, Option.any_some, Std.HashSet.contains_insert,
      Bool.true_and]
    cases byC[c]? with
    | none =>
      by_cases hq : q = q'
      · subst hq; simp
      · simp [beq_false_of_ne hq, beq_false_of_ne (Ne.symm hq)]
    | some s =>
      simp only [Option.getD_some, Option.any_some]
      by_cases hq : q = q'
      · subst hq; simp
      · simp [beq_false_of_ne hq, beq_false_of_ne (Ne.symm hq)]
  · simp [beq_false_of_ne hc, beq_false_of_ne (Ne.symm hc)]

private theorem contains_removeConn (byC : Std.HashMap Nat (Std.HashSet Nat)) (c : Nat) (q : Nat)
    (c' : Nat) (q' : Nat) :
    ((removeConn byC c q)[c']?.any (·.contains q')) =
      ((byC[c']?.any (·.contains q')) && !(c' == c && q' == q)) := by
  unfold removeConn
  cases hget : byC[c]? with
  | none =>
    by_cases hc : c' = c
    · subst hc; simp [hget]
    · simp [beq_false_of_ne hc]
  | some s =>
    simp only
    by_cases hemp : (s.erase q).isEmpty = true
    · simp only [hemp, ↓reduceIte, Std.HashMap.getElem?_erase]
      by_cases hc : c = c'
      · subst hc
        simp only [beq_self_eq_true, ↓reduceIte, Option.any_none, hget, Option.any_some,
          Bool.true_and]
        have hall := Std.HashSet.isEmpty_iff_forall_contains.mp hemp q'
        rw [Std.HashSet.contains_erase] at hall
        by_cases hq : q = q'
        · subst hq; simp
        · simp only [beq_false_of_ne hq, Bool.not_false, Bool.true_and] at hall
          simp [hall]
      · simp [beq_false_of_ne hc, beq_false_of_ne (Ne.symm hc)]
    · have hempf : (s.erase q).isEmpty = false := Bool.eq_false_iff.mpr hemp
      simp only [hempf, Bool.false_eq_true, ↓reduceIte, Std.HashMap.getElem?_insert]
      by_cases hc : c = c'
      · subst hc
        simp only [beq_self_eq_true, ↓reduceIte, Option.any_some, Std.HashSet.contains_erase,
          hget, Bool.true_and]
        by_cases hq : q = q'
        · subst hq; simp
        · simp [beq_false_of_ne hq, beq_false_of_ne (Ne.symm hq)]
      · simp [beq_false_of_ne hc, beq_false_of_ne (Ne.symm hc)]

private theorem contains_addBuckets (byB : Std.HashMap SpanBucket (Std.HashSet (Nat × Nat))) (k : Nat × Nat)
    (bs : List SpanBucket) (b' : SpanBucket) (k' : Nat × Nat) :
    ((addBuckets byB k bs)[b']?.any (·.contains k')) =
      ((byB[b']?.any (·.contains k')) || (bs.contains b' && k' == k)) := by
  unfold addBuckets
  induction bs generalizing byB with
  | nil => simp
  | cons b rest ih =>
    simp only [List.foldl_cons]
    rw [ih]
    have hstep : ((byB.insert b ((byB[b]?.getD ∅).insert k))[b']?.any (·.contains k')) =
        ((byB[b']?.any (·.contains k')) || (b' == b && k' == k)) := by
      rw [Std.HashMap.getElem?_insert]
      by_cases hb : b = b'
      · subst hb
        simp only [beq_self_eq_true, ↓reduceIte, Option.any_some, Std.HashSet.contains_insert,
          Bool.true_and]
        cases byB[b]? with
        | none =>
          by_cases hk : k = k'
          · subst hk; simp
          · simp [beq_false_of_ne hk, beq_false_of_ne (Ne.symm hk)]
        | some s =>
          simp only [Option.getD_some, Option.any_some]
          by_cases hk : k = k'
          · subst hk; simp
          · simp [beq_false_of_ne hk, beq_false_of_ne (Ne.symm hk)]
      · simp [beq_false_of_ne hb, beq_false_of_ne (Ne.symm hb)]
    rw [hstep]
    by_cases hk : k' = k <;> by_cases hb : b' = b
    · subst hk hb; simp
    · subst hk
      cases h1 : (byB[b']?.any (·.contains k')) <;> cases h2 : (rest.contains b') <;>
        simp_all [beq_false_of_ne hb]
    · subst hb; simp [beq_false_of_ne hk]
    · simp [beq_false_of_ne hk]

private theorem contains_removeBuckets (byB : Std.HashMap SpanBucket (Std.HashSet (Nat × Nat))) (k : Nat × Nat)
    (bs : List SpanBucket) (b' : SpanBucket) (k' : Nat × Nat) :
    ((removeBuckets byB k bs)[b']?.any (·.contains k')) =
      ((byB[b']?.any (·.contains k')) && !(bs.contains b' && k' == k)) := by
  unfold removeBuckets
  induction bs generalizing byB with
  | nil => simp
  | cons b rest ih =>
    simp only [List.foldl_cons]
    rw [ih]
    suffices hstep : ((match byB[b]? with
        | none => byB
        | some s =>
          let s' := s.erase k
          if s'.isEmpty then byB.erase b else byB.insert b s')[b']?.any (·.contains k')) =
        ((byB[b']?.any (·.contains k')) && !(b' == b && k' == k)) by
      refine (congrArg (· && !(rest.contains b' && k' == k)) hstep).trans ?_
      by_cases hk : k' = k <;> by_cases hb : b' = b
      · subst hk hb; simp
      · subst hk
        cases h1 : (byB[b']?.any (·.contains k')) <;> cases h2 : (rest.contains b') <;>
          simp_all [beq_false_of_ne hb]
      · subst hb; simp [beq_false_of_ne hk]
      · simp [beq_false_of_ne hk]
    cases hget : byB[b]? with
    | none =>
      by_cases hb : b' = b
      · subst hb; simp [hget]
      · simp [beq_false_of_ne hb]
    | some s =>
      simp only
      by_cases hemp : (s.erase k).isEmpty = true
      · simp only [hemp, ↓reduceIte, Std.HashMap.getElem?_erase]
        by_cases hb : b = b'
        · subst hb
          simp only [beq_self_eq_true, ↓reduceIte, Option.any_none, hget, Option.any_some,
            Bool.true_and]
          have hall := Std.HashSet.isEmpty_iff_forall_contains.mp hemp k'
          rw [Std.HashSet.contains_erase] at hall
          by_cases hk : k = k'
          · subst hk; simp
          · simp only [beq_false_of_ne hk, Bool.not_false, Bool.true_and] at hall
            simp [hall]
        · simp [beq_false_of_ne hb, beq_false_of_ne (Ne.symm hb)]
      · have hempf : (s.erase k).isEmpty = false := Bool.eq_false_iff.mpr hemp
        simp only [hempf, Bool.false_eq_true, ↓reduceIte, Std.HashMap.getElem?_insert]
        by_cases hb : b = b'
        · subst hb
          simp only [beq_self_eq_true, ↓reduceIte, Option.any_some, Std.HashSet.contains_erase,
            hget, Bool.true_and]
          by_cases hk : k = k'
          · subst hk; simp
          · simp [beq_false_of_ne hk, beq_false_of_ne (Ne.symm hk)]
        · simp [beq_false_of_ne hb, beq_false_of_ne (Ne.symm hb)]

private theorem popLive_spec (watches : Std.HashMap (Nat × Nat) WatchEntry) :
    ∀ (n : Nat) (front back : List (Nat × Nat × Nat)),
      let (taken, f', b') := popLive watches n front back
      taken = (liveLru watches front back).take n ∧
      liveLru watches f' b' = (liveLru watches front back).drop n ∧
      (∀ x ∈ taken ++ f' ++ b', x ∈ front ++ back)
  | 0, front, back => by simp [popLive, liveLru]
  | n + 1, [], [] => by simp [popLive, liveLru]
  | n + 1, [], b :: bs => by
    simp only [popLive]
    have ih := popLive_spec watches (n + 1) (b :: bs).reverse []
    rcases hrec : popLive watches (n + 1) (b :: bs).reverse [] with ⟨t, f', b'⟩
    rw [hrec] at ih
    refine ⟨by simpa [liveLru] using ih.1, by simpa [liveLru] using ih.2.1, fun x hx => ?_⟩
    have hmem := ih.2.2 x hx
    simpa [or_comm] using hmem
  | n + 1, (seq, c, q) :: front, back => by
    simp only [popLive]
    cases hget : watches[(c, q)]? with
    | none =>
      have ih := popLive_spec watches (n + 1) front back
      rcases hrec : popLive watches (n + 1) front back with ⟨t, f', b'⟩
      rw [hrec] at ih
      refine ⟨by simpa [liveLru, isLive, hget] using ih.1,
        by simpa [liveLru, isLive, hget] using ih.2.1,
        fun x hx => List.mem_cons_of_mem _ (ih.2.2 x hx)⟩
    | some e =>
      by_cases hseq : e.seq = seq
      · subst hseq
        simp only [beq_self_eq_true, ↓reduceIte]
        have ih := popLive_spec watches n front back
        rcases hrec : popLive watches n front back with ⟨rest, f', b'⟩
        rw [hrec] at ih
        simp only [liveLru, List.cons_append, List.filter_cons, isLive, hget, beq_self_eq_true,
          ↓reduceIte, List.take_succ_cons, List.drop_succ_cons]
        refine ⟨congrArg _ ih.1, ih.2.1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih.2.2 x hrest)
      · have hneq : (e.seq == seq) = false := beq_false_of_ne hseq
        simp only [hneq, Bool.false_eq_true, ↓reduceIte]
        have ih := popLive_spec watches (n + 1) front back
        rcases hrec : popLive watches (n + 1) front back with ⟨t, f', b'⟩
        rw [hrec] at ih
        refine ⟨by simpa [liveLru, isLive, hget, hneq] using ih.1,
          by simpa [liveLru, isLive, hget, hneq] using ih.2.1,
          fun x hx => List.mem_cons_of_mem _ (ih.2.2 x hx)⟩
termination_by _ front back => (front.length + back.length, if front.isEmpty then 1 else 0)
decreasing_by
  all_goals simp_wf
  · right; simp
  · left; omega
  · left; omega
  · left; omega

private theorem nodup_of_map {α β : Type} (f : α → β) :
    ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_map.mpr ⟨x, hm, rfl⟩), nodup_of_map f h.2⟩

/-! ### Derived size and lookup equalities from `Refines` -/

theorem clientOf_isSome_iff {r : State} {c : Nat} : (clientOf r c).isSome ↔ c ∈ r.conns.map (·.id) := by
  simp only [clientOf, Option.isSome_map, List.find?_isSome, List.mem_map, beq_iff_eq]

private theorem Refines.conns_contains {spec : IndexSpec} {s : IndexedState}
    {r : State} (h : Refines spec s r) (c : Nat) : s.conns.contains c = (clientOf r c).isSome := by
  rw [Std.HashMap.contains_eq_isSome_getElem?, h.conns_get]

private theorem Refines.conns_size {spec : IndexSpec} {s : IndexedState}
    {r : State} (h : Refines spec s r) : s.conns.size = r.conns.length := by
  rw [← Std.HashMap.length_keys, ← List.length_map (f := fun x : Conn => x.id)]
  refine nodup_length_eq (nodup_of_distinct Std.HashMap.distinct_keys) h.conns_nodup fun c => ?_
  rw [Std.HashMap.mem_keys, Std.HashMap.mem_iff_contains, h.conns_contains, ← clientOf_isSome_iff]

theorem getD_bump (m : Std.HashMap Client Nat) (k k' : Client) :
    (bump m k).getD k' 0 = m.getD k' 0 + if k = k' then 1 else 0 := by
  unfold bump
  rw [Std.HashMap.getD_insert]
  by_cases hk : k = k' <;> simp [hk]

theorem getD_drop (m : Std.HashMap Client Nat) (k k' : Client) :
    (drop m k).getD k' 0 = m.getD k' 0 - if k = k' then 1 else 0 := by
  unfold drop
  split
  · rw [Std.HashMap.getD_erase]
    by_cases hk : k = k' <;> simp_all <;> omega
  · rw [Std.HashMap.getD_insert]
    by_cases hk : k = k' <;> simp_all

private theorem Refines.watches_size {spec : IndexSpec} {s : IndexedState}
    {r : State} (h : Refines spec s r) : s.watches.size = r.watches.length := by
  rw [← Std.HashMap.length_keys, ← List.length_map (f := fun w : Watch => (w.conn, w.query))]
  refine nodup_length_eq (nodup_of_distinct Std.HashMap.distinct_keys) h.watches_nodup fun ⟨c, q⟩ => ?_
  rw [Std.HashMap.mem_keys, Std.HashMap.mem_iff_contains, Std.HashMap.contains_eq_isSome_getElem?]
  cases hget : s.watches[(c, q)]? with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, List.mem_map, not_exists, not_and]
    intro w hw heq
    have ⟨hc, hq⟩ := Prod.mk.inj heq
    exact (h.watches_none c q).mp hget w hw ⟨hc, hq⟩
  | some e =>
    simp only [Option.isSome_some, true_iff, List.mem_map]
    obtain ⟨w, hw, hc, hq, _⟩ := h.watches_some c q e hget
    exact ⟨w, hw, Prod.ext hc hq⟩

private theorem Refines.held_eq {spec : IndexSpec} {s : IndexedState}
    {r : State} (h : Refines spec s r) (c : Nat) :
    held s c = Live.held r c := by
  unfold held Live.held
  have hnd : ((r.watches.filter (·.conn == c)).map (·.query)).Nodup := by
    have hsub : ((r.watches.filter (·.conn == c)).map fun w => (w.conn, w.query)).Nodup :=
      (List.Sublist.map _ List.filter_sublist).nodup h.watches_nodup
    have hmap : ((r.watches.filter (·.conn == c)).map fun w => (w.conn, w.query)) =
        ((r.watches.filter (·.conn == c)).map (·.query)).map (c, ·) := by
      induction r.watches with
      | nil => rfl
      | cons w rest ih =>
        by_cases hc : w.conn = c
        · subst hc; simp [ih]
        · simp [beq_false_of_ne hc, ih]
    rw [hmap] at hsub
    exact nodup_of_map _ hsub
  rw [← List.length_map (f := Watch.query)]
  cases hget : s.byConn[c]? with
  | none =>
    simp only [Option.map_none, Option.getD_none]
    symm
    rw [List.length_eq_zero_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro w hw hc
    have hce : w.conn = c := by simpa using hc
    subst hce
    have hcon := h.byConn_ok w.conn w.query
    rw [hget] at hcon
    simp only [Option.any_none] at hcon
    have hnone : s.watches[(w.conn, w.query)]? = none := by
      rw [Std.HashMap.contains_eq_isSome_getElem?] at hcon
      cases hg : s.watches[(w.conn, w.query)]? <;> simp_all
    exact (h.watches_none w.conn w.query).mp hnone w hw ⟨rfl, rfl⟩
  | some set =>
    simp only [Option.map_some, Option.getD_some, ← Std.HashSet.length_toList]
    refine nodup_length_eq (nodup_of_distinct Std.HashSet.distinct_toList) hnd fun q => ?_
    rw [Std.HashSet.mem_toList, Std.HashSet.mem_iff_contains]
    have hcon := h.byConn_ok c q
    rw [hget, Option.any_some] at hcon
    rw [hcon, Std.HashMap.contains_eq_isSome_getElem?]
    cases hg : s.watches[(c, q)]? with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, List.mem_map, List.mem_filter,
        not_exists, not_and]
      intro w ⟨hw, hc⟩ hq
      exact (h.watches_none c q).mp hg w hw ⟨by simpa using hc, hq⟩
    | some e =>
      simp only [Option.isSome_some, true_iff, List.mem_map, List.mem_filter]
      obtain ⟨w, hw, hc, hq, _⟩ := h.watches_some c q e hg
      exact ⟨w, ⟨hw, by simp [hc]⟩, hq⟩

private theorem Refines.missed_eq {spec : IndexSpec} {s : IndexedState}
    {r : State} (h : Refines spec s r) (reads : List Span) (v : Version) :
    Indexed.missed spec s reads v = Live.missed spec.fp r reads v := by
  simp [Indexed.missed, Live.missed, h.log_eq, h.heardSince_eq, h.dropped_eq]

private theorem Refines.any_is_iff {spec : IndexSpec} {s : IndexedState}
    {r : State} (h : Refines spec s r) (c : Nat) (q : Nat) :
    r.watches.any (Watch.is c q) = s.watches.contains (c, q) := by
  rw [Std.HashMap.contains_eq_isSome_getElem?]
  cases hg : s.watches[(c, q)]? with
  | none =>
    simp only [Option.isSome_none, List.any_eq_false]
    intro w hw
    simp only [Watch.is, Bool.and_eq_true, beq_iff_eq]
    exact (h.watches_none c q).mp hg w hw
  | some e =>
    simp only [Option.isSome_some, List.any_eq_true]
    obtain ⟨w, hw, hc, hq, _⟩ := h.watches_some c q e hg
    exact ⟨w, hw, by simp [Watch.is, hc, hq]⟩

private theorem Refines.watch_of_mem {spec : IndexSpec} {s : IndexedState}
    {r : State} (h : Refines spec s r) {w : Watch} (hw : w ∈ r.watches) :
    ∃ e, s.watches[(w.conn, w.query)]? = some e ∧ e.reads = w.reads ∧ e.dirty = w.dirty ∧
      e.buckets = spec.readBuckets w.reads ∧ e.seq < s.nextSeq := by
  cases hg : s.watches[(w.conn, w.query)]? with
  | none => exfalso; exact (h.watches_none w.conn w.query).mp hg w hw ⟨rfl, rfl⟩
  | some e =>
    obtain ⟨w', hw', hc, hq, hre, hdir, hbk, hlt⟩ := h.watches_some w.conn w.query e hg
    have heq := mem_watch_unique h.watches_nodup hw' hw hc hq
    subst heq
    exact ⟨e, rfl, hre, hdir, hbk, hlt⟩

private theorem Refines.lru_mem_seq {spec : IndexSpec} {s : IndexedState}
    {r : State} (h : Refines spec s r) {c : Nat} {q : Nat} {e : WatchEntry}
    (hg : s.watches[(c, q)]? = some e) :
    (e.seq, c, q) ∈ liveLru s.watches s.lruFront s.lruBack := by
  obtain ⟨w, hw, hc, hq, _⟩ := h.watches_some c q e hg
  have hpair : (c, q) ∈ (liveLru s.watches s.lruFront s.lruBack).map (fun x => (x.2.1, x.2.2)) := by
    rw [h.lru_eq]
    exact List.mem_map.mpr ⟨w, hw, Prod.ext hc hq⟩
  obtain ⟨⟨seq, c', q'⟩, hmem, heq⟩ := List.mem_map.mp hpair
  have ⟨hc', hq'⟩ := Prod.mk.inj heq
  subst hc'; subst hq'
  have hlive := (List.mem_filter.mp hmem).2
  simp only [isLive, hg, beq_iff_eq] at hlive
  simpa [hlive] using hmem

private theorem Refines.lru_live {s : IndexedState}
    {seq : Nat} {c : Nat} {q : Nat}
    (hmem : (seq, c, q) ∈ liveLru s.watches s.lruFront s.lruBack) :
    ∃ e, s.watches[(c, q)]? = some e ∧ e.seq = seq := by
  have hlive := (List.mem_filter.mp hmem).2
  simp only [isLive] at hlive
  cases hg : s.watches[(c, q)]? with
  | none => simp [hg] at hlive
  | some e =>
    rw [hg] at hlive
    exact ⟨e, rfl, by simpa using hlive⟩

private theorem Refines.seq_inj {spec : IndexSpec} {s : IndexedState}
    {r : State} (h : Refines spec s r) {k1 k2 : Nat × Nat} {e1 e2 : WatchEntry}
    (h1 : s.watches[k1]? = some e1) (h2 : s.watches[k2]? = some e2) (hseq : e1.seq = e2.seq) :
    k1 = k2 := by
  obtain ⟨c1, q1⟩ := k1
  obtain ⟨c2, q2⟩ := k2
  have hm1 := h.lru_mem_seq h1
  have hm2 := h.lru_mem_seq h2
  have haux : ∀ {l : List (Nat × Nat × Nat)}, l.Pairwise (fun a b => a.1 < b.1) →
      ∀ a ∈ l, ∀ b ∈ l, a.1 = b.1 → a = b := by
    intro l hpw
    induction l with
    | nil => intro _ ha; cases ha
    | cons x rest ih =>
      have ⟨hx, hrest⟩ := List.pairwise_cons.mp hpw
      intro a ha b hb heq
      rcases List.mem_cons.mp ha with rfl | ha'
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · have := hx b hb'; omega
      · rcases List.mem_cons.mp hb with rfl | hb'
        · have := hx a ha'; omega
        · exact ih hrest a ha' b hb' heq
  have heq := haux h.lru_sorted _ hm1 _ hm2 hseq
  exact Prod.ext (congrArg (·.2.1) heq) (congrArg (·.2.2) heq)

/-! ### Initial state and per-operation refinement proofs -/

/-- The empty indexed state refines the empty list state. -/
theorem init_refines (spec : IndexSpec) :
    Refines spec {} {} where
  conns_nodup := .nil
  conns_get _ := by simp [clientOf]
  connsOf_eq _ := by simp [connsOf]
  watchesOf_eq _ := by simp [watchesOf]
  owned _ h := by simp at h
  watches_nodup := .nil
  watches_none _ _ := by simp
  watches_some _ _ _ h := by simp at h
  lru_eq := by simp [liveLru]
  lru_sorted := by simp [liveLru]
  lru_bound _ h := by simp at h
  byConn_ok _ _ := by simp
  byBucket_ok _ _ := by simp
  dirty_ok _ := by simp
  lost_eq := rfl
  log_eq := rfl
  heardSince_eq := rfl
  dropped_eq := rfl

private theorem opened_refines (cfg : Config) (spec : IndexSpec)
    {s : IndexedState} {r : State}
    (h : Refines spec s r) (c : Nat) (k : Client) :
    let (s', o1) := Indexed.opened cfg s c k
    let (r', o2) := Live.opened cfg r c k
    Refines spec s' r' ∧ o1 = o2 := by
  unfold Indexed.opened Live.opened
  rw [h.conns_contains c, h.conns_size, h.connsOf_eq k]
  by_cases hcon : (clientOf r c).isSome = true
  · simp only [hcon, ↓reduceIte]; exact ⟨h, trivial⟩
  · have hnew : clientOf r c = none := by simpa using hcon
    simp only [hnew, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    have hnewRef : Refines spec { s with conns := s.conns.insert c k, connsOf := bump s.connsOf k }
        { r with conns := ⟨c, k⟩ :: r.conns } :=
      { h with
        conns_nodup := by
          rw [List.map_cons, List.nodup_cons]
          exact ⟨fun hm => hcon (clientOf_isSome_iff.mpr hm), h.conns_nodup⟩
        conns_get := fun c' => by
          rw [Std.HashMap.getElem?_insert, clientOf_cons, h.conns_get]
          by_cases hc : c = c' <;> simp [hc]
        connsOf_eq := fun k' => by rw [getD_bump, connsOf_cons, h.connsOf_eq]
        watchesOf_eq := fun k' => by rw [opened_watchesOf hnew h.owned, h.watchesOf_eq]
        owned := opened_owned hnew h.owned }
    by_cases hfull : cfg.conns_max ≤ r.conns.length
    · simp only [hfull, ↓reduceIte]; exact ⟨h, trivial⟩
    · simp only [hfull, ↓reduceIte]
      cases hs : cfg.connsShare k with
      | none => exact ⟨hnewRef, rfl⟩
      | some p =>
        obtain ⟨cap, why⟩ := p
        dsimp only
        by_cases hc : cap ≤ connsOf r k
        · simp only [hc, ↓reduceIte]; exact ⟨h, trivial⟩
        · simp only [hc, ↓reduceIte]; exact ⟨hnewRef, trivial⟩

private theorem liveLru_congr {ws1 ws2 : Std.HashMap (Nat × Nat) WatchEntry}
    (hseq : ∀ (k : Nat × Nat), (ws1[k]?.map (·.seq)) = (ws2[k]?.map (·.seq)))
    (front back : List (Nat × Nat × Nat)) :
    liveLru ws1 front back = liveLru ws2 front back := by
  unfold liveLru
  congr 1
  funext item
  unfold isLive
  have hk := hseq (item.2.1, item.2.2)
  cases h1 : ws1[(item.2.1, item.2.2)]? <;> cases h2 : ws2[(item.2.1, item.2.2)]? <;> simp_all

private theorem watch_refines (cfg : Config) (spec : IndexSpec)
    {s : IndexedState} {r : State}
    (h : Refines spec s r) (c : Nat) (q : Nat) (reads : List Span) (v : Version) :
    let (s', o1) := Indexed.watch cfg spec s c q reads v
    let (r', o2) := Live.watch cfg spec.fp r c q reads v
    Refines spec s' r' ∧ o1 = o2 := by
  unfold Indexed.watch Live.watch
  rw [h.missed_eq reads v, h.any_is_iff c q, Std.HashMap.contains_eq_isSome_getElem?]
  cases hg : s.watches[(c, q)]? with
  | some e =>
    simp only [Option.isSome_some, ↓reduceIte]
    let d := Live.missed spec.fp r reads v
    let newBuckets := spec.readBuckets reads
    let rws' := r.watches.map fun w => if w.is c q then { w with reads, dirty := w.dirty || d } else w
    let sws' := s.watches.insert (c, q) { e with reads, dirty := e.dirty || d, buckets := newBuckets }
    change Refines spec
      { s with
          watches := sws'
          byBucket := addBuckets (removeBuckets s.byBucket (c, q) e.buckets) (c, q) newBuckets
          dirtySet := if e.dirty || d then s.dirtySet.insert (c, q) else s.dirtySet }
      { r with watches := rws' } ∧ True
    have hmap_keys : rws'.map (fun w => (w.conn, w.query)) = r.watches.map (fun w => (w.conn, w.query)) := by
      simp only [rws', List.map_map]
      congr 1; funext w; simp only [Function.comp_def]; split <;> rfl
    have hseq_same : ∀ (k : Nat × Nat), (sws'[k]?.map (·.seq)) = (s.watches[k]?.map (·.seq)) := by
      intro k
      simp only [sws', Std.HashMap.getElem?_insert]
      by_cases hk : (c, q) = k
      · subst hk; simp [hg]
      · simp [beq_false_of_ne hk]
    have hkept : Kept r { r with watches := rws' } := map_kept r _ fun w => by split <;> rfl
    refine ⟨{
      conns_nodup := h.conns_nodup
      conns_get := h.conns_get
      connsOf_eq := h.connsOf_eq
      watchesOf_eq := fun k => (h.watchesOf_eq k).trans (hkept.watchesOf k).symm
      owned := hkept.owned h.owned
      watches_nodup := hmap_keys ▸ h.watches_nodup
      watches_none := fun c' q' => by
        simp only [sws', Std.HashMap.getElem?_insert]
        by_cases hk : (c, q) = (c', q')
        · cases hk
          simp only [beq_self_eq_true, ↓reduceIte, reduceCtorEq, false_iff, Classical.not_forall,
            Classical.not_not]
          obtain ⟨w, hw, hc, hq, _⟩ := h.watches_some c q e hg
          refine ⟨{ w with reads, dirty := w.dirty || d }, ?_, hc, hq⟩
          exact List.mem_map.mpr ⟨w, hw, by simp [Watch.is, hc, hq]⟩
        · simp only [beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte, h.watches_none]
          constructor
          · intro hall w' hw' ⟨hc', hq'⟩
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
            by_cases his : w.is c q = true
            · simp only [his, ↓reduceIte] at hc' hq'; exact hall w hw ⟨hc', hq'⟩
            · simp only [his] at hc' hq'; exact hall w hw ⟨hc', hq'⟩
          · intro hall w hw ⟨hc', hq'⟩
            have hne : w.is c q = false := by
              simp only [Watch.is, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
              by_cases hcc : w.conn = c
              · right; intro hqq; exact hk (Prod.ext (hcc.symm.trans hc') (hqq.symm.trans hq'))
              · left; exact hcc
            exact hall w (List.mem_map.mpr ⟨w, hw, by simp [hne]⟩) ⟨hc', hq'⟩
      watches_some := fun c' q' e' hg' => by
        simp only [sws', Std.HashMap.getElem?_insert] at hg'
        by_cases hk : (c, q) = (c', q')
        · cases hk
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg'
          subst hg'
          obtain ⟨w, hw, hc, hq, _, hdir, _, hlt⟩ := h.watches_some c q e hg
          refine ⟨{ w with reads, dirty := w.dirty || d }, ?_, hc, hq, rfl, by simp [hdir], rfl, hlt⟩
          exact List.mem_map.mpr ⟨w, hw, by simp [Watch.is, hc, hq]⟩
        · simp only [beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte] at hg'
          obtain ⟨w, hw, hc, hq, hre, hdir, hbk, hlt⟩ := h.watches_some c' q' e' hg'
          have hne : w.is c q = false := by
            simp only [Watch.is, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
            by_cases hcc : w.conn = c
            · right; intro hqq; exact hk (Prod.ext (hcc.symm.trans hc) (hqq.symm.trans hq))
            · left; exact hcc
          exact ⟨w, List.mem_map.mpr ⟨w, hw, by simp [hne]⟩, hc, hq, hre, hdir, hbk, hlt⟩
      lru_eq := by rw [liveLru_congr hseq_same, h.lru_eq, hmap_keys]
      lru_sorted := by rw [liveLru_congr hseq_same]; exact h.lru_sorted
      lru_bound := h.lru_bound
      byConn_ok := fun c' q' => by
        rw [h.byConn_ok, Std.HashMap.contains_insert]
        by_cases hk : (c, q) = (c', q')
        · cases hk
          simp [Std.HashMap.contains_eq_isSome_getElem?, hg]
        · simp [beq_false_of_ne hk]
      byBucket_ok := fun b' k' => by
        rw [contains_addBuckets, contains_removeBuckets, h.byBucket_ok]
        simp only [sws', Std.HashMap.getElem?_insert]
        by_cases hk : (c, q) = k'
        · subst hk; simp [hg]
        · simp [beq_false_of_ne hk, beq_false_of_ne (Ne.symm hk)]
      dirty_ok := fun k' => by
        simp only [sws', Std.HashMap.getElem?_insert]
        by_cases hk : (c, q) = k'
        · subst hk
          simp only [beq_self_eq_true, ↓reduceIte, Option.any_some]
          by_cases hd : (e.dirty || d) = true
          · simp [hd]
          · have hdf : (e.dirty || d) = false := Bool.eq_false_iff.mpr hd
            have hed : e.dirty = false := by cases he : e.dirty <;> simp_all
            have hd0 : d = false := by cases hdd : d <;> simp_all
            simp [hd0, hed, h.dirty_ok, hg]
        · simp only [beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte]
          by_cases hd : (e.dirty || d) = true
          · simp [hd, Std.HashSet.contains_insert, beq_false_of_ne hk, h.dirty_ok]
          · have hdf : (e.dirty || d) = false := Bool.eq_false_iff.mpr hd
            simp [hdf, h.dirty_ok]
      lost_eq := h.lost_eq
      log_eq := h.log_eq
      heardSince_eq := h.heardSince_eq
      dropped_eq := h.dropped_eq }, trivial⟩
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [h.conns_get c]
    cases hk : clientOf r c
    · exact ⟨h, rfl⟩
    rename_i k
    dsimp only
    rw [h.held_eq c, h.watches_size, h.watchesOf_eq k]
    by_cases href : (cfg.watches_per_conn_max ≤ Live.held r c || cfg.watches_max ≤ r.watches.length) = true
    · simp only [href, ↓reduceIte]; exact ⟨h, trivial⟩
    have hreff : (cfg.watches_per_conn_max ≤ Live.held r c || cfg.watches_max ≤ r.watches.length) = false :=
      Bool.eq_false_iff.mpr href
    simp only [hreff, Bool.false_eq_true, ↓reduceIte]
    by_cases hsh : (cfg.watchesShare k).any (· ≤ watchesOf r k) = true
    · simp only [hsh, ↓reduceIte]; exact ⟨h, trivial⟩
    · have hshf : (cfg.watchesShare k).any (· ≤ watchesOf r k) = false := Bool.eq_false_iff.mpr hsh
      simp only [hshf, Bool.false_eq_true, ↓reduceIte]
      let d := Live.missed spec.fp r reads v
      let newBuckets := spec.readBuckets reads
      let entry : WatchEntry := { reads, dirty := d, seq := s.nextSeq, buckets := newBuckets }
      let sws' := s.watches.insert (c, q) entry
      let nw : Watch := { conn := c, query := q, reads, dirty := d }
      change Refines spec
        { s with
            watches := sws'
            byConn := addConn s.byConn c q
            byBucket := addBuckets s.byBucket (c, q) newBuckets
            dirtySet := if d then s.dirtySet.insert (c, q) else s.dirtySet
            watchesOf := bump s.watchesOf k
            lruBack := (s.nextSeq, c, q) :: s.lruBack
            nextSeq := s.nextSeq + 1 }
        { r with watches := r.watches ++ [nw] } ∧ True
      have hnotmem : (c, q) ∉ r.watches.map (fun w => (w.conn, w.query)) := by
        intro hm
        obtain ⟨w, hw, heq⟩ := List.mem_map.mp hm
        have ⟨hc, hq⟩ := Prod.mk.inj heq
        exact (h.watches_none c q).mp hg w hw ⟨hc, hq⟩
      have hlru_new : liveLru sws' s.lruFront ((s.nextSeq, c, q) :: s.lruBack) =
          liveLru s.watches s.lruFront s.lruBack ++ [(s.nextSeq, c, q)] := by
        unfold liveLru
        rw [List.reverse_cons, ← List.append_assoc, List.filter_append]
        have h1 : (s.lruFront ++ s.lruBack.reverse).filter (isLive sws') =
            (s.lruFront ++ s.lruBack.reverse).filter (isLive s.watches) := by
          refine List.filter_congr fun item hitem => ?_
          have hlt : item.1 < s.nextSeq := by
            apply h.lru_bound item
            rcases List.mem_append.mp hitem with hf | hb
            · exact List.mem_append_left _ hf
            · exact List.mem_append_right _ (List.mem_reverse.mp hb)
          unfold isLive
          simp only [sws', Std.HashMap.getElem?_insert]
          by_cases hk : (c, q) = (item.2.1, item.2.2)
          · cases hk
            simp only [beq_self_eq_true, ↓reduceIte, hg]
            dsimp only [entry]
            exact beq_false_of_ne (by omega)
          · simp [beq_false_of_ne hk]
        have h2 : [(s.nextSeq, c, q)].filter (isLive sws') = [(s.nextSeq, c, q)] := by
          simp [isLive, sws', entry]
        rw [h1, h2]
      refine ⟨{
        conns_nodup := h.conns_nodup
        conns_get := h.conns_get
        connsOf_eq := h.connsOf_eq
        watchesOf_eq := fun k' => by rw [getD_bump, h.watchesOf_eq, watchesOf_append hk]
        owned := owned_append h.owned hk
        watches_nodup := by
          simp only [List.map_append, List.map_singleton]
          exact List.nodup_append.mpr ⟨h.watches_nodup, by simp,
            fun x hx y hy => by simp only [List.mem_singleton] at hy; subst hy; exact fun heq => hnotmem (heq ▸ hx)⟩
        watches_none := fun c' q' => by
          simp only [sws', Std.HashMap.getElem?_insert]
          by_cases hk : (c, q) = (c', q')
          · cases hk
            simp only [beq_self_eq_true, ↓reduceIte, reduceCtorEq, false_iff, Classical.not_forall,
              Classical.not_not]
            exact ⟨nw, by simp, rfl, rfl⟩
          · simp only [beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte, h.watches_none]
            constructor
            · intro hall w hw ⟨hc', hq'⟩
              rcases List.mem_append.mp hw with hw' | hnw
              · exact hall w hw' ⟨hc', hq'⟩
              · simp only [List.mem_singleton] at hnw; subst hnw
                exact hk (Prod.ext hc' hq')
            · intro hall w hw hcq
              exact hall w (List.mem_append_left _ hw) hcq
        watches_some := fun c' q' e' hg' => by
          simp only [sws', Std.HashMap.getElem?_insert] at hg'
          by_cases hk : (c, q) = (c', q')
          · cases hk
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg'
            subst hg'
            exact ⟨nw, by simp, rfl, rfl, rfl, rfl, rfl, Nat.lt_succ_self _⟩
          · simp only [beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte] at hg'
            obtain ⟨w, hw, hc, hq, hre, hdir, hbk, hlt⟩ := h.watches_some c' q' e' hg'
            exact ⟨w, List.mem_append_left _ hw, hc, hq, hre, hdir, hbk, Nat.lt_succ_of_lt hlt⟩
        lru_eq := by rw [hlru_new, List.map_append, h.lru_eq]; simp [nw]
        lru_sorted := by
          rw [hlru_new]
          refine List.pairwise_append.mpr ⟨h.lru_sorted, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
          simp only [List.mem_singleton] at hy; subst hy
          have hmem := (List.mem_filter.mp hx).1
          apply h.lru_bound x
          rcases List.mem_append.mp hmem with hf | hb
          · exact List.mem_append_left _ hf
          · exact List.mem_append_right _ (List.mem_reverse.mp hb)
        lru_bound := fun item hitem => by
          rcases List.mem_append.mp hitem with hf | hb
          · exact Nat.lt_succ_of_lt (h.lru_bound item (List.mem_append_left _ hf))
          · rcases List.mem_cons.mp hb with rfl | hb'
            · exact Nat.lt_succ_self _
            · exact Nat.lt_succ_of_lt (h.lru_bound item (List.mem_append_right _ hb'))
        byConn_ok := fun c' q' => by
          rw [contains_addConn, h.byConn_ok, Std.HashMap.contains_insert]
          by_cases hk : (c, q) = (c', q')
          · cases hk; simp
          · have hneq : (c' == c && q' == q) = false := by
              by_cases hc : c' = c
              · subst hc
                have hq : q' ≠ q := fun hqq => hk (Prod.ext rfl hqq.symm)
                simp [beq_false_of_ne hq]
              · simp [beq_false_of_ne hc]
            simp [beq_false_of_ne hk, hneq]
        byBucket_ok := fun b' k' => by
          rw [contains_addBuckets, h.byBucket_ok]
          simp only [sws', Std.HashMap.getElem?_insert]
          by_cases hk : (c, q) = k'
          · subst hk; simp [hg, entry]
          · simp [beq_false_of_ne hk, beq_false_of_ne (Ne.symm hk)]
        dirty_ok := fun k' => by
          simp only [sws', Std.HashMap.getElem?_insert]
          by_cases hk : (c, q) = k'
          · subst hk
            cases hd : d with
            | true => simp [entry, hd]
            | false => simp [entry, hd, h.dirty_ok, hg]
          · cases hd : d with
            | true => simp [Std.HashSet.contains_insert, beq_false_of_ne hk, h.dirty_ok]
            | false => simp [beq_false_of_ne hk, h.dirty_ok]
        lost_eq := h.lost_eq
        log_eq := h.log_eq
        heardSince_eq := h.heardSince_eq
        dropped_eq := h.dropped_eq }, trivial⟩

/-- Taking away watch `(c, q)`, held once, takes one from the count of any set its connection puts
it in. -/
private theorem count_unwatch {c q : Nat} {p : Watch → Bool} {b : Bool}
    (hp : ∀ w : Watch, w.conn = c → p w = b) :
    ∀ {l : List Watch}, (l.map fun w => (w.conn, w.query)).Nodup → ∀ {w0 : Watch}, w0 ∈ l →
      w0.conn = c → w0.query = q →
      ((l.filter (!·.is c q)).filter p).length = (l.filter p).length - if b then 1 else 0
  | [], _, _, hw, _, _ => by simp at hw
  | x :: rest, hnd, w0, hw, hc, hq => by
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases hx : x.is c q = true
    · have hxc : x.conn = c := by simp [Watch.is] at hx; exact hx.1
      have hrest : rest.filter (!·.is c q) = rest := by
        rw [List.filter_eq_self]
        intro w hw'
        simp only [Bool.not_eq_true']
        cases hwi : w.is c q
        · rfl
        · exfalso
          simp [Watch.is] at hx hwi
          exact hnd.1 (List.mem_map.mpr ⟨w, hw', by rw [hwi.1, hwi.2, hx.1, hx.2]⟩)
      have hpx := hp x hxc
      simp only [List.filter_cons, hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrest, hpx]
      cases b <;> simp
    · have hw0 : w0 ∈ rest := by
        rcases List.mem_cons.mp hw with rfl | h
        · simp [Watch.is, hc, hq] at hx
        · exact h
      have ih := count_unwatch hp hnd.2 hw0 hc hq
      have hge : (if b then 1 else 0) ≤ (rest.filter p).length := by
        cases b
        · simp
        · exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hw0, hp w0 hc⟩)
      simp only [List.filter_cons, hx, Bool.not_false, ↓reduceIte]
      cases hpx : p x <;>
        simp only [↓reduceIte, List.length_cons, Bool.false_eq_true] <;>
        rw [ih] <;> omega

private theorem unwatch_refines (spec : IndexSpec)
    {s : IndexedState} {r : State}
    (h : Refines spec s r) (c : Nat) (q : Nat) :
    Refines spec (Indexed.unwatch s c q) { r with watches := r.watches.filter (!·.is c q) } := by
  unfold Indexed.unwatch
  cases hg : s.watches[(c, q)]? with
  | none =>
    have hfilt : r.watches.filter (!·.is c q) = r.watches := by
      rw [List.filter_eq_self]
      intro w hw
      simp only [Bool.not_eq_true', Watch.is, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases hc : w.conn = c
      · right; intro hq; exact (h.watches_none c q).mp hg w hw ⟨hc, hq⟩
      · left; exact hc
    have hr : { r with watches := r.watches.filter (!·.is c q) } = r := by cases r; simpa using hfilt
    rw [hr]; exact h
  | some e =>
    let sws' := s.watches.erase (c, q)
    have hlru_er : liveLru sws' s.lruFront s.lruBack =
        (liveLru s.watches s.lruFront s.lruBack).filter (fun x => !(x.2.1 == c && x.2.2 == q)) := by
      unfold liveLru
      rw [List.filter_filter]
      refine List.filter_congr fun item _ => ?_
      unfold isLive
      simp only [sws', Std.HashMap.getElem?_erase]
      by_cases hk : (c, q) = (item.2.1, item.2.2)
      · cases hk; simp
      · have hneq : (item.2.1 == c && item.2.2 == q) = false := by
          by_cases hc : item.2.1 = c
          · subst hc; simp [beq_false_of_ne (fun hq => hk (Prod.ext rfl hq.symm))]
          · simp [beq_false_of_ne hc]
        simp [beq_false_of_ne hk, hneq]
    have hmap_filt : ∀ {l : List Watch},
        (l.filter (!·.is c q)).map (fun w => (w.conn, w.query)) =
        (l.map (fun w => (w.conn, w.query))).filter (fun p => !(p.1 == c && p.2 == q)) := by
      intro l
      induction l with
      | nil => rfl
      | cons w rest ih =>
        simp only [List.filter_cons, List.map_cons]
        have hcond : (!w.is c q) = !(w.conn == c && w.query == q) := rfl
        rw [hcond]
        cases !(w.conn == c && w.query == q) <;> simp [ih]
    have hmap_lru : ((liveLru s.watches s.lruFront s.lruBack).filter
        (fun x => !(x.2.1 == c && x.2.2 == q))).map (fun x => (x.2.1, x.2.2)) =
        ((liveLru s.watches s.lruFront s.lruBack).map (fun x => (x.2.1, x.2.2))).filter
        (fun p => !(p.1 == c && p.2 == q)) := by
      induction liveLru s.watches s.lruFront s.lruBack with
      | nil => rfl
      | cons x rest ih =>
        simp only [List.filter_cons, List.map_cons]
        cases !(x.2.1 == c && x.2.2 == q) <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]
    obtain ⟨w0, hw0, hc0, hq0, -⟩ := h.watches_some c q e hg
    change Refines spec
      { s with
          watches := sws'
          watchesOf := match s.conns[c]? with
            | some k => drop s.watchesOf k
            | none => s.watchesOf
          byConn := removeConn s.byConn c q
          byBucket := removeBuckets s.byBucket (c, q) e.buckets
          dirtySet := s.dirtySet.erase (c, q) } _
    refine {
      conns_nodup := h.conns_nodup
      conns_get := h.conns_get
      connsOf_eq := h.connsOf_eq
      watchesOf_eq := fun k' => by
        have hcount := count_unwatch (c := c) (q := q) (p := fun w => clientOf r w.conn == some k')
          (b := clientOf r c == some k') (fun w hw => by rw [hw]) h.watches_nodup hw0 hc0 hq0
        simp only [watchesOf]
        change _ = ((r.watches.filter (!·.is c q)).filter fun w => clientOf r w.conn == some k').length
        rw [hcount, h.conns_get]
        cases hk : clientOf r c with
        | none => simp [h.watchesOf_eq, watchesOf]
        | some k =>
          rw [getD_drop, h.watchesOf_eq]
          by_cases hkk : k = k' <;> simp [hkk, watchesOf]
      owned := fun w hw => h.owned w (List.mem_filter.mp hw).1
      watches_nodup := (List.Sublist.map _ List.filter_sublist).nodup h.watches_nodup
      watches_none := fun c' q' => by
        simp only [sws', Std.HashMap.getElem?_erase]
        by_cases hk : (c, q) = (c', q')
        · cases hk
          simp only [beq_self_eq_true, ↓reduceIte, true_iff]
          intro w hw ⟨hc, hq⟩
          have hf := (List.mem_filter.mp hw).2
          simp [Watch.is, hc, hq] at hf
        · simp only [beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte, h.watches_none]
          constructor
          · intro hall w hw hcq; exact hall w (List.mem_filter.mp hw).1 hcq
          · intro hall w hw ⟨hc, hq⟩
            have hkeep : (!w.is c q) = true := by
              simp only [Bool.not_eq_true', Watch.is, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
              by_cases hcc : w.conn = c
              · right; intro hqq; exact hk (Prod.ext (hcc.symm.trans hc) (hqq.symm.trans hq))
              · left; exact hcc
            exact hall w (List.mem_filter.mpr ⟨hw, hkeep⟩) ⟨hc, hq⟩
      watches_some := fun c' q' e' hg' => by
        simp only [sws', Std.HashMap.getElem?_erase] at hg'
        by_cases hk : (c, q) = (c', q')
        · cases hk; simp at hg'
        · simp only [beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte] at hg'
          obtain ⟨w, hw, hc, hq, hre, hdir, hbk, hlt⟩ := h.watches_some c' q' e' hg'
          have hkeep : (!w.is c q) = true := by
            simp only [Bool.not_eq_true', Watch.is, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
            by_cases hcc : w.conn = c
            · right; intro hqq; exact hk (Prod.ext (hcc.symm.trans hc) (hqq.symm.trans hq))
            · left; exact hcc
          exact ⟨w, List.mem_filter.mpr ⟨hw, hkeep⟩, hc, hq, hre, hdir, hbk, hlt⟩
      lru_eq := by rw [hlru_er, hmap_lru, h.lru_eq, ← hmap_filt]
      lru_sorted := by rw [hlru_er]; exact h.lru_sorted.filter _
      lru_bound := h.lru_bound
      byConn_ok := fun c' q' => by
        rw [contains_removeConn, h.byConn_ok, Std.HashMap.contains_erase]
        by_cases hk : (c, q) = (c', q')
        · cases hk; simp
        · have hneq : (c' == c && q' == q) = false := by
            by_cases hc : c' = c
            · subst hc; simp [beq_false_of_ne (fun hq => hk (Prod.ext rfl hq.symm))]
            · simp [beq_false_of_ne hc]
          simp [beq_false_of_ne hk, hneq]
      byBucket_ok := fun b' k' => by
        rw [contains_removeBuckets, h.byBucket_ok]
        simp only [sws', Std.HashMap.getElem?_erase]
        by_cases hk : (c, q) = k'
        · subst hk; simp [hg]
        · simp [beq_false_of_ne hk, beq_false_of_ne (Ne.symm hk)]
      dirty_ok := fun k' => by
        simp only [sws', Std.HashSet.contains_erase, Std.HashMap.getElem?_erase]
        by_cases hk : (c, q) = k'
        · subst hk; simp
        · simp [beq_false_of_ne hk, h.dirty_ok]
      lost_eq := h.lost_eq
      log_eq := h.log_eq
      heardSince_eq := h.heardSince_eq
      dropped_eq := h.dropped_eq }

/-- Taking away connection `c`, open once, takes one from its client's count. -/
private theorem count_conns_gone {c : Nat} {k : Client} :
    ∀ (l : List Conn), (l.map (·.id)).Nodup →
      ((l.filter (·.id != c)).filter (·.client == k)).length =
        (l.filter (·.client == k)).length - if (l.find? (·.id == c)).map (·.client) = some k then 1 else 0
  | [], _ => by simp
  | x :: rest, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases hx : x.id = c
    · have hrest : rest.filter (·.id != c) = rest := by
        rw [List.filter_eq_self]
        intro y hy
        simp only [bne_iff_ne, ne_eq]
        intro hyc; exact hnd.1 (List.mem_map.mpr ⟨y, hy, by rw [hyc, hx]⟩)
      by_cases hk : x.client = k <;> simp [hx, hrest, hk]
    · have ih := count_conns_gone (c := c) (k := k) rest hnd.2
      have hge : (if (rest.find? (·.id == c)).map (·.client) = some k then 1 else 0) ≤
          (rest.filter (·.client == k)).length := by
        split
        · next hf =>
          obtain ⟨y, hy, hyk⟩ := Option.map_eq_some_iff.mp hf
          exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hy, by simp [hyk]⟩)
        · exact Nat.zero_le _
      have hxc : (x.id == c) = false := beq_false_of_ne hx
      have hxc' : (x.id != c) = true := by simp [hx]
      by_cases hk : x.client = k
      · simp only [List.filter_cons, List.find?_cons, hxc, hxc', hk, beq_self_eq_true, ↓reduceIte,
          List.length_cons]
        rw [ih]; omega
      · have hk' : (x.client == k) = false := beq_false_of_ne hk
        simp only [List.filter_cons, List.find?_cons, hxc, hxc', hk', ↓reduceIte, Bool.false_eq_true]
        exact ih

private theorem gone_refines (spec : IndexSpec)
    {s : IndexedState} {r : State}
    (h : Refines spec s r) (c : Nat) :
    Refines spec (Indexed.gone s c)
      { r with conns := r.conns.filter (·.id != c), watches := r.watches.filter (·.conn != c) } := by
  unfold Indexed.gone
  have hfold : ∀ (qs : List Nat) (s0 : IndexedState) (r0 : State),
      Refines spec s0 r0 →
      Refines spec (qs.foldl (fun acc q => Indexed.unwatch acc c q) s0)
        { r0 with watches := r0.watches.filter (fun w => !(w.conn == c && qs.contains w.query)) } := by
    intro qs
    induction qs with
    | nil =>
      intro s0 r0 h0
      have hr0 : { r0 with watches := r0.watches.filter (fun w => !(w.conn == c && ([] : List Nat).contains w.query)) } = r0 := by
        cases r0; simp
      rw [hr0]; exact h0
    | cons q rest ih =>
      intro s0 r0 h0
      simp only [List.foldl_cons]
      have h1 := unwatch_refines spec h0 c q
      have h2 := ih _ _ h1
      have hfilt : (r0.watches.filter (!·.is c q)).filter
          (fun w => !(w.conn == c && rest.contains w.query)) =
          r0.watches.filter (fun w => !(w.conn == c && (q :: rest).contains w.query)) := by
        rw [List.filter_filter]
        refine List.filter_congr fun w _ => ?_
        simp only [Watch.is, List.contains_cons]
        cases (w.conn == c) <;> cases (w.query == q) <;> cases (rest.contains w.query) <;> rfl
      rw [hfilt] at h2
      exact h2
  have hstep1 : Refines spec
      (match s.byConn[c]? with
       | none => s
       | some qs => qs.fold (init := s) fun acc q => Indexed.unwatch acc c q)
      { r with watches := r.watches.filter (·.conn != c) } := by
    cases hget : s.byConn[c]? with
    | none =>
      have hfilt : r.watches.filter (·.conn != c) = r.watches := by
        rw [List.filter_eq_self]
        intro w hw
        simp only [bne_iff_ne]
        intro hwc; subst hwc
        have hcon := h.byConn_ok w.conn w.query
        rw [hget] at hcon
        have hnone : s.watches[(w.conn, w.query)]? = none := by
          rw [Std.HashMap.contains_eq_isSome_getElem?] at hcon
          cases hg : s.watches[(w.conn, w.query)]? <;> simp_all
        exact (h.watches_none w.conn w.query).mp hnone w hw ⟨rfl, rfl⟩
      have hr : { r with watches := r.watches.filter (·.conn != c) } = r := by cases r; simpa using hfilt
      rw [hr]; exact h
    | some qs =>
      simp only [Std.HashSet.fold_eq_foldl_toList]
      have hsub := hfold qs.toList s r h
      have hfilt : r.watches.filter (fun w => !(w.conn == c && qs.toList.contains w.query)) =
          r.watches.filter (·.conn != c) := by
        refine List.filter_congr fun w hw => ?_
        by_cases hc : w.conn = c
        · subst hc
          obtain ⟨e, hg, _⟩ := h.watch_of_mem hw
          have hcon := h.byConn_ok w.conn w.query
          rw [hget, Option.any_some, Std.HashMap.contains_eq_isSome_getElem?, hg] at hcon
          simp [Std.HashSet.mem_iff_contains, hcon]
        · simp [beq_false_of_ne hc, bne_iff_ne, hc]
      rw [hfilt] at hsub
      exact hsub
  let s1 := match s.byConn[c]? with
    | none => s
    | some qs => qs.fold (init := s) fun acc q => Indexed.unwatch acc c q
  change Refines spec
    { s1 with
        conns := s1.conns.erase c
        connsOf := match s1.conns[c]? with
          | some k => drop s1.connsOf k
          | none => s1.connsOf
        byConn := s1.byConn.erase c } _
  have hs1 : Refines spec s1 { r with watches := r.watches.filter (·.conn != c) } := hstep1
  have hof : ∀ c', c' ≠ c →
      ((r.conns.filter (·.id != c)).find? (·.id == c')).map (·.client) = clientOf r c' := by
    intro c' hc'; simp only [clientOf]; rw [find?_filter_ne _ hc']
  have hnone : ((r.conns.filter (·.id != c)).find? (·.id == c)).map (·.client) = none := by
    simp only [Option.map_eq_none_iff, List.find?_eq_none, List.mem_filter, bne_iff_ne, ne_eq,
      beq_iff_eq]
    exact fun x hx => hx.2
  refine { hs1 with
    conns_nodup := by
      have := (List.filter_sublist (p := (·.id != c)) (l := r.conns)).map (·.id)
      exact this.nodup hs1.conns_nodup
    conns_get := fun c' => by
      rw [Std.HashMap.getElem?_erase]
      by_cases hc : c = c'
      · subst hc; simp only [beq_self_eq_true, ↓reduceIte]; exact hnone.symm
      · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte]
        rw [hs1.conns_get]; exact (hof c' (Ne.symm hc)).symm
    connsOf_eq := fun k' => by
      rw [hs1.conns_get]
      change (match clientOf r c with
        | some k => drop s1.connsOf k
        | none => s1.connsOf).getD k' 0 = ((r.conns.filter (·.id != c)).filter (·.client == k')).length
      rw [count_conns_gone _ h.conns_nodup]
      change _ = connsOf r k' - if clientOf r c = some k' then 1 else 0
      cases hk : clientOf r c with
      | none => simp [hs1.connsOf_eq, connsOf]
      | some k =>
        rw [getD_drop, hs1.connsOf_eq]
        by_cases hkk : k = k' <;> simp [hkk, connsOf]
    watchesOf_eq := fun k' => by
      rw [hs1.watchesOf_eq]
      simp only [watchesOf]
      refine congrArg List.length (List.filter_congr fun w hw => ?_)
      have hne : w.conn ≠ c := by simpa using (List.mem_filter.mp hw).2
      rw [show clientOf { r with conns := r.conns.filter (·.id != c), watches := r.watches.filter (·.conn != c) }
        w.conn = _ from hof w.conn hne]; rfl
    owned := fun w hw => by
      have hne : w.conn ≠ c := by simpa using (List.mem_filter.mp hw).2
      rw [show clientOf { r with conns := r.conns.filter (·.id != c), watches := r.watches.filter (·.conn != c) }
        w.conn = _ from hof w.conn hne]
      exact h.owned w (List.mem_filter.mp hw).1
    byConn_ok := fun c' q' => by
      rw [Std.HashMap.getElem?_erase]
      by_cases hc : c = c'
      · subst hc
        simp only [beq_self_eq_true, ↓reduceIte, Option.any_none]
        symm
        rw [Std.HashMap.contains_eq_isSome_getElem?]
        cases hg : s1.watches[(c, q')]? with
        | none => simp
        | some e =>
          exfalso
          obtain ⟨w, hw, hwc, _⟩ := hs1.watches_some c q' e hg
          have := (List.mem_filter.mp hw).2
          simp [hwc] at this
      · simp [beq_false_of_ne hc, hs1.byConn_ok] }

private theorem commit_refines (cfg : Config) (spec : IndexSpec) (hsound : spec.Sound)
    {s : IndexedState} {r : State}
    (h : Refines spec s r) (k : Version) (writes : List Change) :
    Refines spec (Indexed.commit cfg spec s k writes) (Live.commit cfg spec.fp r k writes) := by
  unfold Indexed.commit Live.commit
  let stepKey := fun (p : Std.HashMap (Nat × Nat) WatchEntry × Std.HashSet (Nat × Nat)) (key : Nat × Nat) =>
    match p.1[key]? with
    | none => p
    | some e =>
      if e.dirty then p
      else if spec.fp.touches writes e.reads then
        (p.1.insert key { e with dirty := true }, p.2.insert key)
      else p
  have hstepKey_inv : ∀ (p : Std.HashMap (Nat × Nat) WatchEntry × Std.HashSet (Nat × Nat)) (key : Nat × Nat),
      (∀ (k' : Nat × Nat), p.2.contains k' = (p.1[k']?.any (·.dirty))) →
      (∀ (k' : Nat × Nat), (stepKey p key).2.contains k' = ((stepKey p key).1[k']?.any (·.dirty))) ∧
      (∀ (k' : Nat × Nat), (stepKey p key).1[k']? =
        p.1[k']?.map fun e => { e with dirty := e.dirty || (k' == key && spec.fp.touches writes e.reads) }) := by
    intro ⟨ws, ds⟩ key hd
    dsimp only [stepKey]
    cases hg : ws[key]? with
    | none =>
      refine ⟨hd, fun k' => ?_⟩
      by_cases hk : k' = key
      · subst hk; simp [hg]
      · cases ws[k']? with
        | none => rfl
        | some e' => cases e'; simp [beq_false_of_ne hk]
    | some e =>
      by_cases hdir : e.dirty = true
      · simp only [hdir, ↓reduceIte]
        refine ⟨hd, fun k' => ?_⟩
        by_cases hk : k' = key
        · subst hk; cases e; simp_all
        · cases ws[k']? with
          | none => rfl
          | some e' => cases e'; simp [beq_false_of_ne hk]
      · have hdirf : e.dirty = false := Bool.eq_false_iff.mpr hdir
        by_cases ht : spec.fp.touches writes e.reads = true
        · simp only [hdirf, Bool.false_eq_true, ↓reduceIte, ht]
          refine ⟨fun k' => ?_, fun k' => ?_⟩
          · rw [Std.HashSet.contains_insert, Std.HashMap.getElem?_insert]
            by_cases hk : key = k'
            · subst hk; simp
            · simp [beq_false_of_ne hk, hd]
          · rw [Std.HashMap.getElem?_insert]
            by_cases hk : key = k'
            · subst hk; simp [hg, ht]
            · cases ws[k']? with
              | none => simp [beq_false_of_ne hk]
              | some e' => cases e'; simp [beq_false_of_ne hk, beq_false_of_ne (Ne.symm hk)]
        · have htf : spec.fp.touches writes e.reads = false := Bool.eq_false_iff.mpr ht
          simp only [hdirf, htf, Bool.false_eq_true, ↓reduceIte]
          refine ⟨hd, fun k' => ?_⟩
          by_cases hk : k' = key
          · subst hk; cases e; simp_all
          · cases ws[k']? with
            | none => rfl
            | some e' => cases e'; simp [beq_false_of_ne hk]
  have hfold_keys : ∀ (ks : List (Nat × Nat)) (p : Std.HashMap (Nat × Nat) WatchEntry × Std.HashSet (Nat × Nat)),
      (∀ (k' : Nat × Nat), p.2.contains k' = (p.1[k']?.any (·.dirty))) →
      (∀ (k' : Nat × Nat), (ks.foldl stepKey p).2.contains k' = ((ks.foldl stepKey p).1[k']?.any (·.dirty))) ∧
      (∀ (k' : Nat × Nat), (ks.foldl stepKey p).1[k']? =
        p.1[k']?.map fun e => { e with dirty := e.dirty || (ks.contains k' && spec.fp.touches writes e.reads) }) := by
    intro ks
    induction ks with
    | nil =>
      intro p hd
      refine ⟨hd, fun k' => ?_⟩
      cases hpk : p.1[k']? with
      | none => simp [hpk]
      | some e => cases e; simp [hpk]
    | cons key rest ih =>
      intro p hd
      simp only [List.foldl_cons]
      have ⟨hd1, h1⟩ := hstepKey_inv p key hd
      have ⟨hd2, h2⟩ := ih (stepKey p key) hd1
      refine ⟨hd2, fun k' => ?_⟩
      rw [h2 k', h1 k']
      cases p.1[k']? with
      | none => rfl
      | some e =>
        simp only [Option.map_some, Option.some.injEq, WatchEntry.mk.injEq, List.contains_cons,
          true_and, and_true]
        cases e.dirty <;> cases (k' == key) <;> cases (rest.contains k') <;>
          cases (spec.fp.touches writes e.reads) <;> rfl
  have hfold_buckets : ∀ (bs : List SpanBucket) (p : Std.HashMap (Nat × Nat) WatchEntry × Std.HashSet (Nat × Nat)),
      (∀ (k' : Nat × Nat), p.2.contains k' = (p.1[k']?.any (·.dirty))) →
      let res := bs.foldl (init := p) fun acc b =>
        match s.byBucket[b]? with
        | none => acc
        | some ks => ks.fold (init := acc) stepKey
      (∀ (k' : Nat × Nat), res.2.contains k' = (res.1[k']?.any (·.dirty))) ∧
      (∀ (k' : Nat × Nat), res.1[k']? =
        p.1[k']?.map fun e =>
          { e with dirty := e.dirty ||
              (bs.any (fun b => s.byBucket[b]?.any (·.contains k')) && spec.fp.touches writes e.reads) }) := by
    intro bs
    induction bs with
    | nil =>
      intro p hd
      refine ⟨hd, fun k' => ?_⟩
      cases hpk : p.1[k']? with
      | none => simp [hpk]
      | some e => cases e; simp [hpk]
    | cons b rest ih =>
      intro p hd
      simp only [List.foldl_cons]
      cases hb : s.byBucket[b]? with
      | none =>
        have ⟨hd2, h2⟩ := ih p hd
        refine ⟨hd2, fun k' => ?_⟩
        rw [h2 k']
        cases p.1[k']? <;> simp [hb]
      | some ks =>
        have ⟨hd1, h1⟩ := hfold_keys ks.toList p hd
        have hfold_eq : ks.fold (init := p) stepKey = ks.toList.foldl stepKey p :=
          Std.HashSet.fold_eq_foldl_toList
        have ⟨hd2, h2⟩ := ih (ks.fold (init := p) stepKey) (hfold_eq ▸ hd1)
        refine ⟨hd2, fun k' => ?_⟩
        rw [h2 k', hfold_eq, h1 k']
        cases p.1[k']? with
        | none => rfl
        | some e =>
          simp only [Option.map_some, Option.some.injEq, WatchEntry.mk.injEq, List.any_cons, hb,
            Option.any_some, true_and, and_true]
          have hmem_iff : ks.toList.contains k' = ks.contains k' := by
            cases hc : ks.contains k' with
            | true => exact List.contains_iff_mem.mpr (Std.HashSet.mem_toList.mpr (Std.HashSet.mem_iff_contains.mpr hc))
            | false =>
              rw [Bool.eq_false_iff]; intro hm
              exact absurd (Std.HashSet.mem_iff_contains.mp (Std.HashSet.mem_toList.mp (List.contains_iff_mem.mp hm))) (by simp [hc])
          rw [hmem_iff]
          cases e.dirty <;> cases (ks.contains k') <;>
            cases (rest.any fun b => s.byBucket[b]?.any (·.contains k')) <;>
            cases (spec.fp.touches writes e.reads) <;> rfl
  have ⟨hd_res, hws_res⟩ := hfold_buckets (spec.writeBuckets writes) (s.watches, s.dirtySet) h.dirty_ok
  let res := (spec.writeBuckets writes).foldl (init := (s.watches, s.dirtySet)) fun acc b =>
    match s.byBucket[b]? with
    | none => acc
    | some ks => ks.fold (init := acc) stepKey
  have hws_exact : ∀ (k' : Nat × Nat), res.1[k']? =
      s.watches[k']?.map fun e => { e with dirty := e.dirty || spec.fp.touches writes e.reads } := by
    intro k'
    rw [hws_res k']
    cases hg : s.watches[k']? with
    | none => rfl
    | some e =>
      simp only [Option.map_some, Option.some.injEq, WatchEntry.mk.injEq, true_and, and_true]
      by_cases ht : spec.fp.touches writes e.reads = true
      · obtain ⟨w, _, _, _, hre, _, hbk, _⟩ := h.watches_some k'.1 k'.2 e hg
        rw [hre] at ht
        obtain ⟨b, hbw, hbr⟩ := hsound writes w.reads ht
        have hany : (spec.writeBuckets writes).any (fun b => s.byBucket[b]?.any (·.contains k')) = true := by
          refine List.any_eq_true.mpr ⟨b, hbw, ?_⟩
          rw [h.byBucket_ok, hg, Option.any_some, hbk]
          exact List.contains_iff_mem.mpr hbr
        simp [ht, hre, hany]
      · have htf : spec.fp.touches writes e.reads = false := Bool.eq_false_iff.mpr ht
        simp [htf]
  have hseq_same : ∀ (k' : Nat × Nat), (res.1[k']?.map (·.seq)) = (s.watches[k']?.map (·.seq)) := by
    intro k'; rw [hws_exact k']; cases s.watches[k']? <;> rfl
  have hmap_keys : (r.watches.map fun w => { w with dirty := w.dirty || spec.fp.touches writes w.reads }).map
      (fun w => (w.conn, w.query)) = r.watches.map (fun w => (w.conn, w.query)) := by
    simp [List.map_map, Function.comp_def]
  let slog := s.log ++ [(k, writes)]
  let scut := slog.length - cfg.log_max
  change Refines spec
    { s with
        watches := res.1
        dirtySet := res.2
        log := slog.drop scut
        dropped := ((slog.take scut).getLast?.map (·.1)).or s.dropped } _
  have hkept : Kept r (Live.commit cfg spec.fp r k writes) :=
    have m := map_kept r (fun w => { w with dirty := w.dirty || spec.fp.touches writes w.reads }) fun _ => rfl
    ⟨rfl, m.count, m.mem⟩
  refine {
    conns_nodup := h.conns_nodup
    conns_get := h.conns_get
    connsOf_eq := h.connsOf_eq
    watchesOf_eq := fun cl => (h.watchesOf_eq cl).trans (hkept.watchesOf cl).symm
    owned := hkept.owned h.owned
    watches_nodup := hmap_keys ▸ h.watches_nodup
    watches_none := fun c' q' => by
      rw [hws_exact, Option.map_eq_none_iff, h.watches_none]
      constructor
      · intro hall w' hw' hcq
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
        exact hall w hw hcq
      · intro hall w hw hcq
        exact hall { w with dirty := w.dirty || spec.fp.touches writes w.reads }
          (List.mem_map.mpr ⟨w, hw, rfl⟩) hcq
    watches_some := fun c' q' e' hg' => by
      rw [hws_exact, Option.map_eq_some_iff] at hg'
      obtain ⟨e, hg, rfl⟩ := hg'
      obtain ⟨w, hw, hc, hq, hre, hdir, hbk, hlt⟩ := h.watches_some c' q' e hg
      exact ⟨{ w with dirty := w.dirty || spec.fp.touches writes w.reads },
        List.mem_map.mpr ⟨w, hw, rfl⟩, hc, hq, hre, by simp [hdir, hre], hbk, hlt⟩
    lru_eq := by rw [liveLru_congr hseq_same, h.lru_eq, hmap_keys]
    lru_sorted := by rw [liveLru_congr hseq_same]; exact h.lru_sorted
    lru_bound := h.lru_bound
    byConn_ok := fun c' q' => by
      rw [h.byConn_ok, Std.HashMap.contains_eq_isSome_getElem?, Std.HashMap.contains_eq_isSome_getElem?,
        hws_exact]
      cases s.watches[(c', q')]? <;> rfl
    byBucket_ok := fun b' k' => by
      rw [h.byBucket_ok, hws_exact]
      cases s.watches[k']? <;> rfl
    dirty_ok := hd_res
    lost_eq := h.lost_eq
    log_eq := by simp [slog, scut, h.log_eq]
    heardSince_eq := h.heardSince_eq
    dropped_eq := by simp [slog, scut, h.log_eq, h.dropped_eq] }

private theorem recheck_refines (cfg : Config) (spec : IndexSpec)
    {s : IndexedState} {r : State}
    (h : Refines spec s r) :
    Refines spec (Indexed.recheck cfg s) { r with watches := Live.recheck cfg r.watches } := by
  unfold Indexed.recheck Live.recheck
  have hpop := popLive_spec s.watches cfg.recheck s.lruFront s.lruBack
  rcases hrec : popLive s.watches cfg.recheck s.lruFront s.lruBack with ⟨taken, f', b'⟩
  rw [hrec] at hpop
  obtain ⟨htaken, hdrop, hsub⟩ := hpop
  let markOne := fun (p : Std.HashMap (Nat × Nat) WatchEntry × Std.HashSet (Nat × Nat)) (item : Nat × Nat × Nat) =>
    match p.1[(item.2.1, item.2.2)]? with
    | some e => (p.1.insert (item.2.1, item.2.2) { e with dirty := true }, p.2.insert (item.2.1, item.2.2))
    | none => p
  have hfold : ∀ (items : List (Nat × Nat × Nat)) (p : Std.HashMap (Nat × Nat) WatchEntry × Std.HashSet (Nat × Nat)),
      (∀ (k' : Nat × Nat), p.2.contains k' = (p.1[k']?.any (·.dirty))) →
      (∀ (k' : Nat × Nat), (items.foldl markOne p).2.contains k' = ((items.foldl markOne p).1[k']?.any (·.dirty))) ∧
      (∀ (k' : Nat × Nat), (items.foldl markOne p).1[k']? =
        p.1[k']?.map fun e => { e with dirty := e.dirty || items.any (fun x => (x.2.1, x.2.2) == k') }) := by
    intro items
    induction items with
    | nil =>
      intro p hd
      refine ⟨hd, fun k' => ?_⟩
      cases hpk : p.1[k']? with
      | none => simp [hpk]
      | some e => cases e; simp [hpk]
    | cons x rest ih =>
      intro p hd
      simp only [List.foldl_cons]
      have h1 : (∀ (k' : Nat × Nat), (markOne p x).2.contains k' = ((markOne p x).1[k']?.any (·.dirty))) ∧
          (∀ (k' : Nat × Nat), (markOne p x).1[k']? =
            p.1[k']?.map fun e => { e with dirty := e.dirty || ((x.2.1, x.2.2) == k') }) := by
        dsimp only [markOne]
        cases hg : p.1[(x.2.1, x.2.2)]? with
        | none =>
          refine ⟨hd, fun k' => ?_⟩
          by_cases hk : (x.2.1, x.2.2) = k'
          · subst hk; simp [hg]
          · cases p.1[k']? with
            | none => rfl
            | some e' => cases e'; simp [beq_false_of_ne hk]
        | some e =>
          refine ⟨fun k' => ?_, fun k' => ?_⟩
          · rw [Std.HashSet.contains_insert, Std.HashMap.getElem?_insert]
            by_cases hk : (x.2.1, x.2.2) = k'
            · subst hk; simp
            · simp [beq_false_of_ne hk, hd]
          · rw [Std.HashMap.getElem?_insert]
            by_cases hk : (x.2.1, x.2.2) = k'
            · subst hk; simp [hg]
            · cases p.1[k']? with
              | none => simp [beq_false_of_ne hk]
              | some e' => cases e'; simp [beq_false_of_ne hk]
      have ⟨hd2, h2⟩ := ih (markOne p x) h1.1
      refine ⟨hd2, fun k' => ?_⟩
      rw [h2 k', h1.2 k']
      cases p.1[k']? with
      | none => rfl
      | some e =>
        simp only [Option.map_some, Option.some.injEq, WatchEntry.mk.injEq, List.any_cons,
          true_and, and_true]
        cases e.dirty <;> cases ((x.2.1, x.2.2) == k') <;>
          cases (rest.any fun y => (y.2.1, y.2.2) == k') <;> rfl
  have ⟨hd_res, hws_res⟩ := hfold taken (s.watches, s.dirtySet) h.dirty_ok
  let res := taken.foldl markOne (s.watches, s.dirtySet)
  have htaken_keys : taken.map (fun x => (x.2.1, x.2.2)) =
      (r.watches.take cfg.recheck).map (fun w => (w.conn, w.query)) := by
    rw [htaken, List.map_take, h.lru_eq, ← List.map_take]
  have hseq_same : ∀ (k' : Nat × Nat), (res.1[k']?.map (·.seq)) = (s.watches[k']?.map (·.seq)) := by
    intro k'; rw [hws_res k']; cases s.watches[k']? <;> rfl
  have hlru_same : liveLru res.1 (taken ++ f') b' = liveLru s.watches s.lruFront s.lruBack := by
    rw [liveLru_congr hseq_same]
    unfold liveLru
    rw [List.append_assoc, List.filter_append]
    have ht_live : taken.filter (isLive s.watches) = taken := by
      rw [List.filter_eq_self]
      intro x hx
      rw [htaken] at hx
      exact (List.mem_filter.mp (List.mem_of_mem_take hx)).2
    rw [ht_live, show (f' ++ b'.reverse).filter (isLive s.watches) = liveLru s.watches f' b' from rfl,
      hdrop, htaken, List.take_append_drop]
    rfl
  let rws' := (r.watches.take cfg.recheck).map ({ · with dirty := true }) ++ r.watches.drop cfg.recheck
  have hrws_keys : rws'.map (fun w => (w.conn, w.query)) = r.watches.map (fun w => (w.conn, w.query)) := by
    simp only [rws', List.map_append, List.map_map, Function.comp_def]
    rw [List.map_take, List.map_drop, List.take_append_drop]
  have hmem_taken_iff : ∀ (c' : Nat) (q' : Nat),
      taken.any (fun x => (x.2.1, x.2.2) == (c', q')) = true ↔
        ∃ w ∈ r.watches.take cfg.recheck, w.conn = c' ∧ w.query = q' := by
    intro c' q'
    constructor
    · intro hany
      obtain ⟨x, hx, heq⟩ := List.any_eq_true.mp hany
      have hpair : (c', q') ∈ (r.watches.take cfg.recheck).map (fun w => (w.conn, w.query)) := by
        rw [← htaken_keys]
        exact List.mem_map.mpr ⟨x, hx, by simpa using heq⟩
      obtain ⟨w, hw, hp⟩ := List.mem_map.mp hpair
      exact ⟨w, hw, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2⟩
    · rintro ⟨w, hw, hc, hq⟩
      have hpair : (c', q') ∈ taken.map (fun x => (x.2.1, x.2.2)) := by
        rw [htaken_keys]
        exact List.mem_map.mpr ⟨w, hw, Prod.ext hc hq⟩
      obtain ⟨x, hx, hp⟩ := List.mem_map.mp hpair
      exact List.any_eq_true.mpr ⟨x, hx, by simp [hp]⟩
  change Refines spec { s with watches := res.1, dirtySet := res.2, lruFront := taken ++ f', lruBack := b' }
    { r with watches := rws' }
  have hkept : Kept r { r with watches := rws' } := recheck_kept cfg r
  refine {
    conns_nodup := h.conns_nodup
    conns_get := h.conns_get
    connsOf_eq := h.connsOf_eq
    watchesOf_eq := fun cl => (h.watchesOf_eq cl).trans (hkept.watchesOf cl).symm
    owned := hkept.owned h.owned
    watches_nodup := hrws_keys ▸ h.watches_nodup
    watches_none := fun c' q' => by
      rw [hws_res, Option.map_eq_none_iff, h.watches_none]
      constructor
      · intro hall w' hw' ⟨hc, hq⟩
        rcases List.mem_append.mp hw' with ht | hd
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
          exact hall w (List.mem_of_mem_take hw) ⟨hc, hq⟩
        · exact hall w' (List.mem_of_mem_drop hd) ⟨hc, hq⟩
      · intro hall w hw hcq
        have hsplit : w ∈ r.watches.take cfg.recheck ∨ w ∈ r.watches.drop cfg.recheck := by
          rw [← List.mem_append, List.take_append_drop]; exact hw
        rcases hsplit with ht | hd
        · exact hall { w with dirty := true } (List.mem_append_left _ (List.mem_map.mpr ⟨w, ht, rfl⟩)) hcq
        · exact hall w (List.mem_append_right _ hd) hcq
    watches_some := fun c' q' e' hg' => by
      rw [hws_res, Option.map_eq_some_iff] at hg'
      obtain ⟨e, hg, rfl⟩ := hg'
      obtain ⟨w, hw, hc, hq, hre, hdir, hbk, hlt⟩ := h.watches_some c' q' e hg
      by_cases htk : taken.any (fun x => (x.2.1, x.2.2) == (c', q')) = true
      · obtain ⟨w', hw', hc', hq'⟩ := (hmem_taken_iff c' q').mp htk
        have heq := mem_watch_unique h.watches_nodup (List.mem_of_mem_take hw') hw
          (hc'.trans hc.symm) (hq'.trans hq.symm)
        subst heq
        exact ⟨{ w' with dirty := true }, List.mem_append_left _ (List.mem_map.mpr ⟨w', hw', rfl⟩),
          hc, hq, hre, by simp [htk], hbk, hlt⟩
      · have hnot_take : w ∉ r.watches.take cfg.recheck := fun hm =>
          htk ((hmem_taken_iff c' q').mpr ⟨w, hm, hc, hq⟩)
        have hdrop_mem : w ∈ r.watches.drop cfg.recheck := by
          have hsp : w ∈ r.watches.take cfg.recheck ∨ w ∈ r.watches.drop cfg.recheck := by
            rw [← List.mem_append, List.take_append_drop]; exact hw
          exact hsp.resolve_left hnot_take
        exact ⟨w, List.mem_append_right _ hdrop_mem, hc, hq, hre, by simp [htk, hdir], hbk, hlt⟩
    lru_eq := by rw [hlru_same, h.lru_eq, hrws_keys]
    lru_sorted := by rw [hlru_same]; exact h.lru_sorted
    lru_bound := fun item hitem => h.lru_bound item (hsub item (by simpa [List.append_assoc] using hitem))
    byConn_ok := fun c' q' => by
      rw [h.byConn_ok, Std.HashMap.contains_eq_isSome_getElem?, Std.HashMap.contains_eq_isSome_getElem?,
        hws_res]
      cases s.watches[(c', q')]? <;> rfl
    byBucket_ok := fun b' k' => by
      rw [h.byBucket_ok, hws_res]
      cases s.watches[k']? <;> rfl
    dirty_ok := hd_res
    lost_eq := h.lost_eq
    log_eq := h.log_eq
    heardSince_eq := h.heardSince_eq
    dropped_eq := h.dropped_eq }

private theorem tick_refines (cfg : Config) (spec : IndexSpec)
    {s : IndexedState} {r : State}
    (h : Refines spec s r) :
    let (s', o1) := Indexed.tick cfg s
    let (r', o2) := Live.tick r
    Refines spec s' r' ∧ o1 = o2 := by
  unfold Indexed.tick Live.tick
  have hdirty_iff : s.dirtySet.isEmpty = !r.watches.any (·.dirty) := by
    cases hemp : s.dirtySet.isEmpty with
    | true =>
      symm; simp only [Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true]
      intro w hw
      obtain ⟨e, hg, _, hdir, _⟩ := h.watch_of_mem hw
      have hcon := Std.HashSet.isEmpty_iff_forall_contains.mp hemp (w.conn, w.query)
      rw [h.dirty_ok, hg, Option.any_some] at hcon
      rw [← hdir, hcon]
    | false =>
      symm; simp only [Bool.not_eq_false', List.any_eq_true]
      have hne : s.dirtySet.toList ≠ [] := by
        intro hnil
        have : s.dirtySet.isEmpty = true := by
          rw [Std.HashSet.isEmpty_iff_forall_contains]
          intro k
          cases hc : s.dirtySet.contains k with
          | false => rfl
          | true =>
            have hmem : k ∈ s.dirtySet.toList := Std.HashSet.mem_toList.mpr (Std.HashSet.mem_iff_contains.mpr hc)
            rw [hnil] at hmem; cases hmem
        simp [hemp] at this
      obtain ⟨k, rest, hcons⟩ := List.exists_cons_of_ne_nil hne
      have hk_in : s.dirtySet.contains k = true :=
        Std.HashSet.mem_iff_contains.mp (Std.HashSet.mem_toList.mp (by rw [hcons]; exact List.mem_cons_self))
      rw [h.dirty_ok] at hk_in
      cases hg : s.watches[k]? with
      | none => simp [hg] at hk_in
      | some e =>
        rw [hg, Option.any_some] at hk_in
        obtain ⟨w, hw, _, _, _, hdir, _⟩ := h.watches_some k.1 k.2 e hg
        exact ⟨w, hw, hdir.symm.trans hk_in⟩
  rw [h.lost_eq, hdirty_iff]
  by_cases hnoop : (!r.lost && !r.watches.any (·.dirty)) = true
  · simp [hnoop, h]
  · simp only [hnoop, Bool.false_eq_true, ↓reduceIte]
    let raw : List ((Nat × Nat) × WatchEntry) :=
      if r.lost then s.watches.toList
      else s.dirtySet.toList.filterMap fun k => s.watches[k]?.map (k, ·)
    let sorted := raw.mergeSort (fun a b => decide (a.2.seq ≤ b.2.seq))
    let outRef := r.watches.filter (Live.told r)
    let keepRef := r.watches.filter (!Live.told r ·)
    -- Every element of `raw` comes from `s.watches` and satisfies `told r`.
    have hraw_mem : ∀ (p : (Nat × Nat) × WatchEntry),
        p ∈ raw ↔ s.watches[p.1]? = some p.2 ∧ (p.2.dirty = true ∨ r.lost = true) := by
      intro ⟨k, e⟩
      dsimp only [raw]
      by_cases hlost : r.lost = true
      · simp only [hlost, ↓reduceIte, or_true, and_true]
        rw [Std.HashMap.mem_toList_iff_getElem?_eq_some]
      · simp only [hlost, Bool.false_eq_true, ↓reduceIte, or_false, List.mem_filterMap]
        constructor
        · rintro ⟨k', hk', hmap⟩
          cases hg : s.watches[k']? with
          | none => simp [hg] at hmap
          | some e' =>
            simp only [hg, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
            obtain ⟨rfl, rfl⟩ := hmap
            have hd := h.dirty_ok k'
            rw [Std.HashSet.mem_toList, Std.HashSet.mem_iff_contains] at hk'
            rw [hk', hg, Option.any_some] at hd
            exact ⟨hg, hd.symm⟩
        · rintro ⟨hg, hdir⟩
          refine ⟨k, ?_, by simp [hg]⟩
          rw [Std.HashSet.mem_toList, Std.HashSet.mem_iff_contains, h.dirty_ok, hg, Option.any_some]
          exact hdir
    have hraw_nodup : raw.Nodup := by
      dsimp only [raw]
      by_cases hlost : r.lost = true
      · simp only [hlost, ↓reduceIte]
        have hdk : (s.watches.toList.map Prod.fst).Nodup := by
          rw [Std.HashMap.map_fst_toList_eq_keys]
          exact nodup_of_distinct Std.HashMap.distinct_keys
        exact nodup_of_map Prod.fst hdk
      · simp only [hlost]
        have hnd : s.dirtySet.toList.Nodup := nodup_of_distinct Std.HashSet.distinct_toList
        have haux : ∀ {l : List (Nat × Nat)}, l.Nodup →
            (l.filterMap fun k => s.watches[k]?.map (k, ·)).Nodup := by
          intro l hl
          induction l with
          | nil => exact .nil
          | cons k rest ih =>
            have ⟨hk_not, hrest⟩ := List.nodup_cons.mp hl
            simp only [List.filterMap_cons]
            cases hg : s.watches[k]? with
            | none => exact ih hrest
            | some e =>
              simp only [Option.map_some]
              refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hrest⟩
              obtain ⟨k', hk', hmp⟩ := List.mem_filterMap.mp hm
              cases hg' : s.watches[k']? with
              | none => simp [hg'] at hmp
              | some e' =>
                simp only [hg', Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmp
                exact hk_not (hmp.1 ▸ hk')
        exact haux hnd
    have hraw_inj : ∀ a ∈ raw, ∀ b ∈ raw, a.2.seq = b.2.seq → a = b := by
      intro a ha b hb hseq
      have ha' := (hraw_mem a).mp ha
      have hb' := (hraw_mem b).mp hb
      have hk := h.seq_inj ha'.1 hb'.1 hseq
      have he : a.2 = b.2 := by
        have ha1 := ha'.1
        rw [hk, hb'.1] at ha1
        exact Option.some.inj ha1.symm
      exact Prod.ext hk he
    have hsorted_pw : sorted.Pairwise (fun a b => a.2.seq < b.2.seq) :=
      pairwise_strict_of_mergeSort (fun p => p.2.seq) hraw_inj hraw_nodup
    have hsorted_mem : ∀ p, p ∈ sorted ↔ p ∈ raw := fun p =>
      (List.mergeSort_perm raw _).mem_iff
    -- Show `sorted.map (fun (k, e) => (e.seq, k.1, k.2))` equals the `told`-filtered `liveLru`!
    let lruTold := (liveLru s.watches s.lruFront s.lruBack).filter fun x =>
      s.watches[(x.2.1, x.2.2)]?.any (fun e => e.dirty || r.lost)
    have hsorted_lru : sorted.map (fun p => (p.2.seq, p.1.1, p.1.2)) = lruTold := by
      have hpw1 : (sorted.map (fun p => (p.2.seq, p.1.1, p.1.2))).Pairwise (fun a b => a.1 < b.1) :=
        List.pairwise_map.mpr hsorted_pw
      have hpw2 : lruTold.Pairwise (fun a b => a.1 < b.1) := h.lru_sorted.filter _
      have hinj_sub : ∀ a ∈ sorted.map (fun p => (p.2.seq, p.1.1, p.1.2)),
          ∀ b ∈ lruTold, a.1 = b.1 → a = b := by
        intro a ha b hb hseq
        obtain ⟨⟨k, e⟩, hmem, rfl⟩ := List.mem_map.mp ha
        have hga := ((hraw_mem (k, e)).mp ((hsorted_mem _).mp hmem)).1
        obtain ⟨eb, hgb, hsb⟩ := Refines.lru_live (List.mem_filter.mp hb).1
        have hk := h.seq_inj hga hgb (hseq.trans hsb.symm)
        exact Prod.ext hseq (Prod.ext (congrArg Prod.fst hk) (congrArg Prod.snd hk))
      have hmem_iff : ∀ x, x ∈ sorted.map (fun p => (p.2.seq, p.1.1, p.1.2)) ↔ x ∈ lruTold := by
        intro ⟨seq, c, q⟩
        constructor
        · intro hm
          obtain ⟨⟨⟨c', q'⟩, e⟩, hsm, heq⟩ := List.mem_map.mp hm
          have hparts : e.seq = seq ∧ c' = c ∧ q' = q := by simpa using heq
          obtain ⟨rfl, rfl, rfl⟩ := hparts
          have ⟨hge, hdt⟩ := (hraw_mem _).mp ((hsorted_mem _).mp hsm)
          refine List.mem_filter.mpr ⟨h.lru_mem_seq hge, ?_⟩
          simp only [hge, Option.any_some, Bool.or_eq_true]
          exact hdt
        · intro hm
          have ⟨hlive, hdt⟩ := List.mem_filter.mp hm
          obtain ⟨e, hge, hseq⟩ := Refines.lru_live hlive
          subst hseq
          simp only [hge, Option.any_some, Bool.or_eq_true] at hdt
          exact List.mem_map.mpr ⟨((c, q), e), (hsorted_mem _).mpr ((hraw_mem _).mpr ⟨hge, hdt⟩), rfl⟩
      -- General pairwise-lt equality using local injectivity on `lruTold`
      have haux : ∀ {l1 l2 : List (Nat × Nat × Nat)},
          l1.Pairwise (fun a b => a.1 < b.1) → l2.Pairwise (fun a b => a.1 < b.1) →
          (∀ x, x ∈ l1 ↔ x ∈ l2) → (∀ a ∈ l1, ∀ b ∈ l2, a.1 = b.1 → a = b) → l1 = l2 := by
        intro l1 l2 h1 h2 hm hi
        induction l1 generalizing l2 with
        | nil =>
          cases l2 with
          | nil => rfl
          | cons y _ => exfalso; exact absurd ((hm y).mpr List.mem_cons_self) (by simp)
        | cons x xs ih =>
          cases l2 with
          | nil => exfalso; exact absurd ((hm x).mp List.mem_cons_self) (by simp)
          | cons y ys =>
            have ⟨hx, hxs⟩ := List.pairwise_cons.mp h1
            have ⟨hy, hys⟩ := List.pairwise_cons.mp h2
            have hxy : x = y := by
              have hxin := (hm x).mp List.mem_cons_self
              have hyin := (hm y).mpr List.mem_cons_self
              rcases List.mem_cons.mp hxin with rfl | hxys
              · rfl
              · rcases List.mem_cons.mp hyin with rfl | hyxs
                · rfl
                · have := hx y hyxs; have := hy x hxys; omega
            subst hxy
            congr 1
            refine ih hxs hys (fun z => ?_) (fun a ha b hb =>
              hi a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
            constructor
            · intro hz
              rcases List.mem_cons.mp ((hm z).mp (List.mem_cons_of_mem _ hz)) with rfl | hzy
              · have := hx z hz; omega
              · exact hzy
            · intro hz
              rcases List.mem_cons.mp ((hm z).mpr (List.mem_cons_of_mem _ hz)) with rfl | hzx
              · have := hy z hz; omega
              · exact hzx
      exact haux hpw1 hpw2 hmem_iff hinj_sub
    -- Consequently, `sorted.map (fun (k, e) => toWatch k e) = outRef`!
    have hkey_match : sorted.map (fun p => p.1) = outRef.map (fun w => (w.conn, w.query)) := by
      have h1 : sorted.map (fun p => p.1) = lruTold.map (fun x => (x.2.1, x.2.2)) := by
        rw [← hsorted_lru, List.map_map]; rfl
      rw [h1]
      have hfilt_map : ∀ {α : Type} (l : List α) (f : α → Nat × Nat) (p : Nat × Nat → Bool),
          (l.filter (fun x => p (f x))).map f = (l.map f).filter p := by
        intro α l f p
        induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.filter_cons, List.map_cons]
          cases p (f x) <;> simp [ih]
      have hl1 : lruTold.map (fun x => (x.2.1, x.2.2)) =
          ((liveLru s.watches s.lruFront s.lruBack).map (fun x => (x.2.1, x.2.2))).filter
            (fun k => s.watches[k]?.any fun e => e.dirty || r.lost) :=
        hfilt_map (liveLru s.watches s.lruFront s.lruBack)
          (fun (x : Nat × Nat × Nat) => (x.2.1, x.2.2))
          (fun k => s.watches[k]?.any fun e => e.dirty || r.lost)
      have hl2 : outRef.map (fun w => (w.conn, w.query)) =
          (r.watches.map (fun w => (w.conn, w.query))).filter
            (fun k => s.watches[k]?.any fun e => e.dirty || r.lost) := by
        rw [← hfilt_map r.watches (fun w => (w.conn, w.query))]
        congr 1
        refine List.filter_congr fun w hw => ?_
        obtain ⟨e, hg, _, hdir, _⟩ := h.watch_of_mem hw
        simp [Live.told, hg, hdir]
      rw [hl1, h.lru_eq, hl2]
    have hout_eq : sorted.map (fun p => toWatch p.1 p.2) = outRef := by
      have haux : ∀ {ps : List ((Nat × Nat) × WatchEntry)} {ws : List Watch},
          ps.map Prod.fst = ws.map (fun w => (w.conn, w.query)) →
          (∀ p ∈ ps, s.watches[p.1]? = some p.2) →
          (∀ w ∈ ws, w ∈ r.watches) →
          ps.map (fun p => toWatch p.1 p.2) = ws := by
        intro ps ws hm hp hw
        induction ps generalizing ws with
        | nil =>
          cases ws with
          | nil => rfl
          | cons _ _ => simp at hm
        | cons p rest ih =>
          cases ws with
          | nil => simp at hm
          | cons w wrest =>
            simp only [List.map_cons, List.cons.injEq] at hm ⊢
            have hg := hp p List.mem_cons_self
            obtain ⟨e, hge, hre, hdir, _⟩ := h.watch_of_mem (hw w List.mem_cons_self)
            have hp1 : p.1 = (w.conn, w.query) := hm.1
            rw [hp1] at hg
            rw [hge] at hg
            have heq : p.2 = e := Option.some.inj hg.symm
            constructor
            · cases w; simp only [toWatch, hp1, heq, hre, hdir]
            · exact ih hm.2 (fun x hx => hp x (List.mem_cons_of_mem _ hx))
                (fun x hx => hw x (List.mem_cons_of_mem _ hx))
      exact haux hkey_match
        (fun p hp => ((hraw_mem p).mp ((hsorted_mem p).mp hp)).1)
        (fun w hw => (List.mem_filter.mp hw).1)
    have houts_eq : tell { lost := r.lost }
        (sorted.map fun p => toWatch p.1 p.2) = tell r outRef := by
      rw [hout_eq]; rfl
    -- Now prove the fold updating `watches`, `nextSeq`, and `lruBack`.
    let updOne := fun (acc : Std.HashMap (Nat × Nat) WatchEntry × Nat × List (Nat × Nat × Nat))
        (p : (Nat × Nat) × WatchEntry) =>
      (acc.1.insert p.1 { p.2 with dirty := false, seq := acc.2.1 }, acc.2.1 + 1,
        (acc.2.1, p.1.1, p.1.2) :: acc.2.2)
    have hfold_upd : ∀ (ps : List ((Nat × Nat) × WatchEntry))
        (ws0 : Std.HashMap (Nat × Nat) WatchEntry) (seq0 : Nat) (back0 : List (Nat × Nat × Nat)),
        (ps.map Prod.fst).Nodup →
        let res := ps.foldl updOne (ws0, seq0, back0)
        res.2.1 = seq0 + ps.length ∧
        (∃ added : List (Nat × Nat × Nat),
          res.2.2 = added.reverse ++ back0 ∧
          added.map (fun x => (x.2.1, x.2.2)) = ps.map Prod.fst ∧
          added.Pairwise (fun a b => a.1 < b.1) ∧
          (∀ x ∈ added, seq0 ≤ x.1 ∧ x.1 < seq0 + ps.length ∧
            res.1[(x.2.1, x.2.2)]?.map (·.seq) = some x.1) ∧
          (∀ k, match ps.find? (fun p => p.1 == k) with
            | some (_, e) => ∃ sq, seq0 ≤ sq ∧ sq < seq0 + ps.length ∧
                res.1[k]? = some { e with dirty := false, seq := sq }
            | none => res.1[k]? = ws0[k]?)) := by
      intro ps
      induction ps with
      | nil =>
        intro ws0 seq0 back0 _
        exact ⟨by simp, [], by simp, rfl, .nil, (fun _ h => by cases h), fun _ => rfl⟩
      | cons p rest ih =>
        intro ws0 seq0 back0 hnd
        rw [List.map_cons, List.nodup_cons] at hnd
        obtain ⟨hp_not, hrest_nd⟩ := hnd
        simp only [List.foldl_cons]
        have hupd_eq : updOne (ws0, seq0, back0) p =
            (ws0.insert p.1 { p.2 with dirty := false, seq := seq0 }, seq0 + 1,
              (seq0, p.1.1, p.1.2) :: back0) := rfl
        rw [hupd_eq]
        have ⟨hlen, added, hback, hkeys, hpw, hadded, hget⟩ :=
          ih (ws0.insert p.1 { p.2 with dirty := false, seq := seq0 }) (seq0 + 1)
            ((seq0, p.1.1, p.1.2) :: back0) hrest_nd
        have hp_not_find : rest.find? (fun x => x.1 == p.1) = none := by
          rw [List.find?_eq_none]
          intro x hx
          simp only [beq_iff_eq]
          intro heq
          exact hp_not (List.mem_map.mpr ⟨x, hx, heq⟩)
        refine ⟨by rw [hlen]; simp only [List.length_cons]; omega, (seq0, p.1.1, p.1.2) :: added, ?_, by simp [hkeys], ?_, ?_, ?_⟩
        · simp [hback, List.append_assoc]
        · refine List.pairwise_cons.mpr ⟨fun b hb => ?_, hpw⟩
          have := (hadded b hb).1; omega
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · refine ⟨Nat.le_refl _, by simp only [List.length_cons]; omega, ?_⟩
            have hgp := hget p.1
            rw [hp_not_find] at hgp
            simp [hgp]
          · obtain ⟨hle, hlt, hseq⟩ := hadded x hx'
            exact ⟨by omega, by simp only [List.length_cons]; omega, hseq⟩
        · intro k
          simp only [List.find?_cons]
          by_cases hk : p.1 = k
          · subst hk
            simp only [beq_self_eq_true]
            have hgp := hget p.1
            rw [hp_not_find] at hgp
            exact ⟨seq0, Nat.le_refl _, by simp only [List.length_cons]; omega, by simp [hgp]⟩
          · simp only [beq_false_of_ne hk]
            have hgk := hget k
            cases hf : rest.find? (fun x => x.1 == k) with
            | none =>
              rw [hf] at hgk
              simp [hgk, Std.HashMap.getElem?_insert, beq_false_of_ne hk]
            | some pe =>
              rw [hf] at hgk
              obtain ⟨sq, hle, hlt, heq⟩ := hgk
              exact ⟨sq, by omega, by simp; omega, heq⟩
    have hsorted_keys_nd : (sorted.map Prod.fst).Nodup := by
      rw [hkey_match]
      exact (List.Sublist.map _ List.filter_sublist).nodup h.watches_nodup
    have ⟨hlen_upd, added, hback_upd, hkeys_added, hpw_added, hadded_props, hget_upd⟩ :=
      hfold_upd sorted s.watches s.nextSeq s.lruBack hsorted_keys_nd
    let res := sorted.foldl updOne (s.watches, s.nextSeq, s.lruBack)
    have hlive_compact : ∀ front back,
        liveLru res.1 (liveLru res.1 front back) [] = liveLru res.1 front back := by
      intro front back
      unfold liveLru
      simp only [List.reverse_nil, List.append_nil, List.filter_filter]
      refine List.filter_congr fun x _ => by cases isLive res.1 x <;> rfl
    let lruFront' := if res.2.2.length > 2 * cfg.watches_max + 64 then liveLru res.1 s.lruFront res.2.2 else s.lruFront
    let lruBack' := if res.2.2.length > 2 * cfg.watches_max + 64 then [] else res.2.2
    have hlru_same_comp : liveLru res.1 lruFront' lruBack' = liveLru res.1 s.lruFront res.2.2 := by
      dsimp only [lruFront', lruBack']
      split
      · exact hlive_compact s.lruFront res.2.2
      · rfl
    have hbound_res : ∀ item ∈ s.lruFront ++ res.2.2, item.1 < res.2.1 := by
      intro item hitem
      rw [hlen_upd]
      rcases List.mem_append.mp hitem with hf | hb
      · have := h.lru_bound item (List.mem_append_left _ hf); omega
      · rw [hback_upd] at hb
        rcases List.mem_append.mp hb with ha | hb0
        · exact (hadded_props item (List.mem_reverse.mp ha)).2.1
        · have := h.lru_bound item (List.mem_append_right _ hb0); omega
    have hbound_final : ∀ item ∈ lruFront' ++ lruBack', item.1 < res.2.1 := by
      intro item hitem
      dsimp only [lruFront', lruBack'] at hitem
      split at hitem
      · simp only [List.append_nil] at hitem
        have hm := (List.mem_filter.mp hitem).1
        apply hbound_res item
        rcases List.mem_append.mp hm with hf | hb
        · exact List.mem_append_left _ hf
        · exact List.mem_append_right _ (List.mem_reverse.mp hb)
      · exact hbound_res item hitem
    -- Compute `liveLru res.1 s.lruFront res.2.2`!
    have hlru_split : liveLru res.1 s.lruFront res.2.2 =
        (liveLru s.watches s.lruFront s.lruBack).filter
          (fun x => !(s.watches[(x.2.1, x.2.2)]?.any fun e => e.dirty || r.lost)) ++ added := by
      unfold liveLru
      rw [hback_upd, List.reverse_append, List.reverse_reverse, ← List.append_assoc, List.filter_append]
      have hpart1 : (s.lruFront ++ s.lruBack.reverse).filter (isLive res.1) =
          ((s.lruFront ++ s.lruBack.reverse).filter (isLive s.watches)).filter
            (fun x => !(s.watches[(x.2.1, x.2.2)]?.any fun e => e.dirty || r.lost)) := by
        rw [List.filter_filter]
        refine List.filter_congr fun item hitem => ?_
        have hlt_item : item.1 < s.nextSeq := by
          apply h.lru_bound item
          rcases List.mem_append.mp hitem with hf | hb
          · exact List.mem_append_left _ hf
          · exact List.mem_append_right _ (List.mem_reverse.mp hb)
        unfold isLive
        have hgk := hget_upd (item.2.1, item.2.2)
        cases hf : sorted.find? (fun p => p.1 == (item.2.1, item.2.2)) with
        | some pe =>
          rw [hf] at hgk
          obtain ⟨sq, hle, _, hres_eq⟩ := hgk
          have hmem_s := List.mem_of_find?_eq_some hf
          have hpred_s : pe.1 = (item.2.1, item.2.2) := by simpa using List.find?_some hf
          have ⟨hge, hdt⟩ := (hraw_mem pe).mp ((hsorted_mem pe).mp hmem_s)
          rw [hpred_s] at hge
          have hneq : (sq == item.1) = false := beq_false_of_ne (by omega)
          have hor : (pe.2.dirty || r.lost) = true := by simp [hdt]
          rw [show res.1[(item.2.1, item.2.2)]? = some { pe.2 with dirty := false, seq := sq } from hres_eq]
          simp [hge, hneq, hor]
        | none =>
          rw [hf] at hgk
          rw [hgk]
          cases hge : s.watches[(item.2.1, item.2.2)]? with
          | none => simp
          | some e =>
            have hnot_dt : (e.dirty || r.lost) = false := by
              cases hdt : (e.dirty || r.lost) with
              | false => rfl
              | true =>
                exfalso
                have hsm : ((item.2.1, item.2.2), e) ∈ sorted :=
                  (hsorted_mem _).mpr ((hraw_mem _).mpr ⟨hge, (Bool.or_eq_true _ _).mp hdt⟩)
                have hnone := List.find?_eq_none.mp hf _ hsm
                simp at hnone
            simp [hnot_dt]
      have hpart2 : added.filter (isLive res.1) = added := by
        rw [List.filter_eq_self]
        intro x hx
        have hseq := (hadded_props x hx).2.2
        unfold isLive
        cases hg : res.1[(x.2.1, x.2.2)]? with
        | none => rw [hg] at hseq; cases hseq
        | some e =>
          rw [hg] at hseq
          have hse : e.seq = x.1 := Option.some.inj hseq
          simp [hse]
      rw [hpart1, hpart2]
    let rws' := keepRef ++ outRef.map ({ · with dirty := false })
    have hfilt_map : ∀ {α : Type} (l : List α) (f : α → Nat × Nat) (p : Nat × Nat → Bool),
        (l.filter (fun x => p (f x))).map f = (l.map f).filter p := by
      intro α l f p
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.filter_cons, List.map_cons]
        cases p (f x) <;> simp [ih]
    have hkeep_keys : keepRef.map (fun w => (w.conn, w.query)) =
        ((liveLru s.watches s.lruFront s.lruBack).filter
          (fun x => !(s.watches[(x.2.1, x.2.2)]?.any fun e => e.dirty || r.lost))).map (fun x => (x.2.1, x.2.2)) := by
      rw [hfilt_map (liveLru s.watches s.lruFront s.lruBack) (fun (x : Nat × Nat × Nat) => (x.2.1, x.2.2))
            (fun k => !(s.watches[k]?.any fun e => e.dirty || r.lost)),
          h.lru_eq,
          ← hfilt_map r.watches (fun w => (w.conn, w.query))
            (fun k => !(s.watches[k]?.any fun e => e.dirty || r.lost))]
      congr 1
      refine List.filter_congr fun w hw => ?_
      obtain ⟨e, hg, _, hdir, _⟩ := h.watch_of_mem hw
      simp [Live.told, hg, hdir]
    have hlru_keys' : (liveLru res.1 lruFront' lruBack').map (fun x => (x.2.1, x.2.2)) =
        rws'.map (fun w => (w.conn, w.query)) := by
      rw [hlru_same_comp, hlru_split, List.map_append, ← hkeep_keys, hkeys_added, hkey_match]
      simp [rws', List.map_append, List.map_map, Function.comp_def]
    have hrws_nodup' : (rws'.map (fun w => (w.conn, w.query))).Nodup := by
      have hperm : List.Perm (rws'.map (fun w => (w.conn, w.query))) (r.watches.map (fun w => (w.conn, w.query))) := by
        simp only [rws', List.map_append, List.map_map, Function.comp_def]
        have hpart : ∀ (l : List Watch) (p : Watch → Bool),
            List.Perm (l.filter (!p ·) ++ l.filter p) l := by
          intro l p
          induction l with
          | nil => exact .nil
          | cons x xs ih =>
            cases hp : p x with
            | false =>
              simp only [List.filter_cons, hp, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
                List.cons_append]
              exact ih.cons x
            | true =>
              simp only [List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact List.perm_middle.trans (ih.cons x)
        simpa [keepRef, outRef, List.map_append] using
          (hpart r.watches (Live.told r)).map (fun w => (w.conn, w.query))
      exact hperm.nodup_iff.mpr h.watches_nodup
    have hcomp_split : (if res.2.2.length > 2 * cfg.watches_max + 64 then (liveLru res.1 s.lruFront res.2.2, []) else (s.lruFront, res.2.2)) = (lruFront', lruBack') := by
      dsimp only [lruFront', lruBack']
      split <;> rfl
    change Refines spec
      { s with
          watches := res.1
          dirtySet := ∅
          nextSeq := res.2.1
          lruFront := (if res.2.2.length > 2 * cfg.watches_max + 64 then (liveLru res.1 s.lruFront res.2.2, []) else (s.lruFront, res.2.2)).1
          lruBack := (if res.2.2.length > 2 * cfg.watches_max + 64 then (liveLru res.1 s.lruFront res.2.2, []) else (s.lruFront, res.2.2)).2
          lost := false }
      { r with watches := rws', lost := false } ∧
      tell { lost := r.lost } (sorted.map fun p => toWatch p.1 p.2) = tell r outRef
    rw [hcomp_split]
    dsimp only
    have hkept : Kept r { r with watches := rws', lost := false } := by
      refine ⟨rfl, fun q hq => count_split _ _ (fun w => { w with dirty := false }) q (fun w => hq _ _ rfl), ?_⟩
      intro w' hw'
      simp only [rws', keepRef, outRef, List.mem_append, List.mem_filter, List.mem_map] at hw'
      rcases hw' with ⟨hw, _⟩ | ⟨w, ⟨hw, _⟩, rfl⟩
      · exact ⟨w', hw, rfl⟩
      · exact ⟨w, hw, rfl⟩
    refine ⟨{
      conns_nodup := h.conns_nodup
      conns_get := h.conns_get
      connsOf_eq := h.connsOf_eq
      watchesOf_eq := fun cl => (h.watchesOf_eq cl).trans (hkept.watchesOf cl).symm
      owned := hkept.owned h.owned
      watches_nodup := hrws_nodup'
      watches_none := fun c' q' => by
        have hgk := hget_upd (c', q')
        cases hf : sorted.find? (fun p => p.1 == (c', q')) with
        | some pe =>
          rw [hf] at hgk
          obtain ⟨sq, _, _, hres_eq⟩ := hgk
          rw [show res.1[(c', q')]? = some { pe.2 with dirty := false, seq := sq } from hres_eq]
          simp only [reduceCtorEq, false_iff, Classical.not_forall, Classical.not_not]
          have hsm := List.mem_of_find?_eq_some hf
          have hpeq : pe.1 = (c', q') := by simpa using List.find?_some hf
          have ⟨hge, hdt⟩ := (hraw_mem pe).mp ((hsorted_mem pe).mp hsm)
          rw [hpeq] at hge
          obtain ⟨w, hw, hc, hq, _, hdir, _⟩ := h.watches_some c' q' pe.2 hge
          have hwt : Live.told r w = true := by simp [Live.told, ← hdir, hdt]
          exact ⟨{ w with dirty := false },
            List.mem_append_right _ (List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hw, hwt⟩, rfl⟩), hc, hq⟩
        | none =>
          rw [hf] at hgk
          rw [show res.1[(c', q')]? = s.watches[(c', q')]? from hgk, h.watches_none]
          constructor
          · intro hall w' hw' hcq
            rcases List.mem_append.mp hw' with hk | ho
            · exact hall w' (List.mem_filter.mp hk).1 hcq
            · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ho
              exact hall w (List.mem_filter.mp hw).1 hcq
          · intro hall w hw hcq
            by_cases ht : Live.told r w = true
            · exact hall { w with dirty := false }
                (List.mem_append_right _ (List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hw, ht⟩, rfl⟩)) hcq
            · exact hall w (List.mem_append_left _ (List.mem_filter.mpr ⟨hw, by simp [ht]⟩)) hcq
      watches_some := fun c' q' e' hg' => by
        have hgk := hget_upd (c', q')
        cases hf : sorted.find? (fun p => p.1 == (c', q')) with
        | some pe =>
          rw [hf] at hgk
          obtain ⟨sq, _, hlt, hres_eq⟩ := hgk
          rw [show res.1[(c', q')]? = some { pe.2 with dirty := false, seq := sq } from hres_eq,
            Option.some.injEq] at hg'
          subst hg'
          have hsm := List.mem_of_find?_eq_some hf
          have hpeq : pe.1 = (c', q') := by simpa using List.find?_some hf
          have ⟨hge, hdt⟩ := (hraw_mem pe).mp ((hsorted_mem pe).mp hsm)
          rw [hpeq] at hge
          obtain ⟨w, hw, hc, hq, hre, hdir, hbk, _⟩ := h.watches_some c' q' pe.2 hge
          have hwt : Live.told r w = true := by simp [Live.told, ← hdir, hdt]
          exact ⟨{ w with dirty := false },
            List.mem_append_right _ (List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hw, hwt⟩, rfl⟩),
            hc, hq, hre, rfl, hbk, by dsimp only [res]; rw [hlen_upd]; exact hlt⟩
        | none =>
          rw [hf] at hgk
          rw [show res.1[(c', q')]? = s.watches[(c', q')]? from hgk] at hg'
          obtain ⟨w, hw, hc, hq, hre, hdir, hbk, hlt⟩ := h.watches_some c' q' e' hg'
          have hnot_t : Live.told r w = false := by
            cases ht : Live.told r w with
            | false => rfl
            | true =>
              exfalso
              have hdt : e'.dirty = true ∨ r.lost = true := by
                simp only [Live.told, Bool.or_eq_true] at ht
                simpa [hdir] using ht
              have hsm : ((c', q'), e') ∈ sorted :=
                (hsorted_mem _).mpr ((hraw_mem _).mpr ⟨hg', hdt⟩)
              have hnone := List.find?_eq_none.mp hf _ hsm
              simp at hnone
          exact ⟨w, List.mem_append_left _ (List.mem_filter.mpr ⟨hw, by simp [hnot_t]⟩),
            hc, hq, hre, hdir, hbk, by dsimp only [res]; rw [hlen_upd]; omega⟩
      lru_eq := hlru_keys'
      lru_sorted := by
        rw [hlru_same_comp, hlru_split]
        refine List.pairwise_append.mpr ⟨h.lru_sorted.filter _, hpw_added, fun x hx y hy => ?_⟩
        have hlt_x : x.1 < s.nextSeq := by
          have hm := (List.mem_filter.mp (List.mem_filter.mp hx).1).1
          apply h.lru_bound x
          rcases List.mem_append.mp hm with hf | hb
          · exact List.mem_append_left _ hf
          · exact List.mem_append_right _ (List.mem_reverse.mp hb)
        have hle_y := (hadded_props y hy).1
        omega
      lru_bound := hbound_final
      byConn_ok := fun c' q' => by
        rw [h.byConn_ok, Std.HashMap.contains_eq_isSome_getElem?, Std.HashMap.contains_eq_isSome_getElem?]
        have hgk := hget_upd (c', q')
        cases hf : sorted.find? (fun p => p.1 == (c', q')) with
        | none => rw [hf] at hgk; rw [show res.1[(c', q')]? = s.watches[(c', q')]? from hgk]
        | some pe =>
          rw [hf] at hgk
          obtain ⟨sq, _, _, hres_eq⟩ := hgk
          have hsm := List.mem_of_find?_eq_some hf
          have hpeq : pe.1 = (c', q') := by simpa using List.find?_some hf
          have ⟨hge, _⟩ := (hraw_mem pe).mp ((hsorted_mem pe).mp hsm)
          rw [hpeq] at hge
          rw [show res.1[(c', q')]? = some { pe.2 with dirty := false, seq := sq } from hres_eq]
          simp [hge]
      byBucket_ok := fun b' k' => by
        rw [h.byBucket_ok]
        have hgk := hget_upd k'
        cases hf : sorted.find? (fun p => p.1 == k') with
        | none => rw [hf] at hgk; rw [show res.1[k']? = s.watches[k']? from hgk]
        | some pe =>
          rw [hf] at hgk
          obtain ⟨sq, _, _, hres_eq⟩ := hgk
          have hsm := List.mem_of_find?_eq_some hf
          have hpeq : pe.1 = k' := by simpa using List.find?_some hf
          have ⟨hge, _⟩ := (hraw_mem pe).mp ((hsorted_mem pe).mp hsm)
          rw [hpeq] at hge
          rw [show res.1[k']? = some { pe.2 with dirty := false, seq := sq } from hres_eq]
          simp [hge]
      dirty_ok := fun k' => by
        simp only [Std.HashSet.contains_empty]
        symm
        have hgk := hget_upd k'
        cases hf : sorted.find? (fun p => p.1 == k') with
        | some pe =>
          rw [hf] at hgk
          obtain ⟨sq, _, _, hres_eq⟩ := hgk
          rw [show res.1[k']? = some { pe.2 with dirty := false, seq := sq } from hres_eq]
          rfl
        | none =>
          rw [hf] at hgk
          rw [show res.1[k']? = s.watches[k']? from hgk]
          cases hge : s.watches[k']? with
          | none => rfl
          | some e =>
            cases hd : e.dirty with
            | false => simp [hd]
            | true =>
              exfalso
              have hsm : (k', e) ∈ sorted :=
                (hsorted_mem _).mpr ((hraw_mem _).mpr ⟨hge, .inl hd⟩)
              have hnone := List.find?_eq_none.mp hf _ hsm
              simp at hnone
      lost_eq := rfl
      log_eq := h.log_eq
      heardSince_eq := h.heardSince_eq
      dropped_eq := h.dropped_eq }, houts_eq⟩

/-- **Functional equivalence of `Indexed.step` and the list reference `Live.step`**:
for every input `x`, stepping the indexed structure preserves `Refines` and emits the exact same
output list as the list-based specification. -/
theorem step_refines (cfg : Config) (spec : IndexSpec) (hsound : spec.Sound)
    {s : IndexedState} {r : State}
    (h : Refines spec s r) (x : In) :
    let (s', o1) := Indexed.step cfg spec s x
    let (r', o2) := Live.step cfg spec.fp r x
    Refines spec s' r' ∧ o1 = o2 := by
  cases x with
  | opened c k => exact opened_refines cfg spec h c k
  | watch c q reads v => exact watch_refines cfg spec h c q reads v
  | unwatch c q => exact ⟨unwatch_refines spec h c q, rfl⟩
  | gone c => exact ⟨gone_refines spec h c, rfl⟩
  | commit k writes => exact ⟨commit_refines cfg spec hsound h k writes, rfl⟩
  | lost v => exact ⟨{ h with lost_eq := rfl, heardSince_eq := rfl }, rfl⟩
  | tick => exact tick_refines cfg spec h
  | recheck => exact ⟨recheck_refines cfg spec h, rfl⟩

/-- Every step of `Indexed` preserves all capacity bounds (`watches_max`, `watches_per_conn_max`,
`log_max`, `conns_max`, and each client's shares) inherited from the list
reference. -/
theorem step_bound (cfg : Config) (spec : IndexSpec) (hsound : spec.Sound)
    {s : IndexedState} {r : State}
    (h : Refines spec s r) (hb : Bounded cfg r) (x : In) :
    let s' := (Indexed.step cfg spec s x).1
    s'.watches.size ≤ cfg.watches_max ∧ (∀ c, Indexed.held s' c ≤ cfg.watches_per_conn_max) ∧
      s'.log.length ≤ cfg.log_max ∧ s'.conns.size ≤ cfg.conns_max ∧
      (∀ k cap why, cfg.connsShare k = some (cap, why) → s'.connsOf.getD k 0 ≤ cap) ∧
      (∀ k cap, cfg.watchesShare k = some cap → s'.watchesOf.getD k 0 ≤ cap) := by
  have hstep := step_refines cfg spec hsound h x
  have hb' := Live.step_bound cfg spec.fp hb x
  have hr : Refines spec (Indexed.step cfg spec s x).1 (Live.step cfg spec.fp r x).1 := hstep.1
  refine ⟨?_, fun c => ?_, ?_, ?_, fun k cap why hk => ?_, fun k cap hk => ?_⟩
  · rw [hr.watches_size]; exact hb'.watches_le
  · rw [hr.held_eq]; exact hb'.held_le c
  · rw [hr.log_eq]; exact hb'.log_le
  · rw [hr.conns_size]; exact hb'.conns_le
  · rw [hr.connsOf_eq]; exact hb'.connsOf_le k cap why hk
  · rw [hr.watchesOf_eq]; exact hb'.watchesOf_le k cap hk

end Indexed

end Lanes.Db.Live
