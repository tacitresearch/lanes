/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.RateLimit
public import Std.Data.HashMap.Lemmas

/-!
A token bucket per key (a user, an address), at most `keys_max` of them. A key the
table does not hold has a full bucket, so a bucket that is full again is dropped without changing
any answer: a full bucket and a fresh one hold the same credit at every later moment.

Dropping is lazy. A request for a new key when the table is full first drops every bucket full at
its moment, at most once every `sweep_ms` so that a flood of new keys does not make each request
scan the table; if no room is made, the request is refused. Refusing, not forgetting a bucket that
is still in debt, keeps every key's limit: a flood of new keys can only shut out other new keys,
until buckets fill again (at most `burst / rate` after the flood stops).

Proved: the table never holds more than `keys_max` buckets (`size_allow_le`), and each key is
limited as one bucket is: in any window of `w` milliseconds at most `burst + rate · w` tokens go
to a key (`allowed_le`, from `RateLimit.allowed_le`), whatever the table held before.
-/

@[expose] public section

namespace Lanes.RateLimit

structure Table.Config where
  bucket : RateLimit.Config
  keys_max : Nat
  /-- The least time between two sweeps for room. -/
  sweep_ms : Nat
  deriving DecidableEq, Repr

structure Table (κ : Type) [BEq κ] [Hashable κ] where
  buckets : Std.HashMap κ Bucket := ∅
  /-- Earliest time the next full-table sweep may run (`none` until the first sweep). -/
  nextSweep_ms : Option Nat := none

namespace Table

variable {κ : Type} [BEq κ] [Hashable κ]

def get (c : RateLimit.Config) (tab : Table κ) (k : κ) : Bucket := tab.buckets[k]?.getD (full c)

def idle (c : RateLimit.Config) (t_ms : Nat) (b : Bucket) : Bool :=
  decide (b.last_ms ≤ t_ms ∧ c.cap ≤ refill c b t_ms)

/-- Earliest timestamp at which `b` is `idle` (full again), or `none` if it can never refill. -/
def idleAt (c : RateLimit.Config) (b : Bucket) : Option Nat :=
  if c.cap ≤ b.credit then some b.last_ms
  else if c.count == 0 then none
  else
    let debt := (c.cap - b.credit).toNat
    some (b.last_ms + (debt + c.count - 1) / c.count)

/-- Earliest timestamp at which some bucket in `m` becomes `idle`, if any can refill. -/
def earliestIdle (c : RateLimit.Config) (m : Std.HashMap κ Bucket) : Option Nat :=
  m.fold (init := none) fun acc _ b =>
    match acc, idleAt c b with
    | some a, some x => some (min a x)
    | a, x => a <|> x

/-- Drops every bucket full at `t_ms`. When nothing is evicted, schedules the next sweep no later
than the earliest kept bucket's refill time so expired entries unlock room without lifting flood
throttling while all entries are still active. -/
def sweep (c : Config) (tab : Table κ) (t_ms : Nat) : Table κ :=
  let kept := tab.buckets.filter (fun _ b => !idle c.bucket t_ms b)
  let next :=
    if kept.size < tab.buckets.size then t_ms + c.sweep_ms
    else match earliestIdle c.bucket kept with
      | some readyAt => min (t_ms + c.sweep_ms) (max (t_ms + 1) readyAt)
      | none => t_ms + c.sweep_ms
  ⟨kept, some next⟩

def makeRoom (c : Config) (tab : Table κ) (t_ms : Nat) : Table κ :=
  if tab.buckets.size < c.keys_max ∨ tab.nextSweep_ms.any (t_ms < ·) then tab
  else tab.sweep c t_ms

/-- `RateLimit.allow` on `k`'s bucket. A new key when the table is full and no room is made is
refused. -/
def allow (c : Config) (tab : Table κ) (k : κ) (t_ms n : Nat) : Bool × Table κ :=
  match tab.buckets[k]? with
  | some b =>
    let r := RateLimit.allow c.bucket b t_ms n
    (r.1, { tab with buckets := tab.buckets.insert k r.2 })
  | none =>
    let tab := makeRoom c tab t_ms
    if tab.buckets.size < c.keys_max then
      let r := RateLimit.allow c.bucket (full c.bucket) t_ms n
      (r.1, if r.1 then { tab with buckets := tab.buckets.insert k r.2 } else tab)
    else (false, tab)

/-- Requests `(key, t_ms, n)` in turn: the tokens given to `k`. -/
def allowed (c : Config) (k : κ) : Table κ → List (κ × Nat × Nat) → Nat
  | _, [] => 0
  | tab, (k', t, n) :: rest =>
    (if (allow c tab k' t n).1 && k' == k then n else 0) + allowed c k (allow c tab k' t n).2 rest

theorem size_makeRoom_le [LawfulBEq κ] (c : Config) (tab : Table κ) (t : Nat) :
    (makeRoom c tab t).buckets.size ≤ tab.buckets.size := by
  unfold makeRoom sweep
  split
  · exact Nat.le_refl _
  · exact Std.HashMap.size_filter_le_size

/-- The table never holds more than `keys_max` buckets. -/
theorem size_allow_le [LawfulBEq κ] (c : Config) {tab : Table κ} (h : tab.buckets.size ≤ c.keys_max)
    (k : κ) (t n : Nat) : (allow c tab k t n).2.buckets.size ≤ c.keys_max := by
  unfold allow
  split
  · rename_i b hb
    have hm : k ∈ tab.buckets := Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [hb])
    simp only [Std.HashMap.size_insert, hm, ite_true]
    exact h
  · have := size_makeRoom_le c tab t
    dsimp only
    split
    · split
      · have := @Std.HashMap.size_insert_le _ _ _ _ (makeRoom c tab t).buckets _ _ k
          (RateLimit.allow c.bucket (full c.bucket) t n).2
        dsimp only
        omega
      · dsimp only; omega
    · dsimp only; omega

/-- `b` and `b'` hold the same credit and monotonic timestamp floor at `t_ms` and after: no
request from then on tells them apart. -/
def Agree (c : RateLimit.Config) (t_ms : Nat) (b b' : Bucket) : Prop :=
  (∀ t', t_ms ≤ t' → refill c b t' = refill c b' t') ∧ max b.last_ms t_ms = max b'.last_ms t_ms

theorem Agree.refl (c : RateLimit.Config) (t : Nat) (b : Bucket) : Agree c t b b := ⟨fun _ _ => rfl, rfl⟩

theorem Agree.trans {c : RateLimit.Config} {t : Nat} {a b d : Bucket} (h₁ : Agree c t a b)
    (h₂ : Agree c t b d) : Agree c t a d :=
  ⟨fun s hs => (h₁.1 s hs).trans (h₂.1 s hs), h₁.2.trans h₂.2⟩

theorem Agree.mono {c : RateLimit.Config} {t t' : Nat} {b b' : Bucket} (h : Agree c t b b')
    (ht : t ≤ t') : Agree c t' b b' :=
  ⟨fun s hs => h.1 s (Nat.le_trans ht hs), by have := h.2; omega⟩

/-- A bucket full at `t` agrees from then on with a fresh one. -/
theorem agree_full_of_idle {c : RateLimit.Config} {t : Nat} {b : Bucket} (h : idle c t b = true) :
    Agree c t (full c) b := by
  simp only [idle, decide_eq_true_eq] at h
  refine ⟨fun s hs => ?_, by simp only [full]; omega⟩
  have hb : refill c b t ≤ refill c b s := by
    unfold refill
    have : ((t - b.last_ms : Nat) : Int) ≤ ((s - b.last_ms : Nat) : Int) := by
      exact_mod_cast (by omega : t - b.last_ms ≤ s - b.last_ms)
    have : (c.count : Int) * ((t - b.last_ms : Nat) : Int) ≤ c.count * ((s - b.last_ms : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_left this (by omega)
    omega
  have := refill_le c b s
  have : refill c (full c) s = c.cap := by
    unfold refill full
    have : (0 : Int) ≤ c.count * ((s - 0 : Nat) : Int) := natCast_nonneg_mul _ _
    simp only
    omega
  omega

theorem allow_agree {c : RateLimit.Config} {t t' n : Nat} {b b' : Bucket} (h : Agree c t b b')
    (ht : t ≤ t') : (RateLimit.allow c b t' n).1 = (RateLimit.allow c b' t' n).1
      ∧ Agree c t' (RateLimit.allow c b t' n).2 (RateLimit.allow c b' t' n).2 := by
  unfold RateLimit.allow
  split
  · exact ⟨rfl, h.mono ht⟩
  · rw [h.1 t' ht]
    split
    · have hmax : max b.last_ms t' = max b'.last_ms t' := (h.mono ht).2
      rw [hmax]
      exact ⟨rfl, Agree.refl _ _ _⟩
    · exact ⟨rfl, h.mono ht⟩

theorem get_sweep_agree [LawfulBEq κ] (c : Config) (tab : Table κ) (t : Nat) (k : κ) :
    Agree c.bucket t ((sweep c tab t).get c.bucket k) (tab.get c.bucket k) := by
  unfold sweep get
  simp only [Std.HashMap.getElem?_filter']
  cases hk : tab.buckets[k]? with
  | none => exact Agree.refl _ _ _
  | some b =>
    by_cases hi : idle c.bucket t b = true
    · simp only [Option.filter_some, hi, Bool.not_true, Bool.false_eq_true, ite_false,
        Option.getD_none, Option.getD_some]
      exact agree_full_of_idle hi
    · simp only [Option.filter_some, Bool.not_eq_true] at hi ⊢
      simp only [hi, Bool.not_false, ite_true]
      exact Agree.refl _ _ _

theorem get_makeRoom_agree [LawfulBEq κ] (c : Config) (tab : Table κ) (t : Nat) (k : κ) :
    Agree c.bucket t ((makeRoom c tab t).get c.bucket k) (tab.get c.bucket k) := by
  unfold makeRoom
  split
  · exact Agree.refl _ _ _
  · exact get_sweep_agree _ _ _ _

theorem makeRoom_none [LawfulBEq κ] (c : Config) {tab : Table κ} {k : κ} (t : Nat)
    (h : tab.buckets[k]? = none) : (makeRoom c tab t).buckets[k]? = none := by
  unfold makeRoom sweep
  split
  · exact h
  · simp [h]

theorem get_of_none (c : RateLimit.Config) {tab : Table κ} {k : κ} (h : tab.buckets[k]? = none) :
    tab.get c k = full c := by
  simp [get, h]

theorem get_insert_self [LawfulBEq κ] (c : RateLimit.Config) (tab : Table κ) (k : κ) (b : Bucket) :
    ({ tab with buckets := tab.buckets.insert k b } : Table κ).get c k = b := by
  simp [get]

/-- A request for `k` is `RateLimit.allow` on its bucket, or refused leaving the bucket as it was. -/
theorem allow_self [LawfulBEq κ] (c : Config) (tab : Table κ) (k : κ) (t n : Nat) :
    ((allow c tab k t n).1, (allow c tab k t n).2.get c.bucket k)
        = RateLimit.allow c.bucket (tab.get c.bucket k) t n
      ∨ ((allow c tab k t n).1 = false
        ∧ (allow c tab k t n).2.get c.bucket k = tab.get c.bucket k) := by
  unfold allow
  split
  · rename_i b hb
    left
    simp only [get_insert_self]
    simp [get, hb]
  · rename_i hk
    have hr := makeRoom_none c t hk
    dsimp only
    split
    · left
      rw [get_of_none c.bucket hk]
      split
      · rename_i hok
        simp only [get_insert_self]
      · rename_i hok
        simp only [Bool.not_eq_true] at hok
        rw [get_of_none c.bucket hr]
        have : RateLimit.allow c.bucket (full c.bucket) t n
            = ((RateLimit.allow c.bucket (full c.bucket) t n).1, full c.bucket) := by
          unfold RateLimit.allow at hok ⊢
          split
          · rfl
          · rename_i hp
            simp only [beq_iff_eq] at hp
            split
            · rename_i hle; simp [hp, hle] at hok
            · rfl
        rw [this, hok]
    · right
      exact ⟨rfl, by rw [get_of_none c.bucket hr, get_of_none c.bucket hk]⟩

/-- A request for another key leaves `k`'s bucket agreeing with what it was. -/
theorem allow_other [LawfulBEq κ] (c : Config) (tab : Table κ) {k k' : κ} (h : (k' == k) = false)
    (t n : Nat) : Agree c.bucket t ((allow c tab k' t n).2.get c.bucket k) (tab.get c.bucket k) := by
  have hins : ∀ (tab : Table κ) (b : Bucket),
      ({ tab with buckets := tab.buckets.insert k' b } : Table κ).get c.bucket k = tab.get c.bucket k := by
    intro tab b
    simp [get, Std.HashMap.getElem?_insert, h]
  unfold allow
  split
  · rw [hins]; exact Agree.refl _ _ _
  · dsimp only
    split
    · split
      · rw [hins]; exact get_makeRoom_agree c tab t k
      · exact get_makeRoom_agree c tab t k
    · exact get_makeRoom_agree c tab t k

theorem allowed_cons (c : Config) (k : κ) (tab : Table κ) (k' : κ) (t n : Nat)
    (rest : List (κ × Nat × Nat)) :
    allowed c k tab ((k', t, n) :: rest)
      = (if (allow c tab k' t n).1 && k' == k then n else 0)
        + allowed c k (allow c tab k' t n).2 rest := rfl

/-- What a key is given is what one bucket gives on some of its requests: the others were refused
for want of room. -/
theorem allowed_eq [LawfulBEq κ] (c : Config) (k : κ) :
    ∀ (reqs : List (κ × Nat × Nat)) (tab : Table κ) (b : Bucket) (t0 : Nat),
      reqs.Pairwise (fun a b => a.2.1 ≤ b.2.1) → (∀ r ∈ reqs, t0 ≤ r.2.1) →
      Agree c.bucket t0 (tab.get c.bucket k) b →
      ∃ sub, sub.Sublist (reqs.map (·.2)) ∧ allowed c k tab reqs = (allowAll c.bucket b sub).1 := by
  intro reqs
  induction reqs with
  | nil => intro _ _ _ _ _ _; exact ⟨[], List.Sublist.slnil, rfl⟩
  | cons r rest ih =>
    obtain ⟨k', t, n⟩ := r
    intro tab b t0 hs ht ha
    have hrest : ∀ r ∈ rest, t ≤ r.2.1 := fun r hm => List.rel_of_pairwise_cons hs hm
    have ht0 : t0 ≤ t := ht (k', t, n) (by simp)
    rw [allowed_cons]
    by_cases hk : (k' == k) = true
    · have hkk : k' = k := eq_of_beq hk
      subst hkk
      simp only [hk, Bool.and_true]
      rcases allow_self c tab k' t n with he | ⟨hf, hg⟩
      · have hag := allow_agree (n := n) ha ht0
        have h1 : (allow c tab k' t n).1 = (RateLimit.allow c.bucket b t n).1 := by
          rw [← hag.1]; exact (Prod.mk.inj he).1
        have h2 : Agree c.bucket t ((allow c tab k' t n).2.get c.bucket k')
            (RateLimit.allow c.bucket b t n).2 := by
          rw [(Prod.mk.inj he).2]; exact hag.2
        obtain ⟨sub, hsub, heq⟩ := ih _ _ t hs.of_cons hrest h2
        refine ⟨(t, n) :: sub, hsub.cons_cons _, ?_⟩
        rw [heq, h1, allowAll_cons]
      · have h2 : Agree c.bucket t ((allow c tab k' t n).2.get c.bucket k') b := by
          rw [hg]; exact ha.mono ht0
        obtain ⟨sub, hsub, heq⟩ := ih _ _ t hs.of_cons hrest h2
        refine ⟨sub, hsub.cons _, ?_⟩
        rw [heq, hf]
        simp
    · simp only [Bool.not_eq_true] at hk
      have h2 := (allow_other c tab hk t n).trans (ha.mono ht0)
      obtain ⟨sub, hsub, heq⟩ := ih _ _ t hs.of_cons hrest h2
      refine ⟨sub, hsub.cons _, ?_⟩
      rw [heq, hk]
      simp

/-- In any window of `w` milliseconds, at most `burst + rate · w` tokens go to `k`, in credit
`burst · period_ms + count · w`, whatever the table held before. -/
theorem allowed_le [LawfulBEq κ] (c : Config) (k : κ) (tab : Table κ) (reqs : List (κ × Nat × Nat))
    (hs : reqs.Pairwise (fun a b => a.2.1 ≤ b.2.1)) (t0 w : Nat)
    (hw : ∀ r ∈ reqs, t0 ≤ r.2.1 ∧ r.2.1 ≤ t0 + w) :
    (allowed c k tab reqs * c.bucket.period_ms : Int) ≤ c.bucket.cap + c.bucket.count * w := by
  obtain ⟨sub, hsub, heq⟩ := allowed_eq c k reqs tab (tab.get c.bucket k) t0 hs
    (fun r hm => (hw r hm).1) (Agree.refl _ _ _)
  rw [heq]
  have hs' : (reqs.map (·.2)).Pairwise (fun a b => a.1 ≤ b.1) := List.pairwise_map.mpr hs
  apply RateLimit.allowed_le c.bucket _ sub (hs'.sublist hsub) t0 w
  intro r hm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (hsub.subset hm)
  exact hw a ha

end Table

/-- Number of independent lock-striped shards in a cross-core rate-limit table. -/
def shardCount : Nat := 64

/-- Deterministic shard index in `[0, shardCount)` for a key. -/
def shardOf {K : Type} [Hashable K] (key : K) : Fin shardCount :=
  ⟨(hash key).toNat % shardCount, Nat.mod_lt _ (by decide)⟩

/-- Per-shard table configuration: divides only `keys_max` across `shardCount` shards (clamping
non-zero `keys_max` to at least 1), leaving `bucket` (`burst`, `count`, `period_ms`) exact. -/
def shardConfig (cfg : Table.Config) : Table.Config :=
  { cfg with keys_max := if cfg.keys_max == 0 then 0 else max 1 (cfg.keys_max / shardCount) }

/-- `shardConfig` preserves the exact configured token-bucket parameters (`burst`, `count`,
`period_ms`). -/
@[simp] theorem shardConfig_bucket (cfg : Table.Config) :
    (shardConfig cfg).bucket = cfg.bucket := rfl

/-- `shardConfig` never raises `keys_max` above the configured limit. -/
theorem shardConfig_keys_max_le (cfg : Table.Config) :
    (shardConfig cfg).keys_max ≤ cfg.keys_max := by
  unfold shardConfig shardCount
  dsimp only
  split
  · exact Nat.zero_le _
  · rename_i h
    have hpos : 0 < cfg.keys_max := by
      simp only [beq_iff_eq] at h
      omega
    have hdiv : cfg.keys_max / 64 ≤ cfg.keys_max := Nat.div_le_self _ _
    omega

/-- `shardConfig` preserves `keys_max = 0` (fail-closed zero capacity). -/
theorem shardConfig_keys_max_zero (cfg : Table.Config) (h : cfg.keys_max = 0) :
    (shardConfig cfg).keys_max = 0 := by
  simp [shardConfig, h]

/-- `shardConfig` keeps at least 1 key slot per shard whenever `0 < cfg.keys_max`. -/
theorem shardConfig_keys_max_pos (cfg : Table.Config) (h : 0 < cfg.keys_max) :
    1 ≤ (shardConfig cfg).keys_max := by
  unfold shardConfig
  have hne : (cfg.keys_max == 0) = false := by
    simp only [beq_eq_false_iff_ne]
    omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  exact Nat.le_max_left _ _

/-- Each shard under `shardConfig cfg` never holds more than `(shardConfig cfg).keys_max`
buckets. -/
theorem Table.shard_size_allow_le {κ : Type} [BEq κ] [Hashable κ] [LawfulBEq κ]
    (cfg : Table.Config) {tab : Table κ} (h : tab.buckets.size ≤ (shardConfig cfg).keys_max)
    (k : κ) (t n : Nat) :
    (Table.allow (shardConfig cfg) tab k t n).2.buckets.size ≤ (shardConfig cfg).keys_max :=
  Table.size_allow_le (shardConfig cfg) h k t n

/-- A key routed to its shard under `shardConfig cfg` is bounded by the exact configured
`cfg.bucket` (`burst`, `count`, `period_ms`). -/
theorem Table.shard_allowed_le {κ : Type} [BEq κ] [Hashable κ] [LawfulBEq κ]
    (cfg : Table.Config) (k : κ) (tab : Table κ) (reqs : List (κ × Nat × Nat))
    (hs : reqs.Pairwise (fun a b => a.2.1 ≤ b.2.1)) (t0 w : Nat)
    (hw : ∀ r ∈ reqs, t0 ≤ r.2.1 ∧ r.2.1 ≤ t0 + w) :
    (Table.allowed (shardConfig cfg) k tab reqs * cfg.bucket.period_ms : Int) ≤
      cfg.bucket.cap + cfg.bucket.count * w :=
  Table.allowed_le (shardConfig cfg) k tab reqs hs t0 w hw

end Lanes.RateLimit

