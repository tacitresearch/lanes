/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Counts
public import Lanes.Db.DbM
public import Lanes.Db.Retry

/-! Shared pure call-execution flow across backends: lazy retry-memoized `freshId` (`IdMemo`), serialization-failure retry/backoff decisions, deadline budgets, and `Counts`/`Tally` accounting. -/

@[expose] public section

namespace Lanes.Db.CallFlow

/-- Retry, backoff, and overall call deadline parameters shared across store drivers. -/
structure Config where
  attempts_max : Nat := 5
  backoff_ms : Nat := 10
  backoffMax_ms : Nat := 200
  deadline_ms : Option Nat := none
  deriving DecidableEq, Repr

/-- Per-call state carried across retry attempts: attempt counter, start timestamp, and lazy
retry-memoized `freshId` buffer (`IdMemo`). -/
structure RetryState where
  attempt : Nat := 0
  started_ms : Nat := 0
  memo : DbM.IdMemo := {}
  deriving DecidableEq, Repr

/-- Outcome of deciding what to do after an attempt ends. -/
inductive Decision (A : Type) where
  | done (result : Result A)
  | retry (wait_ms : Nat) (next : RetryState)
  deriving DecidableEq, Repr

/-- Clamp a millisecond duration or timeout to `UInt32` without wrapping. -/
def clampUInt32 (n : Nat) : UInt32 :=
  (min n 4294967295).toUInt32

/-- Whether a SQLSTATE indicates a serialization failure (`40001`) or deadlock (`40P01`). -/
def isSerializationFailure (sqlstate : String) : Bool :=
  sqlstate == "40001" || sqlstate == "40P01"

/-- Whether a SQLSTATE is safe to retry for a pure transaction: serialization failure, deadlock,
or unique violation (`23505`). -/
def isRetryableSqlState (sqlstate : String) : Bool :=
  isSerializationFailure sqlstate || sqlstate == "23505"

/-- Remaining call deadline budget in milliseconds, or `none` when no overall deadline is set. -/
def remaining_ms (deadline_ms : Option Nat) (started_ms now_ms : Nat) : Option Nat :=
  deadline_ms.map fun d => d - (now_ms - started_ms)

/-- Whether the call's overall deadline budget has elapsed. -/
def expired (deadline_ms : Option Nat) (started_ms now_ms : Nat) : Bool :=
  match deadline_ms with
  | none => false
  | some d => d ≤ now_ms - started_ms

/-- Decide whether to finish with a `Result` or wait `wait_ms` and retry with updated `RetryState`,
honoring `attempts_max`, bounded exponential/jitter backoff, and `deadline_ms`. -/
def decide {A : Type} (cfg : Config) (st : RetryState) (now_ms jitter : Nat) (a : Attempt A) :
    Decision A :=
  match Retry.next cfg.attempts_max st.attempt a with
  | some r => .done r
  | none =>
    let wait := Retry.backoff_ms cfg.backoff_ms cfg.backoffMax_ms st.attempt jitter
    let overBudget := match cfg.deadline_ms with
      | none => false
      | some d => d ≤ (now_ms - st.started_ms) + wait
    if overBudget then
      match a with
      | .conflict => .done (.failed .conflict)
      | .dropped | .committed _ | .aborted _ | .unknown | .error _ => .done (.failed .unavailable)
    else
      .retry wait { st with attempt := st.attempt + 1 }

/-- Look up slot `slot` in the call's retry-memoized `freshId` buffer; `none` means the driver
must draw a fresh id from the store's sequence/supply and pass it to `recordId`. -/
def takeId (st : RetryState) (slot : Nat) : Option Int64 :=
  st.memo.memo[slot]?

/-- Record a freshly drawn id at the next slot of `st.memo` so retries replay it identically. -/
def recordId (st : RetryState) (id : Int64) : RetryState :=
  { st with memo := { st.memo with memo := st.memo.memo ++ [id] } }

/-- Pure `Tallies` accounting hooks matching `Tally.called`, `Tally.attempted`, and `Tally.ended`. -/
def onCall {kinds_max : Nat} (kind : String) (t : Tallies kinds_max) : Tallies kinds_max :=
  t.count kind Tally.called

def onAttempt {kinds_max : Nat} {A : Type} (kind : String) (a : Attempt A)
    (t : Tallies kinds_max) : Tallies kinds_max :=
  t.count kind (Tally.attempted a)

def onEnd {kinds_max : Nat} {A : Type} (kind : String) (r : Result A)
    (t : Tallies kinds_max) : Tallies kinds_max :=
  t.count kind (Tally.ended r)

theorem clampUInt32_le (n : Nat) : (clampUInt32 n).toNat ≤ n := by
  unfold clampUInt32
  have h : min n 4294967295 < UInt32.size := by
    change min n 4294967295 < 4294967296
    omega
  rw [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]
  exact Nat.min_le_left n 4294967295

theorem decide_committed {A : Type} (cfg : Config) (st : RetryState) (now_ms jitter : Nat) (a : A) :
    decide cfg st now_ms jitter (.committed a) = .done (.committed a) := rfl

theorem decide_unknown {A : Type} (cfg : Config) (st : RetryState) (now_ms jitter : Nat) :
    decide cfg st now_ms jitter (.unknown : Attempt A) = .done .unknown := rfl

theorem decide_wait_le {A : Type} {cfg : Config} {st next : RetryState}
    {now_ms jitter wait : Nat} {a : Attempt A}
    (h : decide cfg st now_ms jitter a = .retry wait next) :
    wait ≤ cfg.backoffMax_ms ∧ st.attempt + 1 < cfg.attempts_max ∧ next.memo = st.memo := by
  unfold decide at h
  cases hnext : Retry.next cfg.attempts_max st.attempt a with
  | some _ => simp [hnext] at h
  | none =>
    simp only [hnext] at h
    have hlt : st.attempt + 1 < cfg.attempts_max := by
      cases a <;> simp [Retry.next] at hnext
      all_goals exact hnext
    cases hdl : cfg.deadline_ms with
    | none =>
      simp only [hdl] at h
      injection h with hwait hst
      subst hwait hst
      exact ⟨Retry.backoff_le .., hlt, rfl⟩
    | some d =>
      simp only [hdl] at h
      split at h
      · cases a <;> simp at h
      · injection h with hwait hst
        subst hwait hst
        exact ⟨Retry.backoff_le .., hlt, rfl⟩

theorem decide_respects_deadline {A : Type} {cfg : Config} {d : Nat}
    {st next : RetryState} {now_ms jitter wait : Nat} {a : Attempt A}
    (hd : cfg.deadline_ms = some d)
    (h : decide cfg st now_ms jitter a = .retry wait next) :
    (now_ms - st.started_ms) + wait < d := by
  unfold decide at h
  cases hnext : Retry.next cfg.attempts_max st.attempt a with
  | some _ => simp [hnext] at h
  | none =>
    simp only [hnext, hd] at h
    split at h
    · cases a <;> simp at h
    · rename_i hnot
      injection h with hwait _
      subst hwait
      simp only [decide_eq_true_eq] at hnot
      omega

theorem takeId_recordId (st : RetryState) (id : Int64) :
    takeId (recordId st id) st.memo.memo.length = some id := by
  simp [takeId, recordId]

theorem takeId_recordId_preserved (st : RetryState) (id : Int64) {slot : Nat}
    (h : slot < st.memo.memo.length) :
    takeId (recordId st id) slot = takeId st slot := by
  simp [takeId, recordId, List.getElem?_append_left h]

end Lanes.Db.CallFlow

/-! ## Sequence-block ID supply (`Ids.Supply`) -/

namespace Lanes.Db.Ids

/-- The ids held of one block: from `next` up to `limit`, not included. -/
structure Lane where
  next : Nat
  limit : Nat
  deriving DecidableEq, Repr

/-- The lanes held, the next to take from first. -/
structure Supply where
  lanes : List Lane := []
  deriving DecidableEq, Repr

namespace Supply

/-- The first of the `n` ids taken, of the first lane, which then goes last. A first lane with
fewer than `n` ids is dropped, and nothing is taken while fewer than `lanes_max` lanes are held:
the driver then fetches a block. -/
def take (s : Supply) (lanes_max n : Nat) : Option Nat × Supply :=
  match s.lanes with
  | [] => (none, s)
  | lane :: rest =>
    if s.lanes.length < lanes_max then (none, s)
    else if lane.next + n ≤ lane.limit then
      (some lane.next, { lanes := rest ++ [{ lane with next := lane.next + n }] })
    else (none, { lanes := rest })

/-- After a call took the first `n` ids of a block fetched at `first`: the rest of the block is
the last lane, or is dropped when `lanes_max` lanes are held. -/
def refill (s : Supply) (lanes_max first block n : Nat) : Supply :=
  if s.lanes.length < lanes_max then
    { lanes := s.lanes ++ [{ next := first + n, limit := first + block }] }
  else s

end Supply

/-- What the driver does to the supply for a call that needs `n` ids: it takes them of those
held, or tells of a block it fetched at `first`, whose first `n` the call has. -/
inductive Move where
  | held (n : Nat)
  | fetched (first n : Nat)

/-- The ids a move gives its call, and the supply after it. -/
def Supply.move (lanes_max block : Nat) (s : Supply) : Move → List Nat × Supply
  | .held n =>
    match s.take lanes_max n with
    | (some first, s') => (List.range' first n, s')
    | (none, s') => ([], s')
  | .fetched first n => (List.range' first n, s.refill lanes_max first block n)

def Supply.given (lanes_max block : Nat) (s : Supply) : List Move → List Nat
  | [] => []
  | m :: ms => (s.move lanes_max block m).1 ++ (s.move lanes_max block m).2.given lanes_max block ms

def fetches : List Move → List Nat
  | [] => []
  | .held _ :: ms => fetches ms
  | .fetched first _ :: ms => first :: fetches ms

/-- The blocks at `a` and at `b` share no id. -/
def Apart (block a b : Nat) : Prop := a + block ≤ b ∨ b + block ≤ a

/-- No move takes more than a block. -/
def Fits (block : Nat) : List Move → Prop
  | [] => True
  | .held _ :: ms => Fits block ms
  | .fetched _ n :: ms => n ≤ block ∧ Fits block ms

def Lane.ids (l : Lane) : List Nat := List.range' l.next (l.limit - l.next)

def Supply.ids (s : Supply) : List Nat := s.lanes.flatMap Lane.ids

/-- The ids of every block the moves fetch. -/
def fetched (block : Nat) (ms : List Move) : List Nat := (fetches ms).flatMap (List.range' · block)

theorem Lane.ids_split {l : Lane} {n : Nat} (h : l.next + n ≤ l.limit) :
    l.ids = List.range' l.next n ++ ({ l with next := l.next + n } : Lane).ids := by
  simp only [Lane.ids]
  rw [List.range'_append_1, show n + (l.limit - (l.next + n)) = l.limit - l.next by omega]

/-- A call that takes of what is held leaves each id given or held no more often than it was
held. -/
theorem Supply.held_count (lanes_max block : Nat) (s : Supply) (n x : Nat) :
    (s.move lanes_max block (.held n)).1.count x + (s.move lanes_max block (.held n)).2.ids.count x
      ≤ s.ids.count x := by
  simp only [Supply.move, Supply.take]
  cases hl : s.lanes with
  | nil => simp [Supply.ids, hl]
  | cons lane rest =>
    by_cases hfew : rest.length + 1 < lanes_max
    · simp [Supply.ids, hl, hfew]
    · by_cases hn : lane.next + n ≤ lane.limit
      · simp only [List.length_cons, hfew, ↓reduceIte, hn, Supply.ids, hl, List.flatMap_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append, Lane.ids_split hn]
        omega
      · simp [Supply.ids, hl, hfew, hn]

/-- A call that takes of a block it fetched leaves each id given or held no more often than it
was held or is in the block. -/
theorem Supply.fetched_count (lanes_max : Nat) {block n : Nat} (s : Supply) (first : Nat)
    (hn : n ≤ block) (x : Nat) :
    (List.range' first n).count x + (s.refill lanes_max first block n).ids.count x
      ≤ s.ids.count x + (List.range' first block).count x := by
  have hblock : List.range' first block
      = List.range' first n ++ List.range' (first + n) (first + block - (first + n)) := by
    rw [List.range'_append_1, show n + (first + block - (first + n)) = block by omega]
  simp only [Supply.refill, hblock, List.count_append]
  split
  · simp only [Supply.ids, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.count_append, Lane.ids]
    omega
  · omega

theorem Supply.given_count (lanes_max block : Nat) : ∀ (ms : List Move) (s : Supply), Fits block ms →
    ∀ x, (s.given lanes_max block ms).count x ≤ s.ids.count x + (fetched block ms).count x := by
  intro ms
  induction ms with
  | nil => intro s _ x; simp [Supply.given]
  | cons m ms ih =>
    intro s hfit x
    simp only [Supply.given, List.count_append]
    cases m with
    | held n =>
      have := s.held_count lanes_max block n x
      have := ih (s.move lanes_max block (.held n)).2 hfit x
      simp only [fetched, fetches] at this ⊢
      omega
    | fetched first n =>
      have := s.fetched_count lanes_max first hfit.1 x
      have := ih (s.move lanes_max block (.fetched first n)).2 hfit.2 x
      simp only [fetched, fetches, List.flatMap_cons, List.count_append, Supply.move] at this ⊢
      omega

theorem fetched_nodup {block : Nat} {ms : List Move} (hblocks : (fetches ms).Pairwise (Apart block)) :
    (fetched block ms).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun _ _ => List.nodup_range', hblocks.imp fun hapart x hx y hy => ?_⟩
  have := List.mem_range'_1.mp hx
  have := List.mem_range'_1.mp hy
  rcases hapart with h | h <;> omega

/-- **No id twice.** A process that starts with nothing held gives no id to two calls, whatever
its moves and however many lanes it may hold, when no call takes more than a block and the
blocks it fetches are disjoint. -/
theorem Supply.given_nodup (lanes_max block : Nat) (ms : List Move) (hfit : Fits block ms)
    (hblocks : (fetches ms).Pairwise (Apart block)) :
    (({} : Supply).given lanes_max block ms).Nodup :=
  List.nodup_iff_count.mpr fun x => Nat.le_trans
    (Supply.given_count lanes_max block ms {} hfit x)
    (by simpa [Supply.ids] using List.nodup_iff_count.mp (fetched_nodup hblocks) x)

/-- A move leaves no more than `lanes_max` lanes held. -/
theorem Supply.move_bounded (lanes_max block : Nat) (s : Supply) (m : Move)
    (h : s.lanes.length ≤ lanes_max) : (s.move lanes_max block m).2.lanes.length ≤ lanes_max := by
  cases m with
  | held n =>
    simp only [Supply.move, Supply.take]
    cases hl : s.lanes with
    | nil => simp [hl]
    | cons lane rest =>
      rw [hl, List.length_cons] at h
      by_cases hfew : rest.length + 1 < lanes_max
      · simp only [List.length_cons, hfew, ↓reduceIte, hl]; omega
      · by_cases hn : lane.next + n ≤ lane.limit
        · simp only [List.length_cons, hfew, ↓reduceIte, hn, List.length_append, List.length_nil]; omega
        · simp only [List.length_cons, hfew, ↓reduceIte, hn]; omega
  | fetched first n =>
    simp only [Supply.move, Supply.refill]
    split
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · exact h

end Lanes.Db.Ids
