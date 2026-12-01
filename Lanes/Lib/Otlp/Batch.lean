/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-! An exporter's queue as a pure machine: bounded, one numbered export at a time, retried, and every item counted. -/

@[expose] public section

namespace Lanes.Otlp.Batch

structure Limits where
  maxBatch : Nat := 512
  maxBatch_pos : 0 < maxBatch := by decide
  maxQueue : Nat := 2048
  /-- Measured by the caller. -/
  maxQueueBytes : Nat := 4 * 1024 * 1024
  /-- The least time from one send to the next send of fewer than `maxBatch` items. -/
  interval_ms : Nat := 5000
  /-- From a send, after which an export with no answer is taken as one to try again. -/
  timeout_ms : Nat := 30000
  /-- Tries of an export after its first. -/
  maxRetries : Nat := 3
  /-- The wait before the `n`th try again, from the answer, is `n * backoff_ms`. -/
  backoff_ms : Nat := 1000

inductive Outcome where
  | ok
  /-- `429`, `502`, `503`, `504`, or no answer. -/
  | retry
  | refused
  deriving DecidableEq, Repr

inductive Input (α : Type) where
  | add (item : α) (bytes : Nat) (now_ms : Nat)
  | tick (now_ms : Nat)
  /-- The answer to the export of this number. -/
  | answered (number : Nat) (outcome : Outcome) (now_ms : Nat)

structure Export (α : Type) where
  number : Nat
  items : List α
  tries : Nat
  sent_ms : Nat
  /-- Set while it waits to be tried again: no answer is due. -/
  retryAt_ms : Option Nat := none

structure State (α : Type) where
  queue : List (α × Nat) := []
  bytes : Nat := 0
  inflight : Option (Export α) := none
  lastSend_ms : Nat := 0
  /-- The number of the next export. -/
  next : Nat := 0
  added : Nat := 0
  exported : Nat := 0
  dropped : Nat := 0

variable {α : Type}

def Export.size : Option (Export α) → Nat
  | some e => e.items.length
  | none => 0

namespace State

/-- The items queued and their bytes, within the limits. -/
def Bounded (l : Limits) (s : State α) : Prop :=
  s.queue.length ≤ l.maxQueue ∧ s.bytes = (s.queue.map (·.2)).sum ∧ s.bytes ≤ l.maxQueueBytes
    ∧ Export.size s.inflight ≤ l.maxBatch

/-- Every item added is queued, in the export, exported or dropped. -/
def Counted (s : State α) : Prop :=
  s.added = s.queue.length + Export.size s.inflight + s.exported + s.dropped

end State

/-- An export of the oldest `maxBatch` items, when none is in flight and some are queued. -/
def send (l : Limits) (now_ms : Nat) (s : State α) : State α × Option (Nat × List α) :=
  if s.inflight.isNone && !s.queue.isEmpty then
    let taken := s.queue.take l.maxBatch
    let items := taken.map (·.1)
    ({ s with queue := s.queue.drop l.maxBatch, bytes := s.bytes - (taken.map (·.2)).sum,
               inflight := some { number := s.next, items, tries := 1, sent_ms := now_ms },
               lastSend_ms := now_ms, next := s.next + 1 }, some (s.next, items))
  else (s, none)

/-- An export when a batch is queued. -/
def full (l : Limits) (now_ms : Nat) (s : State α) : State α × Option (Nat × List α) :=
  if l.maxBatch ≤ s.queue.length then send l now_ms s else (s, none)

/-- What the answer to the export `e` in flight does. -/
def settle (l : Limits) (now_ms : Nat) (s : State α) (e : Export α) :
    Outcome → State α × Option (Nat × List α)
  | .ok => full l now_ms { s with inflight := none, exported := s.exported + e.items.length }
  | .retry =>
    if e.tries ≤ l.maxRetries then
      ({ s with inflight := some { e with retryAt_ms := some (now_ms + l.backoff_ms * e.tries) } },
        none)
    else full l now_ms { s with inflight := none, dropped := s.dropped + e.items.length }
  | .refused => full l now_ms { s with inflight := none, dropped := s.dropped + e.items.length }

def step (l : Limits) (s : State α) : Input α → State α × Option (Nat × List α)
  | .add item bytes now_ms =>
    if s.queue.length < l.maxQueue ∧ s.bytes + bytes ≤ l.maxQueueBytes then
      full l now_ms { s with queue := s.queue ++ [(item, bytes)], bytes := s.bytes + bytes,
                             added := s.added + 1 }
    else ({ s with added := s.added + 1, dropped := s.dropped + 1 }, none)
  | .tick now_ms =>
    match s.inflight with
    | some e =>
      match e.retryAt_ms with
      | some at_ms =>
        if at_ms ≤ now_ms then
          ({ s with inflight := some { e with tries := e.tries + 1, retryAt_ms := none,
                                              sent_ms := now_ms } },
            some (e.number, e.items))
        else (s, none)
      | none => if e.sent_ms + l.timeout_ms ≤ now_ms then settle l now_ms s e .retry else (s, none)
    | none => if s.lastSend_ms + l.interval_ms ≤ now_ms then send l now_ms s else (s, none)
  | .answered number outcome now_ms =>
    match s.inflight with
    | none => (s, none)
    | some e =>
      if e.number = number ∧ e.retryAt_ms = none then settle l now_ms s e outcome else (s, none)

/-! ## Proofs -/

private theorem sum_take_add_drop (q : List (α × Nat)) (n : Nat) :
    ((q.take n).map (·.2)).sum + ((q.drop n).map (·.2)).sum = (q.map (·.2)).sum := by
  rw [← List.sum_append, ← List.map_append, List.take_append_drop]

private theorem send_bounded {l : Limits} {now_ms : Nat} {s : State α} (h : s.Bounded l) :
    (send l now_ms s).1.Bounded l := by
  obtain ⟨hq, hb, hbytes, he⟩ := h
  unfold send
  split
  · have hsum := sum_take_add_drop s.queue l.maxBatch
    dsimp only [State.Bounded, Export.size]
    refine ⟨?_, by omega, by omega, ?_⟩
    · simp only [List.length_drop]; omega
    · simp only [List.length_map, List.length_take]; omega
  · exact ⟨hq, hb, hbytes, he⟩

private theorem full_bounded {l : Limits} {now_ms : Nat} {s : State α} (h : s.Bounded l) :
    (full l now_ms s).1.Bounded l := by
  unfold full; split
  · exact send_bounded h
  · exact h

private theorem send_counted {l : Limits} {now_ms : Nat} {s : State α} (h : s.Counted) :
    (send l now_ms s).1.Counted := by
  unfold send State.Counted at *
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at hc
    simp only [Export.size, List.length_map, List.length_take, List.length_drop]
    rw [hc.1] at h
    simp only [Export.size] at h
    omega
  · exact h

private theorem full_counted {l : Limits} {now_ms : Nat} {s : State α} (h : s.Counted) :
    (full l now_ms s).1.Counted := by
  unfold full; split
  · exact send_counted h
  · exact h

private theorem send_size {l : Limits} {now_ms : Nat} {s : State α} {n : Nat} {items : List α}
    (h : (send l now_ms s).2 = some (n, items)) : items.length ≤ l.maxBatch := by
  unfold send at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp only [List.length_map, List.length_take]; omega
  · cases h

private theorem full_size {l : Limits} {now_ms : Nat} {s : State α} {n : Nat} {items : List α}
    (h : (full l now_ms s).2 = some (n, items)) : items.length ≤ l.maxBatch := by
  unfold full at h; split at h
  · exact send_size h
  · cases h

private theorem settle_bounded {l : Limits} {now_ms : Nat} {s : State α} {e : Export α}
    (o : Outcome) (h : s.Bounded l) (hex : s.inflight = some e) :
    (settle l now_ms s e o).1.Bounded l := by
  obtain ⟨hq, hb, hbytes, he⟩ := h
  have hnone : ∀ (s' : State α), s'.queue = s.queue → s'.bytes = s.bytes →
      s'.inflight = none → s'.Bounded l := fun s' h1 h2 h3 =>
    ⟨h1 ▸ hq, by rw [h1, h2]; exact hb, h2 ▸ hbytes, by simp [h3, Export.size]⟩
  cases o with
  | ok => exact full_bounded (hnone _ rfl rfl rfl)
  | retry =>
    simp only [settle]
    split
    · refine ⟨hq, hb, hbytes, ?_⟩
      rw [hex] at he
      simpa [Export.size] using he
    · exact full_bounded (hnone _ rfl rfl rfl)
  | refused => exact full_bounded (hnone _ rfl rfl rfl)

private theorem settle_counted {l : Limits} {now_ms : Nat} {s : State α} {e : Export α}
    (o : Outcome) (h : s.Counted) (hex : s.inflight = some e) :
    (settle l now_ms s e o).1.Counted := by
  unfold State.Counted at h
  rw [hex] at h
  simp only [Export.size] at h
  cases o with
  | ok => apply full_counted; simp only [State.Counted, Export.size]; omega
  | retry =>
    simp only [settle]
    split
    · simp only [State.Counted, Export.size]; omega
    · apply full_counted; simp only [State.Counted, Export.size]; omega
  | refused => apply full_counted; simp only [State.Counted, Export.size]; omega

private theorem settle_size {l : Limits} {now_ms : Nat} {s : State α} {e : Export α}
    {o : Outcome} {n : Nat} {items : List α} (h : (settle l now_ms s e o).2 = some (n, items)) :
    items.length ≤ l.maxBatch := by
  cases o with
  | ok => exact full_size h
  | retry =>
    simp only [settle] at h
    split at h
    · cases h
    · exact full_size h
  | refused => exact full_size h

/-- The queue stays within its limits. -/
theorem step_bounded {l : Limits} {s : State α} (i : Input α) (h : s.Bounded l) :
    (step l s i).1.Bounded l := by
  obtain ⟨hq, hb, hbytes, he⟩ := h
  cases i with
  | add item bytes now_ms =>
    simp only [step]
    split
    · apply full_bounded
      exact ⟨by simp; omega, by simp [hb], by simp; omega, he⟩
    · exact ⟨hq, hb, hbytes, he⟩
  | tick now_ms =>
    simp only [step]
    split
    · rename_i e hex
      split
      · split
        · refine ⟨hq, hb, hbytes, ?_⟩
          rw [hex] at he
          simpa [Export.size] using he
        · exact ⟨hq, hb, hbytes, he⟩
      · split
        · exact settle_bounded _ ⟨hq, hb, hbytes, he⟩ hex
        · exact ⟨hq, hb, hbytes, he⟩
    · split
      · exact send_bounded ⟨hq, hb, hbytes, he⟩
      · exact ⟨hq, hb, hbytes, he⟩
  | answered number outcome now_ms =>
    simp only [step]
    split
    · exact ⟨hq, hb, hbytes, he⟩
    · rename_i e hex
      split
      · exact settle_bounded _ ⟨hq, hb, hbytes, he⟩ hex
      · exact ⟨hq, hb, hbytes, he⟩

/-- An export is never larger than `maxBatch`. -/
theorem step_send {l : Limits} {s : State α} {i : Input α} {n : Nat} {items : List α}
    (hb : s.Bounded l) (h : (step l s i).2 = some (n, items)) : items.length ≤ l.maxBatch := by
  obtain ⟨-, -, -, he⟩ := hb
  cases i with
  | add item bytes now_ms =>
    simp only [step] at h
    split at h
    · exact full_size h
    · cases h
  | tick now_ms =>
    simp only [step] at h
    split at h
    · rename_i e hex
      split at h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          rw [hex] at he
          simpa [Export.size] using he
        · cases h
      · split at h
        · exact settle_size h
        · cases h
    · split at h
      · exact send_size h
      · cases h
  | answered number outcome now_ms =>
    simp only [step] at h
    split at h
    · cases h
    · split at h
      · exact settle_size h
      · cases h

/-- Every item added is accounted for. -/
theorem step_counted {l : Limits} {s : State α} (i : Input α) (h : s.Counted) :
    (step l s i).1.Counted := by
  have h' := h
  unfold State.Counted at h
  cases i with
  | add item bytes now_ms =>
    simp only [step]
    split
    · apply full_counted
      simp only [State.Counted, List.length_append, List.length_singleton]; omega
    · simp only [State.Counted]; omega
  | tick now_ms =>
    simp only [step]
    split
    · rename_i e hex
      split
      · split
        · simp only [State.Counted, Export.size]
          rw [hex] at h; simpa [Export.size] using h
        · exact h'
      · split
        · exact settle_counted _ h' hex
        · exact h'
    · split
      · exact send_counted h'
      · exact h'
  | answered number outcome now_ms =>
    simp only [step]
    split
    · exact h'
    · rename_i e hex
      split
      · exact settle_counted _ h' hex
      · exact h'

/-- An item that finds room is taken: added, and not dropped. -/
theorem step_add_room {l : Limits} {s : State α} {item : α} {bytes now_ms : Nat}
    (room : s.queue.length < l.maxQueue ∧ s.bytes + bytes ≤ l.maxQueueBytes) :
    (step l s (.add item bytes now_ms)).1.added = s.added + 1 ∧
      (step l s (.add item bytes now_ms)).1.dropped = s.dropped := by
  simp only [step, room, and_self, ↓reduceIte, full, send]
  split <;> (try split) <;> simp

/-- The collector's `ok` to the export in flight counts its items as exported. -/
theorem step_ok {l : Limits} {s : State α} {e : Export α} {now_ms : Nat}
    (hex : s.inflight = some e) (hwait : e.retryAt_ms = none) :
    (step l s (.answered e.number .ok now_ms)).1.exported = s.exported + e.items.length := by
  simp only [step, hex, hwait, and_self, ↓reduceIte, settle, full, send]
  split <;> (try split) <;> simp

/-- An answer to another export, or one while the export waits to be tried again, changes
nothing. -/
theorem step_answered_other {l : Limits} {s : State α} {e : Export α} {n now_ms : Nat}
    {o : Outcome} (hex : s.inflight = some e) (h : e.number ≠ n ∨ e.retryAt_ms ≠ none) :
    step l s (.answered n o now_ms) = (s, none) := by
  have : ¬(e.number = n ∧ e.retryAt_ms = none) := by
    rintro ⟨h1, h2⟩; rcases h with h | h <;> contradiction
  simp only [step, hex, this, ↓reduceIte]

theorem empty_bounded (l : Limits) : ({} : State α).Bounded l := by
  simp [State.Bounded, Export.size]

theorem empty_counted : ({} : State α).Counted := by
  simp [State.Counted, Export.size]

end Lanes.Otlp.Batch
