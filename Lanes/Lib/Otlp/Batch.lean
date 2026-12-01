/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
What an exporter keeps between exports, as a pure machine: a bounded queue of items, one export
at a time, sent when the queue holds a batch or when `interval_ms` has passed, and tried again
after `backoff_ms` up to `maxRetries` times. An item that finds the queue full, by count or by
bytes, is dropped and counted, never waited for, and so is a batch whose tries run out or that
the collector refuses. The queue never holds more than its limits (`Batch.State.Bounded`), a
batch is never larger than `maxBatch` (`Batch.step_send`), and every item added is queued, in the
export, exported or dropped (`Batch.State.Counted`).
-/

@[expose] public section

namespace Lanes.Batch

structure Limits where
  /-- Items in one export. -/
  maxBatch : Nat := 512
  /-- Items waiting for an export. -/
  maxQueue : Nat := 2048
  /-- Their bytes, as the caller measures them. -/
  maxQueueBytes : Nat := 4 * 1024 * 1024
  /-- The longest an item waits for an export of fewer than `maxBatch`. -/
  interval_ms : Nat := 5000
  /-- Tries of an export after its first. -/
  maxRetries : Nat := 3
  backoff_ms : Nat := 1000

/-- What the collector made of an export. -/
inductive Outcome where
  | ok
  /-- It may take it later: `429`, `502`, `503`, `504`, or no answer. -/
  | retry
  /-- It never will. -/
  | refused
  deriving DecidableEq, Repr

inductive Input (α : Type) where
  | add (item : α) (bytes : Nat)
  | tick (now_ms : Nat)
  | answered (outcome : Outcome)

/-- The export in flight: what it holds, how many tries it has had, and, when it waits to be
tried again, from when. -/
structure Export (α : Type) where
  items : List α
  tries : Nat
  retryAt_ms : Option Nat := none

structure State (α : Type) where
  queue : List (α × Nat) := []
  bytes : Nat := 0
  inflight : Option (Export α) := none
  lastSend_ms : Nat := 0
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

/-- Send the oldest `maxBatch` items, when no export is in flight and some are queued. -/
def send (l : Limits) (now_ms : Nat) (s : State α) : State α × Option (List α) :=
  if s.inflight.isNone && !s.queue.isEmpty then
    let taken := s.queue.take l.maxBatch
    let items := taken.map (·.1)
    ({ s with queue := s.queue.drop l.maxBatch, bytes := s.bytes - (taken.map (·.2)).sum,
               inflight := some { items, tries := 1 }, lastSend_ms := now_ms }, some items)
  else (s, none)

def step (l : Limits) (s : State α) : Input α → State α × Option (List α)
  | .add item bytes =>
    if s.queue.length < l.maxQueue ∧ s.bytes + bytes ≤ l.maxQueueBytes then
      let s := { s with queue := s.queue ++ [(item, bytes)], bytes := s.bytes + bytes,
                        added := s.added + 1 }
      if l.maxBatch ≤ s.queue.length then send l s.lastSend_ms s else (s, none)
    else ({ s with added := s.added + 1, dropped := s.dropped + 1 }, none)
  | .tick now_ms =>
    match s.inflight with
    | some e =>
      match e.retryAt_ms with
      | some at_ms =>
        if at_ms ≤ now_ms then
          ({ s with inflight := some { e with tries := e.tries + 1, retryAt_ms := none } },
            some e.items)
        else (s, none)
      | none => (s, none)
    | none => if s.lastSend_ms + l.interval_ms ≤ now_ms then send l now_ms s else (s, none)
  | .answered outcome =>
    match s.inflight with
    | none => (s, none)
    | some e =>
      match outcome with
      | .ok =>
        let s := { s with inflight := none, exported := s.exported + e.items.length }
        if l.maxBatch ≤ s.queue.length then send l s.lastSend_ms s else (s, none)
      | .retry =>
        if e.tries ≤ l.maxRetries then
          ({ s with inflight := some { e with retryAt_ms := some (s.lastSend_ms + l.backoff_ms * e.tries) } },
            none)
        else ({ s with inflight := none, dropped := s.dropped + e.items.length }, none)
      | .refused => ({ s with inflight := none, dropped := s.dropped + e.items.length }, none)

/-! ## Proofs -/

private theorem sum_take_add_drop (q : List (α × Nat)) (n : Nat) :
    ((q.take n).map (·.2)).sum + ((q.drop n).map (·.2)).sum = (q.map (·.2)).sum := by
  rw [← List.sum_append, ← List.map_append, List.take_append_drop]

theorem send_bounded {l : Limits} {now_ms : Nat} {s : State α} (h : s.Bounded l) :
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

theorem send_counted {l : Limits} {now_ms : Nat} {s : State α} (h : s.Counted) :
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

/-- An export is never larger than `maxBatch`. -/
theorem step_send {l : Limits} {s : State α} {i : Input α} {items : List α}
    (hb : s.Bounded l) (h : (step l s i).2 = some items) : items.length ≤ l.maxBatch := by
  have hsend : ∀ (s' : State α) now, (send l now s').2 = some items → items.length ≤ l.maxBatch := by
    intro s' now h'
    unfold send at h'
    split at h'
    · simp only [Option.some.injEq] at h'
      subst h'
      simp only [List.length_map, List.length_take]
      omega
    · cases h'
  obtain ⟨-, -, -, he⟩ := hb
  cases i with
  | add item bytes =>
    simp only [step] at h
    split at h
    · split at h
      · exact hsend _ _ h
      · cases h
    · cases h
  | tick now_ms =>
    simp only [step] at h
    split at h
    · rename_i e he'
      split at h
      · split at h
        · simp only [Option.some.injEq] at h
          subst h
          rw [he'] at he
          simpa [Export.size] using he
        · cases h
      · cases h
    · split at h
      · exact hsend _ _ h
      · cases h
  | answered outcome =>
    simp only [step] at h
    split at h
    · cases h
    · split at h
      · split at h
        · exact hsend _ _ h
        · cases h
      · split at h <;> cases h
      · cases h

/-- The queue stays within its limits. -/
theorem step_bounded {l : Limits} {s : State α} (i : Input α) (h : s.Bounded l) :
    (step l s i).1.Bounded l := by
  obtain ⟨hq, hb, hbytes, he⟩ := h
  cases i with
  | add item bytes =>
    simp only [step]
    split
    · rename_i hroom
      have hb' : State.Bounded l
          { s with queue := s.queue ++ [(item, bytes)], bytes := s.bytes + bytes,
                   added := s.added + 1 } :=
        ⟨by simp; omega, by simp [hb], by simp; omega, he⟩
      split
      · exact send_bounded hb'
      · exact hb'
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
      · exact ⟨hq, hb, hbytes, he⟩
    · split
      · exact send_bounded ⟨hq, hb, hbytes, he⟩
      · exact ⟨hq, hb, hbytes, he⟩
  | answered outcome =>
    simp only [step]
    split
    · exact ⟨hq, hb, hbytes, he⟩
    · rename_i e hex
      have hnone : ∀ (s' : State α), s'.queue = s.queue → s'.bytes = s.bytes →
          s'.inflight = none → s'.Bounded l := fun s' h1 h2 h3 =>
        ⟨h1 ▸ hq, by rw [h1, h2]; exact hb, h2 ▸ hbytes, by simp [h3, Export.size]⟩
      split
      · split
        · exact send_bounded (hnone _ rfl rfl rfl)
        · exact hnone _ rfl rfl rfl
      · split
        · refine ⟨hq, hb, hbytes, ?_⟩
          rw [hex] at he
          simpa [Export.size] using he
        · exact hnone _ rfl rfl rfl
      · exact hnone _ rfl rfl rfl

/-- Every item added is accounted for. -/
theorem step_counted {l : Limits} {s : State α} (i : Input α) (h : s.Counted) :
    (step l s i).1.Counted := by
  unfold State.Counted at h
  cases i with
  | add item bytes =>
    simp only [step]
    split
    · split
      · apply send_counted
        simp only [State.Counted, List.length_append, List.length_singleton]; omega
      · simp only [State.Counted, List.length_append, List.length_singleton]; omega
    · simp only [State.Counted]; omega
  | tick now_ms =>
    simp only [step]
    split
    · rename_i e hex
      split
      · split
        · simp only [State.Counted, Export.size]
          rw [hex] at h; simpa [Export.size] using h
        · exact h
      · exact h
    · split
      · exact send_counted h
      · exact h
  | answered outcome =>
    simp only [step]
    split
    · exact h
    · rename_i e hex
      rw [hex] at h
      simp only [Export.size] at h
      split
      · split
        · apply send_counted
          simp only [State.Counted, Export.size]; omega
        · simp only [State.Counted, Export.size]; omega
      · split
        · simp only [State.Counted, Export.size]; omega
        · simp only [State.Counted, Export.size]; omega
      · simp only [State.Counted, Export.size]; omega

theorem empty_bounded (l : Limits) : ({} : State α).Bounded l := by
  simp [State.Bounded, Export.size]

theorem empty_counted : ({} : State α).Counted := by
  simp [State.Counted, Export.size]

end Lanes.Batch
