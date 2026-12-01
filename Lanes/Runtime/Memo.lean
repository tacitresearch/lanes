/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
A function's values at the keys asked last, one a bucket: a core keeps one so that its thread
calls no closure that other cores share, whose count of references every call updates.
-/

@[expose] public section

namespace Lanes

/-- `f`'s values at some keys, at most one a bucket; each entry is `⟨a, f a⟩` by its type. -/
structure Memo {α : Type} {β : α → Type} (f : (a : α) → β a) where
  entries : Array (Option {p : (a : α) × β a // p.2 = f p.1})

namespace Memo

variable {α : Type} [Hashable α] [DecidableEq α] {β : α → Type} {f : (a : α) → β a}

/-- A memo of `buckets` buckets, none of them full. -/
def empty (f : (a : α) → β a) (buckets : Nat) : Memo f :=
  ⟨Array.replicate buckets none⟩

/-- `f a`, from the memo if it holds it, and the memo holding it. -/
@[inline] def get (m : Memo f) (a : α) : {b : β a // b = f a} × Memo f :=
  if h : m.entries.size = 0 then (⟨f a, rfl⟩, m) else
  let k := (hash a).toNat % m.entries.size
  have hk : k < m.entries.size := Nat.mod_lt _ (Nat.pos_of_ne_zero h)
  match m.entries[k] with
  | some ⟨⟨a', b⟩, hb⟩ =>
    if he : a' = a then (⟨he ▸ b, by subst he; exact hb⟩, m)
    else (⟨f a, rfl⟩, ⟨m.entries.set k (some ⟨⟨a, f a⟩, rfl⟩)⟩)
  | none => (⟨f a, rfl⟩, ⟨m.entries.set k (some ⟨⟨a, f a⟩, rfl⟩)⟩)

theorem get_val (m : Memo f) (a : α) : (m.get a).1.val = f a :=
  (m.get a).1.property

end Memo

end Lanes
