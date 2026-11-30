/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
A bounded mailbox that any thread posts to and one thread drains: what crosses from one core to
another (issue #415), and whether a post owes the drainer a wake.
-/

@[expose] public section

namespace Lanes.Mailbox

/-- The bounds of a mailbox (rule 2.6). -/
structure Bounds where
  /-- Posts that may be refused, at most: one more is refused. -/
  inputs_max : Nat := 1024
  /-- Posts that may not be refused, at most: one more overflows, and the process restarts. -/
  mail_max : Nat := 65536

/-- Whether a post may be refused (an input from outside, a call) or not (a message between
actors). -/
inductive Kind where
  | input
  | mail
  deriving DecidableEq, Repr

structure Box (α : Type) where
  /-- Newest first. -/
  posts : List α := []
  inputs : Nat := 0
  mail : Nat := 0
  deriving DecidableEq, Hashable, Repr

inductive Posted where
  /-- In the box. `wake`: the box was empty, so the drainer may be asleep and the poster wakes
  it. -/
  | taken (wake : Bool)
  | refused
  | overflow
  deriving DecidableEq, Repr

variable {α : Type}

namespace Box

/-- The posts, oldest first. -/
def toList (box : Box α) : List α :=
  box.posts.reverse

/-- The counts are those of the posts' kinds. -/
def Counted (kind : α → Kind) (box : Box α) : Prop :=
  box.inputs = box.posts.countP (kind · = .input) ∧ box.mail = box.posts.countP (kind · = .mail)

/-- Neither count is past its bound. -/
def Bounded (b : Bounds) (box : Box α) : Prop :=
  box.inputs ≤ b.inputs_max ∧ box.mail ≤ b.mail_max

end Box

def post (b : Bounds) (kind : Kind) (x : α) (box : Box α) : Posted × Box α :=
  match kind with
  | .input =>
    if box.inputs < b.inputs_max then
      (.taken box.posts.isEmpty, { box with posts := x :: box.posts, inputs := box.inputs + 1 })
    else (.refused, box)
  | .mail =>
    if box.mail < b.mail_max then
      (.taken box.posts.isEmpty, { box with posts := x :: box.posts, mail := box.mail + 1 })
    else (.overflow, box)

/-- Every post, oldest first, and the box empty. -/
def drain (box : Box α) : List α × Box α :=
  (box.toList, {})

theorem post_taken {b : Bounds} {kind : Kind} {x : α} {box : Box α} {w : Bool} {box' : Box α}
    (h : post b kind x box = (.taken w, box')) :
    box'.toList = box.toList ++ [x] ∧ (w = true ↔ box.toList = []) := by
  cases kind <;> simp only [post] at h <;> split at h <;> cases h <;> simp [Box.toList]

theorem post_not_taken {b : Bounds} {kind : Kind} {x : α} {box : Box α} {r : Posted}
    {box' : Box α} (h : post b kind x box = (r, box')) (hr : ∀ w, r ≠ .taken w) : box' = box := by
  cases kind <;> simp only [post] at h <;> split at h <;> cases h <;> first | rfl | exact absurd rfl (hr _)

theorem post_refused {b : Bounds} {kind : Kind} {x : α} {box : Box α} :
    (post b kind x box).1 = .refused ↔ kind = .input ∧ b.inputs_max ≤ box.inputs := by
  cases kind <;> simp only [post] <;> split <;> simp_all

theorem post_overflow {b : Bounds} {kind : Kind} {x : α} {box : Box α} :
    (post b kind x box).1 = .overflow ↔ kind = .mail ∧ b.mail_max ≤ box.mail := by
  cases kind <;> simp only [post] <;> split <;> simp_all

theorem post_counted {kind : α → Kind} {b : Bounds} {x : α} {box : Box α}
    (h : box.Counted kind) : (post b (kind x) x box).2.Counted kind := by
  obtain ⟨hi, hm⟩ := h
  unfold post
  cases hk : kind x <;> simp only <;> split <;>
    simp_all [Box.Counted]

theorem post_bounded {b : Bounds} {kind : Kind} {x : α} {box : Box α} (h : box.Bounded b) :
    (post b kind x box).2.Bounded b := by
  obtain ⟨hi, hm⟩ := h
  cases kind <;> simp only [post] <;> split <;> simp_all [Box.Bounded] <;> omega

theorem drain_eq (box : Box α) : drain box = (box.toList, {}) := rfl

theorem drain_counted (kind : α → Kind) (box : Box α) : (drain box).2.Counted kind := by
  simp [drain, Box.Counted]

theorem drain_bounded (b : Bounds) (box : Box α) : (drain box).2.Bounded b := by
  simp [drain, Box.Bounded]

end Lanes.Mailbox
