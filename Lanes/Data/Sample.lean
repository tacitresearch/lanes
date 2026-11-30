/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Enum

/-! The small values of a type that a search tries, made from pools of the values of its parts. -/

@[expose] public section

namespace Lanes

/-- The values the parts of a sample are drawn from, simplest first. One pool for each kind of
value, so that a number in a request is also a key in a table. -/
structure Pools where
  ints : List Int := [0, 1, 2]
  texts : List String := ["a", "b"]
  bytes : List ByteArray := [.empty, ⟨#[0]⟩]
  /-- The longest list. -/
  length_max : Nat := 1

class Sample (α : Type) where
  sample : Pools → List α
  /-- The names of the constructors, a name for every value: which kinds a search tried. -/
  kinds : List String := [""]
  kind : α → String := fun _ => ""

namespace Sample

@[instance_reducible] def ofEquiv {α β : Type} [Sample α] (f : α → β) (kinds : List String := [""])
    (kind : β → String := fun _ => "") : Sample β where
  sample p := (sample (α := α) p).map f
  kinds
  kind

instance : Sample Int := { sample p := p.ints }
instance : Sample Nat := { sample p := (p.ints.filter (0 ≤ ·)).map (·.toNat) }
instance : Sample Int64 := { sample p := p.ints.map Int64.ofInt }
instance : Sample UInt64 := { sample p := (p.ints.filter (0 ≤ ·)).map (·.toNat.toUInt64) }
instance : Sample String := { sample p := p.texts }
instance : Sample ByteArray := { sample p := p.bytes }

instance (priority := low) {α : Type} [Enum α] : Sample α := { sample _ := Enum.all }

instance {α : Type} [Sample α] : Sample (Option α) :=
  { sample p := none :: (sample p).map some }

def lists {α : Type} (as : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => [] :: as.flatMap fun a => (lists as n).map (a :: ·)

instance {α : Type} [Sample α] : Sample (List α) :=
  { sample p := lists (sample p) p.length_max }

instance {α β : Type} [Sample α] [Sample β] : Sample (α × β) :=
  { sample p := (sample p).flatMap fun a => (sample p).map (a, ·) }

instance {α β : Type} [Sample α] [Sample β] : Sample (α ⊕ β) where
  sample p := (sample p).map .inl ++ (sample p).map .inr
  kinds := (kinds α).map ("inl " ++ ·) ++ (kinds β).map ("inr " ++ ·)
  kind
    | .inl a => "inl " ++ kind a
    | .inr b => "inr " ++ kind b

instance {α : Type} {p : α → Prop} [Sample α] [DecidablePred p] : Sample {a // p a} :=
  { sample ps := (sample ps).filterMap fun a => if h : p a then some ⟨a, h⟩ else none }

end Sample

end Lanes
