/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Encoding.Json.Classes
public import Lanes.Lib.Encoding.Fields

/-!
# What `lanes_data` derives JSON with

`lanes_data … deriving ToJson, FromJson` (`Lanes/Data/Declare.lean`) builds a `Json.Codec` from
the pieces here and those of `Lanes/Lib/Encoding/Fields.lean`, and makes the instances from it,
`LawfulJson` and `NonNullJson` among them. Each piece carries its law, so the law of the whole
holds by construction: no proof is written per type but the distinctness of its keys and tags,
which `decide` checks.

The encoding:

- A structure is an object with a field per Lean field, named as the field is. A field whose
  value is encoded as `null` is left out, and a field that is missing reads as `null`: so a
  field of type `Option α` is left out when it is `none`.
- A constructor is an object with one field, the constructor's name, holding an object of its
  arguments, written as a structure's fields. A constructor whose arguments are all left out, one
  with none among them, is written as its name, a string.

These are the encodings of `Lean`'s own `deriving ToJson, FromJson`, but that Lean leaves out
only a field whose name ends in `?`, and writes `null` for the others, and so writes a
constructor with arguments as an object always. What Lean writes reads back here.
-/

@[expose] public section

namespace Lanes.Json

private theorem filter_key_eq_singleton {α γ : Type} [BEq γ] [LawfulBEq γ] {f : α → γ} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {p : α}, p ∈ l → l.filter (fun q => f q == f p) = [p]
  | [], _, _, hp => by simp at hp
  | a :: l, h, p, hp => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.mpr]
      intro q hq hfq
      exact h.1 (List.mem_map.mpr ⟨q, hq, by simpa using hfq⟩)
    · have hne : (f a == f p) = false := by
        rw [beq_eq_false_iff_ne]
        intro e
        exact h.1 (e ▸ List.mem_map_of_mem hp)
      rw [List.filter_cons_of_neg (by simp [hne]), filter_key_eq_singleton h.2 hp]

/-- An encoding with its laws, from which the instances are made. -/
structure Codec (α : Type) where
  toJson : α → Json
  fromJson? : Json → Except String α
  fromJson?_toJson : ∀ a, fromJson? (toJson a) = .ok a
  toJson_ne_null : ∀ a, toJson a ≠ .null

/-- An object's fields, as JSON. -/
abbrev Fields (α : Type) := Lanes.Fields Json α

namespace Fields

variable {α : Type}

def field (key : String) {β : Type} [ToJson β] [FromJson β] [LawfulJson β] : Fields β where
  keys := [key]
  write b := [(key, toJson b)]
  keys_write _ := rfl
  read look := (fromJson? (look key)).mapError (s!"{key.quote}: " ++ ·)
  read_write b look h := by rw [h _ (List.mem_singleton_self _), fromJson?_toJson]; rfl

/-- The object: the fields that are not `null`. -/
def object (c : Fields α) (a : α) : Json :=
  mkObj ((c.write a).filter (·.2 != .null))

def readObject (c : Fields α) : Json → Except String α
  | j@(.obj _) => c.read j.getObjValD
  | j => .error s!"expected an object, got '{j}'"

theorem getObjValD_object (c : Fields α) (h : c.keys.Nodup) (a : α) :
    ∀ p ∈ c.write a, (c.object a).getObjValD p.1 = p.2 := by
  intro p hp
  have hone : (c.write a).filter (fun q => q.1 == p.1) = [p] :=
    filter_key_eq_singleton (c.keys_write a ▸ h) hp
  have hkept : ((c.write a).filter (·.2 != .null)).filter (·.1 == p.1)
      = [p].filter (·.2 != .null) := by
    rw [List.filter_filter, ← hone, List.filter_filter]
    congr 1
    funext q
    exact Bool.and_comm _ _
  unfold getObjValD object
  by_cases hn : p.2 = .null
  · have : [p].filter (·.2 != .null) = [] := by simp [hn]
    split
    · rename_i v hv
      rw [getObjVal?_mkObj, hkept, this] at hv
      cases hv
    · exact hn.symm
  · have : [p].filter (·.2 != .null) = [p] := by simp [hn]
    rw [(getObjVal?_mkObj (v := p.2)).mpr (by rw [hkept, this]; rfl)]

theorem readObject_object (c : Fields α) (h : c.keys.Nodup) (a : α) :
    c.readObject (c.object a) = .ok a :=
  c.read_write a _ (c.getObjValD_object h a)

theorem object_ne_null (c : Fields α) (a : α) : c.object a ≠ .null := nofun

end Fields

/-- A structure, written as an object of its fields. -/
def Codec.object {α : Type} (c : Fields α) (h : c.keys.Nodup) : Codec α where
  toJson := c.object
  fromJson? := c.readObject
  fromJson?_toJson := c.readObject_object h
  toJson_ne_null := c.object_ne_null

/-- The constructors of an inductive type, as JSON. -/
abbrev Alts (α : Type) := Lanes.Alts Json α

namespace Alts

variable {α : Type}

def ctor (tag : String) (c : Fields α) (h : c.keys.Nodup) : Alts α where
  tags := [tag]
  write a := (tag, c.object a)
  tag_mem _ := List.mem_singleton_self _
  read _ := c.readObject
  read_write := c.readObject_object h

end Alts

/-- A constructor's name and the object of its arguments: a name alone stands for no argument. -/
private def untag : Json → Option (String × Json)
  | .str t => some (t, .obj #[])
  | .obj #[(t, args)] => some (t, args)
  | _ => none

def tag (t : String) (args : Json) : Json :=
  if args = .obj #[] then .str t else .obj #[(t, args)]

private theorem untag_tag (t : String) (args : Json) : untag (tag t args) = some (t, args) := by
  unfold tag
  split
  · rename_i h; rw [h]; rfl
  · rfl

/-- An inductive type, written as its constructors. -/
@[no_expose] def Codec.ofAlts {α : Type} (c : Alts α) : Codec α where
  toJson a := tag (c.write a).1 (c.write a).2
  fromJson? j :=
    match untag j with
    | some (t, args) =>
      if c.tags.contains t then c.read t args else .error s!"no constructor is named {t.quote}"
    | none => .error s!"expected a constructor's name, or an object of one field, got '{j}'"
  fromJson?_toJson a := by
    simp only [untag_tag, List.elem_eq_mem, c.tag_mem a, decide_true, ↓reduceIte, c.read_write]
  toJson_ne_null a := by unfold tag; split <;> nofun

/-- An object without its fields whose value is `null`, which read as missing. -/
def dropNulls : Json → Json
  | .obj fields => .obj (fields.filter (·.2 != .null))
  | j => j

theorem dropNulls_dropNulls (j : Json) : dropNulls (dropNulls j) = dropNulls j := by
  cases j <;> simp [dropNulls, Array.filter_filter]

theorem mem_dedupFields {p : String × Json} : ∀ {l : List (String × Json)}, p ∈ dedupFields l → p ∈ l
  | [], h => h
  | [_], h => h
  | a :: b :: rest, h => by
    rw [dedupFields_cons_cons] at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_dedupFields h)
    · rcases List.mem_cons.mp h with h | h
      · exact h ▸ List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_dedupFields h)

theorem dropNulls_mkObj {l : List (String × Json)} (h : ∀ p ∈ l, p.2 ≠ .null) :
    dropNulls (mkObj l) = mkObj l := by
  unfold mkObj
  simp only [dropNulls, List.filter_toArray]
  rw [List.filter_eq_self.mpr]
  intro p hp
  have := h p (List.mem_mergeSort.mp (mem_dedupFields hp))
  simpa using this

theorem Fields.dropNulls_object {α : Type} (c : Fields α) (a : α) :
    dropNulls (c.object a) = c.object a :=
  dropNulls_mkObj fun p hp => by simpa using (List.mem_filter.mp hp).2

/-- An object's fields after a field `key` that holds `tag`, which reading passes over. -/
private def Fields.tagged {α : Type} (key tag : String) (c : Fields α) : Fields α where
  keys := key :: c.keys
  write a := (key, .str tag) :: c.write a
  keys_write a := by simp [c.keys_write]
  read := c.read
  read_write a look h := c.read_write a look fun p hp => h p (List.mem_cons_of_mem _ hp)

/-- The constructors of an inductive type written as objects that name their constructor in the
field `key`, as `{"type": "text", "text": "…"}`. -/
structure Typed (α : Type) where
  key : String
  alts : Alts α
  key_tag : ∀ a, (alts.write a).2.getObjValD key = .str (alts.write a).1
  ne_null : ∀ a, (alts.write a).2 ≠ .null
  no_nulls : ∀ a, dropNulls (alts.write a).2 = (alts.write a).2

namespace Typed

variable {α β : Type}

@[no_expose] def ctor (key tag : String) (c : Fields α) (h : (key :: c.keys).Nodup) : Typed α where
  key := key
  alts := Alts.ctor tag (c.tagged key tag) h
  key_tag a := (c.tagged key tag).getObjValD_object h a (key, .str tag) (List.mem_cons_self ..)
  ne_null a := (c.tagged key tag).object_ne_null a
  no_nulls a := (c.tagged key tag).dropNulls_object a

def sum (a : Typed α) (b : Typed β) (hk : b.key = a.key)
    (h : (a.alts.tags.all fun t => !b.alts.tags.contains t) = true) : Typed (α ⊕ β) where
  key := a.key
  alts := a.alts.sum b.alts h
  key_tag
    | .inl x => a.key_tag x
    | .inr y => hk ▸ b.key_tag y
  ne_null
    | .inl x => a.ne_null x
    | .inr y => b.ne_null y
  no_nulls
    | .inl x => a.no_nulls x
    | .inr y => b.no_nulls y

def map (c : Typed β) (to : α → β) (back : β → α) (h : ∀ a, back (to a) = a) : Typed α where
  key := c.key
  alts := c.alts.map to back h
  key_tag a := c.key_tag (to a)
  ne_null a := c.ne_null (to a)
  no_nulls a := c.no_nulls (to a)

private def read (c : Typed α) (j : Json) : Except String α :=
  match j.getObjValD c.key with
  | .str t => if c.alts.tags.contains t then c.alts.read t j else .error s!"no type is named {t.quote}"
  | _ => .error s!"expected an object with a string {c.key.quote}, got '{j}'"

private theorem read_write (c : Typed α) (a : α) : c.read (c.alts.write a).2 = .ok a := by
  unfold read
  rw [c.key_tag a]
  simp only [List.elem_eq_mem, c.alts.tag_mem a, decide_true, ↓reduceIte, c.alts.read_write]

/-- Whether `j` is what `c` writes of the constructor it reads `j` as. -/
@[no_expose] def exact (c : Typed α) (j : Json) : Bool :=
  match c.read j with
  | .ok a => (c.alts.write a).2 == j
  | .error _ => false

/-- Whether `j` is an object with a string in `key`, no `null` field, and not a constructor as
`c` writes it: of another type, with a field more, or with one it cannot read. -/
def other (c : Typed α) (j : Json) : Bool :=
  (match j.getObjValD c.key with
    | .str _ => true
    | _ => false)
  && dropNulls j == j && !c.exact j

private theorem read_key {c : Typed α} {j : Json} {a : α} (h : c.read j = .ok a) :
    ∃ t, j.getObjValD c.key = .str t := by
  unfold read at h
  split at h
  · exact ⟨_, by assumption⟩
  · cases h

end Typed

@[no_expose] def Codec.typed {α : Type} (c : Typed α) : Codec α where
  toJson a := (c.alts.write a).2
  fromJson? := c.read
  fromJson?_toJson := c.read_write
  toJson_ne_null := c.ne_null

/-- An inductive type written as `Codec.typed` writes it, or any other object that names a type
in the field, kept as it is: a newer constructor, or a known one with a field more. A `null`
field is read as missing. -/
@[no_expose] def Codec.typedOr {α : Type} (c : Typed α) : Codec (α ⊕ {j : Json // c.other j}) where
  toJson
    | .inl a => (c.alts.write a).2
    | .inr j => j.val
  fromJson? j :=
    let j := dropNulls j
    if h : c.other j then .ok (.inr ⟨j, h⟩) else .inl <$> c.read j
  fromJson?_toJson
    | .inl a => by
      have : c.other (c.alts.write a).2 = false := by
        simp [Typed.other, Typed.exact, c.read_write, c.no_nulls a]
      simp only [c.no_nulls a, this]
      simp [c.read_write]; rfl
    | .inr ⟨j, h⟩ => by
      have hn : dropNulls j = j := by
        simp only [Typed.other, Bool.and_eq_true, beq_iff_eq] at h
        exact h.1.2
      simp [hn, h]
  toJson_ne_null
    | .inl a => c.ne_null a
    | .inr ⟨j, h⟩ => by
      intro hj
      subst hj
      simp [Typed.other, getObjValD, getObjVal?] at h

/-- What `Codec.typedOr` reads is written back as it came, its `null` fields left out. -/
theorem Codec.typedOr_written {α : Type} (c : Typed α) {j : Json} {x : α ⊕ {j : Json // c.other j}}
    (h : (Codec.typedOr c).fromJson? j = .ok x) : (Codec.typedOr c).toJson x = dropNulls j := by
  simp only [Codec.typedOr] at h
  split at h
  · cases h; rfl
  · rename_i hother
    cases hr : c.read (dropNulls j) with
    | error e => rw [hr] at h; cases h
    | ok a =>
      rw [hr] at h
      cases h
      obtain ⟨t, ht⟩ := Typed.read_key hr
      have : c.exact (dropNulls j) = true := by
        simp only [Typed.other, ht, dropNulls_dropNulls, beq_self_eq_true, Bool.true_and,
          Bool.not_eq_true', Bool.not_eq_false] at hother
        simpa using hother
      simp only [Typed.exact, hr, beq_iff_eq] at this
      exact this

def Codec.map {α β : Type} (c : Codec β) (to : α → β) (back : β → α) (h : ∀ a, back (to a) = a) :
    Codec α where
  toJson a := c.toJson (to a)
  fromJson? j := back <$> c.fromJson? j
  fromJson?_toJson a := by rw [c.fromJson?_toJson]; simp [Functor.map, Except.map, h]
  toJson_ne_null a := c.toJson_ne_null (to a)

/-! ### Values their text gives back -/

private theorem nodup_dedupFields : ∀ {l : List (String × Json)},
    l.Pairwise (fun a b => a.1 ≤ b.1) → ((dedupFields l).map Prod.fst).Nodup
  | [], _ => by simp [dedupFields]
  | [_], _ => by simp [dedupFields]
  | a :: b :: bs, hpw => by
    rw [dedupFields_cons_cons]
    have hpw_rest := (List.pairwise_cons.mp hpw).2
    split
    · exact nodup_dedupFields hpw_rest
    · rename_i hne
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, nodup_dedupFields hpw_rest⟩
      intro hmem
      obtain ⟨q, hq, hqa⟩ := List.mem_map.mp hmem
      have hq_in : q ∈ b :: bs := mem_dedupFields hq
      have hab : a.1 ≤ b.1 := (List.pairwise_cons.mp hpw).1 b (by simp)
      rcases List.mem_cons.mp hq_in with rfl | hq_bs
      · exact hne hqa.symm
      · have hbq : b.1 ≤ q.1 := (List.pairwise_cons.mp hpw_rest).1 q hq_bs
        exact hne (Std.le_antisymm hab (hqa ▸ hbq))

private theorem pairwise_dedupFields : ∀ {l : List (String × Json)},
    l.Pairwise (fun a b => a.1 ≤ b.1) → (dedupFields l).Pairwise (fun a b => a.1 ≤ b.1)
  | [], _ => by simp [dedupFields]
  | [_], _ => by simp [dedupFields]
  | a :: b :: bs, hpw => by
    rw [dedupFields_cons_cons]
    have hpw_rest := (List.pairwise_cons.mp hpw).2
    split
    · exact pairwise_dedupFields hpw_rest
    · exact List.pairwise_cons.mpr ⟨fun y hy =>
        (List.pairwise_cons.mp hpw).1 y (mem_dedupFields hy), pairwise_dedupFields hpw_rest⟩

private theorem pairwise_sortFields (fields : List (String × Json)) :
    (sortFields fields).Pairwise (fun a b => a.1 ≤ b.1) := by
  have := List.pairwise_mergeSort (le := fun a b : String × Json => decide (a.1 ≤ b.1))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact Std.le_trans h1 h2)
    (fun a b => by rcases Std.le_total (a := a.1) (b := b.1) with h | h <;> simp [h]) fields
  exact this.imp (by simp)

private theorem dedupFields_of_nodup : ∀ {l : List (String × Json)},
    (l.map Prod.fst).Nodup → dedupFields l = l
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: bs, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hne : a.1 ≠ b.1 := fun heq => hnd.1 (by simp [heq])
    rw [dedupFields_cons_cons, ite_eq_right hne, dedupFields_of_nodup hnd.2]

theorem mkObj_dedupFields_sortFields (fields : List (String × Json)) :
    mkObj (dedupFields (sortFields fields)) = mkObj fields := by
  have hpw := pairwise_dedupFields (pairwise_sortFields fields)
  have hsort : sortFields (dedupFields (sortFields fields)) = dedupFields (sortFields fields) :=
    List.mergeSort_of_pairwise (hpw.imp fun h => by simpa using h)
  simp only [mkObj, hsort, dedupFields_of_nodup (nodup_dedupFields (pairwise_sortFields fields))]

/-- An object of plain values, built by `mkObj`, is plain. -/
theorem plain_mkObj {fields : List (String × Json)} (h : ∀ f ∈ fields, f.2.Plain) :
    (mkObj fields).Plain := by
  have hmem : ∀ f ∈ dedupFields (sortFields fields), f ∈ fields := fun f hf =>
    List.mem_mergeSort.mp (mem_dedupFields hf)
  refine ⟨?_, by simpa [mkObj, NoExponent] using fun k v hf => (h _ (hmem (k, v) hf)).2⟩
  have hmap : ((dedupFields (sortFields fields)).map fun p => (p.1, p.2.normalize))
      = dedupFields (sortFields fields) := by
    conv => rhs; rw [← List.map_id (dedupFields (sortFields fields))]
    exact List.map_congr_left fun p hp => Prod.ext rfl (h p (hmem p hp)).1
  have : (mkObj fields).normalize
      = mkObj ((dedupFields (sortFields fields)).map fun p => (p.1, p.2.normalize)) := by
    simp [mkObj, normalize]
  rw [this, hmap, mkObj_dedupFields_sortFields]

theorem plain_tag (t : String) {args : Json} (h : args.Plain) : (tag t args).Plain := by
  unfold tag
  split
  · simp [Plain, normalize, NoExponent]
  · have := plain_mkObj (fields := [(t, args)]) (by simpa using h)
    simpa [mkObj, sortFields] using this

/-- Every value the fields write is plain. -/
class Fields.Plain {α : Type} (c : Fields α) : Prop where
  plain : ∀ a, ∀ p ∈ c.write a, p.2.Plain

instance : Fields.Plain (Lanes.Fields.unit (V := Json)) := ⟨fun _ _ h => nomatch h⟩

instance {α β : Type} (a : Fields α) (b : Fields β) [Fields.Plain a] [Fields.Plain b] :
    Fields.Plain (Lanes.Fields.pair a b) :=
  ⟨fun x p hp => (List.mem_append.mp hp).elim (Fields.Plain.plain x.1 p) (Fields.Plain.plain x.2 p)⟩

instance {α β : Type} (c : Fields β) [Fields.Plain c] (to : α → β) (back : β → α)
    (h : ∀ a, back (to a) = a) : Fields.Plain (Lanes.Fields.map c to back h) :=
  ⟨fun a => Fields.Plain.plain (c := c) (to a)⟩

instance (key : String) {β : Type} [ToJson β] [FromJson β] [LawfulJson β] [PlainJson β] :
    Fields.Plain (Fields.field key (β := β)) :=
  ⟨fun b p hp => by rw [List.mem_singleton.mp hp]; exact toJson_plain b⟩

theorem Fields.plain_object {α : Type} (c : Fields α) [Fields.Plain c] (a : α) :
    (c.object a).Plain :=
  plain_mkObj fun p hp => Fields.Plain.plain a p (List.mem_filter.mp hp).1

/-- Every constructor's arguments are written as a plain value. -/
class Alts.Plain {α : Type} (c : Alts α) : Prop where
  plain : ∀ a, (c.write a).2.Plain

instance {α : Type} (tag : String) (c : Fields α) [Fields.Plain c] (h : c.keys.Nodup) :
    Alts.Plain (Alts.ctor tag c h) :=
  ⟨c.plain_object⟩

instance {α β : Type} (a : Alts α) (b : Alts β) [Alts.Plain a] [Alts.Plain b]
    (h : (a.tags.all fun t => !b.tags.contains t) = true) : Alts.Plain (Lanes.Alts.sum a b h) :=
  ⟨fun | .inl x => Alts.Plain.plain x | .inr y => Alts.Plain.plain y⟩

instance {α β : Type} (c : Alts β) [Alts.Plain c] (to : α → β) (back : β → α)
    (h : ∀ a, back (to a) = a) : Alts.Plain (Lanes.Alts.map c to back h) :=
  ⟨fun a => Alts.Plain.plain (c := c) (to a)⟩

/-- Every value the codec writes is plain: what `lanes_data` makes `PlainJson` from. -/
class Codec.Plain {α : Type} (c : Codec α) : Prop where
  plain : ∀ a, (c.toJson a).Plain

instance {α : Type} (c : Fields α) [Fields.Plain c] (h : c.keys.Nodup) :
    Codec.Plain (Codec.object c h) :=
  ⟨c.plain_object⟩

instance {α : Type} (c : Alts α) [Alts.Plain c] : Codec.Plain (Codec.ofAlts c) :=
  ⟨fun a => plain_tag _ (Alts.Plain.plain a)⟩

end Lanes.Json
