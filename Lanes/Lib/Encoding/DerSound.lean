/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Encoding.Der
import Lanes.Proof.List.Basic
import all Lanes.Lib.Encoding.Der
import all Lanes.Lib.Time.Civil

/-!
The DER reader takes exactly what the writer writes: `Der.read?_eq_some_iff` for the tree, and
for each typed value a pair, that its node reads back (`Der.oid?_oid`) and that a node that
reads is the one its writer gives (`Der.oid_of_oid?`).
-/

public section

namespace Lanes.Der

/-! ## Tags and lengths -/

theorem Tag.toNat_byte (tag : Tag) (constructed : Bool) :
    (tag.byte constructed).toNat = tag.cls.bits * 64 + (if constructed then 32 else 0) + tag.number.val := by
  obtain ⟨cls, number, hn⟩ := tag
  simp only [Tag.byte, Nat.toUInt8_eq, UInt8.toNat_ofNat']
  cases cls <;> cases constructed <;> simp [Class.bits] <;> omega

theorem Class.ofBits_bits (cls : Class) : Class.ofBits cls.bits = cls := by cases cls <;> rfl

theorem Class.bits_ofBits {n : Nat} (h : n < 4) : (Class.ofBits n).bits = n := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl

theorem Tag.ofByte?_byte (tag : Tag) (constructed : Bool) :
    Tag.ofByte? (tag.byte constructed) = some (tag, constructed) := by
  have hb := Tag.toNat_byte tag constructed
  have hc := Class.ofBits_bits tag.cls
  obtain ⟨cls, number, hn⟩ := tag
  have hq : cls.bits < 4 := by cases cls <;> simp [Class.bits]
  simp only at hb hc
  have h1 : (Tag.byte ⟨cls, ⟨number, hn⟩⟩ constructed).toNat / 64 = cls.bits := by
    rw [hb]; split <;> omega
  have h2 : (Tag.byte ⟨cls, ⟨number, hn⟩⟩ constructed).toNat % 32 = number := by
    rw [hb]; split <;> omega
  have h3 : (Tag.byte ⟨cls, ⟨number, hn⟩⟩ constructed).toNat / 32 % 2
      = if constructed then 1 else 0 := by
    rw [hb]; split <;> omega
  rw [Tag.ofByte?, dite_eq_left (by omega)]
  simp only [h1, h2, h3, hc, Option.some.injEq, Prod.mk.injEq, true_and]
  cases constructed <;> simp

theorem Tag.byte_of_ofByte? {b : UInt8} {tag : Tag} {constructed : Bool}
    (h : Tag.ofByte? b = some (tag, constructed)) : tag.byte constructed = b := by
  have hb := b.toNat_lt
  simp only [Tag.ofByte?] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    apply UInt8.toNat_inj.mp
    rw [Tag.toNat_byte, Class.bits_ofBits (by omega)]
    by_cases hc : b.toNat / 32 % 2 = 1 <;> simp [hc] <;> omega
  · cases h

theorem map_toUInt8_toNat {ds : List Nat} (h : ∀ d ∈ ds, d < 256) :
    (ds.map Nat.toUInt8).map UInt8.toNat = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have := h d (by simp)
    simp only [List.map_cons, Nat.toUInt8_eq, UInt8.toNat_ofNat', ih fun x hx => h x (by simp [hx])]
    congr 1; omega

theorem digits_ne_nil (b n : Nat) : Digits.digits b n ≠ [] := by
  rw [Digits.digits]; split <;> simp

private theorem length?_lengthBytes {n : Nat} (h : n < 2 ^ 32) (rest : List UInt8) :
    length? (lengthBytes n ++ rest) = some (n, rest) := by
  by_cases hs : n < 128
  · have hlt : n.toUInt8 < 128 := by
      rw [UInt8.lt_iff_toNat_lt]
      simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
      show n % 256 < 128
      omega
    have hn : n.toUInt8.toNat = n := by simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']; omega
    simp [lengthBytes, hs, length?, hlt, hn]
  · have hne := digits_ne_nil 256 n
    have hlen : (Digits.digits 256 n).length ≤ 4 :=
      Digits.length_digits_le (by decide) (by decide) (by simpa using h)
    have hpos : 0 < (Digits.digits 256 n).length := List.length_pos_iff.mpr hne
    have hk : (128 + (Digits.digits 256 n).length).toUInt8.toNat = 128 + (Digits.digits 256 n).length := by
      simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']; omega
    have hge : ¬ (128 + (Digits.digits 256 n).length).toUInt8 < 128 := by
      rw [UInt8.lt_iff_toNat_lt, hk]; show ¬ _ < 128; omega
    have hj : Digits.join 256 (((Digits.digits 256 n).map Nat.toUInt8).map UInt8.toNat) = n := by
      rw [map_toUInt8_toNat fun d hd => Digits.lt_of_mem_digits (by decide) hd, Digits.join_digits]
    have hL : lengthBytes n = (128 + (Digits.digits 256 n).length).toUInt8
        :: (Digits.digits 256 n).map Nat.toUInt8 := by
      simp only [lengthBytes, ite_eq_right hs, List.length_map]
    generalize (128 + (Digits.digits 256 n).length).toUInt8 = b at hk hge hL
    have hlen' : ((Digits.digits 256 n).map Nat.toUInt8).length = (Digits.digits 256 n).length :=
      List.length_map _
    generalize (Digits.digits 256 n).map Nat.toUInt8 = ds at hj hL hlen'
    have hcount : b.toNat - 128 = ds.length := by omega
    rw [hL, List.cons_append]
    simp only [length?, ite_eq_right hge, hcount, List.take_left, List.drop_left, hj, hL, and_true,
      ite_eq_left (show ds.length ≤ 4 by omega)]

private theorem length?_eq_some {bytes rest : List UInt8} {n : Nat} (h : length? bytes = some (n, rest)) :
    bytes = lengthBytes n ++ rest := by
  cases bytes with
  | nil => simp [length?] at h
  | cons b tail =>
    simp only [length?, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨_, hb⟩, rfl, rfl⟩ := h
    rw [hb, List.cons_append, List.take_append_drop]

/-! ## The tree -/

theorem element?_write (tag : Tag) (constructed : Bool) {content : List UInt8}
    (h : content.length < 2 ^ 32) (rest : List UInt8) :
    element? (tag.byte constructed :: lengthBytes content.length ++ content ++ rest)
      = some (tag, constructed, content, rest) := by
  simp only [List.cons_append, List.append_assoc, element?, Tag.ofByte?_byte, length?_lengthBytes h,
    List.take_left, ↓reduceIte, List.drop_left]

theorem element?_eq_some {bytes content rest : List UInt8} {tag : Tag} {constructed : Bool}
    (h : element? bytes = some (tag, constructed, content, rest)) :
    bytes = tag.byte constructed :: lengthBytes content.length ++ content ++ rest := by
  cases bytes with
  | nil => simp [element?] at h
  | cons b tail =>
    simp only [element?] at h
    split at h
    · rename_i ht hl
      split at h
      · rename_i hn
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        rw [Tag.byte_of_ofByte? ht, length?_eq_some hl, hn,
          List.append_assoc, List.take_append_drop, List.cons_append]
      · cases h
    · cases h

theorem trees?_nil (depth : Nat) (done : List Der) : trees? depth [] done = some done.reverse := by
  rw [trees?]; split
  · rfl
  · rename_i h; simp [element?] at h

theorem trees?_of_element? {bytes content rest : List UInt8} {tag : Tag} {constructed : Bool}
    (depth : Nat) (done : List Der) (h : element? bytes = some (tag, constructed, content, rest)) :
    trees? depth bytes done =
      if constructed then
        if depth = 0 then none
        else (trees? (depth - 1) content []).bind fun children =>
          trees? depth rest (.cons tag children :: done)
      else trees? depth rest (.prim tag content :: done) := by
  rw [trees?]; split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i h'; rw [h] at h'; cases h'
    repeat' split
    all_goals simp_all

theorem trees?_of_none {bytes : List UInt8} (depth : Nat) (done : List Der) (h : element? bytes = none)
    (hne : bytes ≠ []) : trees? depth bytes done = none := by
  rw [trees?]; split
  · simp [hne]
  · rename_i h'; rw [h] at h'; cases h'

mutual
theorem trees?_write_append (t : Der) (d : Nat) (rest : List UInt8) (done : List Der)
    (hd : t.depth ≤ d) (hs : (write t).length < 2 ^ 32) :
    trees? d (write t ++ rest) done = trees? d rest (t :: done) := by
  cases t with
  | prim tag content =>
    have hc : content.length < 2 ^ 32 := by
      simp only [write, List.length_cons, List.length_append] at hs; omega
    rw [write, trees?_of_element? d done (element?_write tag false hc rest)]
    rfl
  | cons tag children =>
    have hc : (writeAll children).length < 2 ^ 32 := by
      simp only [write, writeAll, List.length_cons, List.length_append] at hs ⊢; omega
    have hd' : depthAll children ≤ d - 1 ∧ d ≠ 0 := by simp only [depth, depthAll] at hd ⊢; omega
    rw [write, show writeAllGo [] children = writeAll children from rfl,
      trees?_of_element? d done (element?_write tag true hc rest),
      trees?_writeAll children (d - 1) [] hd'.1 hc]
    simp [hd'.2]
theorem trees?_writeAll (ts : List Der) (d : Nat) (done : List Der) (hd : depthAll ts ≤ d)
    (hs : (writeAll ts).length < 2 ^ 32) : trees? d (writeAll ts) done = some (done.reverse ++ ts) := by
  cases ts with
  | nil => simp [writeAll_nil, trees?_nil]
  | cons t ts =>
    simp only [writeAll_cons, List.length_append] at hs
    simp only [depthAll_cons] at hd
    rw [writeAll_cons, trees?_write_append t d (writeAll ts) done (by omega) (by omega),
      trees?_writeAll ts d (t :: done) (by omega) (by omega)]
    simp
end

theorem writeAll_of_trees? (d : Nat) : ∀ (n : Nat) (bytes : List UInt8) (done ts : List Der),
    bytes.length ≤ n → trees? d bytes done = some ts →
      ∃ more, ts = done.reverse ++ more ∧ writeAll more = bytes ∧ depthAll more ≤ d := by
  induction d using Nat.strongRecOn with
  | ind d ihd =>
    intro n
    induction n with
    | zero =>
      intro bytes done ts hlen h
      have : bytes = [] := List.length_eq_zero_iff.mp (by omega)
      subst this
      rw [trees?_nil] at h; cases h
      exact ⟨[], by simp [writeAll_nil, depthAll_nil]⟩
    | succ n ihn =>
      intro bytes done ts hlen h
      cases he : element? bytes with
      | none =>
        by_cases hb : bytes = []
        · subst hb; rw [trees?_nil] at h; cases h; exact ⟨[], by simp [writeAll_nil, depthAll_nil]⟩
        · rw [trees?_of_none d done he hb] at h; cases h
      | some x =>
        obtain ⟨tag, constructed, content, rest⟩ := x
        rw [trees?_of_element? d done he] at h
        have hb := element?_eq_some he
        have hl := length_rest_element? he
        cases constructed with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨more, rfl, hw, hdm⟩ := ihn rest _ ts (by omega) h
          refine ⟨.prim tag content :: more, by simp, ?_, by simp only [depthAll_cons, depth]; omega⟩
          rw [hb, writeAll_cons, write, hw]
        | true =>
          by_cases h0 : d = 0
          · simp [h0] at h
          · simp only [↓reduceIte, h0, Option.bind_eq_some_iff] at h
            obtain ⟨children, hc, hm⟩ := h
            obtain ⟨more, rfl, hw, hdm⟩ := ihn rest _ ts (by omega) hm
            obtain ⟨kids, hk, hwc, hdc⟩ :=
              ihd (d - 1) (by omega) content.length content [] children (Nat.le_refl _) hc
            simp only [List.reverse_nil, List.nil_append] at hk
            subst hk
            refine ⟨.cons tag children :: more, by simp, ?_,
              by simp only [depthAll_cons, depth]; change max (depthAll children + 1) _ ≤ d; omega⟩
            rw [hb, writeAll_cons, write, hw]
            change tag.byte true :: lengthBytes (writeAll children).length ++ writeAll children ++ rest
              = tag.byte true :: lengthBytes content.length ++ content ++ rest
            rw [hwc]

theorem readList?_write (t : Der) (limits : Limits) (hd : t.depth ≤ limits.maxDepth)
    (hb : (write t).length ≤ limits.maxBytes) (hs : (write t).length < 2 ^ 32) :
    readList? (write t) limits = some t := by
  have := trees?_write_append t limits.maxDepth [] [] hd hs
  rw [List.append_nil, trees?_nil] at this
  simp [readList?, hb, this]

theorem write_of_readList? {bytes : List UInt8} {limits : Limits} {t : Der}
    (h : readList? bytes limits = some t) :
    write t = bytes ∧ t.depth ≤ limits.maxDepth ∧ bytes.length ≤ limits.maxBytes := by
  simp only [readList?] at h
  split at h
  · rename_i hb
    split at h
    · rename_i ht
      cases h
      obtain ⟨more, hm, hw, hdm⟩ :=
        writeAll_of_trees? limits.maxDepth bytes.length bytes [] [t] (Nat.le_refl _) ht
      simp only [List.reverse_nil, List.nil_append] at hm
      subst hm
      simp only [writeAll_cons, writeAll_nil, List.append_nil, depthAll_cons, depthAll_nil] at hw hdm
      exact ⟨hw, by omega, hb⟩
    · cases h
  · cases h

/-- The reader takes exactly what the writer writes within the limits, which are themselves
below the four bytes of a length. -/
theorem readList?_eq_some_iff {bytes : List UInt8} {limits : Limits} {t : Der}
    (hmax : limits.maxBytes < 2 ^ 32) :
    readList? bytes limits = some t ↔
      write t = bytes ∧ t.depth ≤ limits.maxDepth ∧ bytes.length ≤ limits.maxBytes := by
  refine ⟨write_of_readList?, ?_⟩
  rintro ⟨rfl, hd, hb⟩
  exact readList?_write t limits hd hb (by omega)

theorem read?_encode (t : Der) (limits : Limits) (hd : t.depth ≤ limits.maxDepth)
    (hb : (encode t).size ≤ limits.maxBytes) (hs : (encode t).size < 2 ^ 32) :
    read? (encode t) limits = some t := by
  simp only [encode, ByteArray.size, List.size_toArray] at hb hs
  simpa [read?, encode, ByteArray.size, hb] using readList?_write t limits hd hb hs

theorem read?_eq_some_iff {bytes : ByteArray} {limits : Limits} {t : Der}
    (hmax : limits.maxBytes < 2 ^ 32) :
    read? bytes limits = some t ↔
      encode t = bytes ∧ t.depth ≤ limits.maxDepth ∧ bytes.size ≤ limits.maxBytes := by
  rw [read?]
  split
  · rw [readList?_eq_some_iff hmax]
    constructor
    · rintro ⟨hw, hd, hb⟩
      exact ⟨by simp [encode, hw], hd, by rw [Array.length_toList] at hb; exact hb⟩
    · rintro ⟨rfl, hd, hb⟩
      exact ⟨by simp [encode], hd, by rw [Array.length_toList]; exact hb⟩
  · rename_i hb
    exact ⟨fun h => (by cases h), fun ⟨_, _, h⟩ => absurd h hb⟩

/-! ## Typed values -/

theorem prim?_eq_some_iff {tag : Tag} {t : Der} {content : List UInt8} :
    prim? tag t = some content ↔ t = .prim tag content := by
  cases t with
  | prim t c => simp only [prim?, Option.ite_none_right_eq_some, Option.some.injEq, prim.injEq]
  | cons t cs => simp [prim?]

theorem cons?_eq_some_iff {tag : Tag} {t : Der} {children : List Der} :
    cons? tag t = some children ↔ t = .cons tag children := by
  cases t with
  | prim t c => simp [cons?]
  | cons t cs => simp only [cons?, Option.ite_none_right_eq_some, Option.some.injEq, cons.injEq]

theorem sequence?_eq_some_iff {t : Der} {parts : List Der} :
    sequence? t = some parts ↔ t = sequence parts := cons?_eq_some_iff

theorem octets?_eq_some_iff {t : Der} {bytes : List UInt8} :
    octets? t = some bytes ↔ t = octets bytes := prim?_eq_some_iff

theorem bool?_eq_some_iff {t : Der} {b : Bool} : bool? t = some b ↔ t = bool b := by
  simp only [bool?, bool]
  constructor
  · intro h
    split at h
    · rename_i x hp
      rw [prim?_eq_some_iff.mp hp]
      split at h
      · cases h; simp_all
      · split at h
        · cases h; simp_all
        · cases h
    · cases h
  · rintro rfl
    cases b <;> simp [prim?_eq_some_iff.mpr rfl]

theorem toNat_toUInt8_emod (n : Int) : ((n % 256).toNat.toUInt8).toNat = (n % 256).toNat := by
  simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']; omega

theorem intOf_intBytesOnto (n : Int) (low : List UInt8) :
    intOf (intBytesOnto n low) = low.foldl (fun (n : Int) (b : UInt8) => n * 256 + (b.toNat : Int)) n := by
  induction n, low using intBytesOnto.induct with
  | case1 n low h =>
    rw [intBytesOnto, ite_eq_left h]
    have hv := toNat_toUInt8_emod n
    simp only [intOf, UInt8.lt_iff_toNat_lt, hv]
    congr 1
    show (if (n % 256).toNat < 128 then _ else _) = n
    split <;> omega
  | case2 n low h ih =>
    rw [intBytesOnto, ite_eq_right h, ih, List.foldl_cons, toNat_toUInt8_emod,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    congr 1; omega

theorem intOf_intBytes (n : Int) : intOf (intBytes n) = n := intOf_intBytesOnto n []

theorem intOf_append {bytes : List UInt8} (h : bytes ≠ []) (b : UInt8) :
    intOf (bytes ++ [b]) = intOf bytes * 256 + b.toNat := by
  cases bytes with
  | nil => exact absurd rfl h
  | cons x rest => simp [intOf, List.foldl_append]

theorem intOf_cons (b : UInt8) (rest : List UInt8) :
    intOf (b :: rest) = rest.foldl (fun (n : Int) (b : UInt8) => n * 256 + (b.toNat : Int))
      (if b.toNat < 128 then (b.toNat : Int) else b.toNat - 256) := by
  simp only [intOf, UInt8.lt_iff_toNat_lt]; rfl

theorem intBytesOnto_step (m : Int) (b : UInt8) (low : List UInt8)
    (h : ¬(-128 ≤ m * 256 + b.toNat ∧ m * 256 + b.toNat < 128)) :
    intBytesOnto (m * 256 + b.toNat) low = intBytesOnto m (b :: low) := by
  have hb := b.toNat_lt
  have h1 : (m * 256 + b.toNat) / 256 = m := by omega
  have h2 : ((m * 256 + (b.toNat : Int)) % 256).toNat.toUInt8 = b := by
    apply UInt8.toNat_inj.mp; rw [toNat_toUInt8_emod]; omega
  rw [intBytesOnto, ite_eq_right h, h1, h2]

theorem intMinimal_append {init : List UInt8} (h : 2 ≤ init.length) (more : List UInt8) :
    intMinimal (init ++ more) = intMinimal init := by
  match init, h with
  | a :: b :: rest, _ => rfl

theorem intOf_not_small {content : List UInt8} (hm : intMinimal content = true)
    (hl : 2 ≤ content.length) : ¬(-128 ≤ intOf content ∧ intOf content < 128) := by
  induction content using Lanes.reverse_induction with
  | nil => simp at hl
  | append_singleton init b ih =>
    have hb := b.toNat_lt
    match init with
    | [] => simp at hl
    | [a] =>
      have ha := a.toNat_lt
      simp only [List.cons_append, List.nil_append, intMinimal, decide_eq_true_eq] at hm
      simp only [List.cons_append, List.nil_append, intOf_cons, List.foldl_cons, List.foldl_nil]
      split <;> omega
    | a :: c :: rest =>
      rw [intMinimal_append (by simp)] at hm
      have := ih hm (by simp)
      rw [intOf_append (by simp)]
      omega

theorem intBytesOnto_intOf {content : List UInt8} (hm : intMinimal content = true)
    (low : List UInt8) : intBytesOnto (intOf content) low = content ++ low := by
  induction content using Lanes.reverse_induction generalizing low with
  | nil => simp [intMinimal] at hm
  | append_singleton init b ih =>
    have hb := b.toNat_lt
    match init with
    | [] =>
      have hs : -128 ≤ intOf [b] ∧ intOf [b] < 128 := by
        simp only [intOf_cons, List.foldl_nil]
        split <;> omega
      have hx : ((intOf [b]) % 256).toNat.toUInt8 = b := by
        apply UInt8.toNat_inj.mp
        rw [toNat_toUInt8_emod]
        simp only [intOf_cons, List.foldl_nil]
        split <;> omega
      rw [List.nil_append, intBytesOnto, ite_eq_left hs, hx]; rfl
    | a :: rest =>
      have hi : intMinimal (a :: rest) = true := by
        match rest with
        | [] => rfl
        | c :: rest => rwa [intMinimal_append (by simp)] at hm
      rw [intOf_append (by simp), intBytesOnto_step _ _ _ (by
        rw [← intOf_append (by simp)]; exact intOf_not_small hm (by simp)), ih hi]
      simp

theorem intMinimal_intBytesOnto (n : Int) (low : List UInt8)
    (h : ∀ b rest, low = b :: rest → ¬(-128 ≤ n * 256 + b.toNat ∧ n * 256 + b.toNat < 128)) :
    intMinimal (intBytesOnto n low) = true := by
  induction n, low using intBytesOnto.induct with
  | case1 n low hs =>
    rw [intBytesOnto, ite_eq_left hs]
    match low, h with
    | [], _ => rfl
    | b :: rest, h =>
      have := h b rest rfl
      have hb := b.toNat_lt
      simp only [intMinimal, decide_eq_true_eq, toNat_toUInt8_emod]
      omega
  | case2 n low hs ih =>
    rw [intBytesOnto, ite_eq_right hs]
    apply ih
    intro b rest hb
    cases hb
    rw [toNat_toUInt8_emod, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    omega

/-- An INTEGER reads exactly when it is the node of an integer whose bytes are within the limit. -/
theorem int?_eq_some_iff {t : Der} {n : Int} :
    int? t = some n ↔ t = int n ∧ (intBytes n).length ≤ maxIntegerBytes := by
  simp only [int?, int, Option.bind_eq_some_iff, prim?_eq_some_iff]
  constructor
  · rintro ⟨content, rfl, h⟩
    split at h
    · rename_i hl
      split at h
      · rename_i hm
        cases h
        have := intBytesOnto_intOf hm []
        rw [List.append_nil] at this
        rw [intBytes, this]; exact ⟨rfl, hl⟩
      · cases h
    · cases h
  · rintro ⟨rfl, hl⟩
    have hm : intMinimal (intBytes n) = true := intMinimal_intBytesOnto n [] (by simp)
    exact ⟨_, rfl, by simp [intOf_intBytes, hl, hm]⟩

theorem nat?_int (n : Nat) (h : (intBytes n).length ≤ maxIntegerBytes) : nat? (int n) = some n := by
  simp [nat?, int?_eq_some_iff.mpr ⟨rfl, h⟩]

theorem bits?_eq_some_iff {t : Der} {b : BitString} :
    bits? t = some b ↔ t = bits b ∧ b.valid = true := by
  have hu : b.unused.val.toUInt8.toNat = b.unused.val := by
    simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']; omega
  simp only [bits?, bits]
  constructor
  · intro h
    split at h
    · rename_i unused bytes hp
      rw [prim?_eq_some_iff.mp hp]
      split at h
      · split at h
        · rename_i hv; cases h
          refine ⟨?_, hv⟩
          simp only [Nat.toUInt8_eq, UInt8.ofNat_toNat]
        · cases h
      · cases h
    · cases h
  · rintro ⟨rfl, hv⟩
    obtain ⟨bytes, unused⟩ := b
    simp only [prim?_eq_some_iff.mpr rfl]
    simp only at hu
    simp [hu, hv]

theorem foldl_subidStep_base128Onto (m : Nat) (low : List UInt8) (out : List Nat) :
    (base128Onto m low).foldl subidStep (out, 0) = low.foldl subidStep (out, m) := by
  induction m, low using base128Onto.induct with
  | case1 low => rw [base128Onto, ite_eq_left rfl]
  | case2 m low h ih =>
    have hb : ((m % 128 + 128).toUInt8).toNat = m % 128 + 128 := by
      simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']; omega
    have hge : ¬ (m % 128 + 128).toUInt8 < 128 := by
      rw [UInt8.lt_iff_toNat_lt, hb]; show ¬ _ < 128; omega
    have step : subidStep (out, m / 128) (m % 128 + 128).toUInt8 = (out, m) := by
      simp only [subidStep, ite_eq_right hge, hb, Prod.mk.injEq, true_and]; omega
    rw [base128Onto, ite_eq_right h, ih, List.foldl_cons, step]

theorem foldl_subidStep_base128 (n : Nat) (out : List Nat) (rest : List UInt8) :
    (base128 n ++ rest).foldl subidStep (out, 0) = rest.foldl subidStep (n :: out, 0) := by
  have hb : ((n % 128).toUInt8).toNat = n % 128 := by
    simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']; omega
  have hlt : (n % 128).toUInt8 < 128 := by
    rw [UInt8.lt_iff_toNat_lt, hb]; show _ < 128; omega
  have step : subidStep (out, n / 128) (n % 128).toUInt8 = (n :: out, 0) := by
    simp only [subidStep, ite_eq_left hlt, hb, Prod.mk.injEq, and_true, List.cons.injEq]; omega
  rw [base128, List.foldl_append, foldl_subidStep_base128Onto, List.foldl_cons, List.foldl_nil, step]

theorem foldl_subidStep_flatMap (ns out : List Nat) :
    (ns.flatMap base128).foldl subidStep (out, 0) = (ns.reverse ++ out, 0) := by
  induction ns generalizing out with
  | nil => simp
  | cons n ns ih => rw [List.flatMap_cons, foldl_subidStep_base128, ih]; simp

theorem subids_flatMap (ns : List Nat) : subids (ns.flatMap base128) = ns := by
  simp [subids, foldl_subidStep_flatMap]

theorem base128Onto_ne_nil (m : Nat) {low : List UInt8} (h : low ≠ []) : base128Onto m low ≠ [] := by
  induction m, low using base128Onto.induct with
  | case1 low => rwa [base128Onto, ite_eq_left rfl]
  | case2 m low hm ih => rw [base128Onto, ite_eq_right hm]; exact ih (by simp)

theorem base128_ne_nil (n : Nat) : base128 n ≠ [] := base128Onto_ne_nil _ (by simp)

theorem oidArcs_oidBytes {arcs : List Nat} (h : oidValid arcs = true) :
    oidArcs (oidBytes arcs) = arcs ∧ oidBytes arcs ≠ [] := by
  match arcs, h with
  | a :: b :: rest, h =>
    simp only [oidValid, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    refine ⟨?_, by simp [oidBytes, base128_ne_nil]⟩
    simp only [oidArcs, oidBytes, subids_flatMap]
    split <;> simp <;> omega

/-- An object identifier reads when it is the node of valid arcs whose bytes are within the limit. -/
theorem oid?_oid {arcs : List Nat} (h : oidValid arcs = true)
    (hl : (oidBytes arcs).length ≤ maxOidBytes) : oid? (oid arcs) = some arcs := by
  obtain ⟨ha, hne⟩ := oidArcs_oidBytes h
  simp [oid?, oid, prim?_eq_some_iff.mpr rfl, ha, hne, hl]

/-- An object identifier that reads is the node of its arcs, whose bytes are within the limit. -/
theorem oid_of_oid? {t : Der} {arcs : List Nat} (h : oid? t = some arcs) :
    t = oid arcs ∧ (oidBytes arcs).length ≤ maxOidBytes := by
  simp only [oid?, Option.bind_eq_some_iff, prim?_eq_some_iff] at h
  obtain ⟨content, rfl, h⟩ := h
  split at h
  · rename_i hl
    split at h
    · rename_i hc; cases h; rw [oid, hc.2]; exact ⟨rfl, hl⟩
    · cases h
  · cases h

open Civil

theorem ofTwoDigits_twoDigits {n : Nat} (h : n < 100) :
    ofTwoDigits (48 + n / 10 % 10).toUInt8 (48 + n % 10).toUInt8 = n := by
  simp only [ofTwoDigits, Nat.toUInt8_eq, UInt8.toNat_ofNat']; omega

theorem dateTime?_fields (t : DateTime) :
    dateTime? t.date.year t.date.month t.date.day t.time.hour t.time.minute t.time.second = some t := by
  obtain ⟨⟨y, m, d, hv⟩, ⟨h, mi, s⟩⟩ := t
  simp [dateTime?, hv]

theorem day_lt_100 (d : Date) : d.month < 100 ∧ d.day < 100 := by
  have := d.valid
  simp only [Valid, daysInMonth] at this
  refine ⟨by omega, ?_⟩
  obtain ⟨_, _, _, h⟩ := this
  repeat' split at h
  all_goals omega

theorem utcTime?_utcTime (t : DateTime) (h : 1950 ≤ t.date.year ∧ t.date.year ≤ 2049) :
    utcTime? (utcTime t) = some t := by
  have hd := day_lt_100 t.date
  have hy : (if (t.date.year % 100).toNat < 50 then (2000 + (t.date.year % 100).toNat : Int)
      else 1900 + (t.date.year % 100).toNat) = t.date.year := by split <;> omega
  simp only [utcTime?, utcTime, prim?_eq_some_iff.mpr rfl, utcTimeBytes, clockBytes, twoDigits,
    List.cons_append, List.nil_append, ofTwoDigits_twoDigits (show (t.date.year % 100).toNat < 100 by omega),
    ofTwoDigits_twoDigits hd.1, ofTwoDigits_twoDigits hd.2,
    ofTwoDigits_twoDigits (show t.time.hour.val < 100 by omega),
    ofTwoDigits_twoDigits (show t.time.minute.val < 100 by omega),
    ofTwoDigits_twoDigits (show t.time.second.val < 100 by omega)]
  rw [hy, dateTime?_fields]
  simp

theorem utcTime_of_utcTime? {t : Der} {time : DateTime} (h : utcTime? t = some time) :
    t = utcTime time := by
  simp only [utcTime?] at h
  split at h
  · rename_i hp
    simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨time', _, hb, rfl⟩ := h
    rw [prim?_eq_some_iff.mp hp, utcTime, hb]
  · cases h

theorem generalizedTime?_generalizedTime (t : DateTime) (h : 0 ≤ t.date.year ∧ t.date.year ≤ 9999) :
    generalizedTime? (generalizedTime t) = some t := by
  have hd := day_lt_100 t.date
  have hy : (((t.date.year / 100).toNat * 100 + (t.date.year % 100).toNat : Nat) : Int) = t.date.year := by
    omega
  simp only [generalizedTime?, generalizedTime, prim?_eq_some_iff.mpr rfl, generalizedTimeBytes,
    clockBytes, twoDigits, List.cons_append, List.nil_append,
    ofTwoDigits_twoDigits (show (t.date.year / 100).toNat < 100 by omega),
    ofTwoDigits_twoDigits (show (t.date.year % 100).toNat < 100 by omega),
    ofTwoDigits_twoDigits hd.1, ofTwoDigits_twoDigits hd.2,
    ofTwoDigits_twoDigits (show t.time.hour.val < 100 by omega),
    ofTwoDigits_twoDigits (show t.time.minute.val < 100 by omega),
    ofTwoDigits_twoDigits (show t.time.second.val < 100 by omega)]
  rw [hy, dateTime?_fields]
  simp

theorem generalizedTime_of_generalizedTime? {t : Der} {time : DateTime}
    (h : generalizedTime? t = some time) : t = generalizedTime time := by
  simp only [generalizedTime?] at h
  split at h
  · rename_i hp
    simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨time', _, hb, rfl⟩ := h
    rw [prim?_eq_some_iff.mp hp, generalizedTime, hb]
  · cases h

end Lanes.Der
