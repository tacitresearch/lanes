/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Encoding.Der

/-!
The DER reader takes exactly what the writer writes: `Der.read?_eq_some_iff` for the tree, and
for each typed value a pair, that its node reads back (`Der.int?_int`) and that a node that
reads is the one its writer gives (`Der.int_of_int?`).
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

theorem length?_lengthBytes {n : Nat} (h : n < 2 ^ 32) (rest : List UInt8) :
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

theorem length?_eq_some {bytes rest : List UInt8} {n : Nat} (h : length? bytes = some (n, rest)) :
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

theorem trees?_nil (depth : Nat) : trees? depth [] = some [] := by
  rw [trees?]; split
  · rfl
  · rename_i h; simp [element?] at h

theorem trees?_of_element? {bytes content rest : List UInt8} {tag : Tag} {constructed : Bool}
    (depth : Nat) (h : element? bytes = some (tag, constructed, content, rest)) :
    trees? depth bytes =
      if constructed then
        if depth = 0 then none
        else (trees? (depth - 1) content).bind fun children =>
          (trees? depth rest).map (.cons tag children :: ·)
      else (trees? depth rest).map (.prim tag content :: ·) := by
  rw [trees?]; split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i h'; rw [h] at h'; cases h'; rfl

theorem trees?_of_none {bytes : List UInt8} (depth : Nat) (h : element? bytes = none)
    (hne : bytes ≠ []) : trees? depth bytes = none := by
  rw [trees?]; split
  · simp [hne]
  · rename_i h'; rw [h] at h'; cases h'

mutual
theorem trees?_write_append (t : Der) (d : Nat) (rest : List UInt8) (ts : List Der)
    (hd : t.depth ≤ d) (hs : (write t).length < 2 ^ 32) (hr : trees? d rest = some ts) :
    trees? d (write t ++ rest) = some (t :: ts) := by
  cases t with
  | prim tag content =>
    have hc : content.length < 2 ^ 32 := by
      simp only [write, List.length_cons, List.length_append] at hs; omega
    rw [write,
      trees?_of_element? d (element?_write tag false hc rest), hr]
    rfl
  | cons tag children =>
    have hc : (writeAll children).length < 2 ^ 32 := by
      simp only [write, List.length_cons, List.length_append] at hs; omega
    have hd' : depthAll children ≤ d - 1 ∧ d ≠ 0 := by simp only [depth] at hd; omega
    rw [write,
      trees?_of_element? d (element?_write tag true hc rest), hr,
      trees?_writeAll children (d - 1) hd'.1 hc]
    simp [hd'.2]
theorem trees?_writeAll (ts : List Der) (d : Nat) (hd : depthAll ts ≤ d)
    (hs : (writeAll ts).length < 2 ^ 32) : trees? d (writeAll ts) = some ts := by
  cases ts with
  | nil => exact trees?_nil d
  | cons t ts =>
    simp only [writeAll, List.length_append] at hs
    simp only [depthAll] at hd
    exact trees?_write_append t d (writeAll ts) ts (by omega) (by omega)
      (trees?_writeAll ts d (by omega) (by omega))
end

theorem writeAll_of_trees? (d : Nat) : ∀ (n : Nat) (bytes : List UInt8) (ts : List Der),
    bytes.length ≤ n → trees? d bytes = some ts → writeAll ts = bytes ∧ depthAll ts ≤ d := by
  induction d using Nat.strongRecOn with
  | ind d ihd =>
    intro n
    induction n with
    | zero =>
      intro bytes ts hlen h
      have : bytes = [] := List.length_eq_zero_iff.mp (by omega)
      subst this
      rw [trees?_nil] at h; cases h
      simp [writeAll, depthAll]
    | succ n ihn =>
      intro bytes ts hlen h
      cases he : element? bytes with
      | none =>
        by_cases hb : bytes = []
        · subst hb; rw [trees?_nil] at h; cases h; simp [writeAll, depthAll]
        · rw [trees?_of_none d he hb] at h; cases h
      | some x =>
        obtain ⟨tag, constructed, content, rest⟩ := x
        rw [trees?_of_element? d he] at h
        have hb := element?_eq_some he
        have hl := length_rest_element? he
        cases constructed with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
          obtain ⟨more, hm, rfl⟩ := h
          obtain ⟨hw, hdm⟩ := ihn rest more (by omega) hm
          refine ⟨?_, by simp only [depthAll, depth]; omega⟩
          rw [hb, writeAll, write, hw]
        | true =>
          by_cases h0 : d = 0
          · simp [h0] at h
          · simp only [↓reduceIte, h0, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
            obtain ⟨children, hc, more, hm, rfl⟩ := h
            obtain ⟨hw, hdm⟩ := ihn rest more (by omega) hm
            obtain ⟨hwc, hdc⟩ := ihd (d - 1) (by omega) content.length content children (Nat.le_refl _) hc
            refine ⟨?_, by simp only [depthAll, depth]; omega⟩
            rw [hb, writeAll, write, hw, hwc]

theorem readList?_write (t : Der) (limits : Limits) (hd : t.depth ≤ limits.maxDepth)
    (hb : (write t).length ≤ limits.maxBytes) (hs : (write t).length < 2 ^ 32) :
    readList? (write t) limits = some t := by
  have := trees?_write_append t limits.maxDepth [] [] hd hs (trees?_nil _)
  rw [List.append_nil] at this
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
      have := writeAll_of_trees? limits.maxDepth bytes.length bytes [t] (Nat.le_refl _) ht
      simp only [writeAll, List.append_nil, depthAll] at this
      exact ⟨this.1, by omega, hb⟩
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

theorem intBytes_ne_nil (n : Int) : intBytes n ≠ [] := by
  rw [intBytes]; split <;> simp

theorem intOf_append {bytes : List UInt8} (h : bytes ≠ []) (b : UInt8) :
    intOf (bytes ++ [b]) = intOf bytes * 256 + b.toNat := by
  cases bytes with
  | nil => exact absurd rfl h
  | cons x rest => simp [intOf, List.foldl_append]

theorem toNat_toUInt8_emod (n : Int) : ((n % 256).toNat.toUInt8).toNat = (n % 256).toNat := by
  simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']; omega

theorem intOf_intBytes (n : Int) : intOf (intBytes n) = n := by
  induction n using intBytes.induct with
  | case1 n h =>
    rw [intBytes, ite_eq_left h]
    have hv := toNat_toUInt8_emod n
    simp only [intOf, List.foldl_nil, UInt8.lt_iff_toNat_lt, hv]
    show (if (n % 256).toNat < 128 then _ else _) = n
    split <;> omega
  | case2 n h ih =>
    rw [intBytes, ite_eq_right h, intOf_append (intBytes_ne_nil _), ih, toNat_toUInt8_emod]
    omega

theorem int?_eq_some_iff {t : Der} {n : Int} : int? t = some n ↔ t = int n := by
  simp only [int?, int, Option.bind_eq_some_iff, prim?_eq_some_iff]
  constructor
  · rintro ⟨content, rfl, h⟩
    split at h
    · rename_i hc; cases h; rw [hc]
    · cases h
  · rintro rfl
    exact ⟨_, rfl, by simp [intOf_intBytes]⟩

theorem nat?_int (n : Nat) : nat? (int n) = some n := by
  simp [nat?, int?_eq_some_iff.mpr rfl]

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

theorem foldl_subidStep_high (m : Nat) (out : List Nat) (rest : List UInt8) :
    (base128High m ++ rest).foldl subidStep (out, 0) = rest.foldl subidStep (out, m) := by
  induction m using base128High.induct generalizing rest with
  | case1 => rw [base128High]; simp
  | case2 m h ih =>
    have hb : ((m % 128 + 128).toUInt8).toNat = m % 128 + 128 := by
      simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']; omega
    have hge : ¬ (m % 128 + 128).toUInt8 < 128 := by
      rw [UInt8.lt_iff_toNat_lt, hb]; show ¬ _ < 128; omega
    have step : subidStep (out, m / 128) (m % 128 + 128).toUInt8 = (out, m) := by
      simp only [subidStep, ite_eq_right hge, hb, Prod.mk.injEq, true_and]; omega
    rw [base128High, ite_eq_right h, List.append_assoc, ih, List.singleton_append, List.foldl_cons,
      step]

theorem foldl_subidStep_base128 (n : Nat) (out : List Nat) (rest : List UInt8) :
    (base128 n ++ rest).foldl subidStep (out, 0) = rest.foldl subidStep (out ++ [n], 0) := by
  have hb : ((n % 128).toUInt8).toNat = n % 128 := by
    simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']; omega
  have hlt : (n % 128).toUInt8 < 128 := by
    rw [UInt8.lt_iff_toNat_lt, hb]; show _ < 128; omega
  have step : subidStep (out, n / 128) (n % 128).toUInt8 = (out ++ [n], 0) := by
    simp only [subidStep, ite_eq_left hlt, hb, Prod.mk.injEq, and_true,
      List.append_cancel_left_eq, List.cons.injEq]; omega
  rw [base128, List.append_assoc, foldl_subidStep_high, List.singleton_append, List.foldl_cons,
    step]

theorem foldl_subidStep_flatMap (ns out : List Nat) :
    (ns.flatMap base128).foldl subidStep (out, 0) = (out ++ ns, 0) := by
  induction ns generalizing out with
  | nil => simp
  | cons n ns ih => rw [List.flatMap_cons, foldl_subidStep_base128, ih]; simp

theorem subids_flatMap (ns : List Nat) : subids (ns.flatMap base128) = ns := by
  simp [subids, foldl_subidStep_flatMap]

theorem base128_ne_nil (n : Nat) : base128 n ≠ [] := by simp [base128]

theorem oidArcs_oidBytes {arcs : List Nat} (h : oidValid arcs = true) :
    oidArcs (oidBytes arcs) = arcs ∧ oidBytes arcs ≠ [] := by
  match arcs, h with
  | a :: b :: rest, h =>
    simp only [oidValid, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    refine ⟨?_, by simp [oidBytes, base128_ne_nil]⟩
    simp only [oidArcs, oidBytes, subids_flatMap]
    split <;> simp <;> omega

/-- An object identifier reads exactly when it is the node of valid arcs. -/
theorem oid?_oid {arcs : List Nat} (h : oidValid arcs = true) : oid? (oid arcs) = some arcs := by
  obtain ⟨ha, hne⟩ := oidArcs_oidBytes h
  simp [oid?, oid, prim?_eq_some_iff.mpr rfl, ha, hne]

theorem oid_of_oid? {t : Der} {arcs : List Nat} (h : oid? t = some arcs) : t = oid arcs := by
  simp only [oid?, Option.bind_eq_some_iff, prim?_eq_some_iff] at h
  obtain ⟨content, rfl, h⟩ := h
  split at h
  · rename_i hc; cases h; rw [oid, hc.2]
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
