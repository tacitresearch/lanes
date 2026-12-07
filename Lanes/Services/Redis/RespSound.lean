/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Redis.Resp
public import Lanes.Proof.Utf8
public import Lanes.Proof.ByteArray

/-!
The reader reads back what the encoder writes, in RESP3 (`Value.read_encode`) and in RESP2 for
the values RESP2 has (`Value.read_encode_resp2`), wherever the value starts in a buffer and
whatever follows it.
-/

@[expose] public section

namespace Lanes.Redis

/-- `l` is in `b` from `p` on. -/
def At (b : ByteArray) (p : Nat) (l : List UInt8) : Prop :=
  ∀ i, i < l.length → b[p + i]? = l[i]?

theorem At.append {b : ByteArray} {p : Nat} {x y : List UInt8} :
    At b p (x ++ y) ↔ At b p x ∧ At b (p + x.length) y := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by simp; omega)
      rwa [List.getElem?_append_left hi] at this
    · have := h (x.length + i) (by simp; omega)
      rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, ← Nat.add_assoc] at this
  · rintro ⟨hx, hy⟩ i hi
    by_cases hlt : i < x.length
    · rw [List.getElem?_append_left hlt]; exact hx i hlt
    · have := hy (i - x.length) (by simp at hi; omega)
      rw [List.getElem?_append_right (by omega)]
      rwa [Nat.add_assoc, Nat.add_sub_cancel' (by omega)] at this

theorem At.cons {b : ByteArray} {p : Nat} {x : UInt8} {y : List UInt8} :
    At b p (x :: y) ↔ b[p]? = some x ∧ At b (p + 1) y := by
  have := @At.append b p [x] y
  simp only [List.singleton_append] at this
  rw [this]
  constructor
  · rintro ⟨h, h'⟩; exact ⟨by simpa using h 0 (by simp), by simpa using h'⟩
  · rintro ⟨h, h'⟩
    exact ⟨fun i hi => by
      have : i = 0 := by simp at hi; omega
      subst this; simpa using h, by simpa using h'⟩

theorem lt_size_of_getElem? {b : ByteArray} {i : Nat} {x : UInt8} (h : b[i]? = some x) :
    i < b.size := by
  by_cases hi : i < b.size
  · exact hi
  · rw [getElem?_neg b _ hi] at h; simp at h

theorem At.lt_size {b : ByteArray} {p : Nat} {l : List UInt8} (h : At b p l) (hl : l ≠ []) :
    p + l.length ≤ b.size := by
  have hlen : 0 < l.length := List.length_pos_iff.mpr hl
  have := h (l.length - 1) (by omega)
  rw [List.getElem?_eq_getElem (by omega)] at this
  have := lt_size_of_getElem? this
  omega

theorem At.whole (pre e post : ByteArray) : At (pre ++ e ++ post) pre.size e.data.toList := by
  intro i hi
  simp only [Array.length_toList, ByteArray.size_data] at hi
  rw [ByteArray.append_assoc, getElem?_data, ByteArray.data_append, ByteArray.data_append]
  simp only [Array.toList_append]
  rw [List.getElem?_append_right (by simp), List.getElem?_append_left (by simp; omega)]
  simp

theorem findCrlf_at {b : ByteArray} {l : List UInt8} (h13 : 13 ∉ l) :
    ∀ {p : Nat}, At b p (l ++ [13, 10]) → findCrlf b p = some (p + l.length) := by
  induction l with
  | nil =>
    intro p h
    simp only [List.nil_append, At.cons] at h
    obtain ⟨h0, h1, -⟩ := h
    have hlt : p + 1 < b.size := lt_size_of_getElem? h1
    rw [findCrlf]; simp only [hlt, ↓reduceDIte]
    rw [getElem?_pos b _ (by omega), Option.some.injEq] at h0
    rw [getElem?_pos b _ hlt, Option.some.injEq] at h1
    simp [h0, h1]
  | cons c l ih =>
    intro p h
    simp only [List.mem_cons, not_or] at h13
    simp only [List.cons_append, At.cons] at h
    obtain ⟨h0, h⟩ := h
    have hlt : p + 1 < b.size := by
      have := h.lt_size (by simp); simp at this; omega
    rw [findCrlf]; simp only [hlt, ↓reduceDIte]
    rw [getElem?_pos b _ (by omega), Option.some.injEq] at h0
    have hne : ¬(b[p] = 13 ∧ b[p + 1] = 10) := fun h => h13.1 (h0 ▸ h.1).symm
    simp only [hne, ↓reduceIte, ih h13.2 h, List.length_cons, Option.some.injEq]
    omega

theorem extract_at {b : ByteArray} {p : Nat} {l : List UInt8} (h : At b p l) :
    (b.extract p (p + l.length)).data.toList = l := by
  have hsize : p + l.length ≤ b.size ∨ l = [] := by
    by_cases hl : l = [] <;> simp [hl, h.lt_size]
  apply List.ext_getElem
  · rcases hsize with hs | rfl <;> simp [ByteArray.data_extract] <;> omega
  · intro i h1 h2
    have := h i h2
    rw [getElem?_data, List.getElem?_eq_getElem h2] at this
    simp only [ByteArray.data_extract, Array.toList_extract, List.extract, List.getElem_take,
      List.getElem_drop]
    obtain ⟨_, this⟩ := List.getElem?_eq_some_iff.mp this
    exact this

theorem line_at {b : ByteArray} {p : Nat} {l : List UInt8} (h13 : 13 ∉ l)
    (h : At b p (l ++ [13, 10])) : line b p = some (l, p + l.length + 2) := by
  simp only [line, findCrlf_at h13 h, Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
  exact extract_at (At.append.mp h).1

/-! ## Numbers -/

theorem digitValue?_digitByte : ∀ d, d < 10 → digitValue? (digitByte d) = some d := by decide

theorem digitByte_lt : ∀ d, d < 10 → 48 ≤ (digitByte d).toNat ∧ (digitByte d).toNat ≤ 57 := by
  decide

theorem digitByte_eq_zero : ∀ d, d < 10 → digitByte d = 48 → d = 0 := by decide

theorem mapM_digitValue? {ds : List Nat} (h : ∀ d ∈ ds, d < 10) :
    (ds.map digitByte).mapM digitValue? = some ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, List.mapM_cons, digitValue?_digitByte d (h d (by simp)),
      ih (fun x hx => h x (by simp [hx]))]
    rfl

theorem digits_ne_nil (n : Nat) : Digits.digits 10 n ≠ [] := by
  rw [Digits.digits]; split <;> simp

theorem length_digits_mono {m n : Nat} (h : m ≤ n) :
    (Digits.digits 10 m).length ≤ (Digits.digits 10 n).length := by
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
    by_cases hm : m < 10
    · rw [Digits.digits]
      have hcond : m < 10 ∨ 10 ≤ 1 := Or.inl hm
      simp only [hcond, ↓reduceDIte, List.length_singleton]
      exact List.length_pos_iff.mpr (digits_ne_nil n)
    · have hmc : ¬ (m < 10 ∨ 10 ≤ 1) := by omega
      have hnc : ¬ (n < 10 ∨ 10 ≤ 1) := by omega
      conv => lhs; rw [Digits.digits]
      conv => rhs; rw [Digits.digits]
      simp only [hmc, hnc, ↓reduceDIte, List.length_append, List.length_singleton]
      have := ih (m / 10) (by omega) (n := n / 10) (by omega)
      omega

theorem readNat?_natText (n maxDigits : Nat)
    (hlen : (Digits.digits 10 n).length ≤ maxDigits) :
    readNat? (natText n) maxDigits = some n := by
  have hlt : ∀ d ∈ Digits.digits 10 n, d < 10 := fun d hd => Digits.lt_of_mem_digits (by omega) hd
  obtain ⟨d, ds, hds⟩ := List.exists_cons_of_ne_nil (digits_ne_nil n)
  have hd : d < 10 := hlt d (by simp [hds])
  have hlead : ¬(digitByte d = 48 ∧ ds.map digitByte ≠ []) := by
    rintro ⟨h0, hne⟩
    have hn : n = 0 := Digits.head_digits (b := 10) (by omega) (by rw [hds]; rfl) (digitByte_eq_zero d hd h0)
    subst hn
    rw [Digits.digits] at hds
    simp at hds
    exact hne (by simp [hds.2])
  have hnotGt : ¬ maxDigits < (digitByte d :: ds.map digitByte).length := by
    have : (digitByte d :: ds.map digitByte).length = (Digits.digits 10 n).length := by
      simp [hds]
    omega
  simp only [natText, hds, List.map_cons, readNat?, hnotGt, hlead, Bool.or_self,
    decide_eq_true_eq, ↓reduceIte]
  rw [← List.map_cons, ← hds, mapM_digitValue? hlt, Option.map_some, Digits.join_digits]

theorem natText_digits (n : Nat) : ∀ x ∈ natText n, 48 ≤ x.toNat ∧ x.toNat ≤ 57 := by
  intro x hx
  simp only [natText, List.mem_map] at hx
  obtain ⟨d, hd, rfl⟩ := hx
  exact digitByte_lt d (Digits.lt_of_mem_digits (by omega) hd)

theorem natText_ne_nil (n : Nat) : natText n ≠ [] := by simp [natText, digits_ne_nil]

theorem readInt?_intText (n : Int) (maxDigits : Nat)
    (hlen : (Digits.digits 10 n.natAbs).length ≤ maxDigits) :
    readInt? (intText n) maxDigits = some n := by
  unfold intText
  split
  · rename_i hneg
    obtain ⟨k, hk⟩ : ∃ k, n.natAbs = k + 1 := ⟨n.natAbs - 1, by omega⟩
    have hr := readNat?_natText n.natAbs maxDigits hlen
    rw [hk] at hr
    simp only [readInt?, hk, hr, Option.some.injEq]
    omega
  · rename_i hpos
    have hhead : ∀ rest, natText n.natAbs ≠ 45 :: rest := by
      intro rest h
      have := natText_digits n.natAbs 45 (by rw [h]; simp)
      simp at this
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil (natText_ne_nil n.natAbs)
    have hx45 : x ≠ 45 := fun h => hhead xs (h ▸ hx)
    rw [hx]
    simp only [readInt?]
    split
    · rename_i heq; simp at heq; exact absurd heq.1 hx45
    · rw [← hx, readNat?_natText n.natAbs maxDigits hlen]; simp; omega

theorem intText_no_cr (n : Int) : 13 ∉ intText n := by
  intro h
  unfold intText at h
  split at h
  · simp only [List.mem_cons] at h
    rcases h with h | h
    · exact absurd h (by decide)
    · have := natText_digits _ _ h; simp at this
  · have := natText_digits _ _ h; simp at this

/-! ## The encoder's bytes -/

theorem data_bytesOf (l : List UInt8) : (bytesOf l).data.toList = l := by simp [bytesOf]

theorem data_lineOf (t : UInt8) (l : List UInt8) :
    (lineOf t l).data.toList = t :: l ++ [13, 10] := by
  simp [lineOf, bytesOf, crlf]

theorem data_headerOf (t : UInt8) (n : Nat) :
    (headerOf t n).data.toList = t :: natText n ++ [13, 10] := data_lineOf t _

theorem data_crlf : crlf.data.toList = [13, 10] := rfl

theorem intText_ofNat (n : Nat) : intText (n : Int) = natText n := by
  simp [intText]

theorem readCount_natText (n maxDigits : Nat)
    (hlen : (Digits.digits 10 n).length ≤ maxDigits) :
    readCount (natText n) maxDigits = .ok (some n) := by
  have := readInt?_intText n maxDigits (by simpa using hlen)
  rw [intText_ofNat] at this
  simp [readCount, this]

theorem encodeAll_data (p : Protocol) (acc : ByteArray) (xs : List Value) :
    (Value.encodeAll p acc xs).data.toList =
      acc.data.toList ++ xs.flatMap fun x => (x.encode p).data.toList := by
  induction xs generalizing acc with
  | nil => simp [Value.encodeAll]
  | cons x xs ih => simp [Value.encodeAll, ih]

theorem encodeEntries_data (p : Protocol) (acc : ByteArray) (es : List (Value × Value)) :
    (Value.encodeEntries p acc es).data.toList =
      acc.data.toList ++ (Value.flattenEach es).flatMap fun x => (x.encode p).data.toList := by
  induction es generalizing acc with
  | nil => simp [Value.encodeEntries, Value.flattenEach]
  | cons e es ih =>
    obtain ⟨k, v⟩ := e
    simp [Value.encodeEntries, Value.flattenEach, ih]

theorem length_flattenEach (es : List (Value × Value)) :
    (Value.flattenEach es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => obtain ⟨k, v⟩ := e; simp [Value.flattenEach, ih]; omega

theorem pairUp_flattenEach (es acc : List (Value × Value)) :
    pairUp (Value.flattenEach es) acc = some (acc.reverse ++ es) := by
  induction es generalizing acc with
  | nil => simp [Value.flattenEach, pairUp]
  | cons e es ih => obtain ⟨k, v⟩ := e; simp [Value.flattenEach, pairUp, ih]

/-! ## What the reader reads back -/

/-- The bytes of a text. -/
abbrev textBytes (s : String) : List UInt8 := s.toByteArray.data.toList

mutual
/-- `v` is within `lim`, nested at most `depth` deep, and each text can be written on a line. -/
def Value.Fits (lim : Limits) : Nat → Value → Prop
  | _, .simple s => 13 ∉ textBytes s ∧ 10 ∉ textBytes s
  | _, .error s => 13 ∉ textBytes s ∧ 10 ∉ textBytes s
  | _, .int n => Int64Range n
  | _, .bulk b => b.size ≤ lim.bulk_max_bytes
  | _, .null => True
  | 0, .array _ => False
  | d + 1, .array xs => xs.length ≤ lim.elements_max ∧ Value.FitsAll lim d xs
  | _, .double t => isDouble (textBytes t) = true ∧ 13 ∉ textBytes t
  | _, .bool _ => True
  | _, .bigNumber n => (Digits.digits 10 n.natAbs).length ≤ lim.bigNumber_max_digits
  | _, .verbatim f t => f.toByteArray.size = 3 ∧ t.size + 4 ≤ lim.bulk_max_bytes
  | 0, .map _ => False
  | d + 1, .map es => es.length ≤ lim.elements_max ∧ Value.FitsEntries lim d es
  | 0, .set _ => False
  | d + 1, .set xs => xs.length ≤ lim.elements_max ∧ Value.FitsAll lim d xs
  | 0, .push _ => False
  | d + 1, .push xs => xs.length ≤ lim.elements_max ∧ Value.FitsAll lim d xs

def Value.FitsAll (lim : Limits) (d : Nat) : List Value → Prop
  | [] => True
  | x :: xs => Value.Fits lim d x ∧ Value.FitsAll lim d xs

def Value.FitsEntries (lim : Limits) (d : Nat) : List (Value × Value) → Prop
  | [] => True
  | (k, v) :: es => Value.Fits lim d k ∧ Value.Fits lim d v ∧ Value.FitsEntries lim d es
end

theorem bytesOf_textBytes (s : String) : bytesOf (textBytes s) = s.toByteArray := by
  simp [bytesOf, textBytes]

theorem lineText?_textBytes {s : String} (h13 : 13 ∉ textBytes s) (h10 : 10 ∉ textBytes s) :
    lineText? (textBytes s) = some s := by
  simp only [lineText?, h13, h10, or_self, ↓reduceIte, bytesOf_textBytes, fromUTF8?_toByteArray]

theorem readAt_line {lim : Limits} {b : ByteArray} {d p : Nat} {t : UInt8} {l : List UInt8}
    {v : Value} (ht : isLineType t = true) (h13 : 13 ∉ l)
    (hv : lineValue t l lim.bigNumber_max_digits = .ok v)
    (h : At b p (t :: l ++ [13, 10])) :
    Value.readAt lim b d p = .done v (p + (t :: l ++ [13, 10]).length) := by
  rw [List.cons_append, At.cons] at h
  rw [Value.readAt]
  simp only [h.1, ht, ↓reduceIte, line_at h13 h.2, hv, List.length_cons, List.length_append]
  congr 1
  simp; omega

theorem extract_eq {b : ByteArray} {q : Nat} {data : ByteArray} (h : At b q data.data.toList) :
    b.extract q (q + data.size) = data := by
  have := extract_at h
  simp only [Array.length_toList, ByteArray.size_data] at this
  exact ByteArray.ext (Array.ext' this)

theorem readAt_bulk {lim : Limits} {b : ByteArray} {d p : Nat} {t : UInt8} {data : ByteArray}
    {v : Value} (ht : t = 36 ∨ t = 61) (hmax : data.size ≤ lim.bulk_max_bytes)
    (hv : bulkValue t data = .ok v)
    (h : At b p (t :: natText data.size ++ [13, 10] ++ data.data.toList ++ [13, 10])) :
    Value.readAt lim b d p =
      .done v (p + (t :: natText data.size ++ [13, 10] ++ data.data.toList ++ [13, 10]).length) := by
  have hlt := h.lt_size (by simp)
  rw [List.append_assoc, List.append_assoc, List.cons_append, At.cons, ← List.append_assoc,
    At.append] at h
  obtain ⟨ht', hline, hdata⟩ := h
  rw [At.append] at hdata
  have hcr : 13 ∉ natText data.size := fun h => by have := natText_digits _ _ h; simp at this
  have hnotline : isLineType t = false := by rcases ht with rfl | rfl <;> rfl
  have hcount := readCount_natText data.size (Digits.digits 10 lim.bulk_max_bytes).length
    (length_digits_mono hmax)
  rw [Value.readAt]
  simp only [ht', hnotline, Bool.false_eq_true, ↓reduceIte, ht, line_at hcr hline,
    hcount, Nat.not_lt.mpr hmax]
  simp only [List.length_append, List.length_cons, List.length_nil, Array.length_toList,
    ByteArray.size_data] at hlt hdata ⊢
  have hd := hdata.1
  rw [show p + 1 + ((natText data.size).length + 2) = p + 1 + (natText data.size).length + 2
    by omega] at hd
  have hfit : p + 1 + (natText data.size).length + 2 + data.size + 2 ≤ b.size := by omega
  simp only [hfit, ↓reduceIte, extract_eq hd, hv, Read.done.injEq, true_and]
  omega

theorem readAt_aggregate {lim : Limits} {b : ByteArray} {d p : Nat} {t : UInt8} {n : Nat}
    {body : List UInt8} {xs : List Value} {v : Value} (ht : isAggregateType t = true)
    (hline : isLineType t = false) (hbulk : ¬(t = 36 ∨ t = 61)) (hn : n ≤ lim.elements_max)
    (hmany : ∀ q, At b q body →
      Value.readMany lim b d (if t = 37 then 2 * n else n) q [] = .done xs (q + body.length))
    (hv : aggregate t xs = .ok v) (h : At b p (t :: natText n ++ [13, 10] ++ body)) :
    Value.readAt lim b (d + 1) p = .done v (p + (t :: natText n ++ [13, 10] ++ body).length) := by
  rw [List.append_assoc, List.cons_append, At.cons, ← List.append_assoc, At.append] at h
  obtain ⟨ht', hhead, hbody⟩ := h
  have hcr : 13 ∉ natText n := fun h => by have := natText_digits _ _ h; simp at this
  have hcount := readCount_natText n (Digits.digits 10 lim.elements_max).length
    (length_digits_mono hn)
  rw [Value.readAt]
  have hq : p + 1 + (natText n).length + 2 = p + 1 + (natText n ++ [13, 10]).length := by simp; omega
  simp only [ht', hline, Bool.false_eq_true, ↓reduceIte, hbulk, ht, line_at hcr hhead,
    hcount, Nat.not_lt.mpr hn, hq, hmany _ hbody, hv, Read.done.injEq, true_and]
  simp; omega

theorem length_digits_le_of_lt {n k : Nat} (hk : 0 < k) (h : n < 10 ^ k) :
    (Digits.digits 10 n).length ≤ k := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [Digits.digits]
    by_cases hlt : n < 10
    · have hc : n < 10 ∨ 10 ≤ 1 := Or.inl hlt
      simp only [hc, ↓reduceDIte, List.length_singleton]; omega
    · have hnot : ¬ (n < 10 ∨ 10 ≤ 1) := by omega
      simp only [hnot, ↓reduceDIte, List.length_append, List.length_singleton]
      by_cases hk0 : k = 0
      · subst hk0; simp at h; omega
      · have : n / 10 < 10 ^ k := by rw [Nat.pow_succ] at h; omega
        have := ih (by omega) this
        omega

theorem int64Range_digits {n : Int} (h : Int64Range n) :
    (Digits.digits 10 n.natAbs).length ≤ 19 := by
  have habs : n.natAbs < 10 ^ 19 := by
    simp only [Int64Range] at h
    omega
  exact length_digits_le_of_lt (by omega) habs

theorem readCount_neg_one (maxDigits : Nat) (h : 1 ≤ maxDigits) :
    readCount [45, 49] maxDigits = .ok none := by
  have h1 : readNat? [49] maxDigits = some 1 := by
    have hnt : natText 1 = [49] := by
      rw [natText, Digits.digits]; simp [digitByte]
    rw [← hnt]
    have hlen : (Digits.digits 10 1).length = 1 := by
      rw [Digits.digits]; simp
    exact readNat?_natText 1 maxDigits (by omega)
  simp [readCount, readInt?, h1]
  rfl

/-- The bytes `v` is written as in RESP3. -/
abbrev resp3Bytes (v : Value) : List UInt8 := (v.encode .resp3).data.toList

theorem size_verbatim (f : String) (t : ByteArray) (hf : f.toByteArray.size = 3) :
    (f.toByteArray ++ bytesOf [58] ++ t).size = t.size + 4 := by
  rw [ByteArray.size_append, ByteArray.size_append, hf, show (bytesOf [58]).size = 1 from rfl]
  omega

theorem bulkValue_verbatim (f : String) (t : ByteArray) (hf : f.toByteArray.size = 3) :
    bulkValue 61 (f.toByteArray ++ bytesOf [58] ++ t) = .ok (.verbatim f t) := by
  have hsize := size_verbatim f t hf
  have h3 : (f.toByteArray ++ bytesOf [58] ++ t)[3]? = some 58 := by
    rw [getElem?_data]; simp [bytesOf, hf]
  have hfront : (f.toByteArray ++ bytesOf [58] ++ t).extract 0 3 = f.toByteArray := by
    rw [ByteArray.append_assoc]
    have := extract_append_front ByteArray.empty f.toByteArray (bytesOf [58] ++ t)
    simpa [hf] using this
  have hback : (f.toByteArray ++ bytesOf [58] ++ t).extract 4 (t.size + 4) = t := by
    have := extract_append_front (f.toByteArray ++ bytesOf [58]) t ByteArray.empty
    rw [ByteArray.size_append, hf, show (bytesOf [58]).size = 1 from rfl,
      ByteArray.append_empty] at this
    rwa [show 3 + 1 + t.size = t.size + 4 by omega] at this
  simp only [bulkValue, show ¬((61 : UInt8) = 36) by decide, ↓reduceIte, hsize, h3,
    show 4 ≤ t.size + 4 by omega, and_self, hfront, fromUTF8?_toByteArray, hback]

mutual
theorem readAt_encode (lim : Limits) (b : ByteArray) :
    ∀ (v : Value) (d p : Nat), v.Fits lim d → At b p (resp3Bytes v) →
      Value.readAt lim b d p = .done v (p + (resp3Bytes v).length)
  | .simple s, d, p, hfit, h => by
    simp only [resp3Bytes, Value.encode, data_lineOf] at h ⊢
    exact readAt_line rfl hfit.1 (by simp [lineValue, lineText?_textBytes hfit.1 hfit.2]) h
  | .error s, d, p, hfit, h => by
    simp only [resp3Bytes, Value.encode, data_lineOf] at h ⊢
    exact readAt_line rfl hfit.1 (by simp [lineValue, lineText?_textBytes hfit.1 hfit.2]) h
  | .int n, d, p, hfit, h => by
    simp only [resp3Bytes, Value.encode, data_lineOf] at h ⊢
    refine readAt_line rfl (intText_no_cr n) ?_ h
    simp only [Value.Fits] at hfit
    simp [lineValue, readInt?_intText n 19 (int64Range_digits hfit), hfit]
  | .bulk data, d, p, hfit, h => by
    simp only [resp3Bytes, Value.encode, ByteArray.data_append, Array.toList_append, data_headerOf,
      data_crlf] at h ⊢
    exact readAt_bulk (Or.inl rfl) hfit rfl h
  | .null, d, p, _, h => by
    simp only [resp3Bytes, Value.encode, data_lineOf] at h ⊢
    exact readAt_line rfl (by simp) (by simp [lineValue]) h
  | .double t, d, p, hfit, h => by
    simp only [resp3Bytes, Value.encode, data_lineOf] at h ⊢
    refine readAt_line rfl hfit.2 ?_ h
    simp [lineValue, hfit.1, bytesOf_textBytes, fromUTF8?_toByteArray]
  | .bool v, d, p, _, h => by
    simp only [resp3Bytes, Value.encode, data_lineOf] at h ⊢
    refine readAt_line rfl (by cases v <;> simp) ?_ h
    cases v <;> simp [lineValue]
  | .bigNumber n, d, p, hfit, h => by
    simp only [resp3Bytes, Value.encode, data_lineOf] at h ⊢
    refine readAt_line rfl (intText_no_cr n) ?_ h
    simp only [Value.Fits] at hfit
    simp [lineValue, readInt?_intText n lim.bigNumber_max_digits hfit]
  | .verbatim f t, d, p, hfit, h => by
    have hsize := size_verbatim f t hfit.1
    have hv := bulkValue_verbatim f t hfit.1
    have := @readAt_bulk lim b d p 61 (f.toByteArray ++ bytesOf [58] ++ t) _ (Or.inr rfl)
      (by rw [hsize]; exact hfit.2) hv
    simp only [hsize] at this
    simp only [resp3Bytes, Value.encode, ByteArray.data_append, Array.toList_append, data_headerOf,
      data_crlf, List.append_assoc] at h ⊢
    simpa [List.append_assoc] using this (by simpa [List.append_assoc] using h)
  | .array xs, 0, p, hfit, _ => by simp [Value.Fits] at hfit
  | .array xs, d + 1, p, hfit, h => by
    simp only [resp3Bytes, Value.encode, encodeAll_data, data_headerOf] at h ⊢
    refine readAt_aggregate rfl rfl (by decide) hfit.1 (fun q hq => ?_) rfl h
    simpa using readMany_encode lim b xs d q [] hfit.2 hq
  | .set xs, 0, p, hfit, _ => by simp [Value.Fits] at hfit
  | .set xs, d + 1, p, hfit, h => by
    simp only [resp3Bytes, Value.encode, encodeAll_data, data_headerOf] at h ⊢
    refine readAt_aggregate rfl rfl (by decide) hfit.1 (fun q hq => ?_) rfl h
    simpa using readMany_encode lim b xs d q [] hfit.2 hq
  | .push xs, 0, p, hfit, _ => by simp [Value.Fits] at hfit
  | .push xs, d + 1, p, hfit, h => by
    simp only [resp3Bytes, Value.encode, encodeAll_data, data_headerOf] at h ⊢
    refine readAt_aggregate rfl rfl (by decide) hfit.1 (fun q hq => ?_) rfl h
    simpa using readMany_encode lim b xs d q [] hfit.2 hq
  | .map es, 0, p, hfit, _ => by simp [Value.Fits] at hfit
  | .map es, d + 1, p, hfit, h => by
    simp only [resp3Bytes, Value.encode, encodeEntries_data, data_headerOf] at h ⊢
    have hv : aggregate 37 (Value.flattenEach es) = .ok (.map es) := by
      simp [aggregate, pairUp_flattenEach]
    exact readAt_aggregate rfl rfl (by decide) hfit.1
      (fun q hq => by simpa using readMany_entries lim b es d q [] hfit.2 hq) hv h

theorem readMany_encode (lim : Limits) (b : ByteArray) :
    ∀ (xs : List Value) (d p : Nat) (acc : List Value), Value.FitsAll lim d xs →
      At b p (xs.flatMap resp3Bytes) →
      Value.readMany lim b d xs.length p acc = .done (acc.reverse ++ xs) (p + (xs.flatMap resp3Bytes).length)
  | [], d, p, acc, _, _ => by simp [Value.readMany]
  | x :: xs, d, p, acc, hfit, h => by
    rw [List.flatMap_cons, At.append] at h
    rw [List.length_cons, Value.readMany, readAt_encode lim b x d p hfit.1 h.1]
    simp only
    rw [readMany_encode lim b xs d _ (x :: acc) hfit.2 h.2]
    simp [Nat.add_assoc]

theorem readMany_entries (lim : Limits) (b : ByteArray) :
    ∀ (es : List (Value × Value)) (d p : Nat) (acc : List Value), Value.FitsEntries lim d es →
      At b p ((Value.flattenEach es).flatMap resp3Bytes) →
      Value.readMany lim b d (2 * es.length) p acc =
        .done (acc.reverse ++ Value.flattenEach es) (p + ((Value.flattenEach es).flatMap resp3Bytes).length)
  | [], d, p, acc, _, _ => by simp [Value.readMany, Value.flattenEach]
  | (k, v) :: es, d, p, acc, hfit, h => by
    simp only [Value.flattenEach, List.flatMap_cons, At.append] at h
    rw [show 2 * ((k, v) :: es).length = 2 * es.length + 1 + 1 by simp; omega, Value.readMany,
      readAt_encode lim b k d p hfit.1 h.1]
    simp only
    rw [Value.readMany, readAt_encode lim b v d _ hfit.2.1 h.2.1]
    simp only
    rw [readMany_entries lim b es d _ (v :: k :: acc) hfit.2.2 h.2.2]
    simp [Value.flattenEach, Nat.add_assoc]
end

/-- The reader reads back every value within its limits, wherever it starts and whatever follows. -/
theorem Value.read_encode (lim : Limits) (pre post : ByteArray) (v : Value)
    (h : v.Fits lim lim.depth_max) :
    Value.read lim (pre ++ v.encode .resp3 ++ post) pre.size =
      .done v (pre.size + (v.encode .resp3).size) := by
  have := readAt_encode lim _ v lim.depth_max pre.size h (At.whole pre _ post)
  simpa [Value.read] using this

/-! ## RESP2 -/

mutual
/-- `v` is a value RESP2 has. -/
def Value.Resp2 : Value → Prop
  | .simple _ | .error _ | .int _ | .bulk _ | .null => True
  | .array xs => Value.Resp2All xs
  | _ => False

def Value.Resp2All : List Value → Prop
  | [] => True
  | x :: xs => Value.Resp2 x ∧ Value.Resp2All xs
end

/-- The bytes `v` is written as in RESP2. -/
abbrev resp2Bytes (v : Value) : List UInt8 := (v.encode .resp2).data.toList

mutual
theorem readAt_encode2 (lim : Limits) (b : ByteArray) :
    ∀ (v : Value) (d p : Nat), v.Resp2 → v.Fits lim d → At b p (resp2Bytes v) →
      Value.readAt lim b d p = .done v (p + (resp2Bytes v).length)
  | .simple s, d, p, _, hfit, h => readAt_encode lim b (.simple s) d p hfit h
  | .error s, d, p, _, hfit, h => readAt_encode lim b (.error s) d p hfit h
  | .int n, d, p, _, hfit, h => readAt_encode lim b (.int n) d p hfit h
  | .bulk data, d, p, _, hfit, h => readAt_encode lim b (.bulk data) d p hfit h
  | .null, d, p, _, _, h => by
    simp only [resp2Bytes, Value.encode, data_lineOf] at h ⊢
    rw [List.cons_append, At.cons] at h
    rw [Value.readAt]
    have hline := line_at (b := b) (p := p + 1) (l := [45, 49]) (by decide) h.2
    have hcount := readCount_neg_one (Digits.digits 10 lim.bulk_max_bytes).length
      (List.length_pos_iff.mpr (digits_ne_nil lim.bulk_max_bytes))
    simp only [h.1, show isLineType 36 = false by rfl, Bool.false_eq_true, ↓reduceIte, true_or,
      hline, hcount]
    simp
  | .array xs, 0, p, _, hfit, _ => by simp [Value.Fits] at hfit
  | .array xs, d + 1, p, hr, hfit, h => by
    simp only [resp2Bytes, Value.encode, encodeAll_data, data_headerOf] at h ⊢
    refine readAt_aggregate rfl rfl (by decide) hfit.1 (fun q hq => ?_) rfl h
    simpa using readMany_encode2 lim b xs d q [] hr hfit.2 hq
  | .double _, _, _, hr, _, _ | .bool _, _, _, hr, _, _ | .bigNumber _, _, _, hr, _, _
  | .verbatim _ _, _, _, hr, _, _ | .map _, _, _, hr, _, _ | .set _, _, _, hr, _, _
  | .push _, _, _, hr, _, _ => by simp [Value.Resp2] at hr

theorem readMany_encode2 (lim : Limits) (b : ByteArray) :
    ∀ (xs : List Value) (d p : Nat) (acc : List Value), Value.Resp2All xs →
      Value.FitsAll lim d xs → At b p (xs.flatMap resp2Bytes) →
      Value.readMany lim b d xs.length p acc = .done (acc.reverse ++ xs) (p + (xs.flatMap resp2Bytes).length)
  | [], d, p, acc, _, _, _ => by simp [Value.readMany]
  | x :: xs, d, p, acc, hr, hfit, h => by
    rw [List.flatMap_cons, At.append] at h
    rw [List.length_cons, Value.readMany, readAt_encode2 lim b x d p hr.1 hfit.1 h.1]
    simp only
    rw [readMany_encode2 lim b xs d _ (x :: acc) hr.2 hfit.2 h.2]
    simp [Nat.add_assoc]
end

/-- The same for a value RESP2 has, written in RESP2. -/
theorem Value.read_encode_resp2 (lim : Limits) (pre post : ByteArray) (v : Value)
    (hr : v.Resp2) (h : v.Fits lim lim.depth_max) :
    Value.read lim (pre ++ v.encode .resp2 ++ post) pre.size =
      .done v (pre.size + (v.encode .resp2).size) := by
  have := readAt_encode2 lim _ v lim.depth_max pre.size hr h (At.whole pre _ post)
  simpa [Value.read] using this

end Lanes.Redis
