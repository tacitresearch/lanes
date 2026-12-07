/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
Numbers written in a base up to 16, most significant digit first: as few digits as it takes
(`digits`, never a leading zero) or a fixed number of them (`split`), and read back (`join`,
`ofChars?`). The text formats in `Lanes/Data/` write and read their numbers through these.
Bytes are written in hex, two lowercase digits each, and read back (`Bytes.unhex?_hex`).
-/

@[expose] public section

namespace Lanes.Digits

def join (b : Nat) (ds : List Nat) : Nat := ds.foldl (fun acc d => acc * b + d) 0

theorem foldl_join (b a : Nat) (ds : List Nat) :
    ds.foldl (fun acc d => acc * b + d) a = a * b ^ ds.length + join b ds := by
  induction ds generalizing a with
  | nil => simp [join]
  | cons d ds ih =>
    simp only [List.foldl_cons, join, List.length_cons] at ih ⊢
    rw [ih, ih (0 * b + d), Nat.pow_succ]
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm b, Nat.add_assoc]

theorem join_cons (b d : Nat) (ds : List Nat) : join b (d :: ds) = d * b ^ ds.length + join b ds := by
  simp only [join, List.foldl_cons, Nat.zero_mul, Nat.zero_add]
  exact foldl_join b d ds

theorem join_append (b : Nat) (ds : List Nat) (d : Nat) : join b (ds ++ [d]) = join b ds * b + d := by
  simp [join, List.foldl_append]

theorem join_lt {b : Nat} {ds : List Nat} (h : ∀ d ∈ ds, d < b) : join b ds < b ^ ds.length := by
  induction ds with
  | nil => simp [join]
  | cons d ds ih =>
    rw [join_cons, List.length_cons, Nat.pow_succ]
    have hd := h d (by simp)
    have := ih fun x hx => h x (by simp [hx])
    have : d * b ^ ds.length + b ^ ds.length ≤ b ^ ds.length * b := by
      rw [Nat.mul_comm (b ^ ds.length) b, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hd
    omega

/-- The last `width` digits of `n`. -/
def split (b : Nat) : (width : Nat) → Nat → List Nat
  | 0, _ => []
  | w + 1, n => split b w (n / b) ++ [n % b]

theorem length_split (b w n : Nat) : (split b w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [split, ih]

theorem join_split (b w n : Nat) : join b (split b w n) = n % b ^ w := by
  induction w generalizing n with
  | zero => simp [split, join, Nat.mod_one]
  | succ w ih =>
    rw [split, join_append, ih, Nat.pow_succ, Nat.mul_comm (b ^ w) b, Nat.mod_mul]
    rw [Nat.mul_comm b]; omega

theorem split_add (b w k n : Nat) : split b (w + k) n = split b w (n / b ^ k) ++ split b k n := by
  induction k generalizing n with
  | zero => simp [split]
  | succ k ih =>
    rw [← Nat.add_assoc, split, ih, split, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm b,
      List.append_assoc]

private theorem split_join_reverse {b : Nat} {rs : List Nat} (h : ∀ d ∈ rs, d < b) :
    split b rs.length (join b rs.reverse) = rs.reverse := by
  induction rs with
  | nil => rfl
  | cons d rs ih =>
    have hd : d < b := h d (by simp)
    have hb : 0 < b := by omega
    have h1 : (join b rs.reverse * b + d) / b = join b rs.reverse := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hd, Nat.zero_add]
    have h2 : (join b rs.reverse * b + d) % b = d := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
    rw [List.length_cons, List.reverse_cons, split, join_append, h1, h2,
      ih fun x hx => h x (by simp [hx])]

theorem split_join {b : Nat} {ds : List Nat} (h : ∀ d ∈ ds, d < b) :
    split b ds.length (join b ds) = ds := by
  simpa using split_join_reverse (b := b) (rs := ds.reverse) (by simpa using h)

theorem lt_of_mem_split {b w n d : Nat} (hb : 0 < b) (h : d ∈ split b w n) : d < b := by
  induction w generalizing n with
  | zero => cases h
  | succ w ih =>
    simp only [split, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact ih h
    · exact Nat.mod_lt _ hb

/-- `n` in base `b`, in as few digits as it takes. -/
def digits (b n : Nat) : List Nat :=
  if _h : n < b ∨ b ≤ 1 then [n] else digits b (n / b) ++ [n % b]
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

theorem join_digits {b : Nat} (n : Nat) : join b (digits b n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [digits]
    split
    · simp [join]
    · rw [join_append, ih (n / b) (Nat.div_lt_self (by omega) (by omega))]
      exact Nat.div_add_mod' n b

theorem lt_of_mem_digits {b n d : Nat} (hb : 2 ≤ b) (h : d ∈ digits b n) : d < b := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [digits] at h
    split at h
    · simp only [List.mem_singleton] at h; omega
    · simp only [List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · exact ih (n / b) (Nat.div_lt_self (by omega) (by omega)) h
      · exact Nat.mod_lt _ (by omega)

theorem head_digits {b n d : Nat} (hb : 2 ≤ b) (h : (digits b n).head? = some d) (hd : d = 0) :
    n = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [digits] at h
    split at h
    · simp_all
    · rename_i hn
      have hne : digits b (n / b) ≠ [] := by rw [digits]; split <;> simp
      obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
      rw [hx, List.cons_append, List.head?_cons, Option.some.injEq] at h
      have := ih (n / b) (Nat.div_lt_self (by omega) (by omega)) (by rw [hx, h]; rfl)
      have := Nat.div_pos (show b ≤ n by omega) (show 0 < b by omega)
      omega

theorem length_digits_le {b n k : Nat} (hb : 2 ≤ b) (hk : 1 ≤ k) (h : n < b ^ k) :
    (digits b n).length ≤ k := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    rw [digits]
    split
    · simpa using hk
    · rename_i hn
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hk' : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp at h; omega
        · exact hpos
      have : n / b < b ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; rwa [← Nat.pow_succ]
      simpa using ih (n / b) (Nat.div_lt_self (by omega) (by omega)) hk' this

def char (d : Nat) : Char := if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

/-- Hex digits are read in either case. -/
def valueOf (c : Char) : Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then c.toNat - 48
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then c.toNat - 87
  else if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then c.toNat - 55
  else 16

def value? (b : Nat) (c : Char) : Option Nat := if valueOf c < b then some (valueOf c) else none

theorem value?_char {b d : Nat} (hb : b ≤ 16) (hd : d < b) : value? b (char d) = some d := by
  have : ∀ b, b ≤ 16 → ∀ d, d < b → value? b (char d) = some d := by decide
  exact this b hb d hd

theorem value?_lt {b : Nat} {c : Char} {v : Nat} (h : value? b c = some v) : v < b := by
  unfold value? at h
  split at h
  · simp only [Option.some.injEq] at h; omega
  · cases h

/-- What `char` writes: a lowercase hex digit. -/
def lower : List Char := "0123456789abcdef".toList

theorem char_mem_lower {d : Nat} (hd : d < 16) : char d ∈ lower := by
  have : ∀ d, d < 16 → char d ∈ lower := by decide
  exact this d hd

def valuesGo (b : Nat) (acc : List Nat) : List Char → Option (List Nat)
  | [] => some acc.reverse
  | c :: cs =>
    match value? b c with
    | some d => valuesGo b (d :: acc) cs
    | none => none

def values? (b : Nat) (cs : List Char) : Option (List Nat) := valuesGo b [] cs

theorem valuesGo_acc (b : Nat) (acc : List Nat) (cs : List Char) :
    valuesGo b acc cs = (valuesGo b [] cs).map (acc.reverse ++ ·) := by
  induction cs generalizing acc with
  | nil => simp [valuesGo]
  | cons c cs ih =>
    simp only [valuesGo]
    cases value? b c with
    | none => rfl
    | some d =>
      dsimp only
      rw [ih (d :: acc), ih [d]]
      simp [Option.map_map, Function.comp_def, List.append_assoc]

@[simp] theorem values?_nil (b : Nat) : values? b [] = some [] := rfl

theorem values?_cons (b : Nat) (c : Char) (cs : List Char) :
    values? b (c :: cs) = do return (← value? b c) :: (← values? b cs) := by
  simp only [values?, valuesGo, Option.bind_eq_bind, pure]
  cases value? b c with
  | none => rfl
  | some d =>
    dsimp only
    rw [valuesGo_acc]
    cases valuesGo b [] cs <;> simp

theorem values?_map_char {b : Nat} (hb : b ≤ 16) {ds : List Nat} (h : ∀ d ∈ ds, d < b) :
    values? b (ds.map char) = some ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp [values?_cons, value?_char hb (h d (by simp)), ih fun x hx => h x (by simp [hx])]

theorem lt_of_values? {b : Nat} {cs : List Char} {ds : List Nat} (h : values? b cs = some ds) :
    ∀ d ∈ ds, d < b := by
  induction cs generalizing ds with
  | nil => cases h; simp
  | cons c cs ih =>
    rw [values?_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨v, hv, vs, hvs, rfl⟩ := h
    intro d hd
    simp only [List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact value?_lt hv
    · exact ih hvs d hd

theorem length_values? {b : Nat} {cs : List Char} {ds : List Nat} (h : values? b cs = some ds) :
    ds.length = cs.length := by
  induction cs generalizing ds with
  | nil => cases h; rfl
  | cons c cs ih =>
    rw [values?_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨v, hv, vs, hvs, rfl⟩ := h
    simp [ih hvs]

def ofChars? (b : Nat) (cs : List Char) : Option Nat := (values? b cs).map (join b)

/-- `ofChars?` refusing inputs longer than `maxDigits` before `join`, preventing bignum DoS on
untrusted input. -/
def ofCharsBounded? (b maxDigits : Nat) (cs : List Char) : Option Nat :=
  if cs.length ≤ maxDigits then ofChars? b cs else none

/-- `n` in base `b` with no leading zero, in lowercase. -/
def toChars (b n : Nat) : List Char := (digits b n).map char

theorem ofChars?_toChars {b : Nat} (hb : 2 ≤ b) (hb' : b ≤ 16) (n : Nat) :
    ofChars? b (toChars b n) = some n := by
  simp [ofChars?, toChars, values?_map_char hb' fun d hd => lt_of_mem_digits hb hd, join_digits]

theorem ofCharsBounded?_toChars {b maxDigits : Nat} (hb : 2 ≤ b) (hb' : b ≤ 16) {n : Nat}
    (hlen : (toChars b n).length ≤ maxDigits) :
    ofCharsBounded? b maxDigits (toChars b n) = some n := by
  simp [ofCharsBounded?, hlen, ofChars?_toChars hb hb']

theorem mem_toChars {b n : Nat} {c : Char} (hb : 2 ≤ b) (hb' : b ≤ 16) (h : c ∈ toChars b n) :
    c ∈ lower := by
  simp only [toChars, List.mem_map] at h
  obtain ⟨d, hd, rfl⟩ := h
  exact char_mem_lower (by have := lt_of_mem_digits hb hd; omega)

theorem toChars_ne_nil (b n : Nat) : toChars b n ≠ [] := by
  rw [toChars, digits]; split <;> simp

theorem length_toChars_le {b n k : Nat} (hb : 2 ≤ b) (hk : 1 ≤ k) (h : n < b ^ k) :
    (toChars b n).length ≤ k := by
  simpa [toChars] using length_digits_le hb hk h

theorem char_eq_zero {d : Nat} (hd : d < 16) (h : char d = '0') : d = 0 := by
  have : ∀ d, d < 16 → char d = '0' → d = 0 := by decide
  exact this d hd h

/-- No leading zero (RFC 5952 §4.1): a number other than zero does not start with `0`. -/
theorem head_toChars {b n : Nat} (hb : 2 ≤ b) (hb' : b ≤ 16) (h : (toChars b n).head? = some '0') :
    n = 0 := by
  simp only [toChars, List.head?_map, Option.map_eq_some_iff] at h
  obtain ⟨d, hd, hc⟩ := h
  have hlt := lt_of_mem_digits hb (List.mem_of_head? hd)
  exact head_digits hb hd (char_eq_zero (by omega) hc)

/-- `n` in exactly `width` digits, zeros in front. -/
def fixed (b width n : Nat) : List Char := (split b width n).map char

theorem length_fixed (b w n : Nat) : (fixed b w n).length = w := by
  simp [fixed, length_split]

theorem ofChars?_fixed {b : Nat} (hb : 0 < b) (hb' : b ≤ 16) (w n : Nat) :
    ofChars? b (fixed b w n) = some (n % b ^ w) := by
  simp [ofChars?, fixed, values?_map_char hb' fun d hd => lt_of_mem_split hb hd, join_split]

theorem ofChars?_lt {b : Nat} {cs : List Char} {n : Nat} (h : ofChars? b cs = some n) :
    n < b ^ cs.length := by
  simp only [ofChars?, Option.map_eq_some_iff] at h
  obtain ⟨ds, hds, rfl⟩ := h
  rw [← length_values? hds]
  exact join_lt (lt_of_values? hds)

theorem values?_append (b : Nat) (xs ys : List Char) :
    values? b (xs ++ ys) = (values? b xs).bind fun ds => (values? b ys).map (ds ++ ·) := by
  induction xs with
  | nil => simp [values?_nil]
  | cons c cs ih =>
    simp only [List.cons_append, values?_cons, ih, Option.bind_eq_bind, pure]
    cases value? b c <;> cases values? b cs <;> cases values? b ys <;> rfl

/-- A zero in front changes nothing. -/
theorem ofChars?_cons_zero {b : Nat} (hb : 0 < b) (cs : List Char) :
    ofChars? b ('0' :: cs) = ofChars? b cs := by
  have h0 : value? b '0' = some 0 := by simp [value?, valueOf, hb]
  simp only [ofChars?, values?_cons, h0, Option.bind_eq_bind, pure, Option.bind_some]
  cases values? b cs <;> simp [join_cons]

/-- A zero at the end multiplies by the base. -/
theorem ofChars?_append_zero {b : Nat} (hb : 0 < b) (cs : List Char) :
    ofChars? b (cs ++ ['0']) = (ofChars? b cs).map (· * b) := by
  have h0 : values? b ['0'] = some [0] := by simp [values?_cons, values?_nil, value?, valueOf, hb]
  simp only [ofChars?, values?_append, h0]
  cases values? b cs <;> simp [join_append]

/-- Whether `cs` is a canonical base-10 numeral (nonempty ASCII digits, no leading `'0'` except
`"0"` itself). Checked in O(n) without constructing a bignum. -/
def canonicalDec : List Char → Bool
  | [] => false
  | [c] => '0' ≤ c && c ≤ '9'
  | c :: cs => ('1' ≤ c && c ≤ '9') && cs.all fun d => '0' ≤ d && d ≤ '9'

/-- Lexicographical comparison of equal-length ASCII digit lists. -/
private def ltChars : List Char → List Char → Bool
  | a :: as, b :: bs => if a == b then ltChars as bs else a < b
  | _, _ => false

/-- Whether `now < n` where `cs` is the canonical decimal text of `n`, in O(len) without
constructing a bignum. -/
@[no_expose] def ltDec (now : Nat) (cs : List Char) : Bool :=
  let a := toChars 10 now
  a.length < cs.length || (a.length == cs.length && ltChars a cs)

private theorem char_lt_iff {a b : Nat} (ha : a < 10) (hb : b < 10) :
    decide (char a < char b) = true ↔ a < b := by
  have : ∀ a, a < 10 → ∀ b, b < 10 → (decide (char a < char b) = true ↔ a < b) := by decide
  exact this a ha b hb

private theorem char_inj_dec {a b : Nat} (ha : a < 10) (hb : b < 10) :
    char a = char b ↔ a = b := by
  have : ∀ a, a < 10 → ∀ b, b < 10 → (char a = char b ↔ a = b) := by decide
  exact this a ha b hb

private theorem ltChars_map_char : ∀ {as bs : List Nat},
    as.length = bs.length → (∀ d ∈ as, d < 10) → (∀ d ∈ bs, d < 10) →
    (ltChars (as.map char) (bs.map char) = true ↔ join 10 as < join 10 bs)
  | [], [], _, _, _ => by simp [ltChars, join]
  | a :: as, b :: bs, hlen, ha, hb => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have ha0 : a < 10 := ha a (by simp)
    have hb0 : b < 10 := hb b (by simp)
    have has : ∀ d ∈ as, d < 10 := fun d hd => ha d (by simp [hd])
    have hbs : ∀ d ∈ bs, d < 10 := fun d hd => hb d (by simp [hd])
    simp only [List.map_cons, ltChars, beq_iff_eq, char_inj_dec ha0 hb0, join_cons, hlen]
    by_cases heq : a = b
    · subst heq
      simp only [↓reduceIte, Nat.add_lt_add_iff_left]
      exact ltChars_map_char hlen has hbs
    · simp only [heq, ↓reduceIte, char_lt_iff ha0 hb0]
      have hja := join_lt has
      have hjb := join_lt hbs
      rw [hlen] at hja
      constructor
      · intro hlt
        have hmul : (a + 1) * 10 ^ bs.length ≤ b * 10 ^ bs.length :=
          Nat.mul_le_mul_right _ hlt
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      · intro hlt
        rcases Nat.lt_or_ge a b with hab | hge
        · exact hab
        · have hgt : b < a := by omega
          have hmul : (b + 1) * 10 ^ bs.length ≤ a * 10 ^ bs.length :=
            Nat.mul_le_mul_right _ hgt
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega

private theorem pow_le_of_digits_len {n : Nat} (h : 1 < (digits 10 n).length) :
    10 ^ ((digits 10 n).length - 1) ≤ n := by
  have hne : digits 10 n ≠ [] := by rw [digits]; split <;> simp
  obtain ⟨d, ds, hds⟩ := List.exists_cons_of_ne_nil hne
  have hd0 : d ≠ 0 := by
    intro h0
    have hn0 := head_digits (b := 10) (by decide) (by rw [hds]; rfl) h0
    subst hn0
    simp [digits] at hds
    obtain ⟨rfl, rfl⟩ := hds
    simp [digits] at h
  have hj := join_digits (b := 10) n
  rw [hds, join_cons] at hj
  rw [hds]
  simp only [List.length_cons, Nat.add_sub_cancel]
  have : 1 * 10 ^ ds.length ≤ d * 10 ^ ds.length := Nat.mul_le_mul_right _ (by omega)
  omega

theorem ltDec_toChars (a b : Nat) : ltDec a (toChars 10 b) = decide (a < b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [ltDec, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  have ha : ∀ d ∈ digits 10 a, d < 10 := fun _ hd => lt_of_mem_digits (b := 10) (by decide) hd
  have hb : ∀ d ∈ digits 10 b, d < 10 := fun _ hd => lt_of_mem_digits (b := 10) (by decide) hd
  have hja := join_digits (b := 10) a
  have hjb := join_digits (b := 10) b
  have hltA : a < 10 ^ (digits 10 a).length := by have := join_lt ha; omega
  have hltB : b < 10 ^ (digits 10 b).length := by have := join_lt hb; omega
  have hlenA : (toChars 10 a).length = (digits 10 a).length := List.length_map _
  have hlenB : (toChars 10 b).length = (digits 10 b).length := List.length_map _
  have hposA : 0 < (digits 10 a).length := List.length_pos_iff.mpr (by rw [digits]; split <;> simp)
  have hposB : 0 < (digits 10 b).length := List.length_pos_iff.mpr (by rw [digits]; split <;> simp)
  constructor
  · rintro (h | ⟨hlen, hlt⟩)
    · rw [hlenA, hlenB] at h
      have hge := pow_le_of_digits_len (n := b) (by omega)
      have hpow : 10 ^ (digits 10 a).length ≤ 10 ^ ((digits 10 b).length - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · rw [hlenA, hlenB] at hlen
      have := (ltChars_map_char hlen ha hb).mp hlt
      omega
  · intro hab
    by_cases hlt : (digits 10 a).length < (digits 10 b).length
    · left; omega
    · by_cases heq : (digits 10 a).length = (digits 10 b).length
      · right
        refine ⟨by omega, (ltChars_map_char heq ha hb).mpr (by omega)⟩
      · exfalso
        have hgt : (digits 10 b).length < (digits 10 a).length := by omega
        have hge := pow_le_of_digits_len (n := a) (by omega)
        have hpow : 10 ^ (digits 10 b).length ≤ 10 ^ ((digits 10 a).length - 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega

theorem canonicalDec_toChars (n : Nat) : canonicalDec (toChars 10 n) = true := by
  have hne := toChars_ne_nil 10 n
  obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil hne
  have hall : ∀ ch ∈ c :: cs, '0' ≤ ch ∧ ch ≤ '9' := by
    intro ch hch
    rw [← hcs] at hch
    simp only [toChars, List.mem_map] at hch
    obtain ⟨d, hd, rfl⟩ := hch
    have hlt := lt_of_mem_digits (b := 10) (by decide) hd
    have : ∀ d, d < 10 → ('0' ≤ char d ∧ char d ≤ '9') := by decide
    exact this d hlt
  rw [hcs]
  cases cs with
  | nil =>
    have hc := hall c (by simp)
    simp [canonicalDec, hc.1, hc.2]
  | cons c2 rest =>
    have hc0 : c ≠ '0' := by
      intro h0
      subst h0
      have hn0 := head_toChars (b := 10) (by decide) (by decide) (by rw [hcs]; rfl)
      subst hn0
      simp [toChars, digits] at hcs
    have hc := hall c (by simp)
    have h1 : '1' ≤ c ∧ c ≤ '9' := by
      simp only [Char.le_def, UInt32.le_iff_toNat_le] at hc ⊢
      have hne' : c.val.toNat ≠ ('0' : Char).val.toNat := fun e => hc0 (Char.ext (UInt32.toNat_inj.mp e))
      have h0v : ('0' : Char).val.toNat = 48 := rfl
      have h1v : ('1' : Char).val.toNat = 49 := rfl
      omega
    simp only [canonicalDec, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨h1, fun d hd => hall d (by simp [hd])⟩

private theorem digits_join_rev {rs : List Nat} (hne : rs ≠ [])
    (hlast : rs.getLast? ≠ some 0) (hlt : ∀ d ∈ rs, d < 10) :
    digits 10 (join 10 rs.reverse) = rs.reverse := by
  induction rs with
  | nil => exact absurd rfl hne
  | cons d pre ih =>
    cases pre with
    | nil =>
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, join, List.foldl_cons,
        List.foldl_nil, Nat.zero_mul, Nat.zero_add]
      have hd := hlt d (by simp)
      rw [digits, dite_eq_left (Or.inl hd)]
    | cons p ps =>
      have hd : d < 10 := hlt d (by simp)
      have hpre : ∀ x ∈ p :: ps, x < 10 := fun x hx => hlt x (by simp [hx])
      have hpreLast : (p :: ps).getLast? ≠ some 0 := by simpa using hlast
      have hrevNe : (p :: ps).reverse ≠ [] := by simp
      obtain ⟨h0, hs, hrev⟩ := List.exists_cons_of_ne_nil hrevNe
      have hh0 : h0 ≠ 0 := by
        intro hz
        subst hz
        have : (p :: ps).getLast? = some 0 := by
          rw [← List.head?_reverse, hrev]; rfl
        exact hpreLast this
      have hpos : 0 < join 10 (p :: ps).reverse := by
        rw [hrev, join_cons]
        have : 1 ≤ 10 ^ hs.length := Nat.one_le_pow _ _ (by decide)
        have : 1 * 10 ^ hs.length ≤ h0 * 10 ^ hs.length := Nat.mul_le_mul_right _ (by omega)
        omega
      rw [List.reverse_cons, join_append, digits, dite_eq_right (by omega)]
      have hdiv : (join 10 (p :: ps).reverse * 10 + d) / 10 = join 10 (p :: ps).reverse := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hd, Nat.zero_add]
      have hmod : (join 10 (p :: ps).reverse * 10 + d) % 10 = d := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
      rw [hdiv, hmod, ih (by simp) hpreLast hpre]

private theorem dec_char_roundtrip {ch : Char} (hlo : '0' ≤ ch) (hhi : ch ≤ '9') :
    valueOf ch < 10 ∧ char (valueOf ch) = ch := by
  have h1 : 48 ≤ ch.toNat ∧ ch.toNat < 58 := by
    simp only [Char.le_def, UInt32.le_iff_toNat_le, Char.toNat] at hlo hhi ⊢
    have h0v : ('0' : Char).val.toNat = 48 := rfl
    have h9v : ('9' : Char).val.toNat = 57 := rfl
    exact ⟨by omega, by omega⟩
  have hdec : ∀ n, n < 58 → 48 ≤ n →
      valueOf (Char.ofNat n) < 10 ∧ char (valueOf (Char.ofNat n)) = Char.ofNat n := by decide
  have h := hdec ch.toNat h1.2 h1.1
  rwa [Char.ofNat_toNat] at h

theorem exists_toChars_of_canonicalDec {cs : List Char} (h : canonicalDec cs = true) :
    ∃ n, toChars 10 n = cs := by
  cases cs with
  | nil => simp [canonicalDec] at h
  | cons c rest =>
    cases rest with
    | nil =>
      simp only [canonicalDec, Bool.and_eq_true, decide_eq_true_eq] at h
      have ⟨hlt, hch⟩ := dec_char_roundtrip h.1 h.2
      refine ⟨valueOf c, ?_⟩
      rw [toChars, digits, dite_eq_left (Or.inl hlt)]
      simp [hch]
    | cons c2 tail =>
      simp only [canonicalDec, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      have hc0 : '0' ≤ c ∧ c ≤ '9' := by
        simp only [Char.le_def, UInt32.le_iff_toNat_le] at h ⊢
        have h0v : ('0' : Char).val.toNat = 48 := rfl
        have h1v : ('1' : Char).val.toNat = 49 := rfl
        omega
      let ds := (c :: c2 :: tail).map valueOf
      have hds_lt : ∀ d ∈ ds, d < 10 := by
        intro d hd
        simp only [ds, List.mem_map] at hd
        obtain ⟨ch, hch, rfl⟩ := hd
        rcases List.mem_cons.mp hch with rfl | hch
        · exact (dec_char_roundtrip hc0.1 hc0.2).1
        · exact (dec_char_roundtrip (h.2 ch hch).1 (h.2 ch hch).2).1
      have hlast : ds.reverse.getLast? ≠ some 0 := by
        rw [List.getLast?_reverse]
        simp only [ds, List.map_cons, List.head?_cons, ne_eq, Option.some.injEq]
        simp only [valueOf, Char.le_def, UInt32.le_iff_toNat_le, Char.toNat] at h ⊢
        have h1v : ('1' : Char).val.toNat = 49 := rfl
        have h9v : ('9' : Char).val.toNat = 57 := rfl
        rw [ite_eq_left (by omega)]
        omega
      refine ⟨join 10 ds, ?_⟩
      have hdig := digits_join_rev (rs := ds.reverse) (by simp [ds]) hlast (by simpa using hds_lt)
      simp only [List.reverse_reverse] at hdig
      rw [toChars, hdig]
      simp only [ds, List.map_map]
      conv => rhs; rw [← List.map_id (c :: c2 :: tail)]
      apply List.map_congr_left
      intro ch hch
      rcases List.mem_cons.mp hch with rfl | hch
      · exact (dec_char_roundtrip hc0.1 hc0.2).2
      · exact (dec_char_roundtrip (h.2 ch hch).1 (h.2 ch hch).2).2

end Lanes.Digits

namespace Lanes.Bytes

def hex (bytes : ByteArray) : String :=
  String.ofList (bytes.data.toList.flatMap fun (b : UInt8) =>
    [Digits.char (b.toNat / 16), Digits.char (b.toNat % 16)])

private def nibble? (c : Char) : Option UInt8 :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48).toUInt8
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87).toUInt8
  else none

private def unhexListGo (acc : List UInt8) : List Char → Option (List UInt8)
  | [] => some acc.reverse
  | hi :: lo :: rest =>
    match nibble? hi, nibble? lo with
    | some h, some l => unhexListGo ((h <<< 4 ||| l) :: acc) rest
    | _, _ => none
  | [_] => none

private def unhexList (cs : List Char) : Option (List UInt8) := unhexListGo [] cs

/-- Lowercase hex only, so that one byte string has one spelling. -/
@[no_expose] def unhex? (s : String) : Option ByteArray :=
  (unhexList s.toList).map fun bytes => ⟨bytes.toArray⟩

private theorem nibbles : ∀ b : UInt8, nibble? (Digits.char (b.toNat / 16)) = some (b >>> 4)
    ∧ nibble? (Digits.char (b.toNat % 16)) = some (b &&& 15) ∧ ((b >>> 4) <<< 4 ||| (b &&& 15)) = b := by
  decide

private theorem unhexListGo_hex (acc bytes : List UInt8) :
    unhexListGo acc (bytes.flatMap fun (b : UInt8) =>
      [Digits.char (b.toNat / 16), Digits.char (b.toNat % 16)]) = some (acc.reverse ++ bytes) := by
  induction bytes generalizing acc with
  | nil => simp [unhexListGo]
  | cons b bytes ih =>
    obtain ⟨hi, lo, joined⟩ := nibbles b
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, unhexListGo, hi, lo, joined]
    rw [ih (b :: acc)]
    simp [List.append_assoc]

private theorem unhexList_hex (bytes : List UInt8) :
    unhexList (bytes.flatMap fun (b : UInt8) =>
      [Digits.char (b.toNat / 16), Digits.char (b.toNat % 16)]) = some bytes := by
  simpa [unhexList] using unhexListGo_hex [] bytes

theorem unhex?_hex (bytes : ByteArray) : unhex? (hex bytes) = some bytes := by
  simp [unhex?, hex, unhexList_hex]

end Lanes.Bytes
