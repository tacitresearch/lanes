/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Unicode.Normalize
public import Lanes.Proof.List.Basic

/-!
A normal form is its own normal form: `nfd_nfd`, `nfc_nfc`, `nfd_nfc` and `nfc_nfd`, for every
text. They rest on what `Normalization` carries about its tables (`whole`, `jamo`, `composite`),
on Hangul's arithmetic, and on `ordered`, canonical order as a function of the text, which
`decomposed` computes (`decomposed_eq`). Composition does not change what a text in NFD
decomposes to (`decomposed_composed`): `Composed` is what `composeStep` keeps true.

Its own root: `import Lanes.Lib.Unicode.NormalizeSound`.
-/

public section

namespace Lanes.Unicode

theorem toNat_ofNat_of_lt {n : Nat} (h : n < 0xD800) : (Char.ofNat n).toNat = n := by
  have valid : n.isValidChar := .inl h
  simp [Char.ofNat, valid, Char.ofNatAux, Char.toNat]

namespace Hangul

theorem jamo_of_bounds {c : Char} (lower : 0x1100 ≤ c.toNat) (upper : c.toNat < 0x11C3) :
    jamo c.toNat := by
  simp only [jamo, Bool.and_eq_true, decide_eq_true_eq, leadBase, trailBase, trailCount]
  omega

theorem jamo_ofNat {n : Nat} (lower : 0x1100 ≤ n) (upper : n < 0x11C3) :
    jamo (Char.ofNat n).toNat :=
  jamo_of_bounds (by rw [toNat_ofNat_of_lt (by omega)]; exact lower)
    (by rw [toNat_ofNat_of_lt (by omega)]; exact upper)

theorem jamo_of_mem_decompose? {c d : Char} {parts : List Char}
    (h : decompose? c = some parts) (hd : d ∈ parts) : jamo d.toNat := by
  simp only [decompose?, syllableBase, syllableCount, leadBase, leadCount, vowelBase, vowelCount,
    trailBase, trailCount, Nat.reduceMul] at h
  split at h
  · split at h
    · obtain rfl := Option.some.inj h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with hd | hd <;> exact hd ▸ jamo_ofNat (by omega) (by omega)
    · obtain rfl := Option.some.inj h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with hd | hd | hd <;> exact hd ▸ jamo_ofNat (by omega) (by omega)
  · cases h

/-- A syllable's lead and vowel, and its trail if it has one, in numbers. -/
theorem decompose?_syllable {c : Char} (lower : 0xAC00 ≤ c.toNat) (upper : c.toNat < 0xD7A4) :
    decompose? c = some (
      if (c.toNat - 0xAC00) % 28 = 0 then
        [Char.ofNat (0x1100 + (c.toNat - 0xAC00) / 588),
          Char.ofNat (0x1161 + (c.toNat - 0xAC00) % 588 / 28)]
      else
        [Char.ofNat (0x1100 + (c.toNat - 0xAC00) / 588),
          Char.ofNat (0x1161 + (c.toNat - 0xAC00) % 588 / 28),
          Char.ofNat (0x11A7 + (c.toNat - 0xAC00) % 28)]) := by
  have syllable : 0xAC00 ≤ c.toNat ∧ c.toNat - 0xAC00 < 11172 := by omega
  simp only [decompose?, syllableBase, syllableCount, leadBase, leadCount, vowelBase, vowelCount,
    trailBase, trailCount, Nat.reduceMul, syllable, and_self, ↓reduceIte]
  split <;> rfl

end Hangul

namespace Normalization

theorem decompose_jamo (t : Normalization) {c : Char} (h : Hangul.jamo c.toNat) :
    t.decompose c = [c] := by
  have bounds : 0x1100 ≤ c.toNat ∧ c.toNat < 0x11C3 := by
    simpa [Hangul.jamo, Hangul.leadBase, Hangul.trailBase, Hangul.trailCount] using h
  have above : ¬ c.toNat < firstDecomposition := by simp only [firstDecomposition]; omega
  have none : Hangul.decompose? c = none := by
    simp only [Hangul.decompose?, Hangul.syllableBase, ite_eq_right_iff]
    omega
  simp [decompose, decomposeWith, above, none, Std.HashMap.getD_eq_getD_getElem?, t.jamo _ h]

/-- No character of a decomposition decomposes. -/
theorem decompose_fixed (t : Normalization) {c d : Char} (h : d ∈ t.decompose c) :
    t.decompose d = [d] := by
  simp only [decompose, decomposeWith] at h
  split at h
  · next below =>
    obtain rfl : d = c := by simpa using h
    exact decompose_of_lt t below
  · next above =>
    split at h
    · next found => exact t.decompose_jamo (Hangul.jamo_of_mem_decompose? found h)
    · next found =>
      rw [Std.HashMap.getD_eq_getD_getElem?] at h
      cases lookup : t.decompositions[c.toNat]? with
      | none =>
        obtain rfl : d = c := by simpa [lookup] using h
        simp [decompose, decomposeWith, above, found, Std.HashMap.getD_eq_getD_getElem?, lookup]
      | some parts => exact t.whole _ _ lookup d (by simpa [lookup] using h)

theorem decompose_syllable (t : Normalization) {c : Char} (lower : 0xAC00 ≤ c.toNat)
    (upper : c.toNat < 0xD7A4) :
    t.decompose c =
      if (c.toNat - 0xAC00) % 28 = 0 then
        [Char.ofNat (0x1100 + (c.toNat - 0xAC00) / 588),
          Char.ofNat (0x1161 + (c.toNat - 0xAC00) % 588 / 28)]
      else
        [Char.ofNat (0x1100 + (c.toNat - 0xAC00) / 588),
          Char.ofNat (0x1161 + (c.toNat - 0xAC00) % 588 / 28),
          Char.ofNat (0x11A7 + (c.toNat - 0xAC00) % 28)] := by
  have above : ¬ c.toNat < firstDecomposition := by simp only [firstDecomposition]; omega
  simp only [decompose, decomposeWith, above, ↓reduceIte, Hangul.decompose?_syllable lower upper]

theorem decompose_hangul (t : Normalization) {first second syllable : Char}
    (h : Hangul.compose? first second = some syllable) :
    t.decompose syllable = t.decompose first ++ t.decompose second := by
  simp only [Hangul.compose?, Hangul.syllableBase, Hangul.syllableCount, Hangul.leadBase,
    Hangul.leadCount, Hangul.vowelBase, Hangul.vowelCount, Hangul.trailBase, Hangul.trailCount,
    Nat.reduceMul, Nat.reduceAdd] at h
  split at h
  · next bounds =>
    obtain rfl := Option.some.inj h
    generalize hn : 44032 + ((first.toNat - 4352) * 21 + (second.toNat - 4449)) * 28 = n
    have toNat := toNat_ofNat_of_lt (n := n) (by omega)
    have lead : 4352 + (n - 44032) / 588 = first.toNat := by omega
    have vowel : 4449 + (n - 44032) % 588 / 28 = second.toNat := by omega
    rw [t.decompose_jamo (c := first) (Hangul.jamo_of_bounds (by omega) (by omega)),
      t.decompose_jamo (c := second) (Hangul.jamo_of_bounds (by omega) (by omega)),
      t.decompose_syllable (by omega) (by omega), toNat]
    simp [show (n - 44032) % 28 = 0 by omega, lead, vowel]
  · split at h
    · next bounds =>
      obtain rfl := Option.some.inj h
      generalize hn : first.toNat + (second.toNat - 4519) = n
      have toNat := toNat_ofNat_of_lt (n := n) (by omega)
      have lead : (n - 44032) / 588 = (first.toNat - 44032) / 588 := by omega
      have vowel : (n - 44032) % 588 / 28 = (first.toNat - 44032) % 588 / 28 := by omega
      have trail : 4519 + (n - 44032) % 28 = second.toNat := by omega
      rw [t.decompose_jamo (c := second) (Hangul.jamo_of_bounds (by omega) (by omega)),
        t.decompose_syllable (c := first) (by omega) (by omega),
        t.decompose_syllable (by omega) (by omega), toNat]
      simp [show ¬ (n - 44032) % 28 = 0 by omega, bounds.2.2.1, lead, vowel, trail]
    · cases h

/-- A composite decomposes to what the two it composes from decompose to. -/
theorem decompose_composePair (t : Normalization) {first second composite : Char}
    (h : t.composePair first second = some composite) :
    t.decompose composite = t.decompose first ++ t.decompose second := by
  simp only [composePair] at h
  split at h
  · cases h
  · split at h
    · next found =>
      obtain rfl := Option.some.inj h
      exact t.decompose_hangul found
    · exact t.composite first second composite h

@[expose] def classLE (a b : Classed) : Bool := a.1 ≤ b.1

theorem classLE_trans (a b c : Classed) : classLE a b → classLE b c → classLE a c := by
  simp only [classLE, decide_eq_true_eq]; omega

theorem classLE_total (a b : Classed) : classLE a b || classLE b a := by
  simp only [classLE, Bool.or_eq_true, decide_eq_true_eq]; omega

/-- Canonical order as a function of the text: `pending` is the marks since the last starter. -/
def ordered : List Classed → List Classed → List Classed
  | pending, [] => pending.mergeSort classLE
  | pending, p :: rest =>
    if p.1 = 0 then pending.mergeSort classLE ++ p :: ordered [] rest
    else ordered (pending ++ [p]) rest

/-- Each mark is of a class no lower than the one before it, `prev` before the first. -/
def Rising : Nat → List Classed → Prop
  | _, [] => True
  | prev, p :: rest => (p.1 = 0 ∨ prev ≤ p.1) ∧ Rising p.1 rest

theorem Rising.of_pairwise {l : List Classed} (h : l.Pairwise fun a b => classLE a b) :
    Rising 0 l := by
  suffices ∀ prev, (∀ p ∈ l, prev ≤ p.1) → Rising prev l from this 0 fun _ _ => Nat.zero_le _
  induction l with
  | nil => intros; trivial
  | cons p rest ih =>
    intro prev hp
    have ⟨hrest, hpair⟩ := List.pairwise_cons.mp h
    exact ⟨.inr (hp p List.mem_cons_self),
      ih hpair _ fun q hq => by simpa [classLE] using hrest q hq⟩

theorem Rising.append_starter {prev : Nat} {l rest : List Classed} {p : Classed} (hp : p.1 = 0)
    (hl : Rising prev l) (hrest : Rising 0 rest) : Rising prev (l ++ p :: rest) := by
  induction l generalizing prev with
  | nil => exact ⟨.inl hp, hp ▸ hrest⟩
  | cons q l ih => exact ⟨hl.1, ih hl.2⟩

theorem Rising.of_append {prev : Nat} {l rest : List Classed} (h : Rising prev (l ++ rest)) :
    Rising prev l := by
  induction l generalizing prev with
  | nil => trivial
  | cons q l ih => exact ⟨h.1, ih h.2⟩

theorem Rising.getLast?_le {prev : Nat} {l : List Classed} {p x : Classed}
    (h : Rising prev (l ++ [p])) (hp : p.1 ≠ 0) (hx : l.getLast? = some x) : x.1 ≤ p.1 := by
  induction l generalizing prev with
  | nil => simp at hx
  | cons q l ih =>
    cases l with
    | nil =>
      obtain rfl : q = x := by simpa using hx
      exact h.2.1.resolve_left hp
    | cons r l => exact ih h.2 (by simpa using hx)

theorem ordered_rising (pending l : List Classed) : Rising 0 (ordered pending l) := by
  induction l generalizing pending with
  | nil => exact .of_pairwise (List.pairwise_mergeSort classLE_trans classLE_total _)
  | cons p rest ih =>
    rw [ordered]
    split
    · next hp =>
      exact .append_starter hp
        (.of_pairwise (List.pairwise_mergeSort classLE_trans classLE_total _)) (ih [])
    · exact ih _

/-- A text in canonical order is its own canonical order. -/
theorem ordered_of_rising {prev : Nat} {pending l : List Classed}
    (sorted : pending.Pairwise fun a b => classLE a b) (below : ∀ p ∈ pending, p.1 ≤ prev)
    (h : Rising prev l) : ordered pending l = pending ++ l := by
  induction l generalizing prev pending with
  | nil => simp [ordered, List.mergeSort_of_pairwise sorted]
  | cons p rest ih =>
    rw [ordered]
    split
    · next hp =>
      rw [List.mergeSort_of_pairwise sorted,
        ih (prev := 0) List.Pairwise.nil (by simp) (hp ▸ h.2)]
      rfl
    · next hp =>
      have hprev := h.1.resolve_left hp
      rw [ih (prev := p.1) _ _ h.2]
      · simp
      · exact List.pairwise_append.mpr ⟨sorted, by simp, fun a ha b hb => by
          obtain rfl : b = p := by simpa using hb
          simpa [classLE] using Nat.le_trans (below a ha) hprev⟩
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact Nat.le_trans (below q hq) hprev
        · obtain rfl : q = p := by simpa using hq
          exact Nat.le_refl _

theorem ordered_of_rising_nil {l : List Classed} (h : Rising 0 l) : ordered [] l = l := by
  simpa using ordered_of_rising (pending := []) List.Pairwise.nil (by simp) h

theorem mem_ordered {p : Classed} {pending l : List Classed} :
    p ∈ ordered pending l ↔ p ∈ pending ∨ p ∈ l := by
  induction l generalizing pending with
  | nil => simp [ordered]
  | cons q rest ih =>
    rw [ordered]
    split
    · simp [ih]
    · rw [ih]; simp [or_assoc]

theorem ordered_append_starter {p : Classed} (hp : p.1 = 0) (pending l rest : List Classed) :
    ordered pending (l ++ p :: rest) = ordered pending l ++ p :: ordered [] rest := by
  induction l generalizing pending with
  | nil => simp [ordered, hp]
  | cons q l ih =>
    simp only [List.cons_append, ordered]
    split
    · simp [ih]
    · exact ih _

theorem ordered_marks {pending l : List Classed} (h : ∀ p ∈ l, p.1 ≠ 0) :
    ordered pending l = (pending ++ l).mergeSort classLE := by
  induction l generalizing pending with
  | nil => simp [ordered]
  | cons q l ih =>
    rw [ordered]
    split
    · exact absurd ‹_› (h q List.mem_cons_self)
    · rw [ih fun p hp => h p (List.mem_cons_of_mem _ hp)]
      simp

/-- A mark that nothing before it in its run is above, and that the marks after it are strictly
below, is last in canonical order. -/
theorem ordered_append_mark {p : Classed} (hp : p.1 ≠ 0) {pending l marks : List Classed}
    (hmarks : ∀ m ∈ marks, m.1 ≠ 0 ∧ m.1 < p.1)
    (hlast : ∀ x, (ordered pending (l ++ marks)).getLast? = some x → x.1 ≤ p.1) :
    ordered pending (l ++ p :: marks) = ordered pending (l ++ marks) ++ [p] := by
  induction l generalizing pending with
  | nil =>
    have hm : ∀ m ∈ marks, m.1 ≠ 0 := fun m h => (hmarks m h).1
    rw [List.nil_append, ordered_marks hm] at hlast
    rw [List.nil_append, List.nil_append, ordered_marks hm,
      ordered_marks fun m h => (List.mem_cons.mp h).elim (· ▸ hp) (hm m)]
    refine mergeSort_append_cons_of_le classLE_trans classLE_total (fun x hx => ?_)
      fun m h => by simpa [classLE] using (hmarks m h).2
    have sorted := List.pairwise_mergeSort classLE_trans classLE_total (pending ++ marks)
    have mem : x ∈ (pending ++ marks).mergeSort classLE := by simp [hx]
    obtain ⟨last, hl⟩ : ∃ last, ((pending ++ marks).mergeSort classLE).getLast? = some last := by
      cases h : ((pending ++ marks).mergeSort classLE).getLast? with
      | none => simp [List.getLast?_eq_none_iff.mp h] at mem
      | some last => exact ⟨last, rfl⟩
    rcases le_getLast?_of_pairwise sorted hl mem with rfl | hle
    · simpa [classLE] using hlast _ hl
    · simpa [classLE] using Nat.le_trans (by simpa [classLE] using hle) (hlast _ hl)
  | cons q l ih =>
    simp only [List.cons_append, ordered] at hlast ⊢
    split at hlast
    · next hq =>
      simp only [hq, ↓reduceIte]
      rw [ih fun x hx => hlast x (getLast?_append_cons hx)]
      simp
    · next hq =>
      simp only [hq, ↓reduceIte]
      exact ih hlast

/-- The last of a text in canonical order is no lower than a mark of its last run. -/
theorem le_getLast?_ordered {pending l marks : List Classed} {m x : Classed}
    (hmarks : ∀ m ∈ marks, m.1 ≠ 0) (hm : m ∈ marks)
    (hx : (ordered pending (l ++ marks)).getLast? = some x) : m.1 ≤ x.1 := by
  induction l generalizing pending with
  | nil =>
    rw [List.nil_append, ordered_marks hmarks] at hx
    have sorted := List.pairwise_mergeSort classLE_trans classLE_total (pending ++ marks)
    rcases le_getLast?_of_pairwise (y := m) sorted hx (by simp [hm]) with rfl | hle
    · exact Nat.le_refl _
    · simpa [classLE] using hle
  | cons q l ih =>
    simp only [List.cons_append, ordered] at hx
    split at hx
    · cases h : (ordered [] (l ++ marks)).getLast? with
      | none =>
        have := List.getLast?_eq_none_iff.mp h
        have : m ∈ ordered [] (l ++ marks) := mem_ordered.mpr (.inr (by simp [hm]))
        simp_all
      | some y =>
        obtain rfl : y = x := by simpa [getLast?_append_cons h] using hx
        exact ih h
    · exact ih hx

def classed (t : Normalization) (c : Char) : Classed := (t.combiningClass c, c)

/-- A text decomposed, each character with its class, in the order it came. -/
def flat (t : Normalization) (chars : List Char) : List Classed :=
  (chars.flatMap t.decompose).map t.classed

theorem flat_append (t : Normalization) (a b : List Char) :
    t.flat (a ++ b) = t.flat a ++ t.flat b := by
  simp [flat]

theorem flat_cons (t : Normalization) (c : Char) (rest : List Char) :
    t.flat (c :: rest) = t.flat [c] ++ t.flat rest := by
  simp [flat]

theorem flushMarks_eq (marks out : List Classed) :
    flushMarks marks out = (marks.reverse.mergeSort classLE).reverseAux out := rfl

theorem foldl_addOrdered (t : Normalization) (chars : List Char) (out marks : List Classed) :
    (flushMarks (chars.foldl t.addOrdered (out, marks)).2
        (chars.foldl t.addOrdered (out, marks)).1).reverse
      = out.reverse ++ ordered marks.reverse (chars.map t.classed) := by
  induction chars generalizing out marks with
  | nil => simp [flushMarks_eq, ordered, List.reverseAux_eq]
  | cons c rest ih =>
    simp only [List.foldl_cons, List.map_cons, addOrdered]
    split
    · next hk => rw [ih]; simp [ordered, classed, hk, flushMarks_eq, List.reverseAux_eq]
    · next hk => rw [ih]; simp [ordered, classed, hk]

/-- `decomposed` puts the decomposition of a text in canonical order. -/
theorem decomposed_eq (t : Normalization) (chars : List Char) :
    t.decomposed chars = ordered [] (t.flat chars) := by
  have := foldl_addOrdered t (chars.flatMap t.decompose) [] []
  rw [List.foldl_flatMap] at this
  simpa [decomposed, flat] using this

/-- A character of a text in NFD is its own decomposition, with its class. -/
def Whole (t : Normalization) (p : Classed) : Prop := t.flat [p.2] = [p]

theorem flat_of_whole (t : Normalization) {l : List Classed} (h : ∀ p ∈ l, t.Whole p) :
    t.flat (l.map (·.2)) = l := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    rw [List.map_cons, flat_cons, h p List.mem_cons_self,
      ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
    rfl

theorem whole_of_mem_flat (t : Normalization) {chars : List Char} {p : Classed}
    (h : p ∈ t.flat chars) : t.Whole p := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
  obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hd
  simp [Whole, flat, classed, t.decompose_fixed hc]

theorem whole_of_mem_decomposed (t : Normalization) {chars : List Char} {p : Classed}
    (h : p ∈ t.decomposed chars) : t.Whole p := by
  rw [decomposed_eq, mem_ordered] at h
  exact t.whole_of_mem_flat (h.resolve_left (by simp))

theorem rising_decomposed (t : Normalization) (chars : List Char) :
    Rising 0 (t.decomposed chars) := by
  rw [decomposed_eq]
  exact ordered_rising _ _

/-- A text in NFD decomposes to itself. -/
theorem decomposed_decomposed (t : Normalization) (chars : List Char) :
    t.decomposed ((t.decomposed chars).map (·.2)) = t.decomposed chars := by
  rw [decomposed_eq, t.flat_of_whole fun p hp => t.whole_of_mem_decomposed hp]
  exact ordered_of_rising_nil (t.rising_decomposed chars)

/-- What `composeStep` keeps true once it has a starter: `read` is what was read before the
starter, in canonical order, then the starter's decomposition with the marks kept. -/
structure Run (t : Normalization) (out : List Char) (starter : Char) (marks read : List Classed) :
    Prop where
  read_eq : read
    = ordered [] (t.flat out.reverse) ++ ordered [] (t.flat [starter] ++ marks.reverse)
  starter_first : ∃ p rest, p.1 = 0 ∧ t.flat [starter] = p :: rest
  marks_whole : ∀ m ∈ marks, m.1 ≠ 0 ∧ t.Whole m
  marks_rising : marks.Pairwise fun later earlier => earlier.1 ≤ later.1

/-- What `composeStep` keeps true of a text in NFD, of which `read` is the part read: what is
settled decomposes, in canonical order, to `read`. -/
def Composed (t : Normalization) (s : Composing) (read : List Classed) : Prop :=
  match s.starter with
  | none => s.marks = [] ∧ t.flat s.out.reverse = read
  | some starter => t.Run s.out starter s.marks read

theorem Run.settled {t : Normalization} {out : List Char} {starter : Char}
    {marks read : List Classed} (h : t.Run out starter marks read) :
    ordered [] (t.flat (marks.map (·.2) ++ starter :: out).reverse) = read := by
  obtain ⟨p, rest, hp, first⟩ := h.starter_first
  have marks_eq : t.flat (marks.reverse.map (·.2)) = marks.reverse :=
    t.flat_of_whole fun m hm => (h.marks_whole m (List.mem_reverse.mp hm)).2
  rw [h.read_eq, List.reverse_append, List.reverse_cons, ← List.map_reverse, List.append_assoc,
    flat_append, flat_append, marks_eq, first, List.cons_append, ordered_append_starter hp]
  simp [ordered, hp]

theorem Run.getLast?_le {t : Normalization} {out : List Char} {starter : Char}
    {marks read : List Classed} {next x : Classed} (h : t.Run out starter marks read)
    (rising : Rising 0 (read ++ [next])) (hk : next.1 ≠ 0)
    (hx : (ordered [] (t.flat [starter] ++ marks.reverse)).getLast? = some x) :
    x.1 ≤ next.1 := by
  refine rising.getLast?_le hk ?_
  rw [h.read_eq, List.getLast?_append, hx]
  rfl

theorem ordered_singleton {p : Classed} (hp : p.1 = 0) : ordered [] [p] = [p] := by
  simp [ordered, hp]

/-- The next character composes with the starter: nothing kept since is of its class or above. -/
theorem Run.composed {t : Normalization} {out : List Char} {starter composite : Char}
    {marks read : List Classed} {next : Classed} (h : t.Run out starter marks read)
    (whole : t.Whole next) (rising : Rising 0 (read ++ [next]))
    (composes : t.composePair starter next.2 = some composite)
    (below : ∀ m ∈ marks, m.1 < next.1) : t.Run out composite marks (read ++ [next]) := by
  obtain ⟨p, rest, hp, first⟩ := h.starter_first
  have flat_composite : t.flat [composite] = t.flat [starter] ++ [next] := by
    have next_eq : t.flat [next.2] = [next] := whole
    simp only [flat, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
      t.decompose_composePair composes] at next_eq ⊢
    rw [next_eq]
  refine ⟨?_, ⟨p, rest ++ [next], hp, by rw [flat_composite, first]; rfl⟩, h.marks_whole,
    h.marks_rising⟩
  rw [h.read_eq, flat_composite, List.append_assoc, List.append_assoc]
  congr 1
  by_cases hk : next.1 = 0
  · obtain rfl : marks = [] := by
      cases marks with
      | nil => rfl
      | cons m marks => exact absurd (below m List.mem_cons_self) (by omega)
    simp [ordered_append_starter hk, ordered]
  · exact (ordered_append_mark hk
      (fun m hm => ⟨(h.marks_whole m (List.mem_reverse.mp hm)).1,
        below m (List.mem_reverse.mp hm)⟩)
      fun x hx => h.getLast?_le rising hk hx).symm

/-- The next character is a starter that does not compose: what was kept is settled. -/
theorem Run.restarted {t : Normalization} {out : List Char} {starter : Char}
    {marks read : List Classed} {next : Classed} (h : t.Run out starter marks read)
    (whole : t.Whole next) (hk : next.1 = 0) :
    t.Run (marks.map (·.2) ++ starter :: out) next.2 [] (read ++ [next]) where
  read_eq := by
    simp only [List.reverse_nil, List.append_nil]
    rw [h.settled, whole, ordered_singleton hk]
  starter_first := ⟨next, [], hk, whole⟩
  marks_whole := by simp
  marks_rising := .nil

/-- The next character is a mark that does not compose: it is kept. -/
theorem Run.kept {t : Normalization} {out : List Char} {starter : Char}
    {marks read : List Classed} {next : Classed} (h : t.Run out starter marks read)
    (whole : t.Whole next) (rising : Rising 0 (read ++ [next])) (hk : next.1 ≠ 0) :
    t.Run out starter (next :: marks) (read ++ [next]) where
  read_eq := by
    rw [h.read_eq, List.reverse_cons, ← List.append_assoc (t.flat [starter]),
      ordered_append_mark hk (marks := []) (by simp)
        fun x hx => h.getLast?_le rising hk (by simpa using hx)]
    simp
  starter_first := h.starter_first
  marks_whole := fun m hm => (List.mem_cons.mp hm).elim (· ▸ ⟨hk, whole⟩) (h.marks_whole m)
  marks_rising := List.pairwise_cons.mpr ⟨fun m hm => by
    have hmarks : ∀ q ∈ marks.reverse, q.1 ≠ 0 :=
      fun q hq => (h.marks_whole q (List.mem_reverse.mp hq)).1
    cases hx : (ordered [] (t.flat [starter] ++ marks.reverse)).getLast? with
    | none =>
      have : m ∈ ordered [] (t.flat [starter] ++ marks.reverse) :=
        mem_ordered.mpr (.inr (by simp [hm]))
      simp [List.getLast?_eq_none_iff.mp hx] at this
    | some x =>
      exact Nat.le_trans (le_getLast?_ordered hmarks (List.mem_reverse.mpr hm) hx)
        (h.getLast?_le rising hk hx),
    h.marks_rising⟩

theorem composeStep_composed (t : Normalization) {s : Composing} {read : List Classed}
    {next : Classed} (h : t.Composed s read) (whole : t.Whole next)
    (rising : Rising 0 (read ++ [next])) : t.Composed (t.composeStep s next) (read ++ [next]) := by
  obtain ⟨out, starter, marks⟩ := s
  cases starter with
  | none =>
    obtain ⟨rfl, hread⟩ : marks = [] ∧ t.flat out.reverse = read := h
    simp only [composeStep]
    split
    · next hk =>
      exact {
        read_eq := by
          simp only [List.reverse_nil, List.append_nil]
          rw [hread, whole, ordered_of_rising_nil rising.of_append, ordered_singleton hk]
        starter_first := ⟨next, [], hk, whole⟩
        marks_whole := by simp
        marks_rising := .nil }
    · exact ⟨rfl, by rw [List.reverse_cons, flat_append, hread, whole]⟩
  | some starter =>
    have h : t.Run out starter marks read := h
    simp only [composeStep]
    split
    · next composite found =>
      obtain ⟨composes, below⟩ :
          t.composePair starter next.2 = some composite ∧ ∀ m ∈ marks, m.1 < next.1 := by
        cases marks with
        | nil => exact ⟨by simpa using found, by simp⟩
        | cons m marks =>
          by_cases blocked : next.1 ≤ m.1
          · simp [blocked] at found
          · refine ⟨by simpa [blocked] using found, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · omega
            · have := (List.pairwise_cons.mp h.marks_rising).1 q hq
              omega
      exact h.composed whole rising composes below
    · split
      · next hk => exact h.restarted whole hk
      · next hk => exact h.kept whole rising hk

theorem foldl_composeStep_composed (t : Normalization) {text : List Classed}
    (whole : ∀ p ∈ text, t.Whole p) (rising : Rising 0 text) (rest read : List Classed)
    (s : Composing) (split : read ++ rest = text) (h : t.Composed s read) :
    t.Composed (rest.foldl t.composeStep s) text := by
  induction rest generalizing read s with
  | nil => simpa [← split] using h
  | cons next rest ih =>
    have split' : (read ++ [next]) ++ rest = text := by simpa using split
    exact ih (read ++ [next]) _ split'
      (t.composeStep_composed h (whole next (by simp [← split]))
        (Rising.of_append (split' ▸ rising)))

/-- Composing a text in NFD does not change what it decomposes to. -/
theorem decomposed_composed (t : Normalization) {text : List Classed}
    (whole : ∀ p ∈ text, t.Whole p) (rising : Rising 0 text) :
    t.decomposed (t.composed text) = text := by
  have h := t.foldl_composeStep_composed whole rising text []
    { out := [], starter := none, marks := [] } rfl ⟨rfl, rfl⟩
  rw [decomposed_eq, composed]
  generalize text.foldl t.composeStep { out := [], starter := none, marks := [] } = s at h ⊢
  obtain ⟨out, starter, marks⟩ := s
  cases starter with
  | none =>
    obtain ⟨_, hread⟩ : marks = [] ∧ t.flat out.reverse = text := h
    simpa [Composing.settled, hread] using ordered_of_rising_nil rising
  | some starter => exact Run.settled h

theorem decomposed_composed_decomposed (t : Normalization) (chars : List Char) :
    t.decomposed (t.composed (t.decomposed chars)) = t.decomposed chars :=
  t.decomposed_composed (fun _ hp => t.whole_of_mem_decomposed hp) (t.rising_decomposed chars)

end Normalization

/-- NFD is its own NFD. -/
theorem nfd_nfd (s : String) : nfd (nfd s) = nfd s := by
  simp [nfd_eq, Normalization.decomposed_decomposed]

/-- NFC is its own NFC. -/
theorem nfc_nfc (s : String) : nfc (nfc s) = nfc s := by
  simp [nfc_eq, Normalization.decomposed_composed_decomposed]

/-- Composing does not change what a text decomposes to: the NFD of NFC is the NFD. -/
theorem nfd_nfc (s : String) : nfd (nfc s) = nfd s := by
  simp [nfd_eq, nfc_eq, Normalization.decomposed_composed_decomposed]

/-- The NFC of NFD is the NFC. -/
theorem nfc_nfd (s : String) : nfc (nfd s) = nfc s := by
  simp [nfd_eq, nfc_eq, Normalization.decomposed_decomposed]

end Lanes.Unicode
