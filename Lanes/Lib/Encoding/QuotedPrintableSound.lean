/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Encoding.QuotedPrintable
public import Lanes.Lib.Mail.MessageSound

/-!
The quoted-printable reader reads back what Mail's encoder writes: the lines of
`Mail.quotedPrintable text`, each ended by CR LF as a message carries them, read as the UTF-8 of
each line of the text, each ended by CR LF (`decode_quotedPrintable`).
-/

@[expose] public section

namespace Lanes.QuotedPrintable

open Lanes.Mail

/-! ## The reader -/

theorem content_acc (acc : List UInt8) (s : List Char) :
    content acc s = (content [] s).map (acc.reverse ++ ·) := by
  match s with
  | [] => simp [content]
  | c :: rest =>
    unfold content
    split
    · split
      · rename_i h l more
        split
        · rw [content_acc _ more, content_acc [_] more]
          cases content [] more <;> simp
        · rfl
      · rfl
    · split
      · rw [content_acc _ rest, content_acc [_] rest]
        cases content [] rest <;> simp
      · rfl
termination_by s.length
decreasing_by all_goals (simp_all; try omega)

private theorem hexValue?_hexDigit : ∀ n, n < 16 → hexValue? (Http.hexDigit n) = some n := by decide

private theorem hexDigit_ne : ∀ n, n < 16 → Http.hexDigit n ≠ '=' ∧ isBlank (Http.hexDigit n) = false := by
  decide

theorem content_qpByte (last : Bool) (b : UInt8) (acc : List UInt8) (rest : List Char) :
    content acc (qpByte last b ++ rest) = content (b :: acc) rest := by
  have hb := b.toNat_lt
  unfold qpByte
  split
  · rename_i h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
      beq_iff_eq, Bool.not_eq_true'] at h
    have hc := Url.toNat_ofNat_small (show b.toNat < 0xd800 by omega)
    have hne : Char.ofNat b.toNat ≠ '=' := fun he => by
      have := congrArg Char.toNat he; rw [hc] at this; simp at this; omega
    have hlit : literal (Char.ofNat b.toNat) = true := by
      rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨h32, -⟩
      · simp only [literal, hc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
          ne_eq, hne, not_false_eq_true, and_true]
        exact Or.inl (Or.inl ⟨h1, h2⟩)
      · have : Char.ofNat b.toNat = ' ' := by rw [h32]
        simp [literal, this]
    rw [List.singleton_append]
    conv => lhs; unfold content
    rw [ite_eq_right hne, ite_eq_left hlit, hc, show b.toNat.toUInt8 = b from UInt8.ofNat_toNat]
  · rw [hexByte, List.cons_append, List.cons_append, List.cons_append, List.nil_append, content,
      ite_eq_left rfl]
    simp only [hexValue?_hexDigit _ (show b.toNat / 16 < 16 by omega),
      hexValue?_hexDigit _ (Nat.mod_lt _ (show 16 > 0 by decide))]
    rw [show b.toNat / 16 * 16 + b.toNat % 16 = b.toNat by omega,
      show b.toNat.toUInt8 = b from UInt8.ofNat_toNat]

theorem content_qpAtoms (bytes : List UInt8) (acc : List UInt8) (rest : List Char) :
    content acc ((qpAtoms bytes).flatten ++ rest) = content (bytes.reverse ++ acc) rest := by
  match bytes with
  | [] => rfl
  | [b] => simp [qpAtoms, content_qpByte]
  | b :: c :: more =>
    rw [show qpAtoms (b :: c :: more) = qpByte false b :: qpAtoms (c :: more) from rfl,
      List.flatten_cons, List.append_assoc, content_qpByte, content_qpAtoms (c :: more)]
    simp

/-- A text that reads as `out` whatever follows it: one made of whole atoms. -/
def Whole (c : List Char) : Prop :=
  ∃ out : List UInt8, ∀ acc rest, content acc (c ++ rest) = content (out.reverse ++ acc) rest

theorem Whole.nil : Whole [] := ⟨[], fun _ _ => rfl⟩

theorem Whole.append {c d : List Char} (hc : Whole c) (hd : Whole d) : Whole (c ++ d) := by
  obtain ⟨o, ho⟩ := hc
  obtain ⟨p, hp⟩ := hd
  exact ⟨o ++ p, fun acc rest => by rw [List.append_assoc, ho, hp]; simp⟩

theorem Whole.content {c : List Char} (h : Whole c) : ∃ out, QuotedPrintable.content [] c = some out ∧
    ∀ acc rest, QuotedPrintable.content acc (c ++ rest) = QuotedPrintable.content (out.reverse ++ acc) rest := by
  obtain ⟨o, ho⟩ := h
  refine ⟨o, ?_, ho⟩
  have := ho [] []
  simp only [List.append_nil] at this
  rw [this]; simp [QuotedPrintable.content]

theorem whole_qpAtom {bytes : List UInt8} {a : List Char} (h : a ∈ qpAtoms bytes) : Whole a := by
  match bytes with
  | [] => cases h
  | [b] =>
    simp only [qpAtoms, List.mem_singleton] at h
    exact h ▸ ⟨[b], fun acc rest => content_qpByte true b acc rest⟩
  | b :: c :: more =>
    rw [show qpAtoms (b :: c :: more) = qpByte false b :: qpAtoms (c :: more) from rfl,
      List.mem_cons] at h
    rcases h with h | h
    · exact h ▸ ⟨[b], fun acc rest => content_qpByte false b acc rest⟩
    · exact whole_qpAtom h

theorem qpAtoms_last {bytes : List UInt8} (h : bytes ≠ []) :
    ∃ init b, qpAtoms bytes = init ++ [qpByte true b] := by
  match bytes, h with
  | [b], _ => exact ⟨[], b, rfl⟩
  | b :: c :: more, _ =>
    obtain ⟨init, x, hx⟩ := qpAtoms_last (bytes := c :: more) (List.cons_ne_nil _ _)
    refine ⟨qpByte false b :: init, x, ?_⟩
    rw [show qpAtoms (b :: c :: more) = qpByte false b :: qpAtoms (c :: more) from rfl, hx]
    rfl

/-- A line the reader keeps as it is: it ends in neither `=` nor a blank. -/
def Hard (l : List Char) : Prop := ∀ x, l.getLast? = some x → x ≠ '=' ∧ isBlank x = false

theorem hard_append_qpByte (init : List Char) (b : UInt8) : Hard (init ++ qpByte true b) := by
  intro x hx
  unfold qpByte at hx
  split at hx
  · rename_i h
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.some.injEq] at hx
    subst hx
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
      beq_iff_eq, Bool.not_eq_true'] at h
    have h1 : 33 ≤ b.toNat ∧ b.toNat ≠ 61 := by
      rcases h with ⟨⟨h1, -⟩, h3⟩ | ⟨-, h4⟩
      · exact ⟨h1, h3⟩
      · cases h4
    have hc := Url.toNat_ofNat_small (show b.toNat < 0xd800 by have := b.toNat_lt; omega)
    have hne : ∀ d : Char, d.toNat < 33 ∨ d.toNat = 61 → Char.ofNat b.toNat ≠ d := by
      intro d hd he
      have := congrArg Char.toNat he
      rw [hc] at this
      omega
    refine ⟨hne '=' (Or.inr rfl), ?_⟩
    simp only [isBlank, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨hne ' ' (Or.inl (by decide)), hne '\t' (Or.inl (by decide))⟩
  · simp only [hexByte, List.getLast?_append, List.getLast?_cons_cons, List.getLast?_singleton,
      Option.some_or, Option.some.injEq] at hx
    subst hx
    exact hexDigit_ne _ (Nat.mod_lt _ (by decide))

/-! ## Packing atoms into chunks -/

theorem flatten_pack (w : Nat) : ∀ (cur : List Char) (atoms : List (List Char)),
    (pack w cur atoms).flatten = cur ++ atoms.flatten
  | cur, [] => by
    simp only [pack]; split <;> simp_all
  | cur, a :: rest => by
    simp only [pack]
    split
    · rw [flatten_pack w (cur ++ a) rest]; simp
    · rw [List.flatten_append, flatten_pack w a rest]
      split <;> simp_all

theorem pack_closed {Q : List Char → Prop} (happ : ∀ x y, Q x → Q y → Q (x ++ y)) (w : Nat) :
    ∀ (cur : List Char) (atoms : List (List Char)), Q cur → (∀ a ∈ atoms, Q a) →
      ∀ c ∈ pack w cur atoms, Q c
  | cur, [], hcur, _, c, hc => by
    simp only [pack] at hc
    split at hc
    · cases hc
    · simp only [List.mem_singleton] at hc; exact hc ▸ hcur
  | cur, a :: rest, hcur, hatoms, c, hc => by
    simp only [pack] at hc
    have ha := hatoms a (List.mem_cons_self ..)
    have hrest := fun b hb => hatoms b (List.mem_cons_of_mem a hb)
    split at hc
    · exact pack_closed happ w (cur ++ a) rest (happ _ _ hcur ha) hrest c hc
    · rcases List.mem_append.mp hc with h | h
      · split at h
        · cases h
        · simp only [List.mem_singleton] at h; exact h ▸ hcur
      · exact pack_closed happ w a rest ha hrest c h

theorem pack_getLast (w : Nat) : ∀ (cur : List Char) (init : List (List Char)) (a : List Char),
    a ≠ [] → ∃ x, (pack w cur (init ++ [a])).getLast? = some (x ++ a)
  | cur, [], a, ha => by
    simp only [List.nil_append, pack]
    split
    · refine ⟨cur, ?_⟩
      simp [ha]
    · refine ⟨[], ?_⟩
      simp only [List.isEmpty_iff, ha, ↓reduceIte, List.getLast?_append, List.getLast?_singleton,
        Option.some_or, List.nil_append]
  | cur, b :: init, a, ha => by
    simp only [List.cons_append, pack]
    split
    · exact pack_getLast w (cur ++ b) init a ha
    · obtain ⟨x, hx⟩ := pack_getLast w b init a ha
      refine ⟨x, ?_⟩
      rw [List.getLast?_append, hx]; rfl

/-! ## Lines -/

def lineOf (l : List Char) : Option (List UInt8) := line (l ++ ['\r']) false

theorem lineOf_soft (c : List Char) : lineOf (c ++ ['=']) = content [] c := by
  simp only [lineOf, line, List.append_assoc, List.cons_append, List.nil_append,
    List.getLast?_append, List.getLast?_cons_cons, List.getLast?_singleton, Option.some_or,
    ↓reduceIte]
  have : (c ++ ['=', '\r']).dropLast = c ++ ['='] := by
    rw [show c ++ ['=', '\r'] = (c ++ ['=']) ++ ['\r'] by simp, List.dropLast_concat]
  rw [this, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.dropWhile_cons_of_neg (by decide), List.reverse_cons, List.reverse_reverse]
  simp

theorem lineOf_hard {l : List Char} (h : Hard l) :
    lineOf l = (content [] l).map (· ++ [13, 10]) := by
  have hkept : (l.reverse.dropWhile isBlank).reverse = l := by
    cases hl : l.reverse with
    | nil => simp_all
    | cons x rest =>
      have hx : l.getLast? = some x := by rw [← List.head?_reverse, hl]; rfl
      rw [List.dropWhile_cons_of_neg (by simp [(h x hx).2]), ← hl, List.reverse_reverse]
  have hnot : ¬ l.getLast? = some '=' := fun he => (h '=' he).1 rfl
  simp only [lineOf, line, List.getLast?_append, List.getLast?_singleton, Option.some_or,
    ↓reduceIte, List.dropLast_concat, hkept, hnot]
  simp

theorem lineOf_soft_chunks : ∀ (chunks : List (List Char)) (h : chunks ≠ []),
    (∀ c ∈ chunks, Whole c) → Hard (chunks.getLast h) → ∀ B, content [] chunks.flatten = some B →
      ((soft chunks).mapM lineOf).map List.flatten = some (B ++ [13, 10])
  | [c], _, _, hh, B, hB => by
    simp only [List.getLast_singleton] at hh
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hB
    simp [soft, lineOf_hard hh, hB]
  | c :: d :: rest, _, hw, hh, B, hB => by
    obtain ⟨o, ho, hoc⟩ := (hw c (List.mem_cons_self ..)).content
    rw [List.flatten_cons, hoc, content_acc] at hB
    cases hrest : content [] (d :: rest).flatten with
    | none => rw [hrest] at hB; cases hB
    | some B' =>
      rw [hrest] at hB
      simp only [Option.map_some, Option.some.injEq] at hB
      have ih := lineOf_soft_chunks (d :: rest) (List.cons_ne_nil _ _)
        (fun x hx => hw x (List.mem_cons_of_mem c hx)) hh B' hrest
      simp only [soft, List.mapM_cons, lineOf_soft, ho, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def] at ih ⊢
      cases hm : (soft (d :: rest)).mapM lineOf with
      | none => rw [hm] at ih; cases ih
      | some outs =>
        rw [hm] at ih
        simp only [Option.map_some, Option.some.injEq] at ih
        simp [← hB, ih]

theorem qpByte_ne_nil (last : Bool) (b : UInt8) : qpByte last b ≠ [] := by
  unfold qpByte; split <;> simp [hexByte]

theorem lineOf_qpLine (text : List Char) :
    ((qpLine text).mapM lineOf).map List.flatten
      = some (text.flatMap String.utf8EncodeChar ++ [13, 10]) := by
  generalize hb : text.flatMap String.utf8EncodeChar = bytes
  have hatoms : content [] (pack 75 [] (qpAtoms bytes)).flatten = some bytes := by
    have := content_qpAtoms bytes [] []
    rw [List.append_nil] at this
    rw [flatten_pack, List.nil_append, this]
    simp [content]
  have hall : ∀ c ∈ pack 75 [] (qpAtoms bytes), Whole c :=
    pack_closed (fun _ _ => Whole.append) 75 [] _ Whole.nil (fun _ ha => whole_qpAtom ha)
  unfold qpLine
  rw [hb]
  generalize hp : pack 75 [] (qpAtoms bytes) = chunks at hatoms hall
  cases chunks with
  | nil =>
    simp only [List.flatten_nil, content, List.reverse_nil, Option.some.injEq] at hatoms
    subst hatoms
    simp [lineOf_hard (l := []) (by simp [Hard]), content]
  | cons c cs =>
    have hbytes : bytes ≠ [] := by
      rintro rfl
      simp [qpAtoms, pack] at hp
    obtain ⟨init, b, hab⟩ := qpAtoms_last hbytes
    obtain ⟨x, hx⟩ := pack_getLast 75 [] init (qpByte true b) (qpByte_ne_nil true b)
    rw [← hab, hp, List.getLast?_eq_some_getLast (List.cons_ne_nil c cs), Option.some.injEq] at hx
    exact lineOf_soft_chunks (c :: cs) (List.cons_ne_nil c cs) hall
      (hx ▸ hard_append_qpByte x b) bytes hatoms

/-! ## The body -/

theorem lines_append (cur : List Char) (acc : List (List Char)) {l : List Char} (h : '\n' ∉ l)
    (rest : List Char) : lines cur acc (l ++ rest) = lines (l.reverse ++ cur) acc rest := by
  induction l generalizing cur with
  | nil => rfl
  | cons c l ih =>
    have hc : c ≠ '\n' := fun he => h (he ▸ List.mem_cons_self ..)
    rw [List.cons_append, lines.eq_3 _ _ _ _ hc, ih _ (fun hl => h (List.mem_cons_of_mem c hl))]
    simp

theorem lines_crlf (acc : List (List Char)) (ls : List (List Char)) (h : ∀ l ∈ ls, '\n' ∉ l) :
    lines [] acc (ls.flatMap (· ++ ['\r', '\n'])) = acc.reverse ++ ls.map (· ++ ['\r']) ++ [[]] := by
  induction ls generalizing acc with
  | nil => simp [lines]
  | cons l ls ih =>
    have hl : '\n' ∉ l ++ ['\r'] := by simpa using h l (List.mem_cons_self ..)
    rw [List.flatMap_cons, show l ++ ['\r', '\n'] = (l ++ ['\r']) ++ ['\n'] by simp,
      List.append_assoc, lines_append [] acc hl, List.singleton_append, lines,
      List.append_nil, List.reverse_reverse, ih _ (fun x hx => h x (List.mem_cons_of_mem l hx))]
    simp

theorem decodeLines_crlf (acc : List UInt8) (ls : List (List Char)) :
    decodeLines acc (ls.map (· ++ ['\r']) ++ [[]])
      = (ls.mapM lineOf).map fun outs => acc.reverse ++ outs.flatten := by
  induction ls generalizing acc with
  | nil => simp [decodeLines, line, content]
  | cons l ls ih =>
    rw [List.map_cons, List.cons_append]
    cases hrest : ls.map (· ++ ['\r']) ++ [[]] with
    | nil => simp at hrest
    | cons l' rest =>
      rw [decodeLines, ← hrest]
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def]
      rw [show line (l ++ ['\r']) false = lineOf l from rfl]
      cases lineOf l with
      | none => rfl
      | some bytes =>
        simp only [ih, Option.bind_some]
        cases ls.mapM lineOf <;> simp

theorem lineOf_quotedPrintable (L : List (List Char)) :
    ((L.flatMap qpLine).mapM lineOf).map List.flatten
      = some (L.flatMap fun l => l.flatMap String.utf8EncodeChar ++ [13, 10]) := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    have hl := lineOf_qpLine l
    rw [List.flatMap_cons, List.mapM_append]
    cases h1 : (qpLine l).mapM lineOf with
    | none => rw [h1] at hl; cases hl
    | some o1 =>
      cases h2 : (L.flatMap qpLine).mapM lineOf with
      | none => rw [h2] at ih; cases ih
      | some o2 =>
        rw [h1] at hl; rw [h2] at ih
        simp only [Option.map_some, Option.some.injEq] at hl ih
        simp [← hl, ← ih]

/-- The lines of `quotedPrintable text`, each ended by CR LF as a message carries them, read
back as the UTF-8 of each line of the text, each ended by CR LF. -/
theorem decodeList_quotedPrintable (text : String) :
    decodeList ((quotedPrintable text).flatMap (· ++ ['\r', '\n']))
      = some ((splitLines [] text.toList).flatMap fun l => l.flatMap String.utf8EncodeChar ++ [13, 10]) := by
  have hnl : ∀ l ∈ quotedPrintable text, '\n' ∉ l := fun l hl hn => by
    have := (fits_quotedPrintable text l hl).1 '\n' hn
    simp [safe] at this
  rw [decodeList, lines_crlf [] _ hnl, List.reverse_nil, List.nil_append, decodeLines_crlf,
    quotedPrintable]
  simpa using lineOf_quotedPrintable (splitLines [] text.toList)

theorem decode_quotedPrintable (text : String) :
    decode (String.join ((quotedPrintable text).map fun l => String.ofList l ++ "\r\n"))
      = some ⟨((splitLines [] text.toList).flatMap fun l =>
          l.flatMap String.utf8EncodeChar ++ [13, 10]).toArray⟩ := by
  have : (String.join ((quotedPrintable text).map fun l => String.ofList l ++ "\r\n")).toList
      = (quotedPrintable text).flatMap (· ++ ['\r', '\n']) := by
    simp only [String.toList_join, List.flatMap, List.map_map]
    congr 1
    exact List.map_congr_left fun l _ => by simp [String.toList_append]
  rw [decode, this, decodeList_quotedPrintable]
  rfl

end Lanes.QuotedPrintable
