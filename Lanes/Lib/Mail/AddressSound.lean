/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Mail.Address
public import Lanes.Proof.Utf8

/-! The readers of `Lanes/Lib/Mail/Address.lean` accept exactly their grammar, what they read holds no control or hidden character, and the address of what they read reads back. -/

@[expose] public section

namespace Lanes.Mail

open Grammar

theorem quoted?_sound {cs ds rest : List Char} (h : quoted? cs = some (ds, rest)) :
    ∃ body, cs = body ++ '"' :: rest ∧ Quoted body ds := by
  fun_induction quoted? cs generalizing ds with
  | case1 => cases h
  | case2 => cases h; exact ⟨[], rfl, .nil⟩
  | case3 c rest' hq ih =>
    simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨ds', r, h, rfl, rfl⟩ := h
    obtain ⟨body, rfl, hb⟩ := ih h
    exact ⟨'\\' :: c :: body, rfl, .pair hq hb⟩
  | case4 => simp_all
  | case5 c rest' _ _ hq ih =>
    simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨ds', r, h, rfl, rfl⟩ := h
    obtain ⟨body, rfl, hb⟩ := ih h
    exact ⟨c :: body, rfl, .plain hq hb⟩
  | case6 => simp_all

theorem qtext_ne {c : Char} (h : qtext c = true) : c ≠ '"' ∧ c ≠ '\\' := by
  constructor <;> rintro rfl <;> revert h <;> decide

theorem quoted?_complete {body ds : List Char} (h : Quoted body ds) (rest : List Char) :
    quoted? (body ++ '"' :: rest) = some (ds, rest) := by
  induction h with
  | nil => simp [quoted?]
  | @plain c cs ds hc _ ih =>
    obtain ⟨h1, h2⟩ := qtext_ne hc
    rw [List.cons_append, quoted?.eq_def]
    simp [h2, hc, ih]
  | @pair c cs ds hc _ ih =>
    rw [List.cons_append, List.cons_append, quoted?.eq_def]
    simp [hc, ih]

theorem span_stop {α : Type} {p : α → Bool} {as cs : List α} (ha : ∀ a ∈ as, p a = true)
    (hc : ∀ c, cs.head? = some c → p c = false) :
    (as ++ cs).takeWhile p = as ∧ (as ++ cs).dropWhile p = cs := by
  induction as with
  | nil => cases cs <;> simp_all
  | cons a as ih => simp_all

theorem lex_sound {cs : List Char} {ts : List Token} (h : lex cs = some ts) : Tokens cs ts := by
  fun_induction lex cs generalizing ts with
  | case1 => cases h; exact .nil
  | case2 c rest hb ih => exact .blank hb (ih h)
  | case3 rest ds rest' hq _ ih =>
    simp only [Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨ts', h, rfl⟩ := h
    obtain ⟨body, rfl, hb⟩ := quoted?_sound hq
    exact .quoted hb (ih h)
  | case4 => cases h
  | case5 c rest _ _ hw ih =>
    simp only [Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨ts', h, rfl⟩ := h
    have := Tokens.atom (as := c :: rest.takeWhile wordChar) (by simp)
      (by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hw
        · exact List.all_eq_true.mp List.all_takeWhile a ha)
      (by
        intro a ha
        have := List.head?_dropWhile_not wordChar rest
        simp_all) (ih h)
    simpa [List.takeWhile_append_dropWhile] using this
  | case6 c rest _ _ _ t ht ih =>
    simp only [Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨ts', h, rfl⟩ := h
    exact .delimiter ht (ih h)
  | case7 => cases h

theorem delimiter?_some {c : Char} {t : Token} (h : delimiter? c = some t) :
    isBlank c = false ∧ c ≠ '"' ∧ wordChar c = false := by
  unfold delimiter? at h
  split at h
  · subst_vars; decide
  split at h
  · subst_vars; decide
  split at h
  · subst_vars; decide
  split at h
  · subst_vars; decide
  · cases h

theorem wordChar_plain {c : Char} (h : wordChar c = true) : isBlank c = false ∧ c ≠ '"' := by
  constructor
  · cases hb : isBlank c
    · rfl
    · simp only [isBlank, Bool.or_eq_true, beq_iff_eq] at hb
      rcases hb with rfl | rfl <;> revert h <;> decide
  · rintro rfl; revert h; decide

theorem lex_quote (rest : List Char) : lex ('"' :: rest) =
    match quoted? rest with
    | some (ds, rest') => (Token.quoted ds :: ·) <$> lex rest'
    | none => none := by
  rw [lex]
  simp only [show isBlank '"' = false by decide, Bool.false_eq_true, ↓reduceIte]
  split <;> split <;> simp_all

theorem lex_complete {cs : List Char} {ts : List Token} (h : Tokens cs ts) : lex cs = some ts := by
  induction h with
  | nil => simp [lex]
  | blank hb _ ih => rw [lex]; simp [hb, ih]
  | delimiter hd _ ih =>
    obtain ⟨h1, h2, h3⟩ := delimiter?_some hd
    rw [lex]; simp [h1, h2, h3, hd, ih]
  | @quoted body ds cs ts hq _ ih =>
    rw [List.cons_append, lex_quote, quoted?_complete hq]
    simp [ih]
  | @atom as cs ts hne hall hnext _ ih =>
    obtain _ | ⟨c, as⟩ := as
    · exact absurd rfl hne
    obtain ⟨h1, h2⟩ := wordChar_plain (hall c (by simp))
    obtain ⟨h3, h4⟩ := span_stop (as := as) (fun a ha => hall a (by simp [ha])) hnext
    rw [List.cons_append, lex]
    simp [h1, h2, hall c (by simp), h3, h4, ih]

theorem lex_iff {cs : List Char} {ts : List Token} : lex cs = some ts ↔ Tokens cs ts :=
  ⟨lex_sound, lex_complete⟩

theorem wordParts?_iff {cs charset text : List Char} {encoding : Char} :
    wordParts? cs = some (charset, encoding, text) ↔ Shaped cs charset encoding text := by
  constructor
  · intro h
    unfold wordParts? at h
    split at h
    · rename_i rest
      split at h
      · rename_i e rest' hd
        split at h
        · rename_i hc
          cases h
          refine ⟨?_, ?_, hc.2.1, hc.2.2, ?_⟩
          · have h1 := List.takeWhile_append_dropWhile (p := (· != '?')) (l := rest)
            have h2 := List.takeWhile_append_dropWhile (p := (· != '?')) (l := rest')
            rw [hd] at h1
            rw [hc.1] at h2
            simp only [List.cons_append, List.append_assoc]
            rw [h2, h1]
          · intro hm
            simpa using List.all_eq_true.mp List.all_takeWhile _ hm
          · intro hm
            simpa using List.all_eq_true.mp List.all_takeWhile _ hm
        · cases h
      · cases h
    · cases h
  · rintro ⟨rfl, h1, h2, h3, h4⟩
    obtain ⟨a, b⟩ := span_stop (p := (· != '?')) (as := charset)
      (cs := '?' :: encoding :: '?' :: text ++ ['?', '='])
      (by intro a ha; simp only [bne_iff_ne, ne_eq]; rintro rfl; exact h1 ha) (by simp)
    obtain ⟨c, d⟩ := span_stop (p := (· != '?')) (as := text) (cs := ['?', '='])
      (by intro a ha; simp only [bne_iff_ne, ne_eq]; rintro rfl; exact h4 ha) (by simp)
    simp only [List.cons_append] at a b
    simp [wordParts?, a, b, c, d, h2, h3]

theorem word?_iff {t : Token} {w : Bool × List Char} : word? t = some w ↔ Word t w := by
  constructor
  · intro h
    unfold word? at h
    split at h
    · split at h
      · rename_i hp
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨ds, hd, rfl⟩ := h
        exact .encoded (wordParts?_iff.mp hp) hd
      · rename_i hp
        cases h
        exact .atom fun charset encoding text hs => by
          rw [wordParts?_iff.mpr hs] at hp; cases hp
    · cases h; exact .quoted
    · cases h
  · intro h
    cases h with
    | @atom cs hn =>
      have : wordParts? cs = none := by
        apply Option.eq_none_iff_forall_ne_some.mpr
        rintro ⟨charset, encoding, text⟩ h
        exact hn charset encoding text (wordParts?_iff.mp h)
      simp [word?, this]
    | encoded hs hd => simp [word?, wordParts?_iff.mpr hs, hd]
    | quoted => simp [word?]

theorem words_iff {ts : List Token} {ws : List (Bool × List Char)} :
    ts.mapM word? = some ws ↔ Words ts ws := by
  induction ts generalizing ws with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq]
    exact ⟨fun h => h ▸ .nil, fun h => by cases h; rfl⟩
  | cons t ts ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq]
    constructor
    · rintro ⟨w, hw, ws', hws, rfl⟩
      exact .cons (word?_iff.mp hw) (ih.mp hws)
    · rintro (_ | ⟨hw, hws⟩)
      exact ⟨_, word?_iff.mpr hw, _, ih.mpr hws, rfl⟩

theorem isWord_of_words {ts : List Token} {ws : List (Bool × List Char)} (h : Words ts ws) :
    ∀ t ∈ ts, t.isWord = true := by
  induction h with
  | nil => simp
  | cons hw _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · cases hw <;> rfl
    · exact ih t ht

theorem localPart?_iff {t : Token} {cs : List Char} : localPart? t = some cs ↔ LocalPart t cs := by
  constructor
  · intro h
    unfold localPart? at h
    split at h
    · split at h
      · cases h; exact .dotAtom ‹_›
      · cases h
    · split at h
      · cases h
      · cases h; exact .quoted (by simp_all)
    · cases h
  · intro h
    cases h with
    | dotAtom h => simp [localPart?, h]
    | quoted h => simp [localPart?, h]

theorem addrSpec?_iff {l d : Token} {a b : String} :
    addrSpec? l d = some (a, b) ↔
      ∃ cs ds, AddrSpec [l, .at, d] cs ds ∧ a = String.ofList cs ∧ b = String.ofList ds := by
  constructor
  · intro h
    unfold addrSpec? at h
    split at h
    · rename_i cs ds hl
      split at h
      · rename_i hb
        cases h
        exact ⟨cs, ds, .mk (localPart?_iff.mp hl) hb.1 hb.2.1 hb.2.2.1 (by simpa [or_imp, forall_and] using hb.2.2.2), rfl, rfl⟩
      · cases h
    · cases h
  · rintro ⟨cs, ds, h, rfl, rfl⟩
    cases h with
    | mk hl hd h1 h2 h3 =>
      simp only [List.mem_append, or_imp, forall_and] at h3
      simpa [addrSpec?, localPart?_iff.mpr hl, hd, h1, h2] using h3

theorem mailbox?_sound {ts : List Token} {a : NameAddr} (h : mailbox? ts = some a) :
    Grammar.Mailbox ts a := by
  unfold mailbox? at h
  have hts := List.takeWhile_append_dropWhile (p := Token.isWord) (l := ts)
  split at h
  · rename_i l d h1 h2
    rw [h1, h2] at hts
    simp only [Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨x, y, hxy, rfl⟩ := h
    obtain ⟨cs, ds, hs, rfl, rfl⟩ := addrSpec?_iff.mp hxy
    exact hts ▸ .addrSpec hs
  · rename_i l d _ h2
    rw [h2] at hts
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.exists] at h
    obtain ⟨words, hw, x, y, hxy, rfl⟩ := h
    obtain ⟨cs, ds, hs, rfl, rfl⟩ := addrSpec?_iff.mp hxy
    have := Grammar.Mailbox.nameAddr (words_iff.mp hw) hs
    rw [← hts]; simpa using this
  · cases h

theorem mailbox?_complete {ts : List Token} {a : NameAddr} (h : Grammar.Mailbox ts a) :
    mailbox? ts = some a := by
  cases h with
  | addrSpec hs =>
    have hs' := hs
    cases hs with
    | mk hl hd h1 h2 =>
      have := addrSpec?_iff.mpr ⟨_, _, hs', rfl, rfl⟩
      cases hl <;> simp [mailbox?, Token.isWord, List.takeWhile, List.dropWhile, this]
  | @nameAddr ws ts words l d hw hs =>
    have hs' := hs
    cases hs with
    | @mk l cs ds hl hd h1 h2 =>
      have := addrSpec?_iff.mpr ⟨_, _, hs', rfl, rfl⟩
      obtain ⟨a, b⟩ := span_stop (p := Token.isWord) (as := ws)
        (cs := [.lt, l, .at, .atom d, .gt]) (isWord_of_words hw) (by simp [Token.isWord])
      simp [mailbox?, a, b, words_iff.mpr hw, this]

theorem mailbox?_iff {ts : List Token} {a : NameAddr} : mailbox? ts = some a ↔ Grammar.Mailbox ts a :=
  ⟨mailbox?_sound, mailbox?_complete⟩

/-- `NameAddr.read?` reads a text as a mailbox exactly when the grammar says it is one. -/
theorem NameAddr.read?_iff {s : String} {a : NameAddr} :
    NameAddr.read? s = some a ↔ Grammar.Text s.toList a := by
  simp only [NameAddr.read?, Grammar.Text, ← String.length_toList]
  split
  · simp only [Option.bind_eq_some_iff, lex_iff, mailbox?_iff, true_and, *]
  · simp [*]

/-! ## Lists -/

theorem mailboxes_iff {groups : List (List Token)} {as : List NameAddr} :
    groups.mapM mailbox? = some as ↔ Mailboxes groups as := by
  induction groups generalizing as with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq]
    exact ⟨fun h => h ▸ .nil, fun h => by cases h; rfl⟩
  | cons g groups ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq]
    constructor
    · rintro ⟨a, ha, as', has, rfl⟩
      exact .cons (mailbox?_sound ha) (ih.mp has)
    · rintro (_ | ⟨ha, has⟩)
      exact ⟨_, mailbox?_complete ha, _, ih.mpr has, rfl⟩

theorem intercalate_cons_cons {α : Type} (sep g g' : List α) (gs : List (List α)) :
    sep.intercalate (g :: g' :: gs) = g ++ sep ++ sep.intercalate (g' :: gs) := by
  simp [List.intercalate, List.intersperse]

theorem splitCommas_ne_nil (ts : List Token) : splitCommas ts ≠ [] := by
  fun_induction splitCommas ts <;> simp_all

theorem intercalate_splitCommas (ts : List Token) :
    [Token.comma].intercalate (splitCommas ts) = ts := by
  fun_induction splitCommas ts with
  | case1 => rfl
  | case2 ts ih =>
    obtain ⟨g, gs, h⟩ := List.exists_cons_of_ne_nil (splitCommas_ne_nil ts)
    rw [h] at ih ⊢
    rw [intercalate_cons_cons, ih]; rfl
  | case3 t ts _ g gs h ih =>
    rw [h] at ih
    cases gs with
    | nil => simpa [List.intercalate, List.intersperse] using ih
    | cons g' gs =>
      rw [intercalate_cons_cons] at ih ⊢
      rw [← ih]; simp
  | case4 t ts _ h => exact absurd h (splitCommas_ne_nil ts)

theorem splitCommas_append {g : List Token} (hg : Token.comma ∉ g) (ts : List Token) :
    splitCommas (g ++ ts) =
      match splitCommas ts with
      | g' :: gs => (g ++ g') :: gs
      | [] => [g] := by
  induction g with
  | nil =>
    cases h : splitCommas ts with
    | nil => exact absurd h (splitCommas_ne_nil ts)
    | cons => simp [h]
  | cons t g ih =>
    have ht : t ≠ .comma := fun h => hg (by simp [h])
    rw [List.cons_append, splitCommas.eq_def]
    cases t <;> first | exact absurd rfl ht | skip
    all_goals
      simp only [ih (fun h => hg (by simp [h]))]
      cases splitCommas ts <;> simp

theorem splitCommas_intercalate {groups : List (List Token)} (hne : groups ≠ [])
    (h : ∀ g ∈ groups, Token.comma ∉ g) :
    splitCommas ([Token.comma].intercalate groups) = groups := by
  induction groups with
  | nil => exact absurd rfl hne
  | cons g groups ih =>
    cases groups with
    | nil =>
      have := splitCommas_append (h g (by simp)) []
      simpa [List.intercalate, List.intersperse, splitCommas] using this
    | cons g' gs =>
      rw [intercalate_cons_cons, List.append_assoc, splitCommas_append (h g (by simp))]
      simp only [List.singleton_append, splitCommas]
      rw [ih (by simp) (fun x hx => h x (by simp [hx]))]
      simp

theorem comma_not_mem_of_mailbox {ts : List Token} {a : NameAddr} (h : Grammar.Mailbox ts a) :
    Token.comma ∉ ts := by
  have haddr : ∀ {ts l d}, AddrSpec ts l d → Token.comma ∉ ts := by
    intro ts l d h
    cases h with
    | mk hl => cases hl <;> simp
  cases h with
  | addrSpec hs => exact haddr hs
  | nameAddr hw hs =>
    intro hm
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hm
    rcases hm with (hm | hm) | hm
    · exact absurd (isWord_of_words hw _ hm) (by simp [Token.isWord])
    · exact haddr hs hm
    · simp at hm

theorem comma_not_mem_of_mailboxes {groups : List (List Token)} {as : List NameAddr}
    (h : Mailboxes groups as) : ∀ g ∈ groups, Token.comma ∉ g := by
  induction h with
  | nil => simp
  | cons ha _ ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact comma_not_mem_of_mailbox ha
    · exact ih g hg

/-- `NameAddr.readList?` reads a text as mailboxes exactly when the grammar says it is a list of
them. -/
theorem NameAddr.readList?_iff {s : String} {as : List NameAddr} :
    NameAddr.readList? s = some as ↔ Grammar.ListText s.toList as := by
  simp only [NameAddr.readList?, Grammar.ListText, ← String.length_toList]
  split
  · simp only [Option.bind_eq_some_iff, lex_iff, mailboxes_iff, true_and, *]
    constructor
    · rintro ⟨ts, ht, hm⟩
      exact ⟨_, splitCommas_ne_nil ts, by rwa [intercalate_splitCommas], hm⟩
    · rintro ⟨groups, hne, ht, hm⟩
      exact ⟨_, ht, by rwa [splitCommas_intercalate hne (comma_not_mem_of_mailboxes hm)]⟩
  · simp [*]

/-! ## No control or hidden character -/

/-- Every character of the name and of both sides of the address is `clean`: none is a control
character of ASCII, so none ends a line, and none is `hidden`. -/
def NameAddr.Clean (a : NameAddr) : Prop :=
  (∀ c ∈ a.name.toList, clean c = true) ∧ (∀ c ∈ a.localPart.toList, clean c = true) ∧
    ∀ c ∈ a.domain.toList, clean c = true

def Token.Formed : Token → Prop
  | .atom cs => cs ≠ [] ∧ ∀ c ∈ cs, wordChar c = true
  | .quoted cs => ∀ c ∈ cs, quotable c = true
  | _ => True

def Token.Clean : Token → Prop
  | .atom cs | .quoted cs => ∀ c ∈ cs, clean c = true
  | _ => True

theorem quotable_of_quoted {body ds : List Char} (h : Quoted body ds) :
    ∀ c ∈ ds, quotable c = true := by
  induction h with
  | nil => simp
  | plain hc _ ih =>
    intro c hm
    rcases List.mem_cons.mp hm with rfl | hm
    · simp only [qtext, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
      simpa [quotable] using hc.imp (·.1.1) id
    · exact ih c hm
  | pair hc _ ih =>
    intro c hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hc
    · exact ih c hm

theorem formed_of_tokens {cs : List Char} {ts : List Token} (h : Tokens cs ts) :
    ∀ t ∈ ts, t.Formed := by
  induction h with
  | nil => simp
  | blank _ _ ih => exact ih
  | delimiter hd _ ih =>
    intro t hm
    rcases List.mem_cons.mp hm with rfl | hm
    · unfold delimiter? at hd
      repeat' split at hd
      all_goals first | cases hd; trivial | cases hd
    · exact ih t hm
  | quoted hq _ ih =>
    intro t hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact quotable_of_quoted hq
    · exact ih t hm
  | atom hne hall _ _ ih =>
    intro t hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨hne, hall⟩
    · exact ih t hm

theorem quotable_of_wordChar {c : Char} (h : wordChar c = true) : quotable c = true := by
  simp only [wordChar, Bool.and_eq_true] at h
  simp [quotable, h.1]

theorem clean_of_quotable {c : Char} (h : quotable c = true) : clean c = true := by
  simp only [quotable, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | rfl
  · simp only [printing, visible, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    simp only [clean, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true']
    rcases h with h | h
    · exact ⟨by omega, by simp [hidden]; omega⟩
    · exact ⟨by omega, h.2⟩
  · simp [clean, hidden]

theorem clean_of_formed {t : Token} (h : t.Formed) : t.Clean := by
  cases t with
  | atom cs => exact fun c hc => clean_of_quotable (quotable_of_wordChar (h.2 c hc))
  | quoted cs => exact fun c hc => clean_of_quotable (h c hc)
  | _ => trivial

theorem clean_of_tokens {cs : List Char} {ts : List Token} (h : Tokens cs ts) :
    ∀ t ∈ ts, t.Clean := fun t ht => clean_of_formed (formed_of_tokens h t ht)

theorem clean_of_decodeWord? {charset text ds : List Char} {encoding : Char}
    (h : decodeWord? charset encoding text = some ds) : ∀ c ∈ ds, clean c = true := by
  simp only [decodeWord?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, chars, _, h⟩ := h
  split at h
  · cases h; exact List.all_eq_true.mp ‹_›
  · cases h

theorem clean_of_word {t : Token} {w : Bool × List Char} (h : Word t w) (ht : t.Clean) :
    ∀ c ∈ w.2, clean c = true := by
  cases h with
  | atom => exact ht
  | encoded _ hd => exact clean_of_decodeWord? hd
  | quoted => exact ht

theorem clean_of_joinWords {words : List (Bool × List Char)}
    (h : ∀ w ∈ words, ∀ c ∈ w.2, clean c = true) : ∀ c ∈ joinWords words, clean c = true := by
  fun_induction joinWords words with
  | case1 => simp
  | case2 e w => exact h (e, w) (by simp)
  | case3 e w e' w' rest _ ih =>
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h (e, w) (by simp) c hc
    · exact ih (fun x hx => h x (by simp [hx])) c hc
  | case4 e w e' w' rest _ ih =>
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h (e, w) (by simp) c hc
    · rcases List.mem_cons.mp hc with rfl | hc
      · simp [clean, hidden]
      · exact ih (fun x hx => h x (by simp [hx])) c hc

theorem clean_of_words {ts : List Token} {words : List (Bool × List Char)} (h : Words ts words)
    (ht : ∀ t ∈ ts, t.Clean) : ∀ w ∈ words, ∀ c ∈ w.2, clean c = true := by
  induction h with
  | nil => simp
  | cons hw _ ih =>
    intro w hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact clean_of_word hw (ht _ (by simp))
    · exact ih (fun t h => ht t (by simp [h])) w hm

theorem clean_of_addrSpec {ts : List Token} {l d : List Char} (h : AddrSpec ts l d)
    (ht : ∀ t ∈ ts, t.Clean) : (∀ c ∈ l, clean c = true) ∧ ∀ c ∈ d, clean c = true := by
  cases h with
  | mk hl =>
    refine ⟨?_, ht (.atom d) (by simp)⟩
    cases hl
    · exact ht (.atom l) (by simp)
    · exact ht (.quoted l) (by simp)

theorem clean_of_mailbox {ts : List Token} {a : NameAddr} (h : Grammar.Mailbox ts a)
    (ht : ∀ t ∈ ts, t.Clean) : a.Clean := by
  cases h with
  | addrSpec hs =>
    obtain ⟨hl, hd⟩ := clean_of_addrSpec hs ht
    exact ⟨by simp, by simpa using hl, by simpa using hd⟩
  | nameAddr hw hs =>
    obtain ⟨hl, hd⟩ := clean_of_addrSpec hs (fun t h => ht t (by simp [h]))
    have hn := clean_of_joinWords (clean_of_words hw (fun t h => ht t (by simp [h])))
    exact ⟨by simpa using hn, by simpa using hl, by simpa using hd⟩

/-- What `NameAddr.read?` reads holds no control or hidden character, whatever the text and its
encoded words held. -/
theorem NameAddr.read?_clean {s : String} {a : NameAddr} (h : NameAddr.read? s = some a) :
    a.Clean := by
  obtain ⟨-, ts, ht, hm⟩ := NameAddr.read?_iff.mp h
  exact clean_of_mailbox hm (clean_of_tokens ht)

theorem mem_intercalate {α : Type} {sep g : List α} {groups : List (List α)} {x : α}
    (hg : g ∈ groups) (hx : x ∈ g) : x ∈ sep.intercalate groups := by
  induction groups with
  | nil => cases hg
  | cons g' groups ih =>
    cases groups with
    | nil =>
      rcases List.mem_cons.mp hg with rfl | hg
      · simpa [List.intercalate, List.intersperse] using hx
      · cases hg
    | cons g'' gs =>
      rw [intercalate_cons_cons]
      rcases List.mem_cons.mp hg with rfl | hg
      · simp [hx]
      · simp [ih hg]

theorem NameAddr.readList?_clean {s : String} {as : List NameAddr}
    (h : NameAddr.readList? s = some as) : ∀ a ∈ as, a.Clean := by
  obtain ⟨-, groups, -, ht, hm⟩ := NameAddr.readList?_iff.mp h
  have hc := clean_of_tokens ht
  have : ∀ g ∈ groups, ∀ t ∈ g, t.Clean := fun g hg t h => hc t (mem_intercalate hg h)
  clear ht hc h
  induction hm with
  | nil => simp
  | cons ha _ ih =>
    intro a hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact clean_of_mailbox ha (this _ (by simp))
    · exact ih (fun g hg => this g (by simp [hg])) a hm

/-! ## The address reads back -/

theorem quoted_quote {cs : List Char} (h : ∀ c ∈ cs, quotable c = true) :
    Quoted (NameAddr.quote cs) cs := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    have hc := h c (by simp)
    have ih := ih fun d hd => h d (by simp [hd])
    unfold NameAddr.quote
    split
    · exact .pair hc ih
    · exact .plain (by simp_all [qtext, quotable]) ih

theorem length_quote_le (cs : List Char) : (NameAddr.quote cs).length ≤ 2 * cs.length := by
  induction cs with
  | nil => simp [NameAddr.quote]
  | cons c cs ih => unfold NameAddr.quote; split <;> simp only [List.length_cons] <;> omega

theorem tokens_address {cs ds : List Char} (hne : cs ≠ []) (hq : ∀ c ∈ cs, quotable c = true)
    (hd : (Token.atom ds).Formed) :
    ∃ l, LocalPart l cs ∧ Tokens (NameAddr.localText cs ++ '@' :: ds) [l, .at, .atom ds] := by
  have tail : Tokens ('@' :: ds) [.at, .atom ds] :=
    .delimiter (by decide) (by simpa using Tokens.atom (cs := []) hd.1 hd.2 (by simp) .nil)
  unfold NameAddr.localText
  split
  · rename_i h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨.atom cs, .dotAtom h.1, .atom hne h.2 (by simp [wordChar, delimiters]) tail⟩
  · exact ⟨.quoted cs, .quoted hne, by simpa using Tokens.quoted (quoted_quote hq) tail⟩

theorem read?_address_of_addrSpec {ts : List Token} {cs ds : List Char} (h : AddrSpec ts cs ds)
    (ht : ∀ t ∈ ts, t.Formed) :
    NameAddr.read? (String.ofList (NameAddr.localText cs ++ '@' :: ds))
      = some ⟨"", .ofList cs, .ofList ds⟩ := by
  cases h with
  | @mk l _ _ hl hd h1 h2 h3 =>
    have hq : cs ≠ [] ∧ ∀ c ∈ cs, quotable c = true := by
      cases hl with
      | dotAtom hda =>
        exact ⟨by rintro rfl; simp [dotAtom] at hda,
          fun c hc => quotable_of_wordChar ((ht (.atom cs) (by simp)).2 c hc)⟩
      | quoted hne => exact ⟨hne, ht (.quoted cs) (by simp)⟩
    obtain ⟨l', hl', htok⟩ := tokens_address hq.1 hq.2 (ht (.atom ds) (by simp))
    refine NameAddr.read?_iff.mpr ⟨?_, _, by simpa using htok,
      .addrSpec (.mk hl' hd h1 h2 h3)⟩
    have := length_quote_le cs
    have := length_le_utf8ByteSize_ofList cs
    have := length_le_utf8ByteSize_ofList ds
    simp only [utf8Size, local_max_bytes, domain_max_bytes] at h1 h2
    simp only [NameAddr.localText, String.toList_ofList, mailbox_max_chars]
    split <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

theorem read?_address_of_mailbox {ts : List Token} {a : NameAddr} (h : Grammar.Mailbox ts a)
    (ht : ∀ t ∈ ts, t.Formed) : a.address?.isSome = true := by
  cases h with
  | addrSpec hs =>
    simp only [NameAddr.address?, String.toList_ofList, read?_address_of_addrSpec hs ht, ite_true,
      Option.isSome_some]
  | nameAddr _ hs =>
    simp only [NameAddr.address?, String.toList_ofList,
      read?_address_of_addrSpec hs (fun t h => ht t (by simp [h])), ite_true, Option.isSome_some]

/-- An address given, of any `NameAddr`, is read as its local part and domain. -/
theorem NameAddr.address?_reads {a : NameAddr} {s : String} (h : a.address? = some s) :
    NameAddr.read? s = some ⟨"", a.localPart, a.domain⟩ := by
  simp only [NameAddr.address?] at h
  split at h
  · cases h; assumption
  · cases h

/-- What `NameAddr.read?` reads has an address: a quoted local part is quoted again, so its `@`
and spaces stay inside it. -/
theorem NameAddr.read?_address? {s : String} {a : NameAddr} (h : NameAddr.read? s = some a) :
    a.address?.isSome = true := by
  obtain ⟨-, ts, ht, hm⟩ := NameAddr.read?_iff.mp h
  exact read?_address_of_mailbox hm (formed_of_tokens ht)

theorem NameAddr.readList?_address? {s : String} {as : List NameAddr}
    (h : NameAddr.readList? s = some as) : ∀ a ∈ as, a.address?.isSome = true := by
  obtain ⟨-, groups, -, ht, hm⟩ := NameAddr.readList?_iff.mp h
  have hf := formed_of_tokens ht
  have : ∀ g ∈ groups, ∀ t ∈ g, t.Formed := fun g hg t h => hf t (mem_intercalate hg h)
  clear ht hf h
  induction hm with
  | nil => simp
  | cons ha _ ih =>
    intro a hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact read?_address_of_mailbox ha (this _ (by simp))
    · exact ih (fun g hg => this g (by simp [hg])) a hm

end Lanes.Mail
