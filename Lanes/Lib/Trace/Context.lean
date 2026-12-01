/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Encoding.Digits

/-!
W3C Trace Context: the `traceparent` and `tracestate` headers, read once at the edge into typed
ids and written back. `Parent.parse?` reads a `traceparent` as OpenTelemetry's propagator does,
and what `Parent.render` writes reads back (`Parent.parse?_render`). `State.parse` reads a
`tracestate`, as no members when it is not well formed, and what `State.render` writes reads back
(`State.parse?_render`).
-/

@[expose] public section

namespace Lanes.Trace

/-- A trace id: 16 bytes, not all zero. -/
structure TraceId where
  val : Nat
  lt : val < 2 ^ 128
  pos : 0 < val
  deriving DecidableEq

/-- A span id: 8 bytes, not all zero. -/
structure SpanId where
  val : Nat
  lt : val < 2 ^ 64
  pos : 0 < val
  deriving DecidableEq

instance : Repr TraceId where
  reprPrec t _ := s!"<trace {String.ofList (Digits.fixed 16 32 t.val)}>"

instance : Repr SpanId where
  reprPrec s _ := s!"<span {String.ofList (Digits.fixed 16 16 s.val)}>"

/-- An id from random bytes, big-endian; `none` when they are all zero. -/
def TraceId.ofBytes? (bytes : ByteArray) : Option TraceId :=
  let n := bytes.data.foldl (fun n b => 256 * n + b.toNat) 0 % 2 ^ 128
  if h : 0 < n then some ⟨n, Nat.mod_lt _ (by decide), h⟩ else none

def SpanId.ofBytes? (bytes : ByteArray) : Option SpanId :=
  let n := bytes.data.foldl (fun n b => 256 * n + b.toNat) 0 % 2 ^ 64
  if h : 0 < n then some ⟨n, Nat.mod_lt _ (by decide), h⟩ else none

/-- What a `traceparent` names: the trace, the span of the caller, and its flags. -/
structure Parent where
  trace : TraceId
  span : SpanId
  /-- Bit 0 is `sampled`. -/
  flags : UInt8 := 1
  deriving DecidableEq, Repr

def Parent.sampled (p : Parent) : Bool :=
  p.flags &&& 1 == 1

/-- `n` in `width` lowercase hex digits. -/
def hexOf (width n : Nat) : List Char := Digits.fixed 16 width n

/-- Lowercase hex digits only, so that a value has one spelling. -/
def lowerHex? (cs : List Char) : Option Nat :=
  if cs.all (Digits.lower.contains ·) then Digits.ofChars? 16 cs else none

theorem lowerHex?_hexOf (w n : Nat) : lowerHex? (hexOf w n) = some (n % 16 ^ w) := by
  have hall : (hexOf w n).all (Digits.lower.contains ·) = true := by
    simp only [List.all_eq_true, List.contains_iff_mem, hexOf, Digits.fixed, List.mem_map]
    rintro _ ⟨d, hd, rfl⟩
    exact Digits.char_mem_lower (Digits.lt_of_mem_split (by decide) hd)
  simp only [lowerHex?, hall, ↓reduceIte]
  exact Digits.ofChars?_fixed (b := 16) (by decide) (by decide) w n

theorem length_hexOf (w n : Nat) : (hexOf w n).length = w := Digits.length_fixed _ _ _

theorem hexOf_mem_lower {w n : Nat} {c : Char} (h : c ∈ hexOf w n) : c ∈ Digits.lower := by
  simp only [hexOf, Digits.fixed, List.mem_map] at h
  obtain ⟨d, hd, rfl⟩ := h
  exact Digits.char_mem_lower (Digits.lt_of_mem_split (by decide) hd)

def blank (c : Char) : Bool := c == ' ' || c == '\t'

def trimRight (cs : List Char) : List Char := (cs.reverse.dropWhile blank).reverse

/-- Without the blanks at either end. -/
def trim (cs : List Char) : List Char := trimRight (cs.dropWhile blank)

/-! ## `traceparent` -/

namespace Parent

/-- Version `00`: `00-` trace `-` span `-` flags. -/
def chars (p : Parent) : List Char :=
  hexOf 2 0 ++ '-' :: (hexOf 32 p.trace.val ++ '-' :: (hexOf 16 p.span.val ++
    '-' :: hexOf 2 p.flags.toNat))

def render (p : Parent) : String := String.ofList p.chars

/-- The fields in order: the version, trace, span and flags, each its width in lowercase hex,
joined by `-`. A version other than `00` may be followed by `-` and more, which is not read (W3C
Trace Context, "Versioning of traceparent"); version `ff` is refused. -/
def ofChars? (cs : List Char) : Option Parent :=
  let (v, r1) := cs.splitAt 2
  match r1 with
  | '-' :: r2 =>
    let (t, r3) := r2.splitAt 32
    match r3 with
    | '-' :: r4 =>
      let (s, r5) := r4.splitAt 16
      match r5 with
      | '-' :: r6 =>
        let (f, rest) := r6.splitAt 2
        match lowerHex? v, lowerHex? t, lowerHex? s, lowerHex? f with
        | some version, some trace, some span, some flags =>
          if v.length == 2 && t.length == 32 && s.length == 16 && f.length == 2 && version != 255
              && (rest.isEmpty || (version != 0 && rest.head? == some '-')) then
            if ht : 0 < trace ∧ trace < 2 ^ 128 then
              if hs : 0 < span ∧ span < 2 ^ 64 then
                some ⟨⟨trace, ht.2, ht.1⟩, ⟨span, hs.2, hs.1⟩, flags.toUInt8⟩
              else none
            else none
          else none
        | _, _, _, _ => none
      | _ => none
    | _ => none
  | _ => none

/-- OpenTelemetry's propagator reads no longer `traceparent`. -/
def maxLength : Nat := 512

def parse? (s : String) : Option Parent :=
  if s.length ≤ maxLength then ofChars? (trim s.toList) else none

theorem ofChars?_chars (p : Parent) : ofChars? p.chars = some p := by
  obtain ⟨⟨t, tlt, tpos⟩, ⟨s, slt, spos⟩, f⟩ := p
  have v : lowerHex? (hexOf 2 0) = some 0 := by rw [lowerHex?_hexOf]
  have tr : lowerHex? (hexOf 32 t) = some t := by
    rw [lowerHex?_hexOf, Nat.mod_eq_of_lt (by simpa using tlt)]
  have sp : lowerHex? (hexOf 16 s) = some s := by
    rw [lowerHex?_hexOf, Nat.mod_eq_of_lt (by simpa using slt)]
  have fl : lowerHex? (hexOf 2 f.toNat) = some f.toNat := by
    rw [lowerHex?_hexOf, Nat.mod_eq_of_lt (by simpa using f.toNat_lt)]
  simp only [ofChars?, chars, List.splitAt_eq, List.take_left' (length_hexOf _ _),
    List.drop_left' (length_hexOf _ _), List.take_of_length_le (Nat.le_of_eq (length_hexOf _ _)),
    List.drop_of_length_le (Nat.le_of_eq (length_hexOf _ _)), v, tr, sp, fl, length_hexOf]
  simp [tpos, spos, tlt, slt]

private theorem dropWhile_blank_chars (p : Parent) : p.chars.dropWhile blank = p.chars := by
  have : hexOf 2 0 = ['0', '0'] := by decide
  simp [chars, this, blank]

private theorem not_blank_of_lower {c : Char} (h : c ∈ Digits.lower) : blank c = false := by
  revert c; decide

theorem trim_chars (p : Parent) : trim p.chars = p.chars := by
  rw [trim, dropWhile_blank_chars, trimRight]
  have hne : hexOf 2 p.flags.toNat ≠ [] := by
    intro h; have := length_hexOf 2 p.flags.toNat; simp [h] at this
  obtain ⟨init, last, hl⟩ := List.eq_nil_or_concat (hexOf 2 p.flags.toNat) |>.resolve_left hne
  have hlast : blank last = false :=
    not_blank_of_lower (hexOf_mem_lower (w := 2) (n := p.flags.toNat) (by simp [hl]))
  have : p.chars.reverse = last :: (init.reverse ++ ['-'] ++ (hexOf 16 p.span.val).reverse ++
      ['-'] ++ (hexOf 32 p.trace.val).reverse ++ ['-'] ++ (hexOf 2 0).reverse) := by
    simp [chars, hl]
  rw [this, List.dropWhile_cons_of_neg (by simp [hlast]), ← this, List.reverse_reverse]

/-- What `render` writes reads back. -/
theorem parse?_render (p : Parent) : parse? p.render = some p := by
  have : p.render.length ≤ maxLength := by
    have h : p.chars.length = 55 := by simp [chars, length_hexOf]
    simp [render, String.length_ofList, h, maxLength]
  simp only [render] at this
  simp only [parse?, render, this, ↓reduceIte, String.toList_ofList, trim_chars, ofChars?_chars]

end Parent

/-! ## `tracestate` -/

namespace State

def lcAlpha (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'

def digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def keyChar (c : Char) : Bool :=
  lcAlpha c || digit c || c == '_' || c == '-' || c == '*' || c == '/'

/-- A simple key, or `tenant@system`. -/
def keyValid (cs : List Char) : Bool :=
  if cs.contains '@' then
    match cs.takeWhile (· != '@'), cs.dropWhile (· != '@') with
    | t :: tenant, '@' :: s :: system =>
      (lcAlpha t || digit t) && tenant.length ≤ 240 && tenant.all keyChar
        && lcAlpha s && system.length ≤ 13 && system.all keyChar
    | _, _ => false
  else
    match cs with
    | c :: rest => lcAlpha c && rest.length ≤ 255 && rest.all keyChar
    | [] => false

def nblk (c : Char) : Bool :=
  let n := c.toNat
  (0x21 ≤ n && n ≤ 0x2B) || (0x2D ≤ n && n ≤ 0x3C) || (0x3E ≤ n && n ≤ 0x7E)

def valueChar (c : Char) : Bool := c == ' ' || nblk c

def valueValid (cs : List Char) : Bool :=
  !cs.isEmpty && cs.length ≤ 256 && cs.all valueChar && (cs.getLast?.any nblk)

structure Member where
  key : String
  value : String
  keyValid : keyValid key.toList = true
  valueValid : valueValid value.toList = true
  deriving DecidableEq

instance : Repr Member where
  reprPrec m _ := s!"<{m.key}={m.value}>"

/-- At most 32 members, no key twice. -/
def maxMembers : Nat := 32

end State

structure State where
  members : List State.Member := []
  length_le : members.length ≤ State.maxMembers := by decide
  nodup : (members.map (·.key)).Nodup := by decide
  deriving DecidableEq

namespace State

/-- The pieces between the commas. -/
def pieces : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    match pieces cs with
    | p :: ps => if c == ',' then [] :: p :: ps else (c :: p) :: ps
    | [] => [[c]]

def member? (cs : List Char) : Option Member :=
  let k := cs.takeWhile (· != '=')
  match cs.dropWhile (· != '=') with
  | '=' :: v =>
    if hk : keyValid k = true then
      if hv : valueValid v = true then
        some ⟨String.ofList k, String.ofList v, by simpa using hk, by simpa using hv⟩
      else none
    else none
  | _ => none

/-- Each member without the blanks around it; an empty member is skipped. -/
def members? (cs : List Char) : Option (List Member) :=
  (((pieces cs).map trim).filter (!·.isEmpty)).mapM member?

/-- OpenTelemetry's propagator reads no longer `tracestate`. -/
def maxLength : Nat := 8192

def parse? (s : String) : Option State :=
  if s.length > maxLength then none else
  match members? s.toList with
  | some ms =>
    if h : ms.length ≤ maxMembers ∧ (ms.map (·.key)).Nodup then
      some { members := ms, length_le := h.1, nodup := h.2 }
    else none
  | none => none

/-- A `tracestate` that is not well formed is none: its members are dropped, not passed on. -/
def parse (s : String) : State := (parse? s).getD {}

def Member.chars (m : Member) : List Char := m.key.toList ++ '=' :: m.value.toList

def render (st : State) : String :=
  String.ofList (List.intercalate [','] (st.members.map Member.chars))

private theorem pieces_ne_nil (cs : List Char) : pieces cs ≠ [] := by
  cases cs with
  | nil => simp [pieces]
  | cons c cs => simp only [pieces]; split <;> (try split) <;> simp

private theorem pieces_append {xs ys : List Char} (h : ',' ∉ xs) :
    pieces (xs ++ ',' :: ys) = xs :: pieces ys := by
  induction xs with
  | nil =>
    simp only [List.nil_append, pieces]
    cases hp : pieces ys with
    | nil => exact absurd hp (pieces_ne_nil ys)
    | cons p ps => simp
  | cons c cs ih =>
    have hc : c ≠ ',' := fun e => h (e ▸ List.mem_cons_self)
    have hcs : ',' ∉ cs := fun m => h (List.mem_cons_of_mem _ m)
    simp [pieces, ih hcs, hc]

private theorem pieces_of_not_mem {xs : List Char} (h : ',' ∉ xs) : pieces xs = [xs] := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    have hc : c ≠ ',' := fun e => h (e ▸ List.mem_cons_self)
    have hcs : ',' ∉ cs := fun m => h (List.mem_cons_of_mem _ m)
    simp [pieces, ih hcs, hc]

private theorem pieces_intercalate {xs : List (List Char)} (hne : xs ≠ [])
    (h : ∀ x ∈ xs, ',' ∉ x) : pieces (List.intercalate [','] xs) = xs := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x rest ih =>
    cases rest with
    | nil => simpa using pieces_of_not_mem (h x (by simp))
    | cons y ys =>
      rw [List.intercalate_cons_cons]
      simp only [List.append_assoc, List.singleton_append]
      rw [pieces_append (h x (by simp)), ih (by simp) fun z hz => h z (List.mem_cons_of_mem _ hz)]

private theorem not_blank {c : Char} {p : Char → Bool} (hs : p ' ' = false)
    (ht : p '\t' = false) (h : p c = true) : blank c = false := by
  simp only [blank, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  constructor <;> (rintro rfl; simp_all)

private theorem keyChar_ne {c : Char} (h : keyChar c = true) :
    c ≠ ',' ∧ c ≠ '=' ∧ c ≠ '@' ∧ blank c = false := by
  refine ⟨?_, ?_, ?_, not_blank (p := keyChar) (by decide) (by decide) h⟩ <;>
    (rintro rfl; revert h; decide)

private theorem lead_ne {c : Char} (h : (lcAlpha c || digit c) = true) :
    c ≠ ',' ∧ c ≠ '=' ∧ c ≠ '@' ∧ blank c = false := by
  refine ⟨?_, ?_, ?_, not_blank (p := fun c => lcAlpha c || digit c) (by decide) (by decide) h⟩ <;>
    (rintro rfl; revert h; decide)

private theorem valueChar_ne {c : Char} (h : valueChar c = true) : c ≠ ',' ∧ c ≠ '=' := by
  refine ⟨?_, ?_⟩ <;> (rintro rfl; revert h; decide)

private theorem nblk_blank {c : Char} (h : nblk c = true) : blank c = false :=
  not_blank (p := nblk) (by decide) (by decide) h

private theorem chars_ne {c : Char} (h : (lcAlpha c || digit c) = true ∨ keyChar c = true) :
    c ≠ ',' ∧ c ≠ '=' := by
  rcases h with h | h
  · exact ⟨(lead_ne h).1, (lead_ne h).2.1⟩
  · exact ⟨(keyChar_ne h).1, (keyChar_ne h).2.1⟩

/-- A key holds no `,` or `=` and does not start with a blank. -/
private theorem key_chars {cs : List Char} (h : keyValid cs = true) :
    (∀ c ∈ cs, c ≠ ',' ∧ c ≠ '=') ∧ ∃ c rest, cs = c :: rest ∧ blank c = false := by
  unfold keyValid at h
  split at h
  · split at h
    · rename_i t tenant s system htake hdrop
      have hcs : cs = (t :: tenant) ++ '@' :: s :: system := by
        rw [← htake, ← hdrop, List.takeWhile_append_dropWhile]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨⟨ht, -⟩, htn⟩, hs⟩, -⟩, hsy⟩ := h
      refine ⟨?_, t, tenant ++ '@' :: s :: system, by simp [hcs], (lead_ne ht).2.2.2⟩
      intro c hc
      rw [hcs] at hc
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | hc | rfl | rfl | hc
      · exact chars_ne (.inl ht)
      · exact chars_ne (.inr (htn c hc))
      · decide
      · exact chars_ne (.inl (by simp [hs]))
      · exact chars_ne (.inr (hsy c hc))
    · cases h
  · split at h
    · rename_i c rest _
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨hc, -⟩, hr⟩ := h
      refine ⟨?_, c, rest, rfl, (lead_ne (by simp [hc])).2.2.2⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact chars_ne (.inl (by simp [hc]))
      · exact chars_ne (.inr (hr x hx))
    · cases h

/-- A value holds no `,` or `=` and ends with a character that is not blank. -/
private theorem value_chars {cs : List Char} (h : valueValid cs = true) :
    (∀ c ∈ cs, c ≠ ',' ∧ c ≠ '=') ∧ ∃ init c, cs = init ++ [c] ∧ blank c = false := by
  unfold valueValid at h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_eq_false_iff,
    decide_eq_true_eq, List.all_eq_true, Option.any_eq_true] at h
  obtain ⟨⟨⟨hne, -⟩, hall⟩, last, hlast, hn⟩ := h
  refine ⟨fun c hc => valueChar_ne (hall c hc), ?_⟩
  obtain ⟨init, c, rfl⟩ := List.eq_nil_or_concat cs |>.resolve_left hne
  simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton,
    Option.some_or, Option.some.injEq] at hlast
  exact ⟨init, c, by simp, hlast ▸ nblk_blank hn⟩

private theorem member_chars (m : Member) :
    (∀ c ∈ m.chars, c ≠ ',') ∧ m.chars.dropWhile blank = m.chars ∧
      trimRight m.chars = m.chars ∧ m.chars ≠ [] := by
  obtain ⟨hk, c, rest, hcs, hc⟩ := key_chars m.keyValid
  obtain ⟨hv, init, l, hvs, hl⟩ := value_chars m.valueValid
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Member.chars, List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact (hk x hx).1
    · decide
    · exact (hv x hx).1
  · simp [Member.chars, hcs, hc]
  · have : m.chars.reverse = l :: (init.reverse ++ '=' :: m.key.toList.reverse) := by
      simp [Member.chars, hvs]
    rw [trimRight, this, List.dropWhile_cons_of_neg (by simp [hl]), ← this, List.reverse_reverse]
  · simp [Member.chars]

private theorem member?_chars (m : Member) : member? m.chars = some m := by
  obtain ⟨hk, -⟩ := key_chars m.keyValid
  have hne : ∀ c ∈ m.key.toList, (c != '=') = true := by simpa using fun c hc => (hk c hc).2
  have htake : m.chars.takeWhile (· != '=') = m.key.toList := by
    rw [Member.chars, List.takeWhile_append_of_pos hne]; simp
  have hdrop : m.chars.dropWhile (· != '=') = '=' :: m.value.toList := by
    rw [Member.chars, List.dropWhile_append_of_pos hne]; simp
  obtain ⟨key, value, kv, vv⟩ := m
  simp only [member?, htake, hdrop] at *
  simp [kv, vv]

/-- What `render` writes reads back, when it is within the length the propagator reads. -/
theorem parse?_render (st : State) (h : st.render.length ≤ maxLength) :
    parse? st.render = some st := by
  obtain ⟨ms, hlen, hnd⟩ := st
  have hmembers : members? (List.intercalate [','] (ms.map Member.chars)) = some ms := by
    cases ms with
    | nil => rfl
    | cons m rest =>
      have htrim : ∀ x : Member, trim x.chars = x.chars := fun x => by
        simp [trim, (member_chars x).2.1, (member_chars x).2.2.1]
      rw [members?, pieces_intercalate (by simp) (by
        simp only [List.mem_map]; rintro _ ⟨x, -, rfl⟩; exact fun h => (member_chars x).1 _ h rfl)]
      rw [List.map_map, show (trim ∘ Member.chars) = Member.chars from funext htrim]
      rw [List.filter_eq_self.mpr (by
        intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨y, -, rfl⟩ := hx
        simpa using (member_chars y).2.2.2)]
      rw [List.mapM_map, show (member? ∘ Member.chars) = (pure ·) from funext member?_chars,
        List.mapM_pure]
      simp [pure]
  have hle : ¬ (render ⟨ms, hlen, hnd⟩).length > maxLength := by omega
  simp only [render] at hle
  simp only [parse?, render, hle, ↓reduceIte, String.toList_ofList, hmembers, hlen, hnd,
    and_self, dite_true]

theorem parse_render (st : State) (h : st.render.length ≤ maxLength) : parse st.render = st := by
  simp [parse, parse?_render st h]

end State

end Lanes.Trace
