/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Encoding.Base64

/-!
PEM (RFC 7468) with any label: `-----BEGIN label-----`, the bytes in Base64 on lines of 64
characters, `-----END label-----`. `write` writes a block as Go's `pem.EncodeToMemory` does.
`decode` reads the first block of a text, and what follows it, by Go's `pem.Decode`'s lines: text
before the BEGIN line is skipped, a line may end in CR LF and blanks, and blanks inside the Base64
are dropped. What `write` writes reads back, whatever follows it (`decode_write`).

Go also reads RFC 1421's headers (`Proc-Type: …`), Base64 whose unused bits are not zero, and goes
on to the next BEGIN line when a block does not read; this refuses them (`oracles/README.md`).
-/

@[expose] public section

namespace Lanes.Pem

structure Block where
  label : String
  bytes : ByteArray

/-- `chars` cut into lines of 64, the last shorter. -/
def chunks (chars : List Char) : List (List Char) :=
  if _h : chars = [] then [] else chars.take 64 :: chunks (chars.drop 64)
termination_by chars.length
decreasing_by simp only [List.length_drop]; have := List.length_pos_iff.mpr _h; omega

def chunksLoop (acc : Array (List Char)) (chars : List Char) : Array (List Char) :=
  if _h : chars = [] then acc else chunksLoop (acc.push (chars.take 64)) (chars.drop 64)
termination_by chars.length
decreasing_by simp only [List.length_drop]; have := List.length_pos_iff.mpr _h; omega

theorem chunksLoop_eq (acc : Array (List Char)) (chars : List Char) :
    chunksLoop acc chars = acc ++ (chunks chars).toArray := by
  rw [chunksLoop, chunks]
  split
  · simp
  · rw [chunksLoop_eq]; apply Array.ext'; simp
termination_by chars.length
decreasing_by simp only [List.length_drop]; have := List.length_pos_iff.mpr ‹_›; omega

def chunksTR (chars : List Char) : List (List Char) := (chunksLoop #[] chars).toList

@[csimp] theorem chunks_eq_chunksTR : @chunks = @chunksTR := by
  funext chars; simp [chunksTR, chunksLoop_eq]

def beginLine (label : List Char) : List Char := "-----BEGIN ".toList ++ label ++ "-----".toList
def endLine (label : List Char) : List Char := "-----END ".toList ++ label ++ "-----".toList

def writeList (label : List Char) (bytes : ByteArray) : List Char :=
  beginLine label ++ '\n' :: (chunks (Base64.encode .std bytes).toList).flatMap (· ++ ['\n'])
    ++ endLine label ++ ['\n']

def write (label : String) (bytes : ByteArray) : String := String.ofList (writeList label.toList bytes)

def isBlank (c : Char) : Bool := c == ' ' || c == '\t'

/-- A line as Go's `pem` reads it: without a CR before its LF, nor blanks at its end. -/
def trimLine (l : List Char) : List Char :=
  ((if l.getLast? = some '\r' then l.dropLast else l).reverse.dropWhile isBlank).reverse

def label? (line : List Char) : Option (List Char) :=
  let t := trimLine line
  if "-----BEGIN ".toList.isPrefixOf t && "-----".toList.isSuffixOf t && 16 ≤ t.length then
    some ((t.drop 11).take (t.length - 16))
  else none

/-- The label of the first BEGIN line and the text after it; `line` holds the line so far, last
first. -/
def findBegin (line : List Char) : List Char → Option (List Char × List Char)
  | [] => none
  | '\n' :: rest =>
    match label? line.reverse with
    | some label => some (label, rest)
    | none => findBegin [] rest
  | c :: rest => findBegin (c :: line) rest

/-- The Base64 before the line `stop`, without blanks and CRs, and the text after that line;
`line` holds the line so far and `acc` the Base64 before it, both last first. -/
def body (stop line acc : List Char) : List Char → Option (List Char × List Char)
  | [] => if trimLine line.reverse = stop then some (acc.reverse, []) else none
  | '\n' :: rest =>
    if trimLine line.reverse = stop then some (acc.reverse, rest)
    else body stop [] (line.filter (fun c => !(isBlank c || c == '\r')) ++ acc) rest
  | c :: rest => body stop (c :: line) acc rest

def decodeList (chars : List Char) : Option (List Char × ByteArray × List Char) := do
  let (label, rest) ← findBegin [] chars
  let (text, after) ← body (endLine label) [] [] rest
  let bytes ← Base64.decode .std (String.ofList text)
  return (label, bytes, after)

/-- The first block of `s`, and the text after it. -/
def decode (s : String) : Option (Block × String) :=
  (decodeList s.toList).map fun (label, bytes, rest) => (⟨String.ofList label, bytes⟩, String.ofList rest)

/-! ## What `write` writes reads back -/

theorem flatten_chunks (chars : List Char) : (chunks chars).flatten = chars := by
  rw [chunks]
  split
  · simp_all
  · rw [List.flatten_cons, flatten_chunks (chars.drop 64), List.take_append_drop]
termination_by chars.length
decreasing_by simp only [List.length_drop]; have := List.length_pos_iff.mpr ‹_›; omega

theorem mem_of_mem_chunks {chars c : List Char} {x : Char} (hc : c ∈ chunks chars) (hx : x ∈ c) :
    x ∈ chars := by
  rw [← flatten_chunks chars]
  exact List.mem_flatten.mpr ⟨c, hc, hx⟩

theorem ne_nil_of_mem_chunks {chars c : List Char} (hc : c ∈ chunks chars) : c ≠ [] := by
  rw [chunks] at hc
  split at hc
  · cases hc
  · rename_i h
    rcases List.mem_cons.mp hc with rfl | hc
    · simp; intro h'; exact h (by simpa using h')
    · exact ne_nil_of_mem_chunks hc
termination_by chars.length
decreasing_by simp only [List.length_drop]; have := List.length_pos_iff.mpr ‹_›; omega

/-- A character of Base64: neither a line break, a blank, a CR nor `-`. -/
theorem plain_of_allowed {c : Char} (h : Base64.Encoding.std.Allowed c) :
    c ≠ '\n' ∧ isBlank c = false ∧ c ≠ '\r' ∧ c ≠ '-' := by
  rcases h with ⟨v, rfl⟩ | ⟨_, rfl⟩
  · revert v; decide
  · decide

theorem findBegin_append (line : List Char) {l : List Char} (h : '\n' ∉ l) (rest : List Char) :
    findBegin line (l ++ rest) = findBegin (l.reverse ++ line) rest := by
  induction l generalizing line with
  | nil => rfl
  | cons c l ih =>
    have hc : c ≠ '\n' := fun he => h (he ▸ List.mem_cons_self ..)
    rw [List.cons_append, findBegin.eq_3 _ _ _ hc, ih _ (fun hl => h (List.mem_cons_of_mem c hl))]
    simp

theorem body_append (stop line acc : List Char) {l : List Char} (h : '\n' ∉ l) (rest : List Char) :
    body stop line acc (l ++ rest) = body stop (l.reverse ++ line) acc rest := by
  induction l generalizing line with
  | nil => rfl
  | cons c l ih =>
    have hc : c ≠ '\n' := fun he => h (he ▸ List.mem_cons_self ..)
    rw [List.cons_append, body.eq_3 _ _ _ _ _ hc, ih _ (fun hl => h (List.mem_cons_of_mem c hl))]
    simp

/-- A line that ends in `-` is read as written. -/
theorem trimLine_of_dash {l : List Char} (h : l.getLast? = some '-') : trimLine l = l := by
  have hl : l.reverse.head? = some '-' := by rw [List.head?_reverse, h]
  cases hr : l.reverse with
  | nil => rw [hr] at hl; cases hl
  | cons x rest =>
    rw [hr] at hl
    cases hl
    simp only [trimLine, h, Option.some.injEq, show ('-' : Char) ≠ '\r' by decide, ↓reduceIte, hr,
      List.dropWhile_cons_of_neg (show ¬ isBlank '-' = true by decide)]
    rw [← hr, List.reverse_reverse]

theorem getLast_dashes (xs : List Char) : (xs ++ "-----".toList).getLast? = some '-' := by
  rw [List.getLast?_append]; rfl

theorem getLast_endLine (label : List Char) : (endLine label).getLast? = some '-' := by
  rw [endLine, getLast_dashes]

theorem label?_beginLine (label : List Char) : label? (beginLine label) = some label := by
  have ht : trimLine (beginLine label) = beginLine label :=
    trimLine_of_dash (by rw [beginLine, getLast_dashes])
  have hp : "-----BEGIN ".toList.isPrefixOf (beginLine label) = true := by
    rw [List.isPrefixOf_iff_prefix]; simp [beginLine]
  have hs : "-----".toList.isSuffixOf (beginLine label) = true := by
    rw [List.isSuffixOf_iff_suffix, beginLine]; exact List.suffix_append _ _
  have hl : (beginLine label).length = 16 + label.length := by simp [beginLine]; omega
  simp only [label?, ht, hp, hs, hl, Bool.true_and, decide_eq_true_eq, Nat.le_add_right, ↓reduceIte,
    Option.some.injEq]
  simp [beginLine]

theorem body_chunks (label acc : List Char) (cs : List (List Char))
    (hcs : ∀ c ∈ cs, c ≠ [] ∧ ∀ x ∈ c, x ≠ '\n' ∧ isBlank x = false ∧ x ≠ '\r' ∧ x ≠ '-')
    (rest : List Char) :
    body (endLine label) [] acc (cs.flatMap (· ++ ['\n']) ++ endLine label ++ '\n' :: rest)
      = body (endLine label) [] (cs.flatten.reverse ++ acc) (endLine label ++ '\n' :: rest) := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    have ⟨hne, hc⟩ := hcs c (List.mem_cons_self ..)
    have hnl : '\n' ∉ c := fun h => (hc '\n' h).1 rfl
    have htrim : trimLine c.reverse.reverse ≠ endLine label := by
      intro he
      have hcr : c.getLast? ≠ some '\r' := fun h => (hc '\r' (List.mem_of_getLast? h)).2.2.1 rfl
      have hk : trimLine c = c := by
        cases hr : c.reverse with
        | nil => simp_all
        | cons x more =>
          have hx : x ∈ c := by rw [← List.mem_reverse, hr]; exact List.mem_cons_self ..
          simp only [trimLine, hcr, ↓reduceIte, hr,
            List.dropWhile_cons_of_neg (show ¬ isBlank x = true by simp [(hc x hx).2.1])]
          rw [← hr, List.reverse_reverse]
      rw [List.reverse_reverse, hk] at he
      have : '-' ∈ c := by rw [he]; simp [endLine]
      exact (hc '-' this).2.2.2 rfl
    have hfilter : c.reverse.filter (fun x => !(isBlank x || x == '\r')) = c.reverse :=
      List.filter_eq_self.mpr fun x hx => by
        have := hc x (List.mem_reverse.mp hx)
        simp [this.2.1, this.2.2.1]
    simp only [List.flatMap_cons, List.append_assoc, List.singleton_append]
    rw [body_append _ _ _ hnl, List.append_nil]
    erw [body.eq_2]
    rw [ite_eq_right htrim, hfilter, List.append_eq, ← List.append_assoc, ih _ (fun x hx => hcs x (List.mem_cons_of_mem c hx))]
    simp

theorem decodeList_writeList (label : List Char) (h : '\n' ∉ label) (bytes : ByteArray)
    (rest : List Char) :
    decodeList (writeList label bytes ++ rest) = some (label, bytes, rest) := by
  have hb : '\n' ∉ beginLine label := by simp [beginLine, h]
  have he : '\n' ∉ endLine label := by simp [endLine, h]
  have hcs : ∀ c ∈ chunks (Base64.encode .std bytes).toList,
      c ≠ [] ∧ ∀ x ∈ c, x ≠ '\n' ∧ isBlank x = false ∧ x ≠ '\r' ∧ x ≠ '-' := fun c hc =>
    ⟨ne_nil_of_mem_chunks hc, fun x hx =>
      plain_of_allowed (Base64.allowed_of_mem_encode _ bytes (mem_of_mem_chunks hc hx))⟩
  have hfind : findBegin [] (writeList label bytes ++ rest)
      = some (label, (chunks (Base64.encode .std bytes).toList).flatMap (· ++ ['\n'])
          ++ endLine label ++ '\n' :: rest) := by
    simp only [writeList, List.append_assoc, List.cons_append]
    rw [findBegin_append [] hb, findBegin, List.append_nil, List.reverse_reverse, label?_beginLine]
    simp
  have hbody : body (endLine label) [] []
      ((chunks (Base64.encode .std bytes).toList).flatMap (· ++ ['\n']) ++ endLine label ++ '\n' :: rest)
      = some ((Base64.encode .std bytes).toList, rest) := by
    rw [body_chunks label [] _ hcs, body_append _ _ _ he, body.eq_2, List.append_nil,
      List.reverse_reverse, trimLine_of_dash (getLast_endLine label), ite_eq_left rfl, flatten_chunks]
    simp
  simp only [List.append_assoc] at hbody
  simp [decodeList, hfind, hbody, Base64.decode_encode]

theorem decode_write (label : String) (h : '\n' ∉ label.toList) (bytes : ByteArray) (rest : String) :
    decode (write label bytes ++ rest) = some (⟨label, bytes⟩, rest) := by
  rw [decode, write, String.toList_append, String.toList_ofList, decodeList_writeList _ h]
  simp

end Lanes.Pem
