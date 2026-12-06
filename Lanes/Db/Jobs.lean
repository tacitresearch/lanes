/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Migration
public import Lanes.Data.Declare
public import Lanes.Db.ReadOnly
public import Lanes.Db.DbM
public import Lanes.Lib.Encoding.Json.Classes

/-!
# Jobs: work in a table, due at a time

A job is a row of a table (`Queue`): its work, the time it is due, a key its requester chose,
and how far it has got. Everything that must outlive the process is in the row, so a restart
loses nothing. The outbox is a jobs table whose jobs
are effects (an HTTP call, an email, a payment), written in the transaction that causes them and
due at once; a schedule is a job that runs again `every_ms` after each
success. The attempts of one run share an idempotency key and two runs of a job do not
(`Run.key`): a schedule behind a receiver that honours keys takes effect at every run.

The transactions:

- `enqueue` adds a job in the requester's transaction, under an id the requester gives: a fresh
  one of its handler's context (`Handler.Ctx.id`). A key already in the table makes it a no-op,
  which answers the job that holds it: a request that enqueues twice enqueues once. It inserts
  first and looks the key up only when the insert wrote nothing, so that the read of "no job
  holds this key" and the write are one statement.
- `listDue` reads the ids of the jobs due by `now_ms`, earliest first, at most `limit`. It is a
  query, so it writes nothing and a driver may run it read only.
- `claim` takes one job by its id, if it is still pending and due by `now_ms`: it is leased, so
  that it is due again `lease_ms` later if no answer comes, and its attempts are counted. A job
  whose attempts are all used is failed instead of being taken again. A listing may be stale by
  the time of the claim, so the claim reads the job again.
- `finish` records the answer to one attempt: done, failed, or due again after a backoff. The
  attempt is named by the job's `lease`, which every claim and every finish changes, so an answer
  to an older attempt, or a second answer to this one, changes nothing.
- `finishAll` records the answers to several attempts in one transaction, each as `finish`
  does: an answer that no longer counts changes nothing and the others are recorded. It records
  every answer it is given: the worker bounds the batch.
- `cancel` stops a job that has not ended.

Each decision is a pure function of the job (`Config.claimed`, `Config.finished`); the
transactions only read and write rows, and the worker (`Lanes/Db/Worker.lean`) only carries
them. Every limit is in `Config`.
-/

@[expose] public section

namespace Lanes.Db.Jobs

inductive Status where
  | pending
  | done
  | failed
  | cancelled
  deriving DecidableEq, Repr, Hashable

def Status.code : Status → Int64
  | .pending => 0
  | .done => 1
  | .failed => 2
  | .cancelled => 3

def Status.ofCode (i : Int64) : Option Status :=
  if i = 0 then some .pending else if i = 1 then some .done
  else if i = 2 then some .failed else if i = 3 then some .cancelled else none

theorem Status.ofCode_code (s : Status) : Status.ofCode s.code = some s := by
  cases s <;> decide

/-- How a job's work is written in its row, and read back. -/
structure Payload (W : Type) where
  encode : W → String
  decode : String → Option W
  decode_encode : ∀ w, decode (encode w) = some w

namespace Payload

def text : Payload String := { encode := id, decode := some, decode_encode := fun _ => rfl }

def int64 : Payload Int64 where
  encode i := toString i.toInt
  decode s := s.toInt?.map Int64.ofInt
  decode_encode i := by simp only [Int.toString_eq_repr, Int.toInt?_repr, Option.map_some, Int64.ofInt_toInt]

/-- Another type, through a map each way that gets each value back. -/
def iso {A B : Type} (p : Payload A) (to : B → A) (of : A → B) (h : ∀ b, of (to b) = b) : Payload B where
  encode b := p.encode (to b)
  decode s := (p.decode s).map of
  decode_encode b := by simp [p.decode_encode, h]

/-- Two values, the first written without `:`, then `:`, then the second. -/
def pair {A B : Type} (p : Payload A) (q : Payload B) (hp : ∀ a, ∀ c ∈ (p.encode a).toList, c ≠ ':') :
    Payload (A × B) where
  encode ab := p.encode ab.1 ++ ":" ++ q.encode ab.2
  decode s :=
    match s.toList.dropWhile (· != ':') with
    | ':' :: rest => do
      let a ← p.decode (String.ofList (s.toList.takeWhile (· != ':')))
      let b ← q.decode (String.ofList rest)
      pure (a, b)
    | _ => none
  decode_encode ab := by
    obtain ⟨a, b⟩ := ab
    have hl : (p.encode a ++ ":" ++ q.encode b).toList = (p.encode a).toList ++ ':' :: (q.encode b).toList := by
      simp
    have hpos : ∀ c ∈ (p.encode a).toList, (c != ':') = true := fun c hc => by simpa using hp a c hc
    simp only [hl, List.dropWhile_append_of_pos hpos, List.takeWhile_append_of_pos hpos]
    simp [List.dropWhile, List.takeWhile, String.ofList_toList, p.decode_encode, q.decode_encode]

theorem encode_inj {A : Type} (p : Payload A) {a b : A} (h : p.encode a = p.encode b) : a = b := by
  simpa [p.decode_encode] using congrArg p.decode h

theorem nat_colon (n : Nat) : ∀ c ∈ n.repr.toList, c ≠ ':' := by
  intro c hc heq
  subst heq
  rw [Nat.toList_repr] at hc
  have := Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) hc
  revert this; decide

theorem int64_colon (i : Int64) : ∀ c ∈ (int64.encode i).toList, c ≠ ':' := by
  intro c hc
  simp only [int64, Int.toString_eq_repr, Int.repr_eq_ite] at hc
  split at hc
  · exact nat_colon _ c hc
  · simp only [String.toList_append, List.mem_append] at hc
    rcases hc with hc | hc
    · simp at hc; subst hc; decide
    · exact nat_colon _ c hc

def bool : Payload Bool where
  encode b := if b then "1" else "0"
  decode
    | "1" => some true
    | "0" => some false
    | _ => none
  decode_encode b := by cases b <;> rfl

theorem bool_colon (b : Bool) : ∀ c ∈ (bool.encode b).toList, c ≠ ':' := by
  cases b <;> decide

def nat : Payload Nat where
  encode n := toString n
  decode s := s.toNat?
  decode_encode n := by simp [Nat.toNat?_repr]

def option {A : Type} (p : Payload A) : Payload (Option A) where
  encode
    | none => "0"
    | some a => "1:" ++ p.encode a
  decode s :=
    match s.toList with
    | ['0'] => some none
    | '1' :: ':' :: rest => (p.decode (String.ofList rest)).map some
    | _ => none
  decode_encode
    | none => rfl
    | some a => by simp [String.toList_append, String.ofList_toList, p.decode_encode]

def sum {A B : Type} (p : Payload A) (q : Payload B) : Payload (A ⊕ B) where
  encode
    | .inl a => "L:" ++ p.encode a
    | .inr b => "R:" ++ q.encode b
  decode s :=
    match s.toList with
    | 'L' :: ':' :: rest => (p.decode (String.ofList rest)).map .inl
    | 'R' :: ':' :: rest => (q.decode (String.ofList rest)).map .inr
    | _ => none
  decode_encode
    | .inl a => by simp [String.toList_append, String.ofList_toList, p.decode_encode]
    | .inr b => by simp [String.toList_append, String.ofList_toList, q.decode_encode]

namespace JsonWire

def hexDigit (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | 9 => '9'
  | 10 => 'a' | 11 => 'b' | 12 => 'c' | 13 => 'd' | 14 => 'e'
  | _ => 'f'

def unhexDigit : Char → Option Nat
  | '0' => some 0 | '1' => some 1 | '2' => some 2 | '3' => some 3 | '4' => some 4
  | '5' => some 5 | '6' => some 6 | '7' => some 7 | '8' => some 8 | '9' => some 9
  | 'a' | 'A' => some 10 | 'b' | 'B' => some 11 | 'c' | 'C' => some 12
  | 'd' | 'D' => some 13 | 'e' | 'E' => some 14 | 'f' | 'F' => some 15
  | _ => none

theorem unhexDigit_hexDigit {n : Nat} (h : n < 16) : unhexDigit (hexDigit n) = some n := by
  match n, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | _ + 16, h => omega

def escapeChar (c : Char) : List Char :=
  if c == '\\' then ['\\', '\\']
  else if c == '"' then ['\\', '"']
  else if c == '\n' then ['\\', 'n']
  else if c == '\r' then ['\\', 'r']
  else if c == '\t' then ['\\', 't']
  else if c.toNat < 32 then ['\\', 'u', '0', '0', hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)]
  else [c]

def escapeChars (cs : List Char) : List Char :=
  cs.flatMap escapeChar

def encodeStr (s : String) : List Char :=
  '"' :: escapeChars s.toList ++ ['"']

def parseStrBody : List Char → Option (List Char × List Char)
  | '"' :: rest => some ([], rest)
  | '\\' :: '\\' :: rest => (parseStrBody rest).map fun (cs, r) => ('\\' :: cs, r)
  | '\\' :: '"' :: rest => (parseStrBody rest).map fun (cs, r) => ('"' :: cs, r)
  | '\\' :: 'n' :: rest => (parseStrBody rest).map fun (cs, r) => ('\n' :: cs, r)
  | '\\' :: 'r' :: rest => (parseStrBody rest).map fun (cs, r) => ('\r' :: cs, r)
  | '\\' :: 't' :: rest => (parseStrBody rest).map fun (cs, r) => ('\t' :: cs, r)
  | '\\' :: 'u' :: '0' :: '0' :: h1 :: h2 :: rest =>
    match unhexDigit h1, unhexDigit h2 with
    | some d1, some d2 =>
      (parseStrBody rest).map fun (cs, r) => (Char.ofNat (d1 * 16 + d2) :: cs, r)
    | _, _ => none
  | '\\' :: _ => none
  | c :: rest => (parseStrBody rest).map fun (cs, r) => (c :: cs, r)
  | [] => none

def parseStr : List Char → Option (String × List Char)
  | '"' :: rest => (parseStrBody rest).map fun (cs, r) => (String.ofList cs, r)
  | _ => none

private theorem parseStrBody_plain (c : Char) (rest : List Char)
    (hne1 : c ≠ '\\') (hne2 : c ≠ '"') :
    parseStrBody (c :: rest) = (parseStrBody rest).map fun (ds, r) => (c :: ds, r) := by
  conv => lhs; unfold parseStrBody
  split
  · next h => exact absurd (List.cons.inj h).1 hne2
  · next h => exact absurd (List.cons.inj h).1 hne1
  · next h => exact absurd (List.cons.inj h).1 hne1
  · next h => exact absurd (List.cons.inj h).1 hne1
  · next h => exact absurd (List.cons.inj h).1 hne1
  · next h => exact absurd (List.cons.inj h).1 hne1
  · next h => exact absurd (List.cons.inj h).1 hne1
  · next h => exact absurd (List.cons.inj h).1 hne1
  · next h => rcases List.cons.inj h with ⟨rfl, rfl⟩; rfl
  · next h => cases h

theorem parseStrBody_escapeChars (cs rest : List Char) :
    parseStrBody (escapeChars cs ++ '"' :: rest) = some (cs, rest) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hflat : escapeChars (c :: cs) ++ '"' :: rest = escapeChar c ++ (escapeChars cs ++ '"' :: rest) := by
      simp [escapeChars, List.append_assoc]
    rw [hflat]
    unfold escapeChar
    split
    · next h =>
      have hc : c = '\\' := by simpa using h
      subst hc; simp only [List.cons_append, List.nil_append, parseStrBody, ih, Option.map_some]
    · split
      · next h =>
        have hc : c = '"' := by simpa using h
        subst hc; simp only [List.cons_append, List.nil_append, parseStrBody, ih, Option.map_some]
      · split
        · next h =>
          have hc : c = '\n' := by simpa using h
          subst hc; simp only [List.cons_append, List.nil_append, parseStrBody, ih, Option.map_some]
        · split
          · next h =>
            have hc : c = '\r' := by simpa using h
            subst hc; simp only [List.cons_append, List.nil_append, parseStrBody, ih, Option.map_some]
          · split
            · next h =>
              have hc : c = '\t' := by simpa using h
              subst hc; simp only [List.cons_append, List.nil_append, parseStrBody, ih, Option.map_some]
            · split
              · next hlt =>
                have h1 : c.toNat / 16 < 16 := by omega
                have h2 : c.toNat % 16 < 16 := by omega
                have hre : c.toNat / 16 * 16 + c.toNat % 16 = c.toNat := by omega
                simp only [List.cons_append, List.nil_append, parseStrBody,
                  unhexDigit_hexDigit h1, unhexDigit_hexDigit h2, hre, Char.ofNat_toNat, ih,
                  Option.map_some]
              · next hbs hq _ _ _ _ =>
                have hne1 : c ≠ '\\' := by simpa using hbs
                have hne2 : c ≠ '"' := by simpa using hq
                simp only [List.cons_append, List.nil_append]
                rw [parseStrBody_plain c _ hne1 hne2, ih]
                rfl

theorem parseStr_encodeStr (s : String) (rest : List Char) :
    parseStr (encodeStr s ++ rest) = some (s, rest) := by
  simp only [encodeStr, List.cons_append, List.append_assoc, List.nil_append, parseStr,
    parseStrBody_escapeChars, Option.map_some, String.ofList_toList]

def encodeNum (n : JsonNumber) : List Char :=
  if n.exponent == 0 then n.mantissa.repr.toList
  else n.mantissa.repr.toList ++ 'e' :: '-' :: n.exponent.repr.toList

def splitSign : List Char → List Char × List Char
  | '-' :: rest => (['-'], rest)
  | l => ([], l)

def parseNum (l : List Char) : Option (JsonNumber × List Char) :=
  let (sign, body) := splitSign l
  let ds := body.takeWhile Char.isDigit
  let rest1 := body.dropWhile Char.isDigit
  if ds.isEmpty then none
  else
    match (String.ofList (sign ++ ds)).toInt? with
    | none => none
    | some m =>
      match rest1 with
      | 'e' :: '-' :: afterE =>
        let es := afterE.takeWhile Char.isDigit
        let rest2 := afterE.dropWhile Char.isDigit
        if es.isEmpty then none
        else
          match (String.ofList es).toNat? with
          | none => none
          | some e =>
            if h : e = 0 ∨ m % 10 ≠ 0 then some (⟨m, e, h⟩, rest2) else none
      | _ => some (⟨m, 0, .inl rfl⟩, rest1)

def NumStop (rest : List Char) : Prop :=
  match rest with
  | [] => True
  | c :: _ => !c.isDigit && c != 'e'

private theorem nat_digits_all_digit (n : Nat) :
    ∀ c ∈ n.repr.toList, c.isDigit = true := by
  intro c hc
  rw [Nat.toList_repr] at hc
  exact Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) hc

private theorem nat_digits_nonempty (n : Nat) : n.repr.toList ≠ [] :=
  Nat.toList_repr ▸ Nat.toDigits_ne_nil

private theorem takeWhile_dropWhile_digits (ds rest : List Char)
    (hds : ∀ c ∈ ds, c.isDigit = true) (hstop : rest.head?.all (fun c => !c.isDigit) = true) :
    (ds ++ rest).takeWhile Char.isDigit = ds ∧ (ds ++ rest).dropWhile Char.isDigit = rest := by
  rw [List.takeWhile_append_of_pos hds, List.dropWhile_append_of_pos hds]
  cases rest with
  | nil => simp
  | cons c cs =>
    simp only [List.head?_cons, Option.all_some, Bool.not_eq_true'] at hstop
    simp [hstop]

private theorem int_repr_parts (m : Int) :
    (0 ≤ m ∧ m.repr.toList = m.toNat.repr.toList) ∨
    (m < 0 ∧ m.repr.toList = '-' :: (-m).toNat.repr.toList) := by
  rw [Int.repr_eq_ite]
  split
  · next h => exact .inl ⟨h, rfl⟩
  · next h =>
    refine .inr ⟨by omega, ?_⟩
    simp [String.toList_append]

private theorem nat_repr_head_ne_minus (n : Nat) : n.repr.toList.head? ≠ some '-' := by
  cases h : n.repr.toList with
  | nil => simp
  | cons c cs =>
    have hd := nat_digits_all_digit n c (h ▸ List.mem_cons_self)
    intro heq
    simp only [List.head?_cons, Option.some.injEq] at heq
    subst heq
    revert hd; decide

private theorem parseNum_mantissa (m : Int) (tail : List Char)
    (htail : tail.head?.all (fun c => !c.isDigit) = true) :
    ∃ sign body,
      splitSign (m.repr.toList ++ tail) = (sign, body) ∧
      body.takeWhile Char.isDigit ≠ [] ∧
      body.dropWhile Char.isDigit = tail ∧
      (String.ofList (sign ++ body.takeWhile Char.isDigit)).toInt? = some m := by
  rcases int_repr_parts m with ⟨_, hrepr⟩ | ⟨_, hrepr⟩
  · have hne_minus : (m.repr.toList ++ tail).head? ≠ some '-' := by
      rw [hrepr]
      cases h : m.toNat.repr.toList with
      | nil => exact absurd h (nat_digits_nonempty _)
      | cons c cs =>
        have h1 := nat_repr_head_ne_minus m.toNat
        rw [h] at h1
        simpa using h1
    have hsplit : splitSign (m.repr.toList ++ tail) = ([], m.repr.toList ++ tail) := by
      cases hl : m.repr.toList ++ tail with
      | nil => rfl
      | cons c cs =>
        by_cases hcm : c = '-'
        · subst hcm; rw [hl] at hne_minus; exact absurd rfl hne_minus
        · unfold splitSign
          split
          · next h => exact absurd (List.cons.inj h).1 hcm
          · rfl
    obtain ⟨htw, hdw⟩ := takeWhile_dropWhile_digits m.toNat.repr.toList tail
      (nat_digits_all_digit m.toNat) htail
    refine ⟨[], m.repr.toList ++ tail, hsplit, ?_, ?_, ?_⟩
    · rw [hrepr, htw]; exact nat_digits_nonempty _
    · rw [hrepr, hdw]
    · rw [hrepr, htw, List.nil_append, ← hrepr, String.ofList_toList, Int.toInt?_repr]
  · obtain ⟨htw, hdw⟩ := takeWhile_dropWhile_digits (-m).toNat.repr.toList tail
      (nat_digits_all_digit (-m).toNat) htail
    refine ⟨['-'], (-m).toNat.repr.toList ++ tail, by rw [hrepr]; rfl, ?_, hdw, ?_⟩
    · rw [htw]; exact nat_digits_nonempty _
    · rw [htw, show ['-'] ++ (-m).toNat.repr.toList = m.repr.toList from hrepr.symm,
        String.ofList_toList, Int.toInt?_repr]

theorem parseNum_encodeNum (n : JsonNumber) (rest : List Char) (hstop : NumStop rest) :
    parseNum (encodeNum n ++ rest) = some (n, rest) := by
  have hrestNotDigit : rest.head?.all (fun c => !c.isDigit) = true := by
    cases rest with
    | nil => rfl
    | cons c cs =>
      simp only [NumStop, Bool.and_eq_true] at hstop
      simpa using hstop.1
  have hrestNotE : ∀ cs, rest ≠ 'e' :: cs := by
    intro cs heq
    subst heq
    simp [NumStop] at hstop
  unfold encodeNum
  cases hexp : n.exponent with
  | zero =>
    simp only [beq_self_eq_true, ↓reduceIte]
    obtain ⟨sign, body, hsp, hne, hdw, hint⟩ := parseNum_mantissa n.mantissa rest hrestNotDigit
    unfold parseNum
    rw [hsp]
    dsimp only
    have hne_b : (body.takeWhile Char.isDigit).isEmpty = false := by
      simp [hne]
    rw [hne_b]
    simp only [Bool.false_eq_true, ↓reduceIte, hint, hdw]
    cases rest with
    | nil => cases n; simp_all
    | cons c cs =>
      by_cases hce : c = 'e'
      · subst hce; exact absurd rfl (hrestNotE cs)
      · split
        · next h => exact absurd (List.cons.inj h).1 hce
        · cases n; simp_all
  | succ e' =>
    simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, List.append_assoc]
    have heStop : ('e' :: '-' :: (e' + 1).repr.toList ++ rest).head?.all (fun c => !c.isDigit) = true := rfl
    obtain ⟨sign, body, hsp, hne, hdw, hint⟩ :=
      parseNum_mantissa n.mantissa ('e' :: '-' :: (e' + 1).repr.toList ++ rest) heStop
    obtain ⟨hte, hde⟩ := takeWhile_dropWhile_digits (e' + 1).repr.toList rest
      (nat_digits_all_digit (e' + 1)) hrestNotDigit
    have hene_b : ((e' + 1).repr.toList).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]
      exact nat_digits_nonempty (e' + 1)
    have htonat : (String.ofList (e' + 1).repr.toList).toNat? = some (e' + 1) := by
      rw [String.ofList_toList, Nat.toNat?_repr]
    unfold parseNum
    rw [hsp]
    dsimp only
    have hne_b : (body.takeWhile Char.isDigit).isEmpty = false := by
      simp [hne]
    rw [hne_b]
    simp only [Bool.false_eq_true, ↓reduceIte, hint, hdw, List.cons_append]
    rw [hte, hde, hene_b]
    simp only [Bool.false_eq_true, ↓reduceIte, htonat]
    have hnorm : e' + 1 = 0 ∨ n.mantissa % 10 ≠ 0 := hexp ▸ n.normal
    simp only [hnorm, ↓reduceDIte]
    cases n; simp_all

mutual

def encodeVal : Json → List Char
  | .null => ['n', 'u', 'l', 'l']
  | .bool true => ['t', 'r', 'u', 'e']
  | .bool false => ['f', 'a', 'l', 's', 'e']
  | .num n => encodeNum n
  | .str s => encodeStr s
  | .arr ⟨elems⟩ => '[' :: encodeArr elems ++ [']']
  | .obj ⟨fields⟩ => '{' :: encodeObj fields ++ ['}']
termination_by structural j => j

def encodeArr : List Json → List Char
  | [] => []
  | [x] => encodeVal x
  | x :: y :: rest => encodeVal x ++ ',' :: encodeArr (y :: rest)
termination_by structural xs => xs

def encodeObj : List (String × Json) → List Char
  | [] => []
  | [(k, v)] => encodeStr k ++ ':' :: encodeVal v
  | (k, v) :: y :: rest => encodeStr k ++ ':' :: encodeVal v ++ ',' :: encodeObj (y :: rest)
termination_by structural fs => fs

end

mutual

def parseVal : Nat → List Char → Option (Json × List Char)
  | 0, _ => none
  | fuel + 1, l =>
    match l with
    | 'n' :: 'u' :: 'l' :: 'l' :: rest => some (.null, rest)
    | 't' :: 'r' :: 'u' :: 'e' :: rest => some (.bool true, rest)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: rest => some (.bool false, rest)
    | '"' :: _ => (parseStr l).map fun (s, r) => (.str s, r)
    | '[' :: ']' :: rest => some (.arr #[], rest)
    | '[' :: rest => (parseArrTail fuel rest).map fun (xs, r) => (.arr xs.toArray, r)
    | '{' :: '}' :: rest => some (.obj #[], rest)
    | '{' :: rest => (parseObjTail fuel rest).map fun (fs, r) => (.obj fs.toArray, r)
    | _ => (parseNum l).map fun (n, r) => (.num n, r)

def parseArrTail : Nat → List Char → Option (List Json × List Char)
  | 0, _ => none
  | fuel + 1, l =>
    match parseVal fuel l with
    | none => none
    | some (x, ']' :: rest) => some ([x], rest)
    | some (x, ',' :: rest) => (parseArrTail fuel rest).map fun (xs, r) => (x :: xs, r)
    | some _ => none

def parseObjTail : Nat → List Char → Option (List (String × Json) × List Char)
  | 0, _ => none
  | fuel + 1, l =>
    match parseStr l with
    | some (k, ':' :: rest1) =>
      match parseVal fuel rest1 with
      | some (v, '}' :: rest2) => some ([(k, v)], rest2)
      | some (v, ',' :: rest2) => (parseObjTail fuel rest2).map fun (fs, r) => ((k, v) :: fs, r)
      | _ => none
    | _ => none

end

private theorem encodeNum_head (n : JsonNumber) :
    ∃ c cs, encodeNum n = c :: cs ∧ (c == '-' || c.isDigit) = true := by
  unfold encodeNum
  rcases int_repr_parts n.mantissa with ⟨_, hrepr⟩ | ⟨_, hrepr⟩
  · cases h : n.mantissa.toNat.repr.toList with
    | nil => exact absurd h (nat_digits_nonempty _)
    | cons c cs =>
      have hd := nat_digits_all_digit n.mantissa.toNat c (h ▸ List.mem_cons_self)
      split
      · exact ⟨c, cs, by rw [hrepr, h], by simp [hd]⟩
      · exact ⟨c, cs ++ 'e' :: '-' :: n.exponent.repr.toList, by rw [hrepr, h]; rfl, by simp [hd]⟩
  · split
    · exact ⟨'-', (-n.mantissa).toNat.repr.toList, hrepr, by decide⟩
    · exact ⟨'-', (-n.mantissa).toNat.repr.toList ++ 'e' :: '-' :: n.exponent.repr.toList,
        by rw [hrepr]; rfl, by decide⟩

private theorem encodeVal_head_ne_rbrack (j : Json) : (encodeVal j).head? ≠ some ']' := by
  cases j with
  | null => decide
  | bool b => cases b <;> decide
  | num n =>
    obtain ⟨c, cs, heq, hcd⟩ := encodeNum_head n
    rw [encodeVal, heq]
    intro h; simp at h; subst h; revert hcd; decide
  | str s => simp [encodeVal, encodeStr]
  | arr a => cases a; simp [encodeVal]
  | obj o => cases o; simp [encodeVal]

private theorem encodeVal_length_pos (j : Json) : 0 < (encodeVal j).length := by
  cases j with
  | null => decide
  | bool b => cases b <;> decide
  | num n => obtain ⟨c, cs, heq, _⟩ := encodeNum_head n; simp [encodeVal, heq]
  | str s => simp [encodeVal, encodeStr]
  | arr a => cases a; simp [encodeVal]
  | obj o => cases o; simp [encodeVal]

private theorem parseVal_num_head (fuel' : Nat) (c : Char) (cs : List Char)
    (h1 : c ≠ 'n') (h2 : c ≠ 't') (h3 : c ≠ 'f') (h4 : c ≠ '"') (h5 : c ≠ '[') (h6 : c ≠ '{') :
    parseVal (fuel' + 1) (c :: cs) = (parseNum (c :: cs)).map fun (n, r) => (.num n, r) := by
  unfold parseVal
  split
  · next h => exact absurd (List.cons.inj h).1 h1
  · next h => exact absurd (List.cons.inj h).1 h2
  · next h => exact absurd (List.cons.inj h).1 h3
  · next h => exact absurd (List.cons.inj h).1 h4
  · next h => exact absurd (List.cons.inj h).1 h5
  · next h => exact absurd (List.cons.inj h).1 h5
  · next h => exact absurd (List.cons.inj h).1 h6
  · next h => exact absurd (List.cons.inj h).1 h6
  · rfl

private theorem parseVal_lbrack_head (fuel' : Nat) (c : Char) (cs : List Char) (hne : c ≠ ']') :
    parseVal (fuel' + 1) ('[' :: c :: cs) =
      (parseArrTail fuel' (c :: cs)).map fun (ys, r) => (.arr ys.toArray, r) := by
  unfold parseVal
  split
  · next h => cases h
  · next h => cases h
  · next h => cases h
  · next h => cases h
  · next h => exact absurd (List.cons.inj (List.cons.inj h).2).1 hne
  · next h => rcases List.cons.inj h with ⟨_, rfl⟩; rfl
  · next h => cases h
  · next h => cases h
  · next h => exfalso; exact ‹∀ rest, '[' :: c :: cs = '[' :: rest → False› (c :: cs) rfl

mutual

theorem parseVal_encodeVal : (j : Json) → ∀ fuel rest,
    (encodeVal j).length < fuel → NumStop rest →
    parseVal fuel (encodeVal j ++ rest) = some (j, rest)
  | .null, fuel, rest, hlen, _ => by
    cases fuel with
    | zero => simp [encodeVal] at hlen
    | succ _ => rfl
  | .bool true, fuel, rest, hlen, _ => by
    cases fuel with
    | zero => simp [encodeVal] at hlen
    | succ _ => rfl
  | .bool false, fuel, rest, hlen, _ => by
    cases fuel with
    | zero => simp [encodeVal] at hlen
    | succ _ => rfl
  | .str s, fuel, rest, hlen, _ => by
    cases fuel with
    | zero => simp [encodeVal, encodeStr] at hlen
    | succ _ =>
      simp only [encodeVal, encodeStr, List.cons_append, List.append_assoc,
        parseVal, parseStr, parseStrBody_escapeChars, Option.map_some, String.ofList_toList,
        List.nil_append]
  | .num n, fuel, rest, hlen, hstop => by
    cases fuel with
    | zero => have := encodeVal_length_pos (.num n); omega
    | succ fuel' =>
      obtain ⟨c, cs, heq, hcd⟩ := encodeNum_head n
      have h1 : c ≠ 'n' := fun h => by subst h; revert hcd; decide
      have h2 : c ≠ 't' := fun h => by subst h; revert hcd; decide
      have h3 : c ≠ 'f' := fun h => by subst h; revert hcd; decide
      have h4 : c ≠ '"' := fun h => by subst h; revert hcd; decide
      have h5 : c ≠ '[' := fun h => by subst h; revert hcd; decide
      have h6 : c ≠ '{' := fun h => by subst h; revert hcd; decide
      have hpn := parseNum_encodeNum n rest hstop
      simp only [encodeVal]
      rw [heq, List.cons_append, parseVal_num_head fuel' c (cs ++ rest) h1 h2 h3 h4 h5 h6,
        ← List.cons_append, ← heq, hpn]
      rfl
  | .arr ⟨[]⟩, fuel, rest, hlen, _ => by
    cases fuel with
    | zero => simp [encodeVal] at hlen
    | succ _ => rfl
  | .arr ⟨x :: xs⟩, fuel, rest, hlen, _ => by
    cases fuel with
    | zero => simp [encodeVal] at hlen
    | succ fuel' =>
      have hne : (encodeVal x).head? ≠ some ']' := encodeVal_head_ne_rbrack x
      have hlen' : (encodeArr (x :: xs)).length + 1 < fuel' := by
        simp only [encodeVal, List.length_cons, List.length_append] at hlen
        omega
      have hxpos : 0 < (encodeVal x).length := encodeVal_length_pos x
      have hhead : (encodeArr (x :: xs) ++ ']' :: rest).head? ≠ some ']' := by
        cases xs with
        | nil =>
          simp only [encodeArr]
          cases hx : encodeVal x with
          | nil => rw [hx] at hxpos; simp at hxpos
          | cons c cs => rw [hx] at hne; simpa using hne
        | cons y ys =>
          simp only [encodeArr, List.append_assoc]
          cases hx : encodeVal x with
          | nil => rw [hx] at hxpos; simp at hxpos
          | cons c cs => rw [hx] at hne; simpa using hne
      have hstep : parseVal (fuel' + 1) ('[' :: (encodeArr (x :: xs) ++ ']' :: rest)) =
          (parseArrTail fuel' (encodeArr (x :: xs) ++ ']' :: rest)).map fun (ys, r) => (.arr ys.toArray, r) := by
        cases htail : encodeArr (x :: xs) ++ ']' :: rest with
        | nil => simp at htail
        | cons c cs =>
          rw [htail] at hhead
          have hne' : c ≠ ']' := by simpa using hhead
          exact parseVal_lbrack_head fuel' c cs hne'
      simp only [encodeVal, List.cons_append, List.append_assoc, List.nil_append]
      rw [hstep, parseArrTail_encodeArr (x :: xs) (by simp) fuel' rest hlen']
      rfl
  | .obj ⟨[]⟩, fuel, rest, hlen, _ => by
    cases fuel with
    | zero => simp [encodeVal] at hlen
    | succ _ => rfl
  | .obj ⟨(k, v) :: fs⟩, fuel, rest, hlen, _ => by
    cases fuel with
    | zero => simp [encodeVal] at hlen
    | succ fuel' =>
      have hlen' : (encodeObj ((k, v) :: fs)).length + 1 < fuel' := by
        simp only [encodeVal, List.length_cons, List.length_append] at hlen
        omega
      have hstep : parseVal (fuel' + 1) ('{' :: (encodeObj ((k, v) :: fs) ++ '}' :: rest)) =
          (parseObjTail fuel' (encodeObj ((k, v) :: fs) ++ '}' :: rest)).map fun (gs, r) => (.obj gs.toArray, r) := by
        cases fs with
        | nil => simp [encodeObj, encodeStr, parseVal]
        | cons _ _ => simp [encodeObj, encodeStr, parseVal]
      simp only [encodeVal, List.cons_append, List.append_assoc, List.nil_append]
      rw [hstep, parseObjTail_encodeObj ((k, v) :: fs) (by simp) fuel' rest hlen']
      rfl
termination_by structural j => j

theorem parseArrTail_encodeArr : (xs : List Json) → xs ≠ [] → ∀ fuel rest,
    (encodeArr xs).length + 1 < fuel →
    parseArrTail fuel (encodeArr xs ++ ']' :: rest) = some (xs, rest)
  | [], hne, _, _, _ => absurd rfl hne
  | [x], _, fuel, rest, hlen => by
    cases fuel with
    | zero => omega
    | succ fuel' =>
      simp only [encodeArr] at hlen ⊢
      have hv := parseVal_encodeVal x fuel' (']' :: rest) (by omega) (by simp [NumStop])
      simp only [parseArrTail, hv]
  | x :: y :: rest', _, fuel, rest, hlen => by
    cases fuel with
    | zero => omega
    | succ fuel' =>
      simp only [encodeArr, List.length_append, List.length_cons] at hlen
      simp only [encodeArr, List.append_assoc, List.cons_append]
      have hv := parseVal_encodeVal x fuel' (',' :: (encodeArr (y :: rest') ++ ']' :: rest))
        (by omega) (by simp [NumStop])
      have hxpos : 0 < (encodeVal x).length := encodeVal_length_pos x
      have htail := parseArrTail_encodeArr (y :: rest') (by simp) fuel' rest (by omega)
      simp only [parseArrTail, hv, htail, Option.map_some]
termination_by structural xs => xs

theorem parseObjTail_encodeObj : (fs : List (String × Json)) → fs ≠ [] → ∀ fuel rest,
    (encodeObj fs).length + 1 < fuel →
    parseObjTail fuel (encodeObj fs ++ '}' :: rest) = some (fs, rest)
  | [], hne, _, _, _ => absurd rfl hne
  | [(k, v)], _, fuel, rest, hlen => by
    cases fuel with
    | zero => omega
    | succ fuel' =>
      simp only [encodeObj, List.length_append, List.length_cons] at hlen
      simp only [encodeObj, List.append_assoc, List.cons_append]
      have hstr := parseStr_encodeStr k (':' :: (encodeVal v ++ '}' :: rest))
      have hv := parseVal_encodeVal v fuel' ('}' :: rest) (by omega) (by simp [NumStop])
      simp only [parseObjTail, hstr, hv]
  | (k, v) :: y :: rest', _, fuel, rest, hlen => by
    cases fuel with
    | zero => omega
    | succ fuel' =>
      simp only [encodeObj, List.length_append, List.length_cons] at hlen
      simp only [encodeObj, List.append_assoc, List.cons_append]
      have hstr := parseStr_encodeStr k
        (':' :: (encodeVal v ++ ',' :: (encodeObj (y :: rest') ++ '}' :: rest)))
      have hv := parseVal_encodeVal v fuel'
        (',' :: (encodeObj (y :: rest') ++ '}' :: rest)) (by omega) (by simp [NumStop])
      have hkpos : 0 < (encodeStr k).length := by simp [encodeStr]
      have htail := parseObjTail_encodeObj (y :: rest') (by simp) fuel' rest (by omega)
      simp only [parseObjTail, hstr, hv, htail, Option.map_some]
termination_by structural fs => fs

end

def encodeJson (j : Json) : String :=
  String.ofList (encodeVal j)

def decodeJson (s : String) : Option Json :=
  let cs := s.toList
  match parseVal (cs.length + 1) cs with
  | some (j, []) => some j
  | _ => none

theorem decodeJson_encodeJson (j : Json) : decodeJson (encodeJson j) = some j := by
  unfold decodeJson encodeJson
  simp only [String.toList_ofList]
  have h := parseVal_encodeVal j ((encodeVal j).length + 1) [] (by omega) trivial
  rw [List.append_nil] at h
  rw [h]

end JsonWire

/-- Canonical JSON job payload directly in `Lanes.Db.Jobs` for any type with
`[ToJson W] [FromJson W] [LawfulJson W]` (including every `lanes_data ... deriving ToJson, FromJson`
declaration). Emits valid RFC 8259 JSON with a proved round-trip. -/
def ofJson {W : Type} [ToJson W] [FromJson W] [LawfulJson W] : Payload W where
  encode w := JsonWire.encodeJson (ToJson.toJson w)
  decode s := (JsonWire.decodeJson s).bind fun j => (FromJson.fromJson? j).toOption
  decode_encode w := by
    simp [JsonWire.decodeJson_encodeJson, LawfulJson.fromJson?_toJson, Except.toOption]

abbrev json {W : Type} [ToJson W] [FromJson W] [LawfulJson W] : Payload W := ofJson

end Payload

structure Job (W : Type) where
  id : Int64
  /-- The requester's name for the job, unique in its table. -/
  key : String
  work : W
  due_ms : Int64
  status : Status
  /-- The attempts of this run: claims since it was enqueued or last succeeded. -/
  attempts : Int64
  /-- Names the current attempt: every claim and every finish changes it. -/
  lease : Int64
  /-- 0 for a job that runs once; otherwise it runs again this long after each success. -/
  every_ms : Int64 := 0
  /-- The runs that succeeded. -/
  runs : Int64 := 0
  /-- Why the last attempt failed, if it did. -/
  note : String := ""
  /-- When the job was enqueued, in milliseconds since the epoch. -/
  created_at_ms : Int64 := 0
  deriving DecidableEq, Repr, Hashable

/-- One run of a job: what the idempotency key of its attempts names. -/
@[ext] structure Run where
  job : Int64
  number : Int64
  deriving DecidableEq, Repr, Hashable

/-- The run the job's next attempt is of. -/
def Job.run {W : Type} (j : Job W) : Run := ⟨j.id, j.runs⟩

def Run.payload : Payload Run :=
  (Payload.pair .int64 .int64 Payload.int64_colon).iso (fun r => (r.job, r.number))
    (fun p => ⟨p.1, p.2⟩) fun _ => rfl

/-- What comes before a run in its key, without `:`, so that it ends where the run begins. -/
abbrev KeyName := { s : String // ∀ c ∈ s.toList, c ≠ ':' }

def KeyName.of? (s : String) : Option KeyName :=
  if h : ∀ c ∈ s.toList, c ≠ ':' then some ⟨s, h⟩ else none

def KeyName.payload : Payload KeyName where
  encode name := name.val
  decode := KeyName.of?
  decode_encode name := by simpa [KeyName.of?] using name.property

def Run.keyPayload : Payload (KeyName × Run) :=
  .pair KeyName.payload Run.payload fun name => name.property

/-- The run's idempotency key: `name`, `:`, the job's id, `:`, the run's number. -/
def Run.key (r : Run) (name : KeyName) : String := Run.keyPayload.encode (name, r)

/-- Two runs never share a key, under one name or under two. -/
theorem Run.key_inj {a b : Run} {m n : KeyName} (h : a.key m = b.key n) : m = n ∧ a = b := by
  simpa using Run.keyPayload.encode_inj h

def Run.next (r : Run) : Run := { r with number := r.number + 1 }

theorem Run.next_ne (r : Run) : r.next ≠ r := by simp [Run.next, Run.ext_iff]

/-- The key an attempt carries: the run's, or one the job's work names. A named key is sent as
it is at the first run, as the application's own calls send it, and with `:` and the run's
number at a later one. -/
def Run.sentKey (name : KeyName) (named : Option KeyName) (r : Run) : String :=
  match named with
  | none => r.key name
  | some k => if r.number = 0 then k.val else k.val ++ ":" ++ Payload.int64.encode r.number

/-- Two attempts under one key are of one run, or of runs of one number whose works name one
key. -/
theorem Run.sentKey_inj {m n : KeyName} {j k : Option KeyName} {a b : Run}
    (h : a.sentKey m j = b.sentKey n k) :
    (j = none ∧ k = none ∧ m = n ∧ a = b) ∨ (j.isSome ∧ j = k ∧ a.number = b.number) := by
  have zero : ∀ x : KeyName, x.val.toList.count ':' = 0 := fun x =>
    List.count_eq_zero.mpr fun hc => x.property _ hc rfl
  have int : ∀ i : Int64, (Payload.int64.encode i).toList.count ':' = 0 := fun i =>
    List.count_eq_zero.mpr fun hc => Payload.int64_colon i _ hc rfl
  have two : ∀ (x : KeyName) (r : Run), (r.key x).toList.count ':' = 2 := fun x r => by
    simp [Run.key, Run.keyPayload, Run.payload, KeyName.payload, Payload.pair, Payload.iso, zero, int]
  have hc := congrArg (fun s : String => s.toList.count ':') h
  cases j with
  | none =>
    cases k with
    | none => exact .inl ⟨rfl, rfl, Run.key_inj h⟩
    | some k => simp only [sentKey, two] at hc; split at hc <;> simp [zero, int] at hc
  | some j =>
    cases k with
    | none => simp only [sentKey, two] at hc; split at hc <;> simp [zero, int] at hc
    | some k =>
      refine .inr ⟨rfl, ?_⟩
      simp only [sentKey] at h hc
      split at h <;> split at h
      · next h1 h2 => exact ⟨congrArg some (Subtype.ext h), h1.trans h2.symm⟩
      · next h1 h2 => rw [ite_eq_left h1, ite_eq_right h2] at hc; simp [zero, int] at hc
      · next h1 h2 => rw [ite_eq_right h1, ite_eq_left h2] at hc; simp [zero, int] at hc
      · have := (Payload.pair KeyName.payload .int64 fun name => name.property).encode_inj
          (a := (j, a.number)) (b := (k, b.number)) h
        simp only [Prod.mk.injEq] at this
        exact ⟨congrArg some this.1, this.2⟩

/-- Two runs of a job in a row never share a key. -/
theorem Run.key_next_ne (r : Run) (name : KeyName) : r.next.key name ≠ r.key name :=
  fun h => r.next_ne (Run.key_inj h).2

/-- `j'` is `j` after a claim, a finish or a cancel: its id, key, work, period and creation time
are `j`'s, its run never goes back, and is unchanged if it runs once. -/
def Job.Same {W : Type} (j j' : Job W) : Prop :=
  j'.id = j.id ∧ j'.key = j.key ∧ j'.work = j.work ∧ j'.every_ms = j.every_ms ∧
    j'.created_at_ms = j.created_at_ms ∧ j.runs ≤ j'.runs ∧ (¬ 0 < j.every_ms → j'.runs = j.runs)

/-- Every limit is explicit. -/
structure Config where
  /-- The most jobs a worker has out at once. -/
  batch_max : Nat := 16
  /-- Attempts of one run, at least one. -/
  attempts_max : Nat := 5
  /-- How long a claimed job is held: it is due again after this if no answer is recorded.
  Longer than an attempt's deadline (`Worker.Config.attempt_ms`). -/
  lease_ms : Nat := 60000
  /-- The wait after the first failed attempt; it doubles after each, up to `backoff_max_ms`. -/
  backoff_ms : Nat := 1000
  backoff_max_ms : Nat := 60000
  /-- The longest note kept, in characters. -/
  note_max : Nat := 200
  deriving Repr

/-- What the worker made of an attempt's answer. -/
lanes_data inductive Verdict where
  | ok
  /-- A failure worth another attempt, or no answer. -/
  | retry (why : String)
  /-- A failure no attempt will mend. -/
  | fatal (why : String)
  deriving DecidableEq, Repr, Hashable, Sample

/-- The answer to the attempt `lease` of job `id`. -/
lanes_data structure Outcome where
  id : Int64
  lease : Int64
  verdict : Verdict
  deriving DecidableEq, Repr, Hashable, Sample

namespace Config

variable (cfg : Config)

/-- Clamp a `Nat` millisecond duration into `[0, Int64.maxValue]` so `Int64.ofNat` never wraps
negative on large `lease_ms`, `claim_ms`, or `backoff_max_ms`. -/
def clampMs (n : Nat) : Int64 :=
  Int64.ofNat (min n Int64.maxValue.toInt.toNat)

/-- Saturating signed 64-bit millisecond addition: when `delta_ms > 0` would overflow
`Int64.maxValue`, clamps to `Int64.maxValue` instead of wrapping negative into an infinite tight
loop. -/
def addMsSat (now_ms delta_ms : Int64) : Int64 :=
  if 0 < delta_ms.toInt && Int64.maxValue.toInt - delta_ms.toInt < now_ms.toInt then
    Int64.maxValue
  else
    now_ms + delta_ms

/-- Remaining attempt budget after subtracting `claim` duration from `attempt_ms`. -/
def attemptBudgetMs (attempt_ms claim_elapsed_ms : Nat) : Nat :=
  attempt_ms - claim_elapsed_ms

/-- Effective attempt limit, normalized to at least `1` so `attempts_max := 0` never dead-letters a
job before its first attempt. -/
def attemptsMax : Nat :=
  max 1 cfg.attempts_max

def backoff (attempts : Int64) : Int64 :=
  let shift := min (attempts.toInt.toNat - 1) 30
  Int64.ofNat (min cfg.backoff_max_ms (cfg.backoff_ms * 2 ^ shift))

/-- Backoff clamped to `[0, Int64.maxValue]`. -/
def backoffClamped (attempts : Int64) : Int64 :=
  let shift := min (attempts.toInt.toNat - 1) 30
  clampMs (min cfg.backoff_max_ms (cfg.backoff_ms * 2 ^ shift))

/-- A note, without `NUL` (which text may not hold) and within `note_max`. -/
def clean (why : String) : String :=
  String.ofList ((why.toList.filter (· != '\x00')).take cfg.note_max)

/-- Whether the job's attempts of this run are all used. -/
def spent {W : Type} (j : Job W) : Bool :=
  decide (j.attempts.toInt < 0 ∨ cfg.attemptsMax ≤ j.attempts.toInt.toNat)

/-- A due job, as a claim at `now_ms` leaves it: leased for another attempt, or failed if its
attempts are spent (the last one's lease ran out with no answer recorded). -/
def claimed {W : Type} (now_ms : Int64) (j : Job W) : Job W :=
  if cfg.spent j then { j with status := .failed, lease := j.lease + 1, note := "no answer to the last attempt" }
  else { j with attempts := j.attempts + 1, lease := j.lease + 1, due_ms := now_ms + Int64.ofNat cfg.lease_ms }

/-- Overflow-safe version of `claimed`: clamps `lease_ms` and saturates `now_ms + lease_ms` at
`Int64.maxValue` so signed wraparound can never make a leased job immediately due again. -/
def claimedSafe {W : Type} (now_ms : Int64) (j : Job W) : Job W :=
  if cfg.spent j then { j with status := .failed, lease := j.lease + 1, note := "no answer to the last attempt" }
  else { j with attempts := j.attempts + 1, lease := j.lease + 1, due_ms := addMsSat now_ms (clampMs cfg.lease_ms) }

/-- A leased job, as the answer to its attempt leaves it. A periodic job whose `runs` reached
`Int64.maxValue` is failed instead of wrapping `runs` around. -/
def finished {W : Type} (now_ms : Int64) (j : Job W) : Verdict → Job W
  | .ok =>
    if 0 < j.every_ms then
      if j.runs < Int64.maxValue then
        { j with lease := j.lease + 1, due_ms := now_ms + j.every_ms, attempts := 0, note := "", runs := j.runs + 1 }
      else { j with lease := j.lease + 1, status := .failed, note := "the job's runs reached the limit" }
    else { j with lease := j.lease + 1, status := .done, note := "" }
  | .fatal why => { j with lease := j.lease + 1, status := .failed, note := cfg.clean why }
  | .retry why =>
    if cfg.spent j then { j with lease := j.lease + 1, status := .failed, note := cfg.clean why }
    else { j with lease := j.lease + 1, due_ms := now_ms + cfg.backoff j.attempts, note := cfg.clean why }

/-- Overflow-safe version of `finished`: saturates `now_ms + j.every_ms` and backoff addition at
`Int64.maxValue` instead of wrapping negative into an infinite tight loop. -/
def finishedSafe {W : Type} (now_ms : Int64) (j : Job W) : Verdict → Job W
  | .ok =>
    if 0 < j.every_ms then
      if j.runs < Int64.maxValue then
        { j with lease := j.lease + 1, due_ms := addMsSat now_ms j.every_ms, attempts := 0, note := "", runs := j.runs + 1 }
      else { j with lease := j.lease + 1, status := .failed, note := "the job's runs reached the limit" }
    else { j with lease := j.lease + 1, status := .done, note := "" }
  | .fatal why => { j with lease := j.lease + 1, status := .failed, note := cfg.clean why }
  | .retry why =>
    if cfg.spent j then { j with lease := j.lease + 1, status := .failed, note := cfg.clean why }
    else { j with lease := j.lease + 1, due_ms := addMsSat now_ms (cfg.backoffClamped j.attempts), note := cfg.clean why }

end Config

/-! ## The table -/

/-- A jobs table: its name, and how its work is written. -/
structure Queue (W : Type) where
  /-- A PostgreSQL identifier of at most 56 bytes, so that its indexes' names are too. -/
  name : String
  payload : Payload W

/-- The key is unique: a second job under one key is refused by the index itself. -/
def byKey : Index := { name := "by_key", columns := [1], unique := true }

/-- Pending jobs by the time they are due, then by id: the order `due` reads them in. -/
def byDue : Index := { name := "by_due", columns := [4, 3, 0] }

def columns : List Column :=
  [{ name := "id", ty := .int }, { name := "key", ty := .text }, { name := "work", ty := .text },
   { name := "due_ms", ty := .int }, { name := "status", ty := .int }, { name := "attempts", ty := .int },
   { name := "lease", ty := .int }, { name := "every_ms", ty := .int }, { name := "note", ty := .text },
   { name := "created_at_ms", ty := .int }, { name := "runs", ty := .int }]

namespace Queue

variable {W : Type} (q : Queue W)

def table : Table := { name := q.name, key := 1, columns, indexes := [byKey, byDue] }

/-- The table as the jobs tables of applications made before `runs` declared it. -/
def tableBeforeRuns : Table := { q.table with columns := columns.dropLast }

/-- The migration, recorded as `name`, that adds `runs` to the table made before it, 0 in every
job: `ALTER TABLE … ADD COLUMN runs bigint NOT NULL DEFAULT 0`. -/
def addRuns (name : String) : Migration :=
  .addColumn name q.tableBeforeRuns { name := "runs", ty := .int } (.int 0)

theorem addRuns_tables (name : String) : (q.addRuns name).tables = [q.table] := rfl

def toRow (j : Job W) : Row :=
  [.int j.id, .text j.key, .text (q.payload.encode j.work), .int j.due_ms, .int j.status.code,
   .int j.attempts, .int j.lease, .int j.every_ms, .text j.note, .int j.created_at_ms, .int j.runs]

def ofRow : Row → Option (Job W)
  | [.int id, .text key, .text work, .int due_ms, .int status, .int attempts, .int lease,
     .int every_ms, .text note, .int created_at_ms, .int runs] => do
    some { id, key, work := ← q.payload.decode work, due_ms, status := ← Status.ofCode status,
           attempts, lease, every_ms, note, created_at_ms, runs }
  | _ => none

/-- The jobs of a table made before `runs`, each read as a job that has not run. -/
def jobsBeforeRuns (db : Db) : List (Job W) :=
  (db.rows q.name).filterMap fun r => q.ofRow (r ++ [.int 0])

theorem ofRow_toRow (j : Job W) : q.ofRow (q.toRow j) = some j := by
  simp [ofRow, toRow, q.payload.decode_encode, Status.ofCode_code]

def rows : TableOf (Job W) where
  table := q.table
  toRow := q.toRow
  ofRow := q.ofRow
  ofRow_toRow := q.ofRow_toRow

/-- The pending jobs due by `now_ms`, earliest first, at most `limit`. -/
def due (now_ms : Int64) (limit : Nat) : Scan :=
  { table := q.table, index := some byDue, eq := [.int Status.pending.code],
    upper := some { value := .int now_ms }, limit }

inductive Enqueued where
  | added (id : Int64)
  /-- A job holds the key already: nothing was added. -/
  | already (id : Int64)
  deriving DecidableEq, Repr, Hashable

/-- Headroom reserved below `Table.rowBytes_max` on `enqueue` so a near-1MB job can still fit a
diagnostic failure `note` (up to `200` 4-byte UTF-8 characters = `800` bytes) when transitioning
to `.failed`. -/
def noteHeadroom_bytes : Nat := 800

/-- Maximum row size accepted by `enqueue`, leaving `noteHeadroom_bytes` below `Table.rowBytes_max`. -/
def maxEnqueuedRowBytes : Nat := Table.rowBytes_max - noteHeadroom_bytes

/-- Whether `j`'s row leaves `noteHeadroom_bytes` below `Table.rowBytes_max`. -/
@[irreducible] def fitsHeadroom (j : Job W) : Bool :=
  decide (q.table.rowBytes (q.toRow j) ≤ maxEnqueuedRowBytes)

/-- Add the job `id` under `key`, due at `due_ms`, unless a job holds the key. It aborts if
another job holds the id or if the row leaves less than `noteHeadroom_bytes` below
`Table.rowBytes_max`. -/
def enqueue (id : Int64) (key : String) (work : W) (due_ms : Int64) (every_ms : Int64 := 0)
    (created_at_ms : Int64 := 0) :
    Txn Enqueued := do
  let job : Job W :=
    { id, key, work, due_ms, status := .pending, attempts := 0, lease := 0, every_ms, created_at_ms }
  if q.fitsHeadroom job then
    -- A lookup first would hold PostgreSQL's lock on the key's index page across a round trip.
    if ← q.rows.insert job then pure (.added id)
    else match ← q.rows.lookup byKey [.text key] 1 with
      | j :: _ => pure (.already j.id)
      | [] => .abort "the job's id is taken"
  else
    .abort "the job row leaves no headroom for a failure note"

/-- The id of a row of the jobs table, without decoding its payload. -/
def rowId : Row → Option Int64
  | .int id :: _ => some id
  | _ => none

/-- The ids of the pending jobs due by `now_ms`, earliest first, at most `limit`. Reads only
column 0 so a row with an unreadable payload cannot halt the queue. -/
def listDue (now_ms : Int64) (limit : Nat) : Query (List Int64) := do
  return (← Query.scanCols (q.due now_ms (min limit Scan.limit_max)) [0]).filterMap rowId

/-- Lease the job `id` if it is pending and due by `now_ms`, and answer it if it is leased for
an attempt. -/
def claim (cfg : Config) (id now_ms : Int64) : Txn (Option (Job W)) := do
  match ← q.rows.get [.int id] with
  | some j =>
    if j.status = .pending ∧ j.due_ms ≤ now_ms then
      let j' := cfg.claimed now_ms j
      let _ ← q.rows.update j'
      pure (if j'.status = .pending then some j' else none)
    else pure none
  | none => pure none

/-- Rewrite a raw pending/due jobs row whose payload cannot decode into a `.failed` dead-letter row
with diagnostic `note`, preserving `id`, `key`, `work`, and `created_at_ms`. -/
def deadLetterRow (cfg : Config) (now_ms : Int64) (why : String) : Row → Option Row
  | [.int id, .text key, .text work, .int due_ms, .int status, .int attempts, .int lease,
     .int every_ms, .text _, .int created_at_ms, .int runs] =>
    if status = Status.pending.code ∧ due_ms ≤ now_ms then
      let withNote : Row :=
        [.int id, .text key, .text work, .int due_ms, .int Status.failed.code, .int attempts,
         .int (lease + 1), .int every_ms, .text (cfg.clean why), .int created_at_ms, .int runs]
      if q.table.admits withNote then some withNote
      else
        let bare : Row :=
          [.int id, .text key, .text work, .int due_ms, .int Status.failed.code, .int attempts,
           .int (lease + 1), .int every_ms, .text "", .int created_at_ms, .int runs]
        if q.table.admits bare then some bare else none
    else none
  | _ => none

/-- Poison-pill-safe and overflow-safe claim: reads the raw row without aborting on unreadable
payloads, dead-lettering poison-pill rows as `.failed` instead of starving the queue, and using
`claimedSafe` (saturating `Int64` lease arithmetic) for valid jobs. -/
def claimSafe (cfg : Config) (id now_ms : Int64) : Txn (Option (Job W)) := do
  match ← Txn.get q.table [.int id] with
  | none => pure none
  | some raw =>
    match q.ofRow raw with
    | some j =>
      if j.status = .pending ∧ j.due_ms ≤ now_ms then
        let j' := cfg.claimedSafe now_ms j
        if q.table.admits (q.toRow j') then
          let _ ← q.rows.update j'
          pure (if j'.status = .pending then some j' else none)
        else
          let j'' := { j' with note := "" }
          if q.table.admits (q.toRow j'') then
            let _ ← q.rows.update j''
            pure (if j''.status = .pending then some j'' else none)
          else pure none
      else pure none
    | none =>
      match q.deadLetterRow cfg now_ms "unreadable job payload" raw with
      | some dl =>
        let _ ← Txn.update q.table dl
        pure none
      | none => pure none

/-- Record the answer to the attempt `lease` of job `id` and, when it is the job's current
attempt, run `onFinish j v` atomically in the **same `SERIALIZABLE` transaction** (e.g. saving
external payment ids, updating domain rows, or enqueuing the next saga step). If `onFinish`
aborts, the entire transaction rolls back and the job is NOT marked finished. -/
def finishWith (cfg : Config) (onFinish : Job W → Verdict → Txn Unit)
    (id lease now_ms : Int64) (v : Verdict) : Txn Bool := do
  match ← q.rows.get [.int id] with
  | some j =>
    if j.status = .pending ∧ j.lease = lease then
      let ok ← q.rows.update (cfg.finished now_ms j v)
      if ok then onFinish j v
      pure ok
    else pure false
  | none => pure false

/-- Record the answer to the attempt `lease` of job `id`: whether it was that job's current
attempt, and so counted. -/
def finish (cfg : Config) (id lease now_ms : Int64) (v : Verdict) : Txn Bool := do
  match ← q.rows.get [.int id] with
  | some j =>
    if j.status = .pending ∧ j.lease = lease then q.rows.update (cfg.finished now_ms j v)
    else pure false
  | none => pure false

/-- Record each outcome with `onFinish` in order, atomically in one transaction. -/
def finishAllWith (cfg : Config) (onFinish : Job W → Verdict → Txn Unit)
    (now_ms : Int64) : List Outcome → Txn (List Bool)
  | [] => pure []
  | o :: os => do
    let counted ← q.finishWith cfg onFinish o.id o.lease now_ms o.verdict
    return counted :: (← finishAllWith cfg onFinish now_ms os)

/-- Record each outcome as `finish` does, in order: whether each counted. -/
def finishAll (cfg : Config) (now_ms : Int64) : List Outcome → Txn (List Bool)
  | [] => pure []
  | o :: os => do
    let counted ← q.finish cfg o.id o.lease now_ms o.verdict
    return counted :: (← finishAll cfg now_ms os)

/-- Isolated, overflow-safe finish: never aborts on corrupt/unreadable rows or legacy near-1MB rows
whose failure note would exceed `Table.rowBytes_max` (falling back to an empty note or returning
`false`), so one bad job never rolls back other completed outcomes in `finishAllSafe`. -/
def finishSafe (cfg : Config) (id lease now_ms : Int64) (v : Verdict) : Txn Bool := do
  match ← Txn.get q.table [.int id] with
  | none => pure false
  | some raw =>
    match q.ofRow raw with
    | none => pure false
    | some j =>
      if j.status = .pending ∧ j.lease = lease then
        let j' := cfg.finishedSafe now_ms j v
        if q.table.admits (q.toRow j') then q.rows.update j'
        else
          let j'' := { j' with note := "" }
          if q.table.admits (q.toRow j'') then q.rows.update j''
          else pure false
      else pure false

/-- Batch finish with per-job abort isolation: records every valid outcome even if another row in
the batch is corrupt or oversize. -/
def finishAllSafe (cfg : Config) (now_ms : Int64) : List Outcome → Txn (List Bool)
  | [] => pure []
  | o :: os => do
    let counted ← q.finishSafe cfg o.id o.lease now_ms o.verdict
    return counted :: (← finishAllSafe cfg now_ms os)

/-- Delete rows whose ids are listed, counting those removed. -/
def deleteIds : List Row → Txn Nat
  | [] => pure 0
  | r :: rs => do
    let n ← match rowId r with
      | some id => do if ← Txn.delete q.table [.int id] then pure 1 else pure 0
      | none => pure 0
    return n + (← deleteIds rs)

/-- Delete up to `limit` rows of one status `st` with `due_ms < cutoff_ms`, scanning only column 0
so unreadable dead-letter rows are still pruned. -/
def pruneStatusBefore (st : Status) (cutoff_ms : Int64) (limit : Nat) : Txn Nat := do
  if limit == 0 then pure 0
  else
    let scan : Scan :=
      { table := q.table, index := some byDue,
        eq := [.int st.code],
        upper := some { value := .int cutoff_ms, inclusive := false },
        limit := min limit Scan.limit_max }
    let ids ← Txn.scanCols scan [0]
    q.deleteIds ids

/-- Prune up to `limit` terminal jobs (`.done`, `.failed`, `.cancelled`) strictly before
`cutoff_ms` (`due_ms < cutoff_ms`), leaving every `.pending` job untouched. -/
def pruneTerminalBefore (cutoff_ms : Int64) (limit : Nat) : Txn Nat := do
  let n1 ← q.pruneStatusBefore .done cutoff_ms limit
  let n2 ← q.pruneStatusBefore .failed cutoff_ms (limit - n1)
  let n3 ← q.pruneStatusBefore .cancelled cutoff_ms (limit - n1 - n2)
  return n1 + n2 + n3

/-- Stop the job under `key` if it has not ended: whether there was one. An attempt out when it
is cancelled may still take effect; its answer is not counted. -/
def cancel (key : String) : Txn Bool := do
  match ← q.rows.lookup byKey [.text key] 1 with
  | j :: _ =>
    if j.status = .pending then q.rows.update { j with status := .cancelled, lease := j.lease + 1 }
    else pure false
  | [] => pure false

/-- The job under `key`, if any. -/
def find (key : String) : Txn (Option (Job W)) := do
  return (← q.rows.lookup byKey [.text key] 1).head?

end Queue

/-! ## The worker's transactions -/

lanes_data inductive Req where
  | due (now_ms : Int64) (limit : Nat)
  | claim (id now_ms : Int64)
  /-- Every outcome is recorded: its sender bounds the batch (`Worker.Config.finish_max`). -/
  | finish (now_ms : Int64) (outcomes : List Outcome)
  deriving DecidableEq, Repr, Hashable, Sample

inductive Ans (W : Type) where
  | due (ids : List Int64)
  | claimed (job : Option (Job W))
  | finished (counted : List Bool)
  deriving DecidableEq, Repr, Hashable

/-- The worker's requests, as transactions on the queue. -/
def Queue.handler {W : Type} (q : Queue W) (cfg : Config) : Req → Txn (Ans W)
  | .due now_ms limit => (Ans.due <$> q.listDue now_ms limit).txn
  | .claim id now_ms => .claimed <$> q.claim cfg id now_ms
  | .finish now_ms outcomes => .finished <$> q.finishAll cfg now_ms outcomes

/-- The worker's requests with an atomic `onFinish` transaction hook executed in the same
`SERIALIZABLE` transaction as each counted job completion. -/
def Queue.handlerWith {W : Type} (q : Queue W) (cfg : Config)
    (onFinish : Job W → Verdict → Txn Unit) : Req → Txn (Ans W)
  | .due now_ms limit => (Ans.due <$> q.listDue now_ms limit).txn
  | .claim id now_ms => .claimed <$> q.claim cfg id now_ms
  | .finish now_ms outcomes => .finished <$> q.finishAllWith cfg onFinish now_ms outcomes

/-- The worker's `Handler` with `ids` fresh ids per transaction and an atomic `onFinish` hook
receiving `Handler.Ctx ids` so sagas can update domain rows and enqueue next steps in one commit. -/
def Queue.handlerWithCtx {W : Type} (q : Queue W) (cfg : Config) (ids : Nat)
    (onFinish : Handler.Ctx ids → Job W → Verdict → Txn Unit) : Handler Req (Ans W) where
  ids := ids
  txnAt c
    | .due now_ms limit => (Ans.due <$> q.listDue now_ms limit).txn
    | .claim id now_ms => .claimed <$> q.claim cfg id now_ms
    | .finish now_ms outcomes => .finished <$> q.finishAllWith cfg (onFinish c) now_ms outcomes

/-- Hardened worker handler using `claimSafe` (poison-pill dead-lettering + saturating lease) and
`finishAllSafe` (per-job abort isolation + saturating periodic/backoff arithmetic). -/
def Queue.safeHandler {W : Type} (q : Queue W) (cfg : Config) : Req → Txn (Ans W)
  | .due now_ms limit => (Ans.due <$> q.listDue now_ms limit).txn
  | .claim id now_ms => .claimed <$> q.claimSafe cfg id now_ms
  | .finish now_ms outcomes => .finished <$> q.finishAllSafe cfg now_ms outcomes

/-- The requests of a worker that are queries, each with the query its transaction embeds. -/
abbrev WorkerQueries {R B : Type} (worker : R → Txn B) : Type :=
  (r : R) → Option { x : Query B // worker r = x.txn }

/-- The worker's listing is a query. -/
def Queue.queries {W : Type} (q : Queue W) (cfg : Config) : WorkerQueries (q.handler cfg)
  | .due now_ms limit => some ⟨Ans.due <$> q.listDue now_ms limit, rfl⟩
  | _ => none

/-- The worker's listing is a query when using `handlerWith`. -/
def Queue.queriesWith {W : Type} (q : Queue W) (cfg : Config)
    (onFinish : Job W → Verdict → Txn Unit) : WorkerQueries (q.handlerWith cfg onFinish)
  | .due now_ms limit => some ⟨Ans.due <$> q.listDue now_ms limit, rfl⟩
  | _ => none

private theorem txn_run_bind {α β : Type} (t : Txn α) (f : α → Txn β) (db : Db) :
    (t.bind f).run db = match t.run db with
      | .ok (a, db') => (f a).run db'
      | .error e => .error e := by
  induction t generalizing db with
  | pure a => rfl
  | abort why => rfl
  | op o k ih =>
    simp only [Txn.bind, Txn.run]
    cases o.apply db with
    | error e => rfl
    | ok p => exact ih p.1 p.2

/-- Atomicity of `finishWith`: when `onFinish` aborts on a counted completion, `finishWith` aborts
the entire `Txn` (so the job row update is rolled back and never committed). -/
theorem Queue.finishWith_abort {W : Type} (q : Queue W) (cfg : Config)
    (onFinish : Job W → Verdict → Txn Unit) (id lease now_ms : Int64) (v : Verdict)
    (d d1 : Db) (j : Job W) (msg : String)
    (hget : (q.rows.get [.int id]).run d = .ok (some j, d))
    (hmatch : j.status = .pending ∧ j.lease = lease)
    (hupd : (q.rows.update (cfg.finished now_ms j v)).run d = .ok (true, d1))
    (habort : (onFinish j v).run d1 = .error msg) :
    (q.finishWith cfg onFinish id lease now_ms v).run d = .error msg := by
  simp only [Queue.finishWith, Bind.bind, txn_run_bind, hget, hmatch, and_self, ↓reduceIte, hupd,
    habort]

/-- The hardened worker's listing is a query. -/
def Queue.safeQueries {W : Type} (q : Queue W) (cfg : Config) : WorkerQueries (q.safeHandler cfg)
  | .due now_ms limit => some ⟨Ans.due <$> q.listDue now_ms limit, rfl⟩
  | _ => none
/-- An application's handler and the worker's transactions, on one database. The context is the
application's. -/
def beside {Q A R B : Type} (app : Handler Q A) (worker : R → Txn B) : Handler (Q ⊕ R) (A ⊕ B) where
  ids := app.ids
  txnAt c
    | .inl q => .inl <$> app.txnAt c q
    | .inr r => .inr <$> worker r

/-- The application's queries and the worker's, as queries of the two handlers on one
database. -/
def besideQueries {Q A R B : Type} {app : Handler Q A} (queries : Queries app)
    {worker : R → Txn B} (workerQueries : WorkerQueries worker) : Queries (beside app worker)
  | .inl q => (queries q).map fun r =>
    ⟨.inl <$> r.val, fun c => by rw [Query.txn_map, ← r.property c]; rfl⟩
  | .inr r => (workerQueries r).map fun x =>
    ⟨.inr <$> x.val, fun _ => by rw [Query.txn_map, ← x.property]; rfl⟩

/-- The kind label for a worker request, for metrics. -/
def Req.kind : Req → String
  | .due .. => "jobs.due"
  | .claim .. => "jobs.claim"
  | .finish .. => "jobs.finish"

/-! ## Native `DbM` / `TableRef` API (single safe path with poison-pill isolation & clamping) -/

/-- Physical jobs table row for `DbM` / `TableRef`, storing the encoded `work : String` and raw
`status : Int64` directly so `TableCodec.toRow_of_ofRow` holds unconditionally and corrupt/poison-pill
payloads can be inspected and dead-lettered cleanly inside `DbM` without aborting SQL decoding. -/
structure JobRow where
  id : Int64
  key : String
  work : String
  due_ms : Int64
  status : Int64
  attempts : Int64
  lease : Int64
  every_ms : Int64 := 0
  note : String := ""
  created_at_ms : Int64 := 0
  runs : Int64 := 0
  deriving DecidableEq, Repr, Hashable

namespace JobRow

def table (name : String) : Table :=
  { name, key := 1, columns, indexes := [byKey, byDue] }

def toRow (r : JobRow) : Row :=
  [.int r.id, .text r.key, .text r.work, .int r.due_ms, .int r.status,
   .int r.attempts, .int r.lease, .int r.every_ms, .text r.note, .int r.created_at_ms, .int r.runs]

def ofRow : Row → Option JobRow
  | [.int id, .text key, .text work, .int due_ms, .int status, .int attempts, .int lease,
     .int every_ms, .text note, .int created_at_ms, .int runs] =>
    some { id, key, work, due_ms, status, attempts, lease, every_ms, note, created_at_ms, runs }
  | _ => none

def tableOf (name : String) : TableOf JobRow where
  table := table name
  toRow := toRow
  ofRow := ofRow
  ofRow_toRow _ := rfl

def keyOf (name : String) : KeyOf (tableOf name) Int64 where
  encode i := [.int i]
  decode
    | [.int i] => some i
    | _ => none
  keyOf r := r.id
  decode_encode _ := rfl
  encode_decode {r k} h := by cases r with | nil => cases h | cons v rs => cases v <;> cases rs <;> simp_all
  encode_keyOf _ := rfl

def tableCodec (name : String) : TableCodec Int64 JobRow where
  of := tableOf name
  key := keyOf name
  toRow_of_ofRow {r j} h := by
    dsimp only [tableOf, ofRow] at h
    split at h
    · cases h; rfl
    · cases h

def colKey {t : TableOf JobRow}
    (hget : ∀ r, (t.toRow r).getD 1 .null = .text r.key := by intro r; rfl)
    (hset : ∀ r k, (t.toRow r).set 1 (.text k) = t.toRow { r with key := k } := by intro r k; rfl)
    (hvalid : 1 < t.table.columns.length := by decide) :
    ColOf t String :=
  ColOf.of t 1 "key" (·.key) (fun r k => { r with key := k }) hget hset hvalid

def colDueMs {t : TableOf JobRow}
    (hget : ∀ r, (t.toRow r).getD 3 .null = .int r.due_ms := by intro r; rfl)
    (hset : ∀ r d, (t.toRow r).set 3 (.int d) = t.toRow { r with due_ms := d } := by intro r d; rfl)
    (hvalid : 3 < t.table.columns.length := by decide) :
    ColOf t Int64 :=
  ColOf.of t 3 "due_ms" (·.due_ms) (fun r d => { r with due_ms := d }) hget hset hvalid

def colStatus {t : TableOf JobRow}
    (hget : ∀ r, (t.toRow r).getD 4 .null = .int r.status := by intro r; rfl)
    (hset : ∀ r s, (t.toRow r).set 4 (.int s) = t.toRow { r with status := s } := by intro r s; rfl)
    (hvalid : 4 < t.table.columns.length := by decide) :
    ColOf t Int64 :=
  ColOf.of t 4 "status" (·.status) (fun r s => { r with status := s }) hget hset hvalid

/-- Standalone single-table schema `Db` holding one `JobRow` `TableMap`, for standalone workers
and tests. -/
abbrev StandaloneDb := TableMap Int64 JobRow

def standaloneRef (name : String) : TableRef StandaloneDb Int64 JobRow where
  codec := tableCodec name
  getMap m := m
  setMap _ m := m
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

end JobRow

namespace Queue

variable {W : Type} (q : Queue W)

def encodeJobRow (j : Job W) : JobRow where
  id := j.id
  key := j.key
  work := q.payload.encode j.work
  due_ms := j.due_ms
  status := j.status.code
  attempts := j.attempts
  lease := j.lease
  every_ms := j.every_ms
  note := j.note
  created_at_ms := j.created_at_ms
  runs := j.runs

def decodeJobRow (r : JobRow) : Option (Job W) := do
  let work ← q.payload.decode r.work
  let status ← Status.ofCode r.status
  some { id := r.id, key := r.key, work, due_ms := r.due_ms, status,
         attempts := r.attempts, lease := r.lease, every_ms := r.every_ms,
         note := r.note, created_at_ms := r.created_at_ms, runs := r.runs }

theorem decodeJobRow_encodeJobRow (j : Job W) : q.decodeJobRow (q.encodeJobRow j) = some j := by
  simp [decodeJobRow, encodeJobRow, q.payload.decode_encode, Status.ofCode_code]

/-- Enqueue a job with an explicit `id` inside `TxnME`, reserving `noteHeadroom_bytes` below
`Table.rowBytes_max` and deduplicating on the unique `key`. -/
def enqueueWithIdM {Db E : Type} (ref : TableRef Db Int64 JobRow)
    (id : Int64) (key : String) (work : W) (due_ms : Int64)
    (every_ms : Int64 := 0) (created_at_ms : Int64 := 0)
    (onErr : String → E)
    (hkeyGet : ∀ r, (ref.codec.of.toRow r).getD 1 .null = .text r.key := by intro r; rfl)
    (hkeySet : ∀ r k, (ref.codec.of.toRow r).set 1 (.text k) =
      ref.codec.of.toRow { r with key := k } := by intro r k; rfl)
    (hkeyValid : 1 < ref.table.columns.length := by decide) :
    TxnME Db E Enqueued := do
  let job : Job W :=
    { id, key, work, due_ms, status := .pending, attempts := 0, lease := 0, every_ms, created_at_ms }
  if q.fitsHeadroom job then
    if ← ref.insert (q.encodeJobRow job) then
      pure (.added id)
    else
      match ← ref.scanWhere ((JobRow.colKey hkeyGet hkeySet hkeyValid).eq key) .pk 1 with
      | r :: _ => pure (.already r.id)
      | [] => .abort (onErr "the job's id is taken")
  else
    .abort (onErr "the job row leaves no headroom for a failure note")

/-- Enqueue a job allocating a fresh `id` via `DbM.freshId` and stamping `created_at_ms` from
`DbM.nowMs`. -/
def enqueueM {Db : Type} (ref : TableRef Db Int64 JobRow)
    (key : String) (work : W) (due_ms : Int64) (every_ms : Int64 := 0)
    (hkeyGet : ∀ r, (ref.codec.of.toRow r).getD 1 .null = .text r.key := by intro r; rfl)
    (hkeySet : ∀ r k, (ref.codec.of.toRow r).set 1 (.text k) =
      ref.codec.of.toRow { r with key := k } := by intro r k; rfl)
    (hkeyValid : 1 < ref.table.columns.length := by decide) :
    TxnM Db Enqueued := do
  let jobId ← DbM.freshId
  let now_ms ← DbM.nowMs
  q.enqueueWithIdM ref jobId key work due_ms every_ms now_ms (fun s => s) hkeyGet hkeySet hkeyValid

/-- Read-only query listing up to `limit` pending job ids due by `now_ms`, earliest first.
Because `JobRow` keeps `work` as raw text, unreadable poison-pill rows never block listing. -/
def listDueM {Db E : Type} {eff : Effect} (_q : Queue W) (ref : TableRef Db Int64 JobRow)
    (now_ms : Int64) (limit : Nat)
    (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms := by intro r; rfl)
    (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) =
      ref.codec.of.toRow { r with due_ms := d } := by intro r d; rfl)
    (hdueValid : 3 < ref.table.columns.length := by decide)
    (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status := by intro r; rfl)
    (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) =
      ref.codec.of.toRow { r with status := s } := by intro r s; rfl)
    (hstValid : 4 < ref.table.columns.length := by decide) :
    DbM eff Db E (List Int64) := do
  let colDue := JobRow.colDueMs hdueGet hdueSet hdueValid
  let colSt := JobRow.colStatus hstGet hstSet hstValid
  let rows ← ref.scanWhere ((colSt.eq Status.pending.code).and (colDue.le now_ms))
    colDue.asc (min limit Scan.limit_max)
  return rows.map (·.id)

/-- Single safe `DbM` claim: uses saturating `Int64` lease arithmetic (`claimedSafe`), dead-letters
unreadable poison-pill rows as `.failed` instead of aborting or starving the queue, and falls back
to an empty note if a legacy row is near `Table.rowBytes_max`. -/
def claimM {Db E : Type} (ref : TableRef Db Int64 JobRow) (cfg : Config)
    (id now_ms : Int64) : TxnME Db E (Option (Job W)) := do
  match ← ref.get id with
  | none => pure none
  | some raw =>
    match q.decodeJobRow raw with
    | some j =>
      if j.status = .pending ∧ j.due_ms ≤ now_ms then
        let j' := cfg.claimedSafe now_ms j
        let r' := q.encodeJobRow j'
        if q.table.admits (JobRow.toRow r') then
          discard <| ref.replace r'
          pure (if j'.status = .pending then some j' else none)
        else
          let j'' := { j' with note := "" }
          let r'' := q.encodeJobRow j''
          if q.table.admits (JobRow.toRow r'') then
            discard <| ref.replace r''
            pure (if j''.status = .pending then some j'' else none)
          else pure none
      else pure none
    | none =>
      if raw.status = Status.pending.code ∧ raw.due_ms ≤ now_ms then
        let dl := { raw with status := Status.failed.code, lease := raw.lease + 1,
                             note := cfg.clean "unreadable job payload" }
        if q.table.admits (JobRow.toRow dl) then
          discard <| ref.replace dl
        else
          let dlBare := { dl with note := "" }
          if q.table.admits (JobRow.toRow dlBare) then
            discard <| ref.replace dlBare
        pure none
      else pure none

/-- Single safe `DbM` finish with an atomic `onFinish` hook: uses saturating `Int64` backoff/period
arithmetic (`finishedSafe`), isolates corrupt or oversize rows without aborting the batch, and
runs `onFinish j v` atomically in the same `SERIALIZABLE` transaction (if `onFinish` aborts, the
job row update rolls back too). -/
def finishWithM {Db E : Type} (ref : TableRef Db Int64 JobRow) (cfg : Config)
    (onFinish : Job W → Verdict → TxnME Db E Unit)
    (id lease now_ms : Int64) (v : Verdict) : TxnME Db E Bool := do
  match ← ref.get id with
  | none => pure false
  | some raw =>
    match q.decodeJobRow raw with
    | none => pure false
    | some j =>
      if j.status = .pending ∧ j.lease = lease then
        let j' := cfg.finishedSafe now_ms j v
        let r' := q.encodeJobRow j'
        let chosen? : Option JobRow :=
          if q.table.admits (JobRow.toRow r') then some r'
          else
            let r'' := q.encodeJobRow { j' with note := "" }
            if q.table.admits (JobRow.toRow r'') then some r'' else none
        match chosen? with
        | some rf =>
          let ok ← ref.replace rf
          if ok then onFinish j v
          pure ok
        | none => pure false
      else pure false

/-- Single safe `DbM` finish without an `onFinish` hook. -/
def finishM {Db E : Type} (ref : TableRef Db Int64 JobRow) (cfg : Config)
    (id lease now_ms : Int64) (v : Verdict) : TxnME Db E Bool :=
  q.finishWithM ref cfg (fun _ _ => pure ()) id lease now_ms v

/-- Safe batch finish with per-job abort isolation and atomic `onFinish` hook. -/
def finishAllWithM {Db E : Type} (ref : TableRef Db Int64 JobRow) (cfg : Config)
    (onFinish : Job W → Verdict → TxnME Db E Unit) (now_ms : Int64) :
    List Outcome → TxnME Db E (List Bool)
  | [] => pure []
  | o :: os => do
    let counted ← q.finishWithM ref cfg onFinish o.id o.lease now_ms o.verdict
    return counted :: (← finishAllWithM ref cfg onFinish now_ms os)

/-- Safe batch finish with per-job abort isolation. -/
def finishAllM {Db E : Type} (ref : TableRef Db Int64 JobRow) (cfg : Config)
    (now_ms : Int64) : List Outcome → TxnME Db E (List Bool) :=
  q.finishAllWithM ref cfg (fun _ _ => pure ()) now_ms

/-- Prune all terminal jobs (`.done`, `.failed`, `.cancelled`, including dead-lettered poison-pill
rows) with `due_ms < cutoff_ms`, leaving every `.pending` job untouched. -/
def pruneTerminalBeforeM {Db E : Type} (_q : Queue W) (ref : TableRef Db Int64 JobRow)
    (cutoff_ms : Int64)
    (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms := by intro r; rfl)
    (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) =
      ref.codec.of.toRow { r with due_ms := d } := by intro r d; rfl)
    (hdueValid : 3 < ref.table.columns.length := by decide)
    (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status := by intro r; rfl)
    (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) =
      ref.codec.of.toRow { r with status := s } := by intro r s; rfl)
    (hstValid : 4 < ref.table.columns.length := by decide) :
    TxnME Db E Nat :=
  let colDue := JobRow.colDueMs hdueGet hdueSet hdueValid
  let colSt := JobRow.colStatus hstGet hstSet hstValid
  ref.deleteWhereCount ((colSt.ne Status.pending.code).and (colDue.lt cutoff_ms))

/-- Cancel the pending job under `key`, if any. -/
def cancelM {Db E : Type} (_q : Queue W) (ref : TableRef Db Int64 JobRow) (key : String)
    (hkeyGet : ∀ r, (ref.codec.of.toRow r).getD 1 .null = .text r.key := by intro r; rfl)
    (hkeySet : ∀ r k, (ref.codec.of.toRow r).set 1 (.text k) =
      ref.codec.of.toRow { r with key := k } := by intro r k; rfl)
    (hkeyValid : 1 < ref.table.columns.length := by decide) :
    TxnME Db E Bool := do
  match ← ref.scanWhere ((JobRow.colKey hkeyGet hkeySet hkeyValid).eq key) .pk 1 with
  | r :: _ =>
    if r.status = Status.pending.code then
      ref.replace { r with status := Status.cancelled.code, lease := r.lease + 1 }
    else pure false
  | [] => pure false

/-- Look up the job under `key`, if any. Works in both `QueryME` and `TxnME`. -/
def findM {Db E : Type} {eff : Effect} (ref : TableRef Db Int64 JobRow) (key : String)
    (hkeyGet : ∀ r, (ref.codec.of.toRow r).getD 1 .null = .text r.key := by intro r; rfl)
    (hkeySet : ∀ r k, (ref.codec.of.toRow r).set 1 (.text k) =
      ref.codec.of.toRow { r with key := k } := by intro r k; rfl)
    (hkeyValid : 1 < ref.table.columns.length := by decide) :
    DbM eff Db E (Option (Job W)) := do
  match ← ref.scanWhere ((JobRow.colKey hkeyGet hkeySet hkeyValid).eq key) .pk 1 with
  | r :: _ => pure (q.decodeJobRow r)
  | [] => pure none

/-- The ONE safe `DbM` worker request handler with an atomic `onFinish` hook (poison-pill
dead-lettering, saturating timestamps, per-job batch isolation, and atomic saga rollback). -/
def handlerWithM {Db E : Type} (ref : TableRef Db Int64 JobRow) (cfg : Config)
    (onFinish : Job W → Verdict → TxnME Db E Unit)
    (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms := by intro r; rfl)
    (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) =
      ref.codec.of.toRow { r with due_ms := d } := by intro r d; rfl)
    (hdueValid : 3 < ref.table.columns.length := by decide)
    (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status := by intro r; rfl)
    (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) =
      ref.codec.of.toRow { r with status := s } := by intro r s; rfl)
    (hstValid : 4 < ref.table.columns.length := by decide) :
    Req → TxnME Db E (Ans W)
  | .due now_ms limit =>
    .due <$> q.listDueM ref now_ms limit hdueGet hdueSet hdueValid hstGet hstSet hstValid
  | .claim id now_ms =>
    .claimed <$> q.claimM ref cfg id now_ms
  | .finish now_ms outcomes =>
    .finished <$> q.finishAllWithM ref cfg onFinish now_ms outcomes

/-- The ONE safe `DbM` worker request handler (poison-pill dead-lettering, saturating timestamps,
and per-job batch isolation). -/
def handlerM {Db E : Type} (ref : TableRef Db Int64 JobRow) (cfg : Config)
    (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms := by intro r; rfl)
    (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) =
      ref.codec.of.toRow { r with due_ms := d } := by intro r d; rfl)
    (hdueValid : 3 < ref.table.columns.length := by decide)
    (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status := by intro r; rfl)
    (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) =
      ref.codec.of.toRow { r with status := s } := by intro r s; rfl)
    (hstValid : 4 < ref.table.columns.length := by decide) :
    Req → TxnME Db E (Ans W) :=
  q.handlerWithM ref cfg (fun _ _ => pure ()) hdueGet hdueSet hdueValid hstGet hstSet hstValid

end Queue

/-- Standalone write-command GADT for a `DbM` jobs worker (`Worker.startDbM`). -/
inductive WorkerCmd (W : Type) : Type → Type where
  | req (r : Req) : WorkerCmd W (Ans W)

def Queue.workerCmdHandlerWith {W Db E : Type} (q : Queue W) (ref : TableRef Db Int64 JobRow)
    (cfg : Config) (onFinish : Job W → Verdict → TxnME Db E Unit)
    (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms := by intro r; rfl)
    (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) =
      ref.codec.of.toRow { r with due_ms := d } := by intro r d; rfl)
    (hdueValid : 3 < ref.table.columns.length := by decide)
    (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status := by intro r; rfl)
    (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) =
      ref.codec.of.toRow { r with status := s } := by intro r s; rfl)
    (hstValid : 4 < ref.table.columns.length := by decide) :
    CmdHandlerE Db E (WorkerCmd W) where
  run
    | .req r => q.handlerWithM ref cfg onFinish hdueGet hdueSet hdueValid hstGet hstSet hstValid r

def Queue.workerCmdHandler {W Db E : Type} (q : Queue W) (ref : TableRef Db Int64 JobRow)
    (cfg : Config)
    (hdueGet : ∀ r, (ref.codec.of.toRow r).getD 3 .null = .int r.due_ms := by intro r; rfl)
    (hdueSet : ∀ r d, (ref.codec.of.toRow r).set 3 (.int d) =
      ref.codec.of.toRow { r with due_ms := d } := by intro r d; rfl)
    (hdueValid : 3 < ref.table.columns.length := by decide)
    (hstGet : ∀ r, (ref.codec.of.toRow r).getD 4 .null = .int r.status := by intro r; rfl)
    (hstSet : ∀ r s, (ref.codec.of.toRow r).set 4 (.int s) =
      ref.codec.of.toRow { r with status := s } := by intro r s; rfl)
    (hstValid : 4 < ref.table.columns.length := by decide) :
    CmdHandlerE Db E (WorkerCmd W) :=
  q.workerCmdHandlerWith ref cfg (fun _ _ => pure ()) hdueGet hdueSet hdueValid hstGet hstSet hstValid

end Lanes.Db.Jobs
