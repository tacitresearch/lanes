/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Crypto.Native
public import Lanes.Lib.Encoding.Base64
public import Lanes.Lib.Encoding.Digits
public import Lanes.Data.Declare

/-!
Password hashes as PHC strings: `$argon2id$v=19$m=<KiB>,t=<passes>,p=<lanes>$<salt>$<hash>`
with the salt and the hash in base64 without padding, as libsodium's `crypto_pwhash_str` and
Argon2's reference implementation write it (`Phc`). A stored hash carries what made it, so
`Password.verify` reads the cost and the salt from it: raising the cost leaves it readable, and
`Verdict.rehash` says when to store it again at the deployment's cost, while `Password.pepper` is
mixed via Argon2id's `secret` parameter (empty pepper matches standard unpeppered PHC hashes).
A new hash has a salt of 16 random bytes (`Password.hash`). Verifying needs the stored hash, so
it is done where both it and the password are, outside any step: an adapter's handler, or a
request's own task.

Use it for stored passwords: `Password.hash` with a fresh salt at sign-up (`HandlerM.randomBytes`,
`HandlerM.compute`), `Password.verify` at sign-in, storing again when it answers `Verdict.rehash`.
Instead of: a password hashed with a fast digest, a hash without its cost and salt, or a comparison
of hashes that is not constant time.
-/

@[expose] public section

namespace Lanes.Auth

/-- Maximum parallelism accepted in a parsed PHC string. -/
def Phc.maxLanes : UInt32 := 16

/-- An Argon2id hash, version 19, with what made it: the salt is 8 to 64 bytes. Lanes computes
hashes of 32 bytes, so one of another length never verifies. -/
structure Phc where
  cost : Argon2id
  lanes : UInt32
  salt : ByteArray
  hash : ByteArray
  lanes_ok : 0 < lanes.toNat ∧ lanes.toNat ≤ Phc.maxLanes.toNat ∧ 8 * lanes.toNat ≤ cost.mem_kib.toNat
  salt_ok : 8 ≤ salt.size ∧ salt.size ≤ 64

namespace Phc

theorem lanes_lt (p : Phc) :
    0 < p.lanes.toNat ∧ p.lanes.toNat < 2 ^ 24 ∧ 8 * p.lanes.toNat ≤ p.cost.mem_kib.toNat :=
  ⟨p.lanes_ok.1, Nat.lt_of_le_of_lt p.lanes_ok.2.1 (by decide), p.lanes_ok.2.2⟩

/-- The text before the first `c`, and the text after it. -/
private def cut (c : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | d :: rest => if d = c then some ([], rest) else (cut c rest).map fun (a, b) => (d :: a, b)

/-- What follows `p`, if the text starts with it. -/
def after : List Char → List Char → Option (List Char)
  | [], cs => some cs
  | p :: ps, c :: cs => if p = c then after ps cs else none
  | _ :: _, [] => none

/-- A field of at most ten digits, as a 32-bit number. -/
private def number? (cs : List Char) : Option UInt32 :=
  if cs.length ≤ 10 then
    (Digits.ofChars? 10 cs).bind fun n => if n < 2 ^ 32 then some n.toUInt32 else none
  else none

def encode (p : Phc) : String :=
  String.ofList ("$argon2id$v=19$m=".toList ++ Digits.toChars 10 p.cost.mem_kib.toNat
    ++ ',' :: 't' :: '=' :: Digits.toChars 10 p.cost.ops.toNat
    ++ ',' :: 'p' :: '=' :: Digits.toChars 10 p.lanes.toNat
    ++ '$' :: Base64.encodeList .rawStd p.salt.data.toList
    ++ '$' :: Base64.encodeList .rawStd p.hash.data.toList)

/-- A PHC string of Argon2id, version 19, its parameters in the order `m`, `t`, `p`. -/
@[no_expose] def parse? (s : String) : Option Phc := do
  let rest ← after "$argon2id$v=19$m=".toList s.toList
  let (m, rest) ← cut ',' rest
  let rest ← after "t=".toList rest
  let (t, rest) ← cut ',' rest
  let rest ← after "p=".toList rest
  let (p, rest) ← cut '$' rest
  let (salt, hash) ← cut '$' rest
  let mem_kib ← number? m
  let ops ← number? t
  let lanes ← number? p
  let salt ← (Base64.decodeList .rawStd salt).map (ByteArray.mk ·.toArray)
  let hash ← (Base64.decodeList .rawStd hash).map (ByteArray.mk ·.toArray)
  if h : 0 < ops ∧ ops ≤ Argon2id.maxOps ∧ 8 ≤ mem_kib ∧ mem_kib ≤ Argon2id.maxMem_kib then
    let cost : Argon2id := ⟨ops, mem_kib, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    if h' : (0 < lanes.toNat ∧ lanes.toNat ≤ Phc.maxLanes.toNat ∧ 8 * lanes.toNat ≤ cost.mem_kib.toNat)
        ∧ (8 ≤ salt.size ∧ salt.size ≤ 64) then
      some ⟨cost, lanes, salt, hash, h'.1, h'.2⟩
    else none
  else none

/-- Whether `password` gives this hash under its cost, lanes, salt and optional secret (pepper),
compared in time that does not depend on where they differ. -/
def check (p : Phc) (password : ByteArray) (secret : ByteArray := .empty) : Bool :=
  match p.cost.derive p.lanes password p.salt secret .empty p.salt_ok.1 p.lanes_lt with
  | some tag => Bytes.same tag p.hash
  | none => false

theorem check_iff (p : Phc) (password : ByteArray) (secret : ByteArray := .empty) :
    p.check password secret = true
      ↔ p.cost.derive p.lanes password p.salt secret .empty p.salt_ok.1 p.lanes_lt = some p.hash := by
  unfold check
  cases p.cost.derive p.lanes password p.salt secret .empty p.salt_ok.1 p.lanes_lt with
  | none => simp
  | some tag => simp [Bytes.same_iff]

instance : DecidableEq Phc := fun a b =>
  if h : a.cost.ops = b.cost.ops ∧ a.cost.mem_kib = b.cost.mem_kib ∧ a.lanes = b.lanes
      ∧ a.salt = b.salt ∧ Bytes.same a.hash b.hash then
    isTrue (by
      obtain ⟨⟨ao, am, _, _, _, _⟩, al, as, ah, _, _⟩ := a
      obtain ⟨⟨bo, bm, _, _, _, _⟩, bl, bs, bh, _, _⟩ := b
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      simp only at h1 h2 h3 h4 h5
      subst h1 h2 h3 h4
      cases (Bytes.same_iff _ _).mp h5
      rfl)
  else isFalse (by
    intro heq
    subst heq
    exact h ⟨rfl, rfl, rfl, rfl, (Bytes.same_iff _ _).mpr rfl⟩)

instance : Repr Phc := ⟨fun p _ => s!"<argon2id m={p.cost.mem_kib},t={p.cost.ops},p={p.lanes}>"⟩

/-! The string reads back as the hash it was written from. -/

private theorem cut_append {c : Char} {a b : List Char} (h : c ∉ a) : cut c (a ++ c :: b) = some (a, b) := by
  induction a with
  | nil => simp [cut]
  | cons d a ih =>
    have hd : d ≠ c := fun e => h (e ▸ List.mem_cons_self ..)
    simp [cut, hd, ih (fun m => h (List.mem_cons_of_mem _ m))]

theorem after_append (p r : List Char) : after p (p ++ r) = some r := by
  induction p with
  | nil => rfl
  | cons c p ih => simp [after, ih]

theorem not_mem_toChars {c : Char} (hc : c ∉ Digits.lower) (n : Nat) : c ∉ Digits.toChars 10 n :=
  fun h => hc (Digits.mem_toChars (by omega) (by omega) h)

private theorem number?_toChars (n : UInt32) : number? (Digits.toChars 10 n.toNat) = some n := by
  have hlt := n.toNat_lt
  have hlen := Digits.length_toChars_le (b := 10) (k := 10) (by omega) (by omega)
    (Nat.lt_trans hlt (by decide))
  simp [number?, hlen, Digits.ofChars?_toChars (b := 10) (by omega) (by omega), hlt]

theorem mem_encodeList {e : Base64.Encoding} {c : Char} :
    ∀ {bytes : List UInt8}, c ∈ Base64.encodeList e bytes → c = '=' ∨ ∃ v, c = e.alphabet.char v
  | [], h => by simp [Base64.encodeList] at h
  | [_], h | [_, _], h => by
    simp only [Base64.encodeList, Base64.pad, List.cons_append, List.nil_append,
      List.mem_cons] at h
    split at h <;> simp only [List.mem_replicate, List.not_mem_nil] at h <;>
      rcases h with rfl | rfl | h <;> first | exact .inr ⟨_, rfl⟩ | skip
    all_goals first
      | (rcases h with rfl | h <;> first | exact .inr ⟨_, rfl⟩ | skip)
      | skip
    all_goals simp_all
  | _ :: _ :: _ :: rest, h => by
    simp only [Base64.encodeList, List.mem_cons] at h
    rcases h with rfl | rfl | rfl | rfl | h
    any_goals exact .inr ⟨_, rfl⟩
    exact mem_encodeList h

theorem dollar_not_mem_encodeList (bytes : List UInt8) : '$' ∉ Base64.encodeList .rawStd bytes := by
  intro h
  rcases mem_encodeList h with h | ⟨v, hv⟩
  · cases h
  · revert hv; revert v; decide

theorem parse?_encode (p : Phc) : parse? p.encode = some p := by
  obtain ⟨⟨ops, mem_kib, hops, hopsMax, hmem, hmemMax⟩, lanes, salt, hash, hl, hs⟩ := p
  have hd : ∀ n, ',' ∉ Digits.toChars 10 n := not_mem_toChars (by decide)
  have hd' : ∀ n, '$' ∉ Digits.toChars 10 n := not_mem_toChars (by decide)
  simp only [parse?, encode, String.toList_ofList, List.append_assoc, List.cons_append,
    after_append, show "t=".toList = ['t', '='] from rfl, show "p=".toList = ['p', '='] from rfl,
    after, ite_true, cut_append (hd _), cut_append (hd' _), cut_append (dollar_not_mem_encodeList _),
    Option.bind_eq_bind, Option.bind_some, number?_toChars, Base64.decodeList_encodeList,
    Option.map_some, Array.toArray_toList]
  simp [hops, hopsMax, hmem, hmemMax, hl, hs]

end Phc

/-- What is stored of a password: an Argon2id PHC string with a per-hash random salt. -/
inductive Stored where
  | phc (p : Phc)
  deriving DecidableEq, Repr

namespace Stored

def text : Stored → String
  | .phc p => p.encode

def read? (s : String) : Option Stored :=
  (Phc.parse? s).map .phc

theorem read?_text (s : Stored) : read? s.text = some s := by
  cases s with
  | phc p => simp [read?, text, Phc.parse?_encode]

end Stored

structure Password where
  cost : Argon2id
  /-- A secret of the deployment, mixed as Argon2id's `secret` parameter for PHC hashes
  (`Password.hash` / `Password.verify`). -/
  pepper : ByteArray := .empty

/-- A new hash of `password` at the deployment's cost, in one lane, under `salt` and
`config.pepper`: 16 bytes from `randomBytes`, drawn for this hash. -/
def Password.hash (config : Password) (salt : ByteArray) (h : salt.size = 16) (password : String) :
    Option Phc :=
  (config.cost.derive 1 password.toUTF8 salt config.pepper .empty (by omega) config.cost.oneLane).map
    fun hash =>
      { cost := config.cost, lanes := 1, salt, hash,
        lanes_ok := ⟨by decide, by decide, config.cost.oneLane.2.2⟩, salt_ok := by omega }

/-- What a password is, checked against what is stored of it. -/
inductive Verdict where
  | wrong
  | ok
  /-- Right, but stored otherwise than the deployment would store it now: store
  `Password.hash` of it in its place. -/
  | rehash
  deriving DecidableEq, Repr

/-- Whether a hash is as the deployment makes one now: its cost, one lane, 16 bytes of salt. -/
def Password.current (config : Password) (p : Phc) : Bool :=
  p.cost.ops == config.cost.ops && p.cost.mem_kib == config.cost.mem_kib && p.lanes == 1
    && p.salt.size == 16

/-- Check `password` against a stored PHC hash under its own cost and salt and the deployment's
pepper. -/
def Password.verify (config : Password) (password : String) : Stored → Verdict
  | .phc p => if p.check password.toUTF8 config.pepper then (if config.current p then .ok else .rehash) else .wrong

theorem Password.verify_hash (config : Password) {salt : ByteArray}
    (h : salt.size = 16) (password : String) {p : Phc}
    (hp : config.hash salt h password = some p) :
    config.verify password (.phc p) = .ok := by
  simp only [Password.hash, Option.map_eq_some_iff] at hp
  obtain ⟨hash, hd, rfl⟩ := hp
  have hc : Phc.check
      { cost := config.cost, lanes := 1, salt := salt, hash := hash,
        lanes_ok := ⟨by decide, by decide, config.cost.oneLane.2.2⟩, salt_ok := by omega }
      password.toUTF8 config.pepper = true :=
    (Phc.check_iff _ _ _).mpr hd
  simp only [verify, hc, ite_true]
  simp [current, h]

/-- A password passes only if it gives the stored hash under the stored cost, salt and pepper. -/
theorem Password.verify_phc {config : Password} {password : String} {p : Phc}
    (h : config.verify password (.phc p) ≠ .wrong) :
    p.cost.derive p.lanes password.toUTF8 p.salt config.pepper .empty p.salt_ok.1 p.lanes_lt = some p.hash := by
  simp only [verify] at h
  split at h
  · exact (Phc.check_iff _ _ _).mp (by assumption)
  · exact absurd rfl h

end Lanes.Auth
