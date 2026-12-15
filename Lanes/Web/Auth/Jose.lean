/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Crypto.Verify
public import Lanes.Lib.Encoding.Json
public import Lanes.Lib.Encoding.Base64

/-!
Signed JSON as an identity provider sends it: JWS in compact form (RFC 7515 §7.1) and the keys
of a JWK Set (RFC 7517), for the two algorithms of the allow-list, RS256 and ES256 (RFC 7518
§3.3, §3.4). The name in a token's header is read only through `Alg.parse?`, so `none`, the HMAC
algorithms and every other name are refused before any key is looked at, and a key checks only
the algorithm of its type (`Jwk.fits`): an RSA key is never taken for an HMAC secret.

`verify_ok` says what an accepted token is: a header that names RS256 or ES256, and a key of the
set, of that algorithm and of the header's `kid`, under which the signature checks.
-/

@[expose] public section

namespace Lanes.Jose

inductive Alg where
  | rs256
  | es256
  | ps256
  | eddsa
  deriving DecidableEq, Repr, Hashable

def Alg.name : Alg → String
  | .rs256 => "RS256"
  | .es256 => "ES256"
  | .ps256 => "PS256"
  | .eddsa => "EdDSA"

/-- The allow-list. -/
def Alg.parse? (s : String) : Option Alg :=
  if s = "RS256" then some .rs256
  else if s = "ES256" then some .es256
  else if s = "PS256" then some .ps256
  else if s = "EdDSA" then some .eddsa
  else none

theorem Alg.parse?_eq_some {s : String} {a : Alg} : parse? s = some a ↔ s = a.name := by
  cases a <;> by_cases h1 : s = "RS256" <;> by_cases h2 : s = "ES256"
    <;> by_cases h3 : s = "PS256" <;> by_cases h4 : s = "EdDSA"
    <;> simp_all [parse?, name]

/-- Why a token is refused. -/
inductive Refusal where
  /-- Not three parts of base64url, or a header that is not a JSON object with a name in `alg`. -/
  | malformed
  /-- An algorithm outside the allow-list, `none` and the HMAC ones among them. -/
  | alg (name : String)
  /-- An extension the header says must be understood (`crit`): none is. -/
  | critical
  /-- No key of the set is of the token's algorithm and `kid`. -/
  | unknownKey
  | signature
  deriving DecidableEq, Repr

structure Jwk where
  kid : Option String := none
  /-- The algorithm the set says the key is for, if it says. -/
  alg : Option Alg := none
  key : PublicKey

/-- Whether the key may check a signature made with `alg`: RS256 and PS256 by an RSA key, ES256
by a P-256 key, EdDSA by an Ed25519 key, and each only if the set names no other algorithm for
it. -/
def Jwk.fits (k : Jwk) (alg : Alg) : Bool :=
  k.alg.all (· == alg) && match alg, k.key with
    | .rs256, .rsa .. => true
    | .ps256, .rsa .. => true
    | .es256, .p256 .. => true
    | .eddsa, .ed25519 .. => true
    | _, _ => false

/-- Whether `k` verifies `sig` over `msg` under `alg`. -/
def Jwk.verifies (k : Jwk) (alg : Alg) (msg sig : ByteArray) : Bool :=
  match alg with
  | .ps256 => k.key.verifiesPss msg sig
  | .rs256 | .es256 | .eddsa => k.key.verifies msg sig

def str? (j : Json) (name : String) : Option String :=
  match j.getObjVal? name with
  | .ok (.str s) => some s
  | _ => none

/-- A member written in base64url without padding, bounded in encoded length before decoding. -/
private def bytesBounded? (j : Json) (name : String) (maxEncodedBytes : Nat) : Option ByteArray :=
  (str? j name).bind fun s =>
    if s.utf8ByteSize ≤ maxEncodedBytes then Base64.decode .rawUrl s else none

/-- A member written in base64url without padding. -/
def bytes? (j : Json) (name : String) : Option ByteArray :=
  (str? j name).bind (Base64.decode .rawUrl)

/-- A key for signatures: RSA with `n` and `e`, EC on P-256 with `x` and `y`, or OKP on Ed25519
with `x`, valid (`PublicKey.valid`). Any other key is not read, since a set also holds keys for
other uses. -/
@[no_expose] def Jwk.read? (j : Json) : Option Jwk := do
  match j.getObjVal? "use" with
  | .error _ => pure ()
  | .ok (.str "sig") => pure ()
  | .ok _ => none
  match j.getObjVal? "key_ops" with
  | .error _ => pure ()
  | .ok (.arr ops) =>
    if ops.all (fun | .str _ => true | _ => false)
        && ops.any (fun | .str "verify" => true | _ => false) then
      pure ()
    else none
  | .ok _ => none
  let alg ← match j.getObjVal? "alg" with
    | .error _ => some none
    | .ok (.str name) => (Alg.parse? name).map some
    | .ok _ => none
  let kid ← match j.getObjVal? "kid" with
    | .error _ => some none
    | .ok (.str k) => some (some k)
    | .ok _ => none
  let key ← match str? j "kty" with
    | some "RSA" =>
      (bytesBounded? j "n" 1368).bind fun n =>
        (bytesBounded? j "e" 44).map (PublicKey.rsa n)
    | some "EC" =>
      if str? j "crv" == some "P-256" then
        (bytesBounded? j "x" 44).bind fun x => (bytesBounded? j "y" 44).map (PublicKey.p256 x)
      else none
    | some "OKP" =>
      if str? j "crv" == some "Ed25519" then
        (bytesBounded? j "x" 44).map PublicKey.ed25519
      else none
    | _ => none
  if key.valid then return { kid, alg, key } else none

/-- The keys of a JWK Set that `Jwk.read?` reads. -/
def readKeys (text : String) : Except Refusal (List Jwk) :=
  match Json.parse text with
  | .ok j =>
    match j.getObjVal? "keys" with
    | .ok (.arr keys) => .ok (keys.toList.filterMap Jwk.read?)
    | _ => .error .malformed
  | .error _ => .error .malformed

/-- A token in compact form, taken apart. -/
structure Compact where
  header : Json
  alg : Alg
  kid : Option String
  /-- What the signature is over: the first two parts, as sent, and the dot between. -/
  signed : ByteArray
  payload : ByteArray
  signature : ByteArray

/-- The algorithm and the key id a header names. -/
def readHeader (j : Json) : Except Refusal (Alg × Option String) :=
  match j, j.getObjVal? "crit", j.getObjVal? "alg", j.getObjVal? "kid" with
  | .obj _, .ok _, _, _ => .error .critical
  | .obj _, .error _, .ok (.str name), kid =>
    match Alg.parse? name, kid with
    | some a, .ok (.str k) => .ok (a, some k)
    | some a, .error _ => .ok (a, none)
    | some _, .ok _ => .error .malformed
    | none, _ => .error (.alg name)
  | _, _, _, _ => .error .malformed

theorem readHeader_alg {j : Json} {a : Alg} {kid : Option String}
    (h : readHeader j = .ok (a, kid)) : j.getObjVal? "alg" = .ok (.str a.name) := by
  unfold readHeader at h
  split at h <;> try cases h
  rename_i halg
  rw [halg]
  split at h <;> cases h <;> rename_i hp <;> rw [Alg.parse?_eq_some.mp hp]

def Compact.read (token : String) : Except Refusal Compact :=
  match token.splitOn "." with
  | [h, p, s] =>
    match Base64.decode .rawUrl h, Base64.decode .rawUrl p, Base64.decode .rawUrl s with
    | some hb, some pb, some sb =>
      match (String.fromUTF8? hb).map Json.parseUnique with
      | some (.ok j) =>
        (readHeader j).map fun (alg, kid) =>
          { header := j, alg, kid, signed := (h ++ "." ++ p).toUTF8, payload := pb, signature := sb }
      | _ => .error .malformed
    | _, _, _ => .error .malformed
  | _ => .error .malformed

/-- A token's header names an algorithm of the allow-list, exactly. -/
theorem Compact.read_alg {token : String} {c : Compact} (h : Compact.read token = .ok c) :
    c.header.getObjVal? "alg" = .ok (.str c.alg.name) := by
  unfold Compact.read at h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> try cases h
  rename_i j _
  cases hh : readHeader j with
  | error _ => rw [hh] at h; cases h
  | ok v =>
    rw [hh] at h
    cases h
    exact readHeader_alg hh

/-- The keys that may check the token: of its algorithm, and of its `kid` if it names one. -/
private def candidates (keys : List Jwk) (c : Compact) : List Jwk :=
  keys.filter fun k => k.fits c.alg && (c.kid.isNone || k.kid == c.kid)

@[no_expose] def Compact.verify (c : Compact) (keys : List Jwk) : Except Refusal Unit :=
  if (candidates keys c).isEmpty then .error .unknownKey
  else if (candidates keys c).any fun k => k.verifies c.alg c.signed c.signature then .ok ()
  else .error .signature

theorem Compact.verify_ok {keys : List Jwk} {c : Compact} (h : c.verify keys = .ok ()) :
    ∃ k ∈ keys, k.fits c.alg ∧ (c.kid = none ∨ k.kid = c.kid)
      ∧ k.verifies c.alg c.signed c.signature := by
  unfold Compact.verify at h
  split at h
  · cases h
  · split at h
    · rename_i hany
      obtain ⟨k, hk, hv⟩ := List.any_eq_true.mp hany
      simp only [candidates, List.mem_filter, Bool.and_eq_true, Bool.or_eq_true,
        Option.isNone_iff_eq_none, beq_iff_eq] at hk
      exact ⟨k, hk.1, hk.2.1, hk.2.2.imp id Eq.symm |>.imp id (fun h => h.symm), hv⟩
    · cases h

/-- The token, if a key of `keys` that may check it does. -/
def verify (keys : List Jwk) (token : String) : Except Refusal Compact :=
  match Compact.read token with
  | .error why => .error why
  | .ok c =>
    match c.verify keys with
    | .error why => .error why
    | .ok () => .ok c

theorem verify_ok {keys : List Jwk} {token : String} {c : Compact}
    (h : verify keys token = .ok c) :
    Compact.read token = .ok c ∧ c.header.getObjVal? "alg" = .ok (.str c.alg.name)
      ∧ ∃ k ∈ keys, k.fits c.alg ∧ (c.kid = none ∨ k.kid = c.kid)
        ∧ k.verifies c.alg c.signed c.signature := by
  unfold verify at h
  split at h
  · cases h
  · rename_i c' hr
    split at h
    · cases h
    · rename_i hv
      cases h
      exact ⟨hr, Compact.read_alg hr, Compact.verify_ok hv⟩

end Lanes.Jose
