/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Crypto.Pbkdf2
public import Lanes.Lib.Crypto.Md5
public import Lanes.Lib.Encoding.Base64

/-!
What a client computes to authenticate to PostgreSQL: the MD5 digest it answers `md5` with, and
SCRAM-SHA-256 (RFC 5802, RFC 7677), with or without channel binding (`SCRAM-SHA-256-PLUS`, of
type `tls-server-end-point`, RFC 5929), as pure functions of the password, the client's nonce,
the hash of the server's certificate and what the server sent.

Passwords are normalized with SASLprep (RFC 4013: mapping of Table B.1 / C.1.2, NFKC
compatibility/combining normalization, prohibited-codepoint fallback matching PostgreSQL's
`pg_saslprep`). Server-final messages accept optional trailing `,extensions` (RFC 5802 §7).
-/

@[expose] public section

namespace Lanes.Postgres

/-- `md5` followed by the hex of `md5 (hex (md5 (password ++ user)) ++ salt)`, as PostgreSQL
asks for it. -/
def md5Answer (user password : String) (salt : ByteArray) : String :=
  let inner := Bytes.hex (Md5.hash (password ++ user).toUTF8)
  "md5" ++ Bytes.hex (Md5.hash (inner.toUTF8 ++ salt))

namespace Scram

def mechanism : String := "SCRAM-SHA-256"

def mechanismPlus : String := "SCRAM-SHA-256-PLUS"

/-! ## SASLprep (RFC 4013) -/

def isAsciiPrintable (c : Char) : Bool :=
  0x20 ≤ c.toNat && c.toNat ≤ 0x7E

/-- RFC 3454 Table B.1: commonly mapped to nothing. -/
private def mappedToNothing (cp : Nat) : Bool :=
  cp == 0x00AD || cp == 0x034F || cp == 0x1806
    || (0x180B ≤ cp && cp ≤ 0x180D)
    || (0x200B ≤ cp && cp ≤ 0x200D)
    || cp == 0x2060
    || (0xFE00 ≤ cp && cp ≤ 0xFE0F)
    || cp == 0xFEFF

/-- RFC 3454 Table C.1.2: non-ASCII space characters mapped to ASCII space (`0x20`). -/
private def nonAsciiSpace (cp : Nat) : Bool :=
  cp == 0x00A0 || cp == 0x1680 || (0x2000 ≤ cp && cp ≤ 0x200B)
    || cp == 0x202F || cp == 0x205F || cp == 0x3000

/-- RFC 4013 §2.3 prohibited code points (C.1.2, C.2.1, C.2.2, C.3, C.4, C.5, C.6, C.7, C.8, C.9). -/
private def saslProhibited (cp : Nat) : Bool :=
  cp ≤ 0x1F || cp == 0x7F
    || (0x80 ≤ cp && cp ≤ 0x9F)
    || cp == 0x06DD || cp == 0x070F || cp == 0x180E || cp == 0x200C || cp == 0x200D
    || cp == 0x2028 || cp == 0x2029 || (0x2060 ≤ cp && cp ≤ 0x2063)
    || (0x206A ≤ cp && cp ≤ 0x206F) || cp == 0xFEFF || (0xFFF9 ≤ cp && cp ≤ 0xFFFC)
    || (0xE000 ≤ cp && cp ≤ 0xF8FF) || (0xF0000 ≤ cp && cp ≤ 0xFFFFD)
    || (0x100000 ≤ cp && cp ≤ 0x10FFFD)
    || (0xFDD0 ≤ cp && cp ≤ 0xFDEF) || (cp &&& 0xFFFE) == 0xFFFE
    || (0xD800 ≤ cp && cp ≤ 0xDFFF)
    || (0x2FF0 ≤ cp && cp ≤ 0x2FFB)
    || cp == 0x0340 || cp == 0x0341 || cp == 0x200E || cp == 0x200F
    || (0x202A ≤ cp && cp ≤ 0x202E)
    || cp == 0xE0001 || (0xE0020 ≤ cp && cp ≤ 0xE007F)
    || nonAsciiSpace cp

/-- NFKC compatibility decompositions for common Unicode characters (RFC 4013 examples,
fullwidth ASCII, superscripts, Roman numerals, ligatures, and singletons). -/
private def compatDecomp (c : Char) : List Char :=
  let cp := c.toNat
  if 0xFF01 ≤ cp && cp ≤ 0xFF5E then [Char.ofNat (cp - 0xFEE0)]
  else match cp with
    | 0x00A8 => [' ', Char.ofNat 0x0308]
    | 0x00AA => ['a']
    | 0x00AF => [' ', Char.ofNat 0x0304]
    | 0x00B2 => ['2']
    | 0x00B3 => ['3']
    | 0x00B4 => [' ', Char.ofNat 0x0301]
    | 0x00B5 => [Char.ofNat 0x03BC]
    | 0x00B8 => [' ', Char.ofNat 0x0327]
    | 0x00B9 => ['1']
    | 0x00BA => ['o']
    | 0x00BC => ['1', Char.ofNat 0x2044, '4']
    | 0x00BD => ['1', Char.ofNat 0x2044, '2']
    | 0x00BE => ['3', Char.ofNat 0x2044, '4']
    | 0x017F => ['s']
    | 0x2126 => [Char.ofNat 0x03A9]
    | 0x212A => ['K']
    | 0x212B => [Char.ofNat 0x00C5]
    | 0x2160 => ['I']
    | 0x2161 => ['I', 'I']
    | 0x2162 => ['I', 'I', 'I']
    | 0x2163 => ['I', 'V']
    | 0x2164 => ['V']
    | 0x2165 => ['V', 'I']
    | 0x2166 => ['V', 'I', 'I']
    | 0x2167 => ['V', 'I', 'I', 'I']
    | 0x2168 => ['I', 'X']
    | 0x2169 => ['X']
    | 0x216A => ['X', 'I']
    | 0x216B => ['X', 'I', 'I']
    | 0x216C => ['L']
    | 0x216D => ['C']
    | 0x216E => ['D']
    | 0x216F => ['M']
    | 0x2170 => ['i']
    | 0x2171 => ['i', 'i']
    | 0x2172 => ['i', 'i', 'i']
    | 0x2173 => ['i', 'v']
    | 0x2174 => ['v']
    | 0x2175 => ['v', 'i']
    | 0x2176 => ['v', 'i', 'i']
    | 0x2177 => ['v', 'i', 'i', 'i']
    | 0x2178 => ['i', 'x']
    | 0x2179 => ['x']
    | 0x217A => ['x', 'i']
    | 0x217B => ['x', 'i', 'i']
    | 0x217C => ['l']
    | 0x217D => ['c']
    | 0x217E => ['d']
    | 0x217F => ['m']
    | 0xFB00 => ['f', 'f']
    | 0xFB01 => ['f', 'i']
    | 0xFB02 => ['f', 'l']
    | 0xFB03 => ['f', 'f', 'i']
    | 0xFB04 => ['f', 'f', 'l']
    | 0xFB05 => ['s', 't']
    | 0xFB06 => ['s', 't']
    | _ => [c]

/-- Canonical composition for Latin-1 base + combining diacritic and Hangul Jamo. -/
private def composePair (base comb : Char) : Option Char :=
  let b := base.toNat
  let c := comb.toNat
  -- Hangul L + V -> LV
  if 0x1100 ≤ b && b ≤ 0x1112 && 0x1161 ≤ c && c ≤ 0x1175 then
    some (Char.ofNat (0xAC00 + ((b - 0x1100) * 21 + (c - 0x1161)) * 28))
  -- Hangul LV + T -> LVT
  else if 0xAC00 ≤ b && b ≤ 0xD7A3 && (b - 0xAC00) % 28 == 0 && 0x11A8 ≤ c && c ≤ 0x11C2 then
    some (Char.ofNat (b + (c - 0x11A7)))
  else match b, c with
    | 0x0041, 0x0300 => some (Char.ofNat 0x00C0) | 0x0041, 0x0301 => some (Char.ofNat 0x00C1)
    | 0x0041, 0x0302 => some (Char.ofNat 0x00C2) | 0x0041, 0x0303 => some (Char.ofNat 0x00C3)
    | 0x0041, 0x0308 => some (Char.ofNat 0x00C4) | 0x0041, 0x030A => some (Char.ofNat 0x00C5)
    | 0x0043, 0x0327 => some (Char.ofNat 0x00C7)
    | 0x0045, 0x0300 => some (Char.ofNat 0x00C8) | 0x0045, 0x0301 => some (Char.ofNat 0x00C9)
    | 0x0045, 0x0302 => some (Char.ofNat 0x00CA) | 0x0045, 0x0308 => some (Char.ofNat 0x00CB)
    | 0x0049, 0x0300 => some (Char.ofNat 0x00CC) | 0x0049, 0x0301 => some (Char.ofNat 0x00CD)
    | 0x0049, 0x0302 => some (Char.ofNat 0x00CE) | 0x0049, 0x0308 => some (Char.ofNat 0x00CF)
    | 0x004E, 0x0303 => some (Char.ofNat 0x00D1)
    | 0x004F, 0x0300 => some (Char.ofNat 0x00D2) | 0x004F, 0x0301 => some (Char.ofNat 0x00D3)
    | 0x004F, 0x0302 => some (Char.ofNat 0x00D4) | 0x004F, 0x0303 => some (Char.ofNat 0x00D5)
    | 0x004F, 0x0308 => some (Char.ofNat 0x00D6)
    | 0x0055, 0x0300 => some (Char.ofNat 0x00D9) | 0x0055, 0x0301 => some (Char.ofNat 0x00DA)
    | 0x0055, 0x0302 => some (Char.ofNat 0x00DB) | 0x0055, 0x0308 => some (Char.ofNat 0x00DC)
    | 0x0059, 0x0301 => some (Char.ofNat 0x00DD)
    | 0x0061, 0x0300 => some (Char.ofNat 0x00E0) | 0x0061, 0x0301 => some (Char.ofNat 0x00E1)
    | 0x0061, 0x0302 => some (Char.ofNat 0x00E2) | 0x0061, 0x0303 => some (Char.ofNat 0x00E3)
    | 0x0061, 0x0308 => some (Char.ofNat 0x00E4) | 0x0061, 0x030A => some (Char.ofNat 0x00E5)
    | 0x0063, 0x0327 => some (Char.ofNat 0x00E7)
    | 0x0065, 0x0300 => some (Char.ofNat 0x00E8) | 0x0065, 0x0301 => some (Char.ofNat 0x00E9)
    | 0x0065, 0x0302 => some (Char.ofNat 0x00EA) | 0x0065, 0x0308 => some (Char.ofNat 0x00EB)
    | 0x0069, 0x0300 => some (Char.ofNat 0x00EC) | 0x0069, 0x0301 => some (Char.ofNat 0x00ED)
    | 0x0069, 0x0302 => some (Char.ofNat 0x00EE) | 0x0069, 0x0308 => some (Char.ofNat 0x00EF)
    | 0x006E, 0x0303 => some (Char.ofNat 0x00F1)
    | 0x006F, 0x0300 => some (Char.ofNat 0x00F2) | 0x006F, 0x0301 => some (Char.ofNat 0x00F3)
    | 0x006F, 0x0302 => some (Char.ofNat 0x00F4) | 0x006F, 0x0303 => some (Char.ofNat 0x00F5)
    | 0x006F, 0x0308 => some (Char.ofNat 0x00F6)
    | 0x0075, 0x0300 => some (Char.ofNat 0x00F9) | 0x0075, 0x0301 => some (Char.ofNat 0x00FA)
    | 0x0075, 0x0302 => some (Char.ofNat 0x00FB) | 0x0075, 0x0308 => some (Char.ofNat 0x00FC)
    | 0x0079, 0x0301 => some (Char.ofNat 0x00FD) | 0x0079, 0x0308 => some (Char.ofNat 0x00FF)
    | _, _ => none

private def composeChars (cs : List Char) : List Char :=
  go cs []
where
  go : List Char → List Char → List Char
    | [], acc => acc.reverse
    | c :: rest, prev :: acc =>
      match composePair prev c with
      | some combined => go rest (combined :: acc)
      | none => go rest (c :: prev :: acc)
    | c :: rest, [] => go rest [c]

/-- Prepare a SCRAM password with SASLprep (RFC 4013): printable ASCII passes through unchanged;
non-ASCII maps Table B.1 / C.1.2 and applies NFKC normalization, falling back to `s` if the
result contains prohibited code points (matching PostgreSQL's `pg_saslprep`). -/
@[no_expose] def saslPrep (s : String) : String :=
  if s.all isAsciiPrintable then s
  else
    let mapped := s.toList.flatMap fun c =>
      let cp := c.toNat
      if mappedToNothing cp then []
      else if nonAsciiSpace cp then [' ']
      else compatDecomp c
    let normalized := composeChars mapped
    if normalized.any (fun c => saslProhibited c.toNat) then s
    else String.ofList normalized

theorem saslPrep_ascii (s : String) (h : s.all isAsciiPrintable = true) :
    saslPrep s = s := by
  simp [saslPrep, h]

/-- What the client says of channel binding (RFC 5802 §6, the GS2 header). -/
inductive Binding where
  /-- `n`: the client does not bind, as without TLS. -/
  | none
  /-- `y`: the client would bind, and thinks the server cannot; a server that offered
  `SCRAM-SHA-256-PLUS` refuses it, so stripping the offer is seen. -/
  | unoffered
  /-- `p=tls-server-end-point`: bound to the hash of the server's certificate. -/
  | endPoint (hash : ByteArray)
  deriving DecidableEq, Hashable

def Binding.header : Binding → String
  | .none => "n,,"
  | .unoffered => "y,,"
  | .endPoint _ => "p=tls-server-end-point,,"

def Binding.mechanism : Binding → String
  | .endPoint _ => mechanismPlus
  | _ => Scram.mechanism

/-- What the client's last message says in `c=`, in base 64: the GS2 header, and then the
binding data, if any. -/
def Binding.data : Binding → ByteArray
  | .endPoint hash => "p=tls-server-end-point,,".toUTF8 ++ hash
  | b => b.header.toUTF8

/-- A name in a SCRAM message, with `=` and `,` escaped. PostgreSQL ignores it and uses the
user of the start-up message, so libpq sends it empty. -/
private def saslName (s : String) : String :=
  String.join (s.toList.map fun c => if c = '=' then "=3D" else if c = ',' then "=2C" else c.toString)

private def firstBare (user nonce : String) : String := "n=" ++ saslName user ++ ",r=" ++ nonce

/-- The client's first message: the GS2 header, then the bare part. -/
@[no_expose] def first (binding : Binding) (user nonce : String) : String := binding.header ++ firstBare user nonce

/-- What the server's first message says. -/
structure ServerFirst where
  nonce : String
  salt : ByteArray
  iterations : Nat

def field (key : Char) (s : String) : Option String :=
  match s.toList with
  | k :: '=' :: rest => if k = key then some (String.ofList rest) else none
  | _ => none

/-- `r=…,s=…,i=…`, possibly followed by extensions, which are ignored; a mandatory extension
(`m=`) first is refused, as RFC 5802 says. -/
def parseServerFirst (s : String) : Option ServerFirst := do
  match s.splitOn "," with
  | r :: salt :: i :: rest =>
    if rest.any (·.isEmpty) then none
    else
      let nonce ← field 'r' r
      let salt ← field 's' salt >>= Base64.decode .std
      let iterations ← field 'i' i >>= String.toNat?
      pure { nonce, salt, iterations }
  | _ => none

inductive Refusal where
  /-- The server's nonce does not extend the client's, or is the client's alone. -/
  | nonce
  /-- No iterations, or more than the configuration allows. -/
  | iterations
  /-- The server's first message is not one. -/
  | malformed
  deriving DecidableEq, Repr

/-- What the client answers to the server's first message `serverFirst`: its last message, and
the signature the server's last must carry. At most `iterations_max` iterations are computed, so
that a server cannot make the client work without bound. -/
@[no_expose] def respond (binding : Binding) (user password clientNonce serverFirst : String)
    (iterations_max : Nat) : Except Refusal (String × ByteArray) :=
  match parseServerFirst serverFirst with
  | none => .error .malformed
  | some sf =>
    if !(clientNonce.isPrefixOf sf.nonce) || sf.nonce.length ≤ clientNonce.length then
      .error .nonce
    else if sf.iterations = 0 || iterations_max < sf.iterations then .error .iterations
    else
      let prepared := saslPrep password
      let salted := Pbkdf2.derive prepared.toUTF8 sf.salt sf.iterations 32
      let clientKey := hmac salted "Client Key".toUTF8
      let storedKey := Sha256.hash clientKey
      let withoutProof := "c=" ++ Base64.encode .std binding.data ++ ",r=" ++ sf.nonce
      let auth := firstBare user clientNonce ++ "," ++ serverFirst ++ "," ++ withoutProof
      let proof := Pbkdf2.xor clientKey (hmac storedKey auth.toUTF8)
      let serverKey := hmac salted "Server Key".toUTF8
      .ok (withoutProof ++ ",p=" ++ Base64.encode .std proof, hmac serverKey auth.toUTF8)

/-- Whether the server's last message `v=…[,extensions]` carries the signature expected. An error
`e=…` or anything else does not. -/
def verify (expected : ByteArray) (serverFinal : String) : Bool :=
  match serverFinal.splitOn "," with
  | first :: rest =>
    if rest.any (·.isEmpty) then false
    else match (field 'v' first).bind (Base64.decode .std) with
      | some signature => Bytes.same expected signature
      | none => false
  | [] => false

theorem respond_nonce {binding : Binding} {user password clientNonce serverFirst : String}
    {iterations_max : Nat} {sf : ServerFirst} (h : parseServerFirst serverFirst = some sf)
    (hn : clientNonce.isPrefixOf sf.nonce = false) :
    respond binding user password clientNonce serverFirst iterations_max = .error .nonce := by
  simp [respond, h, hn]

theorem respond_iterations {binding : Binding} {user password clientNonce serverFirst : String}
    {iterations_max : Nat} {sf : ServerFirst} (h : parseServerFirst serverFirst = some sf)
    (hn : clientNonce.isPrefixOf sf.nonce = true) (hl : clientNonce.length < sf.nonce.length)
    (hi : iterations_max < sf.iterations) :
    respond binding user password clientNonce serverFirst iterations_max = .error .iterations := by
  simp [respond, h, hn, show ¬ sf.nonce.length ≤ clientNonce.length by omega, hi]

/-- The client's last message binds what `binding` says: it starts with `c=` and the GS2
header and binding data in base 64 (`Binding.data`), which for `tls-server-end-point` are the
header and the certificate's hash given (`Binding.data_endPoint`). The server compares that
with its own, so a client that went through a relay holding another certificate is refused;
and the proof is computed over it, so it cannot be changed on the way. -/
theorem respond_binds {binding : Binding} {user password clientNonce serverFirst : String}
    {iterations_max : Nat} {final : String} {signature : ByteArray}
    (h : respond binding user password clientNonce serverFirst iterations_max = .ok (final, signature)) :
    ∃ nonce proof, final = "c=" ++ Base64.encode .std binding.data ++ ",r=" ++ nonce ++ ",p=" ++ proof := by
  unfold respond at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        exact ⟨_, _, h.1.symm⟩

theorem Binding.data_endPoint (hash : ByteArray) :
    (Binding.endPoint hash).data = "p=tls-server-end-point,,".toUTF8 ++ hash := rfl

end Scram

end Lanes.Postgres
