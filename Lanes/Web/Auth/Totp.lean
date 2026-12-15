/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Crypto.Native
public import Lanes.Lib.Crypto.Sha1
public import Lanes.Lib.Crypto.Sha512
public import Lanes.Lib.Encoding.Base32

/-!
# TOTP (RFC 6238)

Time-based One-Time Passwords (RFC 6238 / HOTP RFC 4226) for second-factor authentication,
supporting HMAC-SHA-1, HMAC-SHA-256 (via OpenSSL `Lanes.hmac`), and HMAC-SHA-512, with Base32
secret encoding (`Lanes.Base32`), a bounded clock-skew window, and a monotonic `lastUsedStep`
replay guard so no time step is accepted twice.

Soundness theorems (`verify_in_window`, `verify_step_strictly_advances`, `verify_codeAt`) live in
`Lanes/Web/Auth/TotpSound.lean`.
-/

@[expose] public section

namespace Lanes.Auth.Totp

/-- Hash algorithm for RFC 6238 TOTP. Most authenticator apps default to `.sha1`. -/
inductive Algorithm where
  | sha1
  | sha256
  | sha512
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- RFC 2104 HMAC over an arbitrary hash function and block size. -/
private def hmacWith (blockSize : Nat) (hash : ByteArray → ByteArray)
    (key msg : ByteArray) : ByteArray :=
  let k := if key.size > blockSize then hash key else key
  let ipad : ByteArray := ⟨Array.ofFn fun (i : Fin blockSize) => (k[i.val]?.getD 0) ^^^ 0x36⟩
  let opad : ByteArray := ⟨Array.ofFn fun (i : Fin blockSize) => (k[i.val]?.getD 0) ^^^ 0x5c⟩
  hash (opad ++ hash (ipad ++ msg))

/-- Compute HMAC for the configured TOTP algorithm. -/
@[no_expose] def hmacBytes (alg : Algorithm) (key msg : ByteArray) : ByteArray :=
  match alg with
  | .sha1 => hmacWith 64 Sha1.hash key msg
  | .sha256 => Lanes.hmac key msg
  | .sha512 => hmacWith 128 Sha512.hash key msg

/-- Encode a 64-bit time-step counter in big-endian order (RFC 4226 §5.3). -/
def counterBytes (step : Nat) : ByteArray :=
  let v := UInt64.ofNat step
  ⟨#[ (v >>> 56).toUInt8, (v >>> 48).toUInt8, (v >>> 40).toUInt8, (v >>> 32).toUInt8,
      (v >>> 24).toUInt8, (v >>> 16).toUInt8, (v >>> 8).toUInt8, v.toUInt8 ]⟩

/-- RFC 4226 §5.3 dynamic truncation of an HMAC digest (20, 32, or 64 bytes) to a 31-bit integer. -/
def dynamicTruncate (mac : ByteArray) : UInt32 :=
  if h : 20 ≤ mac.size then
    let offset := (mac[mac.size - 1] &&& 0x0f).toNat
    if ho : offset + 4 ≤ mac.size then
      ((mac[offset] &&& 0x7f).toUInt32 <<< 24)
        ||| (mac[offset + 1].toUInt32 <<< 16)
        ||| (mac[offset + 2].toUInt32 <<< 8)
        ||| mac[offset + 3].toUInt32
    else 0
  else 0

/-- Format `n % 10^digits` as a zero-padded decimal string of length `digits`. -/
def formatCode (digits : Nat) (n : Nat) : String :=
  let s := toString (n % (10 ^ digits))
  if s.length < digits then
    String.ofList (List.replicate (digits - s.length) '0') ++ s
  else s

/-- Bounded TOTP configuration (RFC 6238). -/
structure Config where
  /-- HMAC hash algorithm (default `.sha1`, the RFC 6238 / authenticator-app default). -/
  algorithm : Algorithm := .sha1
  /-- Decimal digits per code, between 6 and 8 inclusive (default 6). -/
  digits : Nat := 6
  /-- Time step length in seconds (default 30). -/
  period_s : Nat := 30
  /-- Clock-skew tolerance in steps on each side of the current step (default 1, max 10). -/
  window : Nat := 1
  digits_min : 6 ≤ digits := by decide
  digits_max : digits ≤ 8 := by decide
  period_pos : 0 < period_s := by decide
  window_max : window ≤ 10 := by decide
  deriving DecidableEq, Repr

/-- The time-step counter `T = floor(unix_s / period_s)` (with `T0 = 0`). -/
def Config.stepOf (cfg : Config) (unix_s : Nat) : Nat :=
  unix_s / cfg.period_s

/-- Compute the TOTP code for an explicit time step `step`. -/
def codeForStep (cfg : Config) (secret : ByteArray) (step : Nat) : String :=
  let mac := hmacBytes cfg.algorithm secret (counterBytes step)
  formatCode cfg.digits (dynamicTruncate mac).toNat

/-- Compute the TOTP code at Unix timestamp `unix_s` (seconds). -/
def codeAt (cfg : Config) (secret : ByteArray) (unix_s : Nat) : String :=
  codeForStep cfg secret (cfg.stepOf unix_s)

/-- Whether `step` is strictly newer than `lastUsedStep` (when present). -/
def stepAllowed (lastUsedStep : Option Nat) (step : Nat) : Bool :=
  match lastUsedStep with
  | none => true
  | some prev => decide (prev < step)

/-- Verify a supplied TOTP `code` at `now_s` within `[nowStep - cfg.window, nowStep + cfg.window]`,
rejecting any step `≤ prev` when `lastUsedStep = some prev`.
Returns `some matchedStep` on success so the caller can persist `matchedStep` as the new
`lastUsedStep` in the same database transaction, or `none` on failure. -/
def verify (cfg : Config) (secret : ByteArray) (now_s : Nat) (code : String)
    (lastUsedStep : Option Nat := none) : Option Nat :=
  let nowStep := cfg.stepOf now_s
  let lo := nowStep - cfg.window
  let hi := nowStep + cfg.window
  let steps := (List.range (hi - lo + 1)).map (· + lo)
  steps.foldl (fun acc s =>
    let ok := stepAllowed lastUsedStep s &&
      Bytes.same (codeForStep cfg secret s).toUTF8 code.toUTF8
    acc.elim (if ok then some s else none) some) none

/-- Encode a raw TOTP shared secret in unpadded Base32 (RFC 4648) for provisioning / QR codes. -/
def encodeSecret (secret : ByteArray) : String :=
  Base32.encode .rawStd secret

/-- Decode a Base32-encoded TOTP shared secret (accepting unpadded or standard padded RFC 4648). -/
def decodeSecret (s : String) : Option ByteArray :=
  Base32.decode .rawStd s <|> Base32.decode .std s

end Lanes.Auth.Totp
