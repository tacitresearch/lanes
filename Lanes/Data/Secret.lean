/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Crypto.Native

/-!
A value never to be printed or logged: a password, a key, a token. `Repr` and `ToString` show
only that it is one, so a configuration or a message that holds one may derive `Repr` and be
logged. `reveal` is the one way to the text. Equality compares bytes in constant time (`Bytes.same`).

`Hmac.Key` is a signing key of the server's: at least `Hmac.Key.bytes_min` bytes, by its type, so
that no key a deployment configures is short enough to be guessed. `Key.of?` checks bytes read at
run time, `Key.of` takes the proof (`by decide` for a literal), and `Key.fresh`
(`Lanes/Lib/Crypto/Random.lean`) draws one; `Secret.Bytes.fresh` draws secret bytes that are
no key, such as a pepper.

Use it for every password, key or token an application holds: read one with `Environment.secret` or
`Environment.key`, and reveal it only where it is used. Instead of: a `String` that a `Repr`, a log
line or an error message could print.
-/

@[expose] public section

namespace Lanes

structure Secret where
  /-- Read only to use it: to sign with it, or to send it where it belongs. -/
  reveal : String
  deriving Hashable, Inhabited

instance : DecidableEq Secret := fun a b =>
  if h : Bytes.same a.reveal.toUTF8 b.reveal.toUTF8 then
    isTrue (by
      cases a; cases b
      exact congrArg _ (String.toByteArray_inj.mp ((Bytes.same_iff _ _).mp h)))
  else
    isFalse (by
      intro heq
      exact h ((Bytes.same_iff _ _).mpr (heq ▸ rfl)))

instance : Repr Secret := ⟨fun _ _ => "<secret>"⟩

instance : ToString Secret := ⟨fun _ => "<secret>"⟩

theorem Secret.toString_eq (s : Secret) : toString s = "<secret>" := rfl

namespace Hmac

/-- The fewest bytes of a key: the size of an HMAC-SHA-256 tag, below which a key is weaker than
the tag it makes (RFC 2104, section 3). -/
def Key.bytes_min : Nat := 32

/-- A key of the server's, of at least `Key.bytes_min` bytes, which has no `Repr` so that it is
not printed. Its length says nothing of how it was drawn: a key is as hard to guess as its source
is random. -/
structure Key where
  bytes : ByteArray
  long : Key.bytes_min ≤ bytes.size

/-- The key of `bytes`, if they are enough. -/
def Key.of? (bytes : ByteArray) : Option Key :=
  if long : Key.bytes_min ≤ bytes.size then some ⟨bytes, long⟩ else none

/-- The key of `bytes`, which are enough: `by decide` proves it of a literal. -/
def Key.of (bytes : ByteArray) (long : Key.bytes_min ≤ bytes.size := by decide) : Key := ⟨bytes, long⟩

theorem Key.of?_eq_some_iff {bytes : ByteArray} {key : Key} :
    Key.of? bytes = some key ↔ key.bytes = bytes := by
  unfold Key.of?
  split
  · constructor
    · intro h; cases h; rfl
    · intro h; cases key; cases h; rfl
  · constructor
    · intro h; cases h
    · intro h; cases key; cases h; contradiction

/-- Bytes too few are no key. -/
theorem Key.of?_eq_none_iff {bytes : ByteArray} : Key.of? bytes = none ↔ bytes.size < Key.bytes_min := by
  unfold Key.of?
  split <;> simp <;> omega

def Key.mac (key : Key) (msg : ByteArray) : ByteArray := hmac key.bytes msg

theorem size_mac (key : Key) (msg : ByteArray) : (key.mac msg).size = 32 := size_hmac _ _

end Hmac

/-- Secret bytes that are no signing key, of the length one must have: a password pepper. -/
abbrev Secret.Bytes := { bytes : ByteArray // Hmac.Key.bytes_min ≤ bytes.size }

/-- The signing key of secret bytes. -/
def Hmac.Key.ofBytes (bytes : Secret.Bytes) : Hmac.Key := .of bytes.val bytes.property

/-- The key of secret bytes signs with those bytes. -/
@[simp] theorem Hmac.Key.bytes_ofBytes (bytes : Secret.Bytes) : (Hmac.Key.ofBytes bytes).bytes = bytes.val :=
  rfl

end Lanes
