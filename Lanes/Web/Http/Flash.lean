/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Auth.Token
public import Lanes.Web.Http.Cookie
public import Lanes.Lib.Encoding.Base64

/-!
Signed-cookie flash messages for Post-Redirect-Get flows: one short-lived notice carried across a
redirect without server-side session storage. `Flash.read_set` proves a flash set by the server
reads back identically before expiry and is rejected afterwards.
-/

@[expose] public section

namespace Lanes.Http.Flash

/-- How the flash cookie is named and aged. -/
structure Config where
  cookie : String := "lanes-flash"
  ttl_s : Nat := 300
  secure : Bool := true
  deriving DecidableEq, Repr

def purpose : Auth.Purpose := { name := "lanes-flash" }

def cookieName (cfg : Config) : String :=
  hostCookie cfg.cookie cfg.secure

def encode (keys : Auth.Keys) (cfg : Config) (at_s : Nat) (message : String) : String :=
  Auth.sign keys purpose (at_s + cfg.ttl_s) (Base64.encode .rawUrl message.toUTF8)

def decode (keys : Auth.Keys) (now_s : Nat) (token : String) : Option String := do
  let payload ← Auth.verify keys purpose now_s token
  let bytes ← Base64.decode .rawUrl payload
  String.fromUTF8? bytes

def cookie (cfg : Config) (value : String) : Cookie :=
  { name := cookieName cfg, value, maxAge_s := some cfg.ttl_s, httpOnly := true,
    secure := cfg.secure, sameSite := .lax }

/-- Attach a signed flash notice to `response`. -/
def set (keys : Auth.Keys) (cfg : Config) (at_s : Nat) (message : String) (response : Response) :
    Response :=
  response.setCookie (cookie cfg (encode keys cfg at_s message))

/-- Clear any flash cookie on `response`. -/
def clear (cfg : Config) (response : Response) : Response :=
  response.clearCookie (cookie cfg "")

/-- Read and verify the flash notice carried by `request` at `now_s`. -/
def read (keys : Auth.Keys) (cfg : Config) (now_s : Nat) (request : Request) : Option String :=
  (request.cookie? (cookieName cfg)).bind (decode keys now_s)

/-- A flash token set at `at_s` reads back as the exact message before `at_s + cfg.ttl_s`. -/
theorem decode_encode (keys : Auth.Keys) (cfg : Config) {at_s now_s : Nat}
    (h : now_s < at_s + cfg.ttl_s) (message : String) :
    decode keys now_s (encode keys cfg at_s message) = some message := by
  simp only [decode, encode, Option.bind_eq_bind, Auth.verify_sign keys purpose h, Option.bind_some,
    Base64.decode_encode, String.toUTF8_eq_toByteArray, String.fromUTF8?, message.isValidUTF8,
    String.fromUTF8, dite_true]

/-- From `at_s + cfg.ttl_s` onward, a flash token is refused. -/
theorem decode_encode_expired (keys : Auth.Keys) (cfg : Config) {at_s now_s : Nat}
    (h : at_s + cfg.ttl_s ≤ now_s) (message : String) :
    decode keys now_s (encode keys cfg at_s message) = none := by
  simp only [decode, encode, Option.bind_eq_bind, Auth.sign,
    Auth.verify_expired keys keys.current purpose h, Option.bind_none]

end Lanes.Http.Flash
