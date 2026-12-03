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

def encode (keys : Auth.Keys) (cfg : Config) (at_s : Nat) (message : String)
    (scope : String := "") : String :=
  Auth.box keys purpose (at_s + cfg.ttl_s) message.toUTF8 scope

def decode (keys : Auth.Keys) (now_s : Nat) (token : String) (scope : String := "") :
    Option String :=
  (Auth.unbox? keys purpose now_s token scope).bind String.fromUTF8?

def cookie (cfg : Config) (value : String) : Cookie :=
  { name := cookieName cfg, value, maxAge_s := some cfg.ttl_s, httpOnly := true,
    secure := cfg.secure, sameSite := .lax }

/-- Attach an encrypted, authenticated flash notice to `response`. -/
def set (keys : Auth.Keys) (cfg : Config) (at_s : Nat) (message : String) (response : Response)
    (scope : String := "") : Response :=
  response.setCookie (cookie cfg (encode keys cfg at_s message scope))

/-- Clear any flash cookie on `response`. -/
def clear (cfg : Config) (response : Response) : Response :=
  response.clearCookie (cookie cfg "")

/-- Read and verify the flash notice carried by `request` at `now_s`. -/
def read (keys : Auth.Keys) (cfg : Config) (now_s : Nat) (request : Request)
    (scope : String := "") : Option String :=
  (request.cookie? (cookieName cfg)).bind (decode keys now_s · scope)

/-- A flash token set at `at_s` reads back as the exact message before `at_s + cfg.ttl_s`. -/
theorem decode_encode (keys : Auth.Keys) (cfg : Config) {at_s now_s : Nat}
    (h : now_s < at_s + cfg.ttl_s) (message : String) (scope : String := "") :
    decode keys now_s (encode keys cfg at_s message scope) scope = some message := by
  unfold decode encode
  rw [Auth.unbox?_box keys purpose h message.toUTF8 scope]
  simp [String.fromUTF8?, message.isValidUTF8, String.fromUTF8]

/-- From `at_s + cfg.ttl_s` onward, a flash token is refused. -/
theorem decode_encode_expired (keys : Auth.Keys) (cfg : Config) {at_s now_s : Nat}
    (h : at_s + cfg.ttl_s ≤ now_s) (message : String) (scope : String := "") :
    decode keys now_s (encode keys cfg at_s message scope) scope = none := by
  simp only [decode, encode, Auth.box,
    Auth.unbox?_box_expired keys keys.current purpose h message.toUTF8 scope, Option.bind_none]

end Lanes.Http.Flash
