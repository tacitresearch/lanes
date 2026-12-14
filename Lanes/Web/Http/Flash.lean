/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Auth.Token
public import Lanes.Web.Http.Cookie

/-!
Encrypted-cookie flash messages for Post-Redirect-Get flows: one short-lived notice carried across
a redirect without server-side session storage, sealed with `Auth.Box`. `Flash.decode_encode`
(`Lanes/Web/Http/FlashSound.lean`) proves a flash set by the server reads back identically before
expiry, and `Flash.decode_encode_expired` that it is refused afterwards.
-/

@[expose] public section

namespace Lanes.Http.Flash

/-- How the flash cookie is named and aged. -/
structure Config where
  cookie : String := "lanes-flash"
  ttl_s : Nat := 300
  secure : Bool := true
  deriving DecidableEq, Repr

/-- A flash notice's tokens: its text, sealed for its own purpose. -/
def box : Auth.Box String := ⟨{ name := "lanes-flash" }⟩

def cookieName (cfg : Config) : String :=
  hostCookie cfg.cookie cfg.secure

/-- The token of a notice set at `at_s`; `none` when it would pass `Auth.box_max` bytes. -/
def encode (keys : Auth.Keys) (cfg : Config) (at_s : Nat) (message : String)
    (scope : String := "") : Option String :=
  box.box keys (at_s + cfg.ttl_s) message scope

def decode (keys : Auth.Keys) (now_s : Nat) (token : String) (scope : String := "") :
    Option String :=
  box.unbox? keys now_s token scope

def cookie (cfg : Config) (value : String) : Cookie :=
  { name := cookieName cfg, value, maxAge_s := some cfg.ttl_s, httpOnly := true,
    secure := cfg.secure, sameSite := .lax }

/-- Attach an encrypted, authenticated flash notice to `response`. A notice whose token would
pass `Auth.box_max` bytes, which a browser would not keep, is not set: the flash cookie is
cleared instead, so no notice from before is shown in its place. -/
def set (keys : Auth.Keys) (cfg : Config) (at_s : Nat) (message : String) (response : Response)
    (scope : String := "") : Response :=
  match encode keys cfg at_s message scope with
  | some token => response.setCookie (cookie cfg token)
  | none => response.clearCookie (cookie cfg "")

/-- Clear any flash cookie on `response`. -/
def clear (cfg : Config) (response : Response) : Response :=
  response.clearCookie (cookie cfg "")

/-- Read and verify the flash notice carried by `request` at `now_s`. -/
def read (keys : Auth.Keys) (cfg : Config) (now_s : Nat) (request : Request)
    (scope : String := "") : Option String :=
  (request.cookie? (cookieName cfg)).bind (decode keys now_s · scope)

end Lanes.Http.Flash
