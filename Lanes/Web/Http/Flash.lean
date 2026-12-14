/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.SealedCookie

/-!
Encrypted-cookie flash messages for Post-Redirect-Get flows: one short-lived notice carried across
a redirect without server-side session storage, a `SealedCookie` of its text. That a notice set
reads back identically before expiry, and is refused afterwards, is `SealedCookie.read_make` and
`SealedCookie.read_make_expired` of `Flash.Config.sealed`.

Use it for a notice after a redirect ("Saved"): `Flash.set` on the answer that redirects,
`Flash.read` on the page it leads to, with the sub-router's `AuthScheme.flash` naming the cookie so
it is cleared once shown. Instead of: a notice in the query string, or a table of notices.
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

/-- The flash cookie, a `SealedCookie` of the notice's text. -/
def Config.sealed (cfg : Config) : SealedCookie String :=
  { box, name := cfg.cookie, secure := cfg.secure, lifetime := .maxAge cfg.ttl_s }

def cookieName (cfg : Config) : String := cfg.sealed.cookieName

/-- `response` with an encrypted, authenticated flash notice; `none` when the notice's token would
pass `Auth.box_max` bytes, which a browser would not keep (JSON escaping can make a message's
token up to six times its length), so the caller chooses what to answer without it. -/
def set (keys : Auth.Keys) (cfg : Config) (at_s : Nat) (message : String) (response : Response)
    (scope : String := "") : Option Response :=
  (cfg.sealed.make keys at_s cfg.ttl_s message scope).map response.setCookie

/-- Clear any flash cookie on `response`. -/
def clear (cfg : Config) (response : Response) : Response :=
  response.setCookie cfg.sealed.clear

/-- Read and verify the flash notice carried by `request` at `now_s`. -/
def read (keys : Auth.Keys) (cfg : Config) (now_s : Nat) (request : Request)
    (scope : String := "") : Option String :=
  cfg.sealed.read keys now_s request scope

end Lanes.Http.Flash
