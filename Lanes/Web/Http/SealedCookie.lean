/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Auth.Token
public import Lanes.Web.Http.Cookie

/-!
A cookie that carries a value sealed with an `Auth.Box`: a session, a preference, a flash notice.
`SealedCookie.make` is the one way to build such a cookie, `__Host-` over HTTPS, `HttpOnly`,
`SameSite=Lax`, kept until the browser closes or for a `Max-Age` (`CookieLifetime`), and `none` when the sealed value
passes `Auth.box_max` bytes, which no browser keeps: the caller answers without it.
`SealedCookie.read` opens what a request's cookie carries, and `SealedCookie.clear` is the cookie
that clears it. `SealedCookie.read_make` (`Lanes/Web/Http/SealedCookieSound.lean`) proves a cookie
made reads back as its value until it expires, and `SealedCookie.read_make_expired` that it is
refused from then on.

Use it for any cookie whose value the client must not read or forge. Instead of: a `Cookie` built by
hand around `Auth.Box`, or a value in a cookie in plain text.
-/

@[expose] public section

namespace Lanes.Http

/-- How long a browser keeps a cookie. -/
inductive CookieLifetime where
  /-- Until the browser closes (no `Max-Age`): a sign-in on a shared computer ends with it. -/
  | browserSession
  /-- `s` seconds (`Max-Age`), across restarts of the browser: a preference. -/
  | maxAge (s : Nat)
  deriving DecidableEq, Repr

/-- The `Max-Age` of a lifetime: none for the browser's session. -/
def CookieLifetime.maxAge_s : CookieLifetime → Option Nat
  | .browserSession => none
  | .maxAge s => some s

/-- A cookie carrying a value of `α` sealed by `box`, named `name` (`__Host-` before it when
`secure`, `hostCookie`), which a browser keeps for `lifetime`. How long its value opens is given
where one is made (`make`). -/
structure SealedCookie (α : Type) where
  box : Auth.Box α
  name : String
  /-- Whether pages are served over HTTPS (`Origin.isSecure`): the cookie is then `Secure` and
  `__Host-`. -/
  secure : Bool
  lifetime : CookieLifetime

namespace SealedCookie

variable {α : Type}

/-- The name the cookie is set and read under. -/
def cookieName (c : SealedCookie α) : String := hostCookie c.name c.secure

/-- The cookie holding `value`: `HttpOnly`, `SameSite=Lax`, `Secure` when `c.secure`, held for
`c.lifetime`. -/
def withValue (c : SealedCookie α) (value : String) : Cookie :=
  { name := c.cookieName, value, maxAge_s := c.lifetime.maxAge_s, httpOnly := true,
    secure := c.secure, sameSite := .lax }

variable [ToJson α] [FromJson α]

/-- The cookie carrying `a`, sealed at `at_s` under `keys` and bound to `scope` until
`at_s + ttl_s`; `none` when its token would pass `Auth.box_max` bytes, which a browser would not
keep, so the caller chooses what to answer without it. Use it instead of a `Cookie` built by hand
around `Box.box`, with its name, flags and `Max-Age` chosen in each application. -/
def make (c : SealedCookie α) (keys : Auth.Keys) (at_s ttl_s : Nat) (a : α) (scope : String := "") :
    Option Cookie :=
  (c.box.box keys (at_s + ttl_s) a scope).map c.withValue

/-- The value `request`'s cookie carries, if it opens under `keys` for `scope` at `now_s`. Use it
instead of `Request.cookie?` and `Box.unbox?` written out. -/
def read (c : SealedCookie α) (keys : Auth.Keys) (now_s : Nat) (request : Request)
    (scope : String := "") : Option α :=
  (request.cookie? c.cookieName).bind (c.box.unbox? keys now_s · scope)

/-- The cookie that clears it: empty, and expired at once. -/
def clear (c : SealedCookie α) : Cookie := (c.withValue "").expired

end SealedCookie

end Lanes.Http
