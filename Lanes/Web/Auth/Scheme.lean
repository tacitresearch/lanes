/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Router.Policy
public import Lanes.Web.Http.SealedCookie

/-!
# Cookie and Bearer `AuthScheme` builders

Reusable builders for the two standard `Http.AuthScheme` shapes:

- `Auth.cookieScheme`: reads a sealed session cookie (`Http.SealedCookie`), binds CSRF tokens to
  the session key, and checks `sameOrigin` against `origin` on mutating requests.
- `Auth.bearerScheme`: unboxes an `Authorization: Bearer <token>` header through an `Auth.Box`,
  tagging the credential source as `.header`.

Both accept either a pure or DB-backed `Http.AuthResolver` and ship with `@[simp]` projection
lemmas plus `cookieScheme_viaCookie` / `bearerScheme_viaHeader` so router authorization and
confidentiality proofs unfold directly.
-/

@[expose] public section

namespace Lanes.Auth

open Lanes.Db Lanes.Http

/-- Build a cookie-backed `Http.AuthScheme` from a `Http.SealedCookie Claim`.
Opens the cookie under `keys` at `now_s`, binds CSRF checks to `sessionKey claim` and `origin`,
and resolves `Cred` to `U` through `resolve` (pure or DB-backed). -/
def cookieScheme {S E U Claim Cred : Type} [DbState S] [FromJson Claim]
    (cookie : SealedCookie Claim) (keys : Auth.Keys) (origin : String)
    (sessionKey : Claim → String)
    (toCred : Nat → Claim → Cred)
    (resolve : AuthResolver S E Cred U)
    (flash : Option Flash.Config := none)
    (anonCsrf : Option AnonCsrf.Config := none)
    (csrf : CsrfNames := {})
    (onUnauthenticated : Request → Response := fun req => Http.formatError req 401 "unauthorized")
    (onForbidden : Request → Response := fun req => Http.formatError req 403 "forbidden") :
    AuthScheme S U E Cred where
  verify now_s req :=
    (cookie.read keys now_s req).map fun c =>
      { cred := toCred now_s c, source := .cookie (sessionKey c) }
  resolve := resolve
  keys := some keys
  origin := some origin
  flash := flash
  anonCsrf := anonCsrf
  csrf := csrf
  onUnauthenticated := onUnauthenticated
  onForbidden := onForbidden

/-- Build a bearer-token `Http.AuthScheme` unboxing an `Authorization: Bearer <token>` header
through `box` under `keys`, tagging the credential source as `.header`, and resolving `Cred` to
`U` through `resolve`. -/
def bearerScheme {S E U Claim Cred : Type} [DbState S] [FromJson Claim]
    (box : Auth.Box Claim) (keys : Auth.Keys)
    (toCred : Nat → Claim → Cred)
    (resolve : AuthResolver S E Cred U)
    (origin : Option String := none)
    (onUnauthenticated : Request → Response := fun req => Http.formatError req 401 "unauthorized")
    (onForbidden : Request → Response := fun req => Http.formatError req 403 "forbidden") :
    AuthScheme S U E Cred where
  verify now_s req :=
    (req.bearer? >>= box.unbox? keys now_s).map fun c =>
      { cred := toCred now_s c, source := .header }
  resolve := resolve
  keys := some keys
  origin := origin
  onUnauthenticated := onUnauthenticated
  onForbidden := onForbidden

section Simps

variable {S E U Claim Cred : Type} [DbState S] [FromJson Claim]

@[simp] theorem cookieScheme_verify (cookie : SealedCookie Claim) (keys : Auth.Keys)
    (origin : String) (sessionKey : Claim → String) (toCred : Nat → Claim → Cred)
    (resolve : AuthResolver S E Cred U) (flash : Option Flash.Config)
    (anonCsrf : Option AnonCsrf.Config) (csrf : CsrfNames)
    (onUnauthenticated onForbidden : Request → Response) (now_s : Nat) (req : Request) :
    (cookieScheme cookie keys origin sessionKey toCred resolve flash anonCsrf csrf
      onUnauthenticated onForbidden).verify now_s req =
      (cookie.read keys now_s req).map fun c =>
        { cred := toCred now_s c, source := .cookie (sessionKey c) } := rfl

@[simp] theorem cookieScheme_resolve (cookie : SealedCookie Claim) (keys : Auth.Keys)
    (origin : String) (sessionKey : Claim → String) (toCred : Nat → Claim → Cred)
    (resolve : AuthResolver S E Cred U) (flash : Option Flash.Config)
    (anonCsrf : Option AnonCsrf.Config) (csrf : CsrfNames)
    (onUnauthenticated onForbidden : Request → Response) :
    (cookieScheme cookie keys origin sessionKey toCred resolve flash anonCsrf csrf
      onUnauthenticated onForbidden).resolve = resolve := rfl

@[simp] theorem cookieScheme_keys (cookie : SealedCookie Claim) (keys : Auth.Keys)
    (origin : String) (sessionKey : Claim → String) (toCred : Nat → Claim → Cred)
    (resolve : AuthResolver S E Cred U) (flash : Option Flash.Config)
    (anonCsrf : Option AnonCsrf.Config) (csrf : CsrfNames)
    (onUnauthenticated onForbidden : Request → Response) :
    (cookieScheme cookie keys origin sessionKey toCred resolve flash anonCsrf csrf
      onUnauthenticated onForbidden).keys = some keys := rfl

@[simp] theorem cookieScheme_origin (cookie : SealedCookie Claim) (keys : Auth.Keys)
    (origin : String) (sessionKey : Claim → String) (toCred : Nat → Claim → Cred)
    (resolve : AuthResolver S E Cred U) (flash : Option Flash.Config)
    (anonCsrf : Option AnonCsrf.Config) (csrf : CsrfNames)
    (onUnauthenticated onForbidden : Request → Response) :
    (cookieScheme cookie keys origin sessionKey toCred resolve flash anonCsrf csrf
      onUnauthenticated onForbidden).origin = some origin := rfl

@[simp] theorem cookieScheme_flash (cookie : SealedCookie Claim) (keys : Auth.Keys)
    (origin : String) (sessionKey : Claim → String) (toCred : Nat → Claim → Cred)
    (resolve : AuthResolver S E Cred U) (flash : Option Flash.Config)
    (anonCsrf : Option AnonCsrf.Config) (csrf : CsrfNames)
    (onUnauthenticated onForbidden : Request → Response) :
    (cookieScheme cookie keys origin sessionKey toCred resolve flash anonCsrf csrf
      onUnauthenticated onForbidden).flash = flash := rfl

@[simp] theorem cookieScheme_anonCsrf (cookie : SealedCookie Claim) (keys : Auth.Keys)
    (origin : String) (sessionKey : Claim → String) (toCred : Nat → Claim → Cred)
    (resolve : AuthResolver S E Cred U) (flash : Option Flash.Config)
    (anonCsrf : Option AnonCsrf.Config) (csrf : CsrfNames)
    (onUnauthenticated onForbidden : Request → Response) :
    (cookieScheme cookie keys origin sessionKey toCred resolve flash anonCsrf csrf
      onUnauthenticated onForbidden).anonCsrf = anonCsrf := rfl

@[simp] theorem cookieScheme_csrf (cookie : SealedCookie Claim) (keys : Auth.Keys)
    (origin : String) (sessionKey : Claim → String) (toCred : Nat → Claim → Cred)
    (resolve : AuthResolver S E Cred U) (flash : Option Flash.Config)
    (anonCsrf : Option AnonCsrf.Config) (csrf : CsrfNames)
    (onUnauthenticated onForbidden : Request → Response) :
    (cookieScheme cookie keys origin sessionKey toCred resolve flash anonCsrf csrf
      onUnauthenticated onForbidden).csrf = csrf := rfl

@[simp] theorem cookieScheme_customCheckCsrf (cookie : SealedCookie Claim) (keys : Auth.Keys)
    (origin : String) (sessionKey : Claim → String) (toCred : Nat → Claim → Cred)
    (resolve : AuthResolver S E Cred U) (flash : Option Flash.Config)
    (anonCsrf : Option AnonCsrf.Config) (csrf : CsrfNames)
    (onUnauthenticated onForbidden : Request → Response) :
    (cookieScheme cookie keys origin sessionKey toCred resolve flash anonCsrf csrf
      onUnauthenticated onForbidden).customCheckCsrf = none := rfl

/-- Every credential verified by `cookieScheme` carries a `.cookie` source. -/
theorem cookieScheme_viaCookie {cookie : SealedCookie Claim} {keys : Auth.Keys}
    {origin : String} {sessionKey : Claim → String} {toCred : Nat → Claim → Cred}
    {resolve : AuthResolver S E Cred U} {flash : Option Flash.Config}
    {anonCsrf : Option AnonCsrf.Config} {csrf : CsrfNames}
    {onUnauthenticated onForbidden : Request → Response}
    {now_s : Nat} {req : Request} {v : Auth.Verified Cred}
    (h : (cookieScheme cookie keys origin sessionKey toCred resolve flash anonCsrf csrf
      onUnauthenticated onForbidden).verify now_s req = some v) :
    v.source.isCookie = true := by
  simp only [cookieScheme_verify, Option.map_eq_some_iff] at h
  obtain ⟨_, -, rfl⟩ := h
  rfl

@[simp] theorem bearerScheme_verify (box : Auth.Box Claim) (keys : Auth.Keys)
    (toCred : Nat → Claim → Cred) (resolve : AuthResolver S E Cred U)
    (origin : Option String) (onUnauthenticated onForbidden : Request → Response)
    (now_s : Nat) (req : Request) :
    (bearerScheme box keys toCred resolve origin onUnauthenticated onForbidden).verify now_s req =
      (req.bearer? >>= box.unbox? keys now_s).map fun c =>
        { cred := toCred now_s c, source := .header } := rfl

@[simp] theorem bearerScheme_resolve (box : Auth.Box Claim) (keys : Auth.Keys)
    (toCred : Nat → Claim → Cred) (resolve : AuthResolver S E Cred U)
    (origin : Option String) (onUnauthenticated onForbidden : Request → Response) :
    (bearerScheme box keys toCred resolve origin onUnauthenticated onForbidden).resolve =
      resolve := rfl

@[simp] theorem bearerScheme_keys (box : Auth.Box Claim) (keys : Auth.Keys)
    (toCred : Nat → Claim → Cred) (resolve : AuthResolver S E Cred U)
    (origin : Option String) (onUnauthenticated onForbidden : Request → Response) :
    (bearerScheme box keys toCred resolve origin onUnauthenticated onForbidden).keys =
      some keys := rfl

@[simp] theorem bearerScheme_origin (box : Auth.Box Claim) (keys : Auth.Keys)
    (toCred : Nat → Claim → Cred) (resolve : AuthResolver S E Cred U)
    (origin : Option String) (onUnauthenticated onForbidden : Request → Response) :
    (bearerScheme box keys toCred resolve origin onUnauthenticated onForbidden).origin =
      origin := rfl

@[simp] theorem bearerScheme_customCheckCsrf (box : Auth.Box Claim) (keys : Auth.Keys)
    (toCred : Nat → Claim → Cred) (resolve : AuthResolver S E Cred U)
    (origin : Option String) (onUnauthenticated onForbidden : Request → Response) :
    (bearerScheme box keys toCred resolve origin onUnauthenticated onForbidden).customCheckCsrf =
      none := rfl

/-- Every credential verified by `bearerScheme` carries a `.header` source. -/
theorem bearerScheme_viaHeader {box : Auth.Box Claim} {keys : Auth.Keys}
    {toCred : Nat → Claim → Cred} {resolve : AuthResolver S E Cred U}
    {origin : Option String} {onUnauthenticated onForbidden : Request → Response}
    {now_s : Nat} {req : Request} {v : Auth.Verified Cred}
    (h : (bearerScheme box keys toCred resolve origin onUnauthenticated onForbidden).verify
      now_s req = some v) :
    v.source = .header := by
  simp only [bearerScheme_verify, Option.map_eq_some_iff] at h
  obtain ⟨_, -, rfl⟩ := h
  rfl

end Simps

end Lanes.Auth
