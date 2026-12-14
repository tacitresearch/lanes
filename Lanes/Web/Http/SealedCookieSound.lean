/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.SealedCookie
public import Lanes.Web.Auth.TokenSound

/-! A sealed cookie reads back as the value it was made of until it expires, and is refused from
then on; it is refused exactly when its token is too long for a browser; and over HTTPS it is a
`__Host-` cookie a browser keeps only from the site itself. -/

@[expose] public section

namespace Lanes.Http.SealedCookie

variable {α : Type} [ToJson α] [FromJson α] (c : SealedCookie α)

omit [FromJson α] in
/-- What `make` builds is the cookie of the sealed token, under the cookie's name. -/
theorem make_eq_some {keys : Auth.Keys} {at_s ttl_s : Nat} {a : α} {scope : String} {ck : Cookie}
    (h : c.make keys at_s ttl_s a scope = some ck) :
    ck.name = c.cookieName ∧ c.box.box keys (at_s + ttl_s) a scope = some ck.value := by
  simp only [make, Option.map_eq_some_iff] at h
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨rfl, ht⟩

omit [FromJson α] in
/-- `make` refuses a value exactly when its token would pass `Auth.box_max` bytes. -/
theorem make_eq_none {keys : Auth.Keys} {at_s ttl_s : Nat} {a : α} {scope : String} :
    c.make keys at_s ttl_s a scope = none ↔ Auth.box_max <
      (Auth.box keys c.box.purpose (at_s + ttl_s) (Json.text a).toUTF8 scope).utf8ByteSize := by
  simp [make, Auth.Box.box_eq_none]

/-- **A cookie made reads back as its value until it expires**: a request carrying the value of
the cookie `make` built, under its name, reads (`read`) as `a` before `at_s + ttl_s`. -/
theorem read_make [LawfulJson α] [PlainJson α] {keys : Auth.Keys} {at_s ttl_s now_s : Nat}
    (h : now_s < at_s + ttl_s) {a : α} {scope : String} {ck : Cookie}
    (hmake : c.make keys at_s ttl_s a scope = some ck) {request : Request}
    (hcarries : request.cookie? c.cookieName = some ck.value) :
    c.read keys now_s request scope = some a := by
  obtain ⟨-, ht⟩ := c.make_eq_some hmake
  simp only [read, hcarries, Option.bind_some]
  exact c.box.unbox?_box keys h ht

/-- **From its expiry on, a cookie made is refused**, under any keys. -/
theorem read_make_expired (keys keys' : Auth.Keys) {at_s ttl_s now_s : Nat}
    (h : at_s + ttl_s ≤ now_s) {a : α} {scope : String} {ck : Cookie}
    (hmake : c.make keys at_s ttl_s a scope = some ck) {request : Request}
    (hcarries : request.cookie? c.cookieName = some ck.value) :
    c.read keys' now_s request scope = none := by
  obtain ⟨-, ht⟩ := c.make_eq_some hmake
  simp only [read, hcarries, Option.bind_some]
  exact c.box.unbox?_box_expired keys keys' h ht

omit [FromJson α] in
/-- The cookie `make` builds is `HttpOnly` and `SameSite=Lax`, held for the cookie's lifetime,
`Secure` exactly when `c.secure`, and, over HTTPS, `__Host-` with `Path=/` and no `Domain`, so a
browser keeps it only from the site itself. -/
theorem make_attributes {keys : Auth.Keys} {at_s ttl_s : Nat} {a : α} {scope : String} {ck : Cookie}
    (h : c.make keys at_s ttl_s a scope = some ck) :
    ck.httpOnly = true ∧ ck.sameSite = .lax ∧ ck.maxAge_s = c.lifetime.maxAge_s ∧
      ck.secure = c.secure ∧ ck.path = "/" ∧ ck.domain = none ∧
      (c.secure = true → ck.name = "__Host-" ++ c.name) := by
  simp only [make, Option.map_eq_some_iff] at h
  obtain ⟨t, -, rfl⟩ := h
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun hs => ?_⟩
  simp [withValue, cookieName, hostCookie, hs]

omit [ToJson α] [FromJson α] in
/-- **The cookie that clears it is the one a browser holds, expired**: the cookie's own name, `Path=/`,
no `Domain`, `Secure` as it is, empty, and `Max-Age=0`, so a browser drops the cookie it set. -/
theorem clear_attributes :
    c.clear.name = c.cookieName ∧ c.clear.path = "/" ∧ c.clear.domain = none ∧
      c.clear.secure = c.secure ∧ c.clear.value = "" ∧ c.clear.maxAge_s = some 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Lanes.Http.SealedCookie
