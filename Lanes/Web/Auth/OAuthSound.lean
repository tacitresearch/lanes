/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Auth.OAuth
public import Lanes.Web.Auth.TokenSound
import all Lanes.Web.Auth.OAuth

/-! A sign-in's binding cookie gives back the ticket it was made of. -/

@[expose] public section

namespace Lanes.OAuth.Ticket

/-- A binding cookie gives back its ticket until an hour past the ticket's expiry. -/
theorem ofCookie_toCookie (key : Hmac.Key) {t : Ticket} {now_ms : Nat}
    (h : now_ms / 1000 < t.expires_ms / 1000 + 3600) {cookie : String}
    (hc : t.toCookie key = some cookie) : ofCookie key now_ms cookie = some t :=
  box.unbox?_box _ h hc

end Lanes.OAuth.Ticket
