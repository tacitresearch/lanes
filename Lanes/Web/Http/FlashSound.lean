/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.Flash
public import Lanes.Web.Auth.TokenSound

/-! A flash notice reads back as it was set before its expiry, and is refused from then on. -/

@[expose] public section

namespace Lanes.Http.Flash

/-- A flash token set at `at_s` reads back as the exact message before `at_s + cfg.ttl_s`. -/
theorem decode_encode (keys : Auth.Keys) (cfg : Config) {at_s now_s : Nat}
    (h : now_s < at_s + cfg.ttl_s) {message token : String} {scope : String}
    (ht : encode keys cfg at_s message scope = some token) :
    decode keys now_s token scope = some message :=
  box.unbox?_box keys h ht

/-- From `at_s + cfg.ttl_s` onward, a flash token is refused. -/
theorem decode_encode_expired (keys : Auth.Keys) (cfg : Config) {at_s now_s : Nat}
    (h : at_s + cfg.ttl_s ≤ now_s) {message token : String} {scope : String}
    (ht : encode keys cfg at_s message scope = some token) :
    decode keys now_s token scope = none :=
  box.unbox?_box_expired keys keys h ht

end Lanes.Http.Flash
