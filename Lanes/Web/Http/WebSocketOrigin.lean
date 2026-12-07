/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-! WebSocket origin policy: which `Origin` a browser's upgrade may carry (CSWSH). -/

@[expose] public section

namespace Lanes.WebSocket

/-- Origin policy for browser WebSocket upgrades (CSWSH protection). `inherit` uses the owning
sub-router's `auth.origin`, and fails closed with `403` when that is unset. -/
inductive OriginPolicy where
  | inherit
  | exact (origin : String)
  | allowAny
  deriving DecidableEq, Repr

/-- Resolve `.inherit` against an optional router origin. -/
def OriginPolicy.resolve (p : OriginPolicy) (routerOrigin : Option String) : OriginPolicy :=
  match p, routerOrigin with
  | .inherit, some orig => .exact orig
  | _, _ => p

end Lanes.WebSocket
