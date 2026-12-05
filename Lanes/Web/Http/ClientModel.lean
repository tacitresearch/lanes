/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Outside.Basic
public import Lanes.Web.Http.Client

/-! `Outside` model for HTTP client calls (`Client.Port`, `Client.outside`). -/

@[expose] public section

namespace Lanes.Http.Client

open Lanes.Model

variable {In Out : Type}

/-- Which outputs are calls and which inputs answer them. `none` for a response means there was
none: the service could not be reached, took too long, or answered what is not HTTP. -/
structure Port (In Out : Type) where
  called : Out → Option (Nat × Call)
  reply : (call : Nat) → Option Response → In
  replied : In → Option Nat

/-- What a service may do: answer a call that is open, once, with any response or with none. It
may also never answer, so whoever calls keeps its own deadline. It remembers the open calls. -/
def outside (port : Port In Out) : Outside In Out (List Nat) where
  init := []
  allow calls x :=
    match port.replied x with
    | some call => if call ∈ calls then some (calls.erase call) else none
    | none => none
  observe calls out :=
    match port.called out with
    | some (call, _) => call :: calls
    | none => calls

end Lanes.Http.Client
