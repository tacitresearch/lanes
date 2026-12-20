/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.AppWrites
public import Lanes.Web.Http.Router

/-! The part of an application shared by serving, Loopback and the service model. -/

@[expose] public section

namespace Lanes.App

/-- Pure application logic. The origin, secrets and limits are inputs. A runtime adds linked
stores, worker bindings and the single-attempt interpreter for calls. -/
structure Definition (S E : Type) [Db.DbState S] (Cmd : Type → Type)
    (C : Type := Empty) (A : Type := Empty) (L : Type → Type := Mem.None) where
  writes : Writes S E Cmd
  /-- The router for the public origin (defaults to the router of no sub-router, for worker-only binaries). -/
  router : String → Http.Router S E Cmd C A L := fun _ => Http.Router.of []
  /-- The process memory each instance keeps, made from the configuration the binary reads at its
  start, with the proof of what it keeps within (`Mem.keep m h`): none (`Mem.Kept.none`) by
  default, for a router that keeps none. -/
  memory : Mem.Kept L := by exact Mem.Kept.none

end Lanes.App
