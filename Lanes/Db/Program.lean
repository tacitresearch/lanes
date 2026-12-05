/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.ReadOnly

/-! What an application gives a store to run, whichever store it is. -/

@[expose] public section

namespace Lanes.Db

structure Program (Q A : Type) where
  schema : Schema
  handler : Handler Q A
  /-- The requests a store may run read only. -/
  queries : Queries handler := fun _ => none
  /-- The name a request's calls are counted under: one of a few, never the request's data. -/
  kind : Q → String := fun _ => "all"
  /-- The requests that are live routes' queries: a store answers them with the version they read
  at and the spans they read (`Calls.watch`). -/
  live : Q → Bool := fun _ => false
  /-- The tables a live query may read; a live query that reads another fails. A store announces
  every commit that wrote one of them: PostgreSQL those only, and the store in memory, which its
  programs share, every commit that changed something. -/
  liveTables : List String := []
  /-- The requests whose calls are given an order (`Handler.Ctx.order`), for `Sequenced.insert`. -/
  ordered : Q → Bool := fun _ => false

/-- Compose two programs on one database, deduplicating shared schema tables and live table names. -/
def Program.combine {Q₁ A₁ Q₂ A₂ : Type} (p₁ : Program Q₁ A₁) (p₂ : Program Q₂ A₂) :
    Program (Q₁ ⊕ Q₂) (A₁ ⊕ A₂) where
  schema := p₁.schema ++ p₂.schema.filter fun t => !p₁.schema.any (·.name == t.name)
  handler := p₁.handler.sum p₂.handler
  queries := Queries.sum p₁.queries p₂.queries
  kind
    | .inl q => p₁.kind q
    | .inr q => p₂.kind q
  live
    | .inl q => p₁.live q
    | .inr q => p₂.live q
  liveTables := p₁.liveTables ++ p₂.liveTables.filter (!p₁.liveTables.contains ·)
  ordered
    | .inl q => p₁.ordered q
    | .inr q => p₂.ordered q

end Lanes.Db
