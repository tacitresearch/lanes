/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Query
public import Lanes.Db.Retry

/-!
Trusted standalone read-only raw SQL escape hatch (`RawQuery Db E α`). Kept strictly outside `DbM`
so `DbM.liftQuery` can never embed raw SQL inside a writable `TxnM`; executes only via standalone
read-only `runRawQuery` / `watchRawQuery` (which enforce `BEGIN READ ONLY` on PostgreSQL and
`PRAGMA query_only = ON` on SQLite). Listed in `TRUSTED.md` because `spec` is not proved equivalent
to the raw SQL string.
-/

@[expose] public section

namespace Lanes.Db

/-- Standalone read-only raw SQL escape hatch. Cannot be embedded inside `DbM` or `TxnM`: runs
only via standalone `runRawQuery` / `watchRawQuery` (enforcing `BEGIN READ ONLY` on PostgreSQL
and `PRAGMA query_only = ON` on SQLite) while emitting `.wholeTable t` footprints for every table
listed in `tables`. `spec` is trusted for pure tests and the in-memory store. -/
structure RawQuery (Db E α : Type) where
  tables : List String
  sql : String
  params : List Value := []
  decode : List Row → Except String α
  spec : Db → Except E α

namespace RawQuery

/-- Lower to a read-only `SqlOp.rawRead` carrying the declared `tables` footprint. -/
def toSqlOp {Db E α : Type} (q : RawQuery Db E α) : SqlOp :=
  .rawRead q.tables q.sql q.params

/-- Pure semantic evaluation against a typed `Db` state. -/
def run {Db E α : Type} (q : RawQuery Db E α) (db : Db) : Except E α :=
  q.spec db

/-- Transform the typed error `E` to `E'`. -/
def mapError {Db E E' α : Type} (f : E → E') (q : RawQuery Db E α) : RawQuery Db E' α :=
  { q with spec := fun db => (q.spec db).mapError f }

end RawQuery

end Lanes.Db
