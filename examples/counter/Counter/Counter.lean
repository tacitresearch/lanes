import Lanes

/-!
# A counter, kept in PostgreSQL

The logic: the table and one transaction per request. This file has no IO (Lanes rule 2.4) and no
theorems, so that `Check.lean` and `Main.lean`, which import it, build while a proof is broken.
The theorems are in `Counter/Proofs.lean`.

The application has no actor of its own. Its system is the library's relay
(`Db.Relay.system Request Response`), which sends each request to the store as a call under the
request's own id, and answers with what the store answered.

The process keeps nothing: the count is a row of the table `counts`, so a restart loses nothing
and several instances behind a load balancer share one count. A request is one transaction, run
by the store at `SERIALIZABLE` and tried again on a conflict, which is safe because the
transaction is pure: it is all the request does.
-/

namespace Counter

open Lanes Lanes.Db

/-- A counter, by name. `lanes_data` declares its table with the `table` line: `counts`, keyed
by `name`. `migrations/0001_counts.sql` creates it, and the server refuses to start when the
database's table differs from this one (`Postgres.Typed.prepare`). -/
lanes_data structure Count where
  name : String
  value : Int64
  deriving DecidableEq, Repr, Hashable
  table counts key name

def schema : Schema := [counts.table]

inductive Request where
  | increment
  | read
  deriving DecidableEq, Repr, Hashable

structure Response where
  value : Int64
  /-- Whether the request was applied. An increment at the limit is refused. -/
  applied : Bool
  deriving DecidableEq, Repr, Hashable

/-- Explicit configuration (rule 2.5). -/
structure Config where
  /-- The count never exceeds this (rule 2.6: bound everything). Below `2 ^ 63`. -/
  limit : Nat := 1000

/-- The one counter of the page. -/
def counterName : String := "main"

/-- The count: none if the row is not there yet. -/
def current : Txn Count := do
  return (← counts.get [.text counterName]).getD { name := counterName, value := 0 }

/-- The transactions. This is the part to review: each is pure, and what it reads and writes is
all a request does. A handler that needs the time or fresh ids gives `txnAt`, which is told the
call's context, and `ids`, how many ids a call is given (`Handler.Ctx`). -/
def handler (config : Config) : Handler Request Response where
  txn
    | .increment => do
      let c ← current
      if c.value.toInt.toNat < config.limit then
        let c := { c with value := Int64.ofNat (c.value.toInt.toNat + 1) }
        let _ ← counts.upsert c
        return ⟨c.value, true⟩
      else return ⟨c.value, false⟩
    | .read => do return ⟨(← current).value, true⟩

end Counter
