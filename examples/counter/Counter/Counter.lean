import Lanes

/-!
# A counter, kept in PostgreSQL

The logic: the table, one transaction per request, which requests only read, and the invariant. This file has
no IO (Lanes rule 2.4) and no theorems, so that `Check.lean` and `Main.lean`, which import it,
build while a proof is broken. The theorems are in `Counter/Proofs.lean`.

The process keeps nothing: the count is a row of the table `counts`. The system is the library's
relay (`Db.Relay.system Request Response`), which sends each request to the store and answers
with what the store answered.
-/

namespace Counter

open Lanes Lanes.Db

lanes_data structure Count where
  name : String
  value : Int64
  deriving DecidableEq, Repr, Hashable
  table counts key name

def schema : Schema := [counts.table]

/-- The table as `migrations/0001_counts.sql` makes it, holding nothing. -/
def first : Db.Migration := { name := "0001_counts.sql", tables := [counts.table] }

/-- The migrations of `migrations/`, as Lean sees them: a change to a table is a new file there
and a new migration here, with its obligation proved (`Counter.first_keeps`). -/
def migrations : List Db.Migration := [first]

lanes_data inductive Request where
  | increment
  | read
  deriving DecidableEq, Repr, Hashable, Sample

structure Response where
  value : Int64
  /-- An increment at the limit is not applied. -/
  applied : Bool
  deriving DecidableEq, Repr, Hashable

structure Config where
  limit : Nat := 1000
  limit_lt : limit < 2 ^ 63 := by decide

def counterName : String := "main"

def current : Query Count := do
  return (← counts.query.get [.text counterName]).getD { name := counterName, value := 0 }

def read : Query Response := do
  return ⟨(← current).value, true⟩

def handler (config : Config) : Handler Request Response where
  txn
    | .increment => do
      let c ← current.txn
      if c.value.toInt.toNat < config.limit then
        let c := { c with value := Int64.ofNat (c.value.toInt.toNat + 1) }
        let _ ← counts.upsert c
        return ⟨c.value, true⟩
      else return ⟨c.value, false⟩
    | .read => read.txn

def queries (config : Config) : Queries (handler config)
  | .read => some ⟨read, fun _ => rfl⟩
  | .increment => none

/-- A count is between zero and the limit. -/
def Count.Within (config : Config) (c : Count) : Prop :=
  0 ≤ c.value.toInt ∧ c.value.toInt ≤ config.limit

instance (config : Config) : DecidablePred (Count.Within config) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Every count of the table is between zero and the limit. -/
def Within (config : Config) (db : Db) : Prop :=
  counts.Every (Count.Within config) db

instance (config : Config) : DecidablePred (Within config) :=
  fun db => inferInstanceAs (Decidable (counts.Every (Count.Within config) db))

/-- The name a request's calls are counted under on the metrics page. -/
def Request.kind : Request → String
  | .increment => "increment"
  | .read => "read"

def program (config : Config) : Program Request Response :=
  { schema, handler := handler config, queries := queries config, kind := Request.kind }

end Counter
