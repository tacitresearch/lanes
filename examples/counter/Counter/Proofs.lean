import Lanes.Semantics
import Counter.Counter

/-!
The theorems. Nothing executable imports this file: `lake test` runs the checks, then builds it
with warnings as errors, and a `sorry` fails it.

The invariant is proved per transaction: each one, run on a database whose counts are within the
limit, leaves one whose counts are (`preserves`). The store runs transactions at `SERIALIZABLE`,
so the invariant holds in every database the store's model allows (`within_always`).
-/

namespace Counter

open Lanes Lanes.Db

/-- A count is between zero and the limit. -/
def Count.Within (config : Config) (c : Count) : Prop :=
  0 ≤ c.value.toInt ∧ c.value.toInt ≤ config.limit

/-- Every count of the table is between zero and the limit. -/
def Within (config : Config) (db : Db) : Prop :=
  counts.Every (Count.Within config) db

variable {config : Config}

theorem ofNat_within (hlimit : config.limit < 2 ^ 63) (name : String) {n : Nat}
    (h : n ≤ config.limit) : Count.Within config { name, value := Int64.ofNat n } := by
  simp only [Count.Within, Int64.toInt_ofNat_of_lt (by omega : n < 2 ^ 63)]
  omega

/-- Every transaction keeps every count within the limit. A query keeps every invariant, so the
increment is the one case. -/
theorem preserves (hlimit : config.limit < 2 ^ 63) :
    Preserves (handler config) (Within config) :=
  Preserves.of_queries (queries config) fun _ q hq db hw => by
    cases q with
    | read => cases hq
    | increment =>
      txn_wp [handler, current]
      grind [Within, Count.Within, ofNat_within]

theorem within_empty : Within config (Db.empty schema) := by
  intro x hx
  simp [Db.empty, Db.rows, schema] at hx

/-- **The count never passes the limit**, in any database the store may hold after any run of
the relay beside the store's model: with lost `COMMIT`s, failures, calls taking effect late,
restarts, every call still outstanding taking effect, and whatever context each call is given
(`ctxs`). -/
theorem within_always (hlimit : config.limit < 2 ^ 63) (cfg : Db.Config)
    (ctxs : Db.Call Request → List (Handler.Ctx (handler config).ids))
    {events : List (Event (Relay.sig Request Response))} {s : Db.State Request Response}
    (hrun : (Db.outside cfg (handler config) (Db.empty schema) (Relay.port Request Response)
      ctxs).after events = some s) :
    ∀ w ∈ s.worlds, ∀ w' ∈ w.expand (handler config) ctxs w.fuel, Within config w'.db :=
  Db.invariant cfg _ within_empty (preserves hlimit) hrun

end Counter
