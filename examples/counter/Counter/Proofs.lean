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

variable {config : Config}

theorem ofNat_within (name : String) {n : Nat} (h : n ≤ config.limit) :
    Count.Within config { name, value := Int64.ofNat n } := by
  have := config.limit_lt
  simp only [Count.Within, Int64.toInt_ofNat_of_lt (by omega : n < 2 ^ 63)]
  omega

/-- Every transaction keeps every count within the limit. A query keeps every invariant, so the
increment is the one case. -/
theorem preserves : Preserves (handler config) (Within config) :=
  Preserves.of_queries (queries config) fun _ q hq db hw => by
    cases q with
    | read => cases hq
    | increment =>
      txn_wp [handler, current]
      grind [Within, Count.Within, ofNat_within]

/-- **The migration keeps the invariant**: on a database without counts it makes the table with
none, so every count is within the limit. -/
theorem first_keeps : first.Keeps (fun db => db.rows counts.table.name = []) (Within config) := by
  intro db h x hx
  simp only [Migration.rows_apply, first] at hx
  split at hx <;> simp [Db.rows_create, h] at hx

theorem within_empty : Within config (Db.empty schema) := by
  intro x hx
  simp [Db.empty, Db.rows, schema] at hx

/-- **The count never passes the limit**, in any database the store may hold after any run of
the relay beside the store's model: with lost `COMMIT`s, failures, calls taking effect late,
restarts, every call still outstanding taking effect, and whatever context each call is given
(`ctxs`). -/
theorem within_always (cfg : Db.Config)
    (ctxs : Db.Call Request → List (Handler.Ctx (handler config).ids))
    {events : List (Event (Relay.sig Request Response))} {s : Db.State Request Response}
    (hrun : (Db.outside cfg (handler config) (Db.empty schema) (Relay.port Request Response)
      ctxs).after events = some s) :
    ∀ w ∈ s.worlds, ∀ w' ∈ w.expand (handler config) ctxs w.fuel, Within config w'.db :=
  Db.invariant cfg _ within_empty preserves hrun

end Counter
