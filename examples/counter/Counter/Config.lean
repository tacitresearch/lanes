import Lanes

/-!
# Counter configuration

What `counter` reads once at start (`Setup`, by `setup`): the variables every Lanes binary reads
(`App.envReader`: where it listens, its public origin, its database, its live key) and its own
(`COUNTER_LIMIT`).
-/

namespace Counter

open Lanes

/-- How high the count goes: an `Int64` from zero, as a count is, so that the two compare directly
and a count below the limit has a next one that does not wrap. -/
abbrev Limit := { n : Int64 // 0 ≤ n }

/-- A limit is read as a whole number below `2 ^ 63`; any other text is refused at start. -/
instance : Environment.Value Limit :=
  .refine (fun s => s.toNat?.bind fun n =>
      if h : n < 2 ^ 63 then some ⟨.ofNat n, Int64.le_iff_toInt_le.mpr (by
        rw [Int64.toInt_ofNat_of_lt h]; simp)⟩ else none)
    (toString ·.val) "a whole number below 2^63"

/-- What the domain is configured with. -/
structure Config where
  limit : Limit

/-- What `counter` reads from its environment at start. -/
structure Setup where
  env : App.EnvConfig
  config : Config

open Environment in
/-- The reader of `Setup`: `counter --env-example` prints the variables it reads. The application
has a store whose table `/_lanes/live` watches, so it reads `DATABASE_URL` and `LANES_LIVE_KEY`
(`App.Uses.live`); `App.run` refuses to start when that is not what its `App.Config` uses. -/
def setup : Reader Setup := do
  let env ← App.envReader .live
  let limit ← get "COUNTER_LIMIT" (⟨1000, by decide⟩ : Limit)
    (doc := "The most the count reaches: an increment at it is refused.")
  return { env, config := { limit } }

end Counter
