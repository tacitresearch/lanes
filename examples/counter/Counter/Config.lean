import Lanes

/-!
# Counter configuration

What `counter` reads once at start (`Setup`, by `setup`): the variables every Lanes binary reads
(`App.envReader`: where it listens, its public origin, its database, its live key) and its own
(`COUNTER_LIMIT`).
-/

namespace Counter

open Lanes

/-- How high the count goes: below `2 ^ 63`, so a count under the limit has a next one that an
`Int64` column holds, and an increment never wraps. -/
abbrev Limit := Fin (2 ^ 63)

/-- A limit is read as a whole number below `2 ^ 63`; any other text is refused at start. -/
instance : Environment.Value Limit :=
  .refine (fun s => s.toNat?.bind fun n => if h : n < 2 ^ 63 then some ⟨n, h⟩ else none)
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
  let limit ← get "COUNTER_LIMIT" (1000 : Limit)
    (doc := "The most the count reaches: an increment at it is refused.")
  return { env, config := { limit } }

end Counter
