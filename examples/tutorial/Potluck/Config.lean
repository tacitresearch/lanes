import Lanes

/-!
# Potluck configuration

What `potluck` reads once at start (`Setup`, by `setup`): the variables every Lanes binary reads
(`App.envReader`: where it listens, its public origin, its database, its live key) and its own
(`POTLUCK_SEATS`).
-/

namespace Potluck

open Lanes

/-- How many seats the table has: at least one, and at most 1000, so the page that lists every
guest stays short. -/
abbrev Seats := { n : Nat // 0 < n ∧ n ≤ 1000 }

/-- A number of seats is read as a whole number from 1 to 1000; any other text is refused at
start. -/
instance : Environment.Value Seats :=
  .refine (fun s => s.toNat?.bind fun n => if h : 0 < n ∧ n ≤ 1000 then some ⟨n, h⟩ else none)
    (toString ·.val) "a whole number from 1 to 1000"

/-- What the domain is configured with. -/
structure Config where
  /-- How many guests can sign up. Lowered below the guests already signed up, it refuses every
  new name until enough leave: the theorems start from an empty database under one setting. -/
  seats : Seats

/-- What `potluck` reads from its environment at start. -/
structure Setup where
  env : App.EnvConfig
  config : Config

open Environment in
/-- The reader of `Setup`: `potluck --env-example` prints the variables it reads. The guest list
is a live table, so it reads `DATABASE_URL` and `LANES_LIVE_KEY` (`App.Uses.live`). -/
def setup : Reader Setup := do
  let env ← App.envReader .live
  let seats ← get "POTLUCK_SEATS" (⟨12, by decide⟩ : Seats)
    (doc := "How many guests can sign up: one more is refused.")
  return { env, config := { seats } }

end Potluck
