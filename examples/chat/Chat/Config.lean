import Lanes

/-!
# Chat configuration

What `chat` reads once at start (`Setup`, by `setup`): the variables every Lanes binary reads
(`App.envReader`: where it listens, its public origin, its database, its live key) and its own
(`CHAT_LINES_KEPT`).
-/

namespace Chat

open Lanes

/-- How many lines the room keeps: at least one, and at most 100 000, so the room stays small. -/
abbrev Kept := { n : Nat // 0 < n ∧ n ≤ 100000 }

/-- A count of lines is read as a whole number from 1 to 100 000; any other text is refused at
start. -/
instance : Environment.Value Kept :=
  .refine (fun s => s.toNat?.bind fun n => if h : 0 < n ∧ n ≤ 100000 then some ⟨n, h⟩ else none)
    (toString ·.val) "a whole number from 1 to 100000"

/-- What the room's domain is configured with. -/
structure Config where
  /-- The most lines the room keeps: saying one more deletes the oldest. A room that holds more,
  under a larger setting before, is not shrunk: each say deletes one line and adds one. -/
  kept : Kept

/-- What `chat` reads from its environment at start. -/
structure Setup where
  env : App.EnvConfig
  config : Config

open Environment in
/-- The reader of `Setup`: `chat --env-example` prints the variables it reads. -/
def setup : Reader Setup := do
  let env ← App.envReader .live
  let kept ← get "CHAT_LINES_KEPT" (⟨500, by decide⟩ : Kept)
    (doc := "The most lines the room keeps: saying one more deletes the oldest.")
  return { env, config := { kept } }

end Chat
