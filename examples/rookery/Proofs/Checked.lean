import Lanes.Proofs
import Proofs.Service
import Tests.Service

/-! The theorems are of the runs `lake test` checks. The tests do not import the proofs, so the
proofs import the tests' setups and say so here: each database a model check starts from is
`Valid`, as the commands that seed it keep it so, and `Rookery.valid_served` is of each run. -/

namespace Rookery.Check.ServiceTests

open Lanes Lanes.Db Lanes.Check Rookery

/-- A database seeded by a command from a `Valid` one is `Valid`: the command committed and kept
it so (`cmd_preserves`), or aborted and left it as it was. -/
theorem seed_valid {β : Type} (cfg : Config) (c : Cmd β) {db : RookeryDb} (hdb : Valid cfg db)
    (firstId : Nat) : Valid cfg (seed ((cmdHandler cfg).run c) db firstId) := by
  unfold seed seed?
  cases hrun : ((cmdHandler cfg).run c).run {} (fun i => Int64.ofNat i) firstId db with
  | error => exact hdb
  | ok r =>
    obtain ⟨a, db', i'⟩ := r
    exact DbM.wp_sound _ _ _ _ (cmd_preserves cfg c {} db hdb) _ _ a db' i' hrun

/-- The model checks' start databases are `Valid`. -/
theorem start_valid : Valid twoSessions.config start :=
  seed_valid _ _ (first_keeps _) _

/-- `seededDb` is `Valid`, at the limits the model checks run at. -/
theorem seededDb_valid : Valid twoSessions.config seededDb :=
  (seed_valid config _ (seed_valid config _ (first_keeps config) _) _ :)

/-- `Rookery.valid_served` is of the runs of two log-ins at once, with any faults
(`interleaved`, `faulty`): their requests are tasks of the router's. -/
example (faults : Service.Faults) :
    (Service.model (logIns faults)).toSpec.Invariant fun s => Valid twoSessions.config s.db :=
  valid_served _ twoSessions start_valid fun _ => ⟨_, _, _, rfl⟩

/-- `Rookery.valid_served` is of the runs from `seededDb` (`posts`, `follow`, `failed`). -/
example (requests : List Http.Request) :
    (Service.model (fromSeeded requests)).toSpec.Invariant fun s => Valid twoSessions.config s.db :=
  valid_served _ twoSessions seededDb_valid fun _ => ⟨_, _, _, rfl⟩

end Rookery.Check.ServiceTests
