import Lanes.Proofs
import Potluck.Model

/-! The theorems of `potluck`: no request through `Web.router` seats more guests than there are
seats, and a sign-up stores its guest while a seat is free. -/

namespace Potluck

open Lanes Lanes.Db Lanes.Db.DbM Lanes.Check

/-- Every command keeps the guests within the seats. -/
theorem cmd_preserves (config : Config) : CmdPreserves (cmdHandler config).run (Seated config) := by
  intro _ cmd m db hinv
  cases cmd with
  | signUp guest =>
    unfold cmdHandler signUp
    db_wp
    intro hlt
    have hcount : db.guests.countWhere (WhereClause.true_ (t := PotluckDb.guestsCodec)).eval =
        db.guests.size := TableMap.countWhere_true _
    have := TableMap.size_upsert_le db.guests guest.name guest
    show (db.guests.upsert _ _).size ≤ config.seats.val
    omega

/-- The empty database, which the application starts from, seats no one. -/
theorem first_keeps (config : Config) : Seated config PotluckDb.empty := Nat.zero_le _

/-- **Never more guests than seats.** Every raw database the store reaches, running as SQL any
transaction the application writes (`writes`) with retries, aborts, commits not answered and
crashes, stores a `PotluckDb` with at most `config.seats` guests. -/
theorem seated_always (config : Config) : (writes config).Always (Seated config) :=
  App.Writes.always PotluckDb.stores_empty (first_keeps config)
    (.of_commands rfl rfl (cmd_preserves config))

/-- **No request through the router seats more guests than there are seats.** In every state
`Check.Service.model` reaches of any setup from the empty database whose every task is a request
through `Web.router` (`route`) and that runs no task on a timer (`taskAt = none`): under every
interleaving of their steps, with crashes and store calls failed or not answered that commit late
or never. -/
theorem seated_served {X R D OE : Type} [BEq X] (config : Config) (origin : String)
    (app : Service.Setup X PotluckDb PotluckError Unit Unit R D OE)
    (hdb : app.db = PotluckDb.empty)
    (htask : ∀ x, ∃ observe request, app.task x = route config origin observe request)
    (htaskAt : app.taskAt = none := by rfl) :
    (Service.model app).toSpec.Invariant fun s => Seated config s.db :=
  Service.invariant app (hdb ▸ first_keeps config) (fun x => by
    obtain ⟨observe, request, h⟩ := htask x
    rw [h]
    exact (routes config).task_preserves _ (cmd_preserves config) _)
    (htaskAt := htaskAt)

/-- **A sign-up while a seat is free stores its guest.** It commits, answers `guest`, and stores
it under its name. -/
theorem signUp_stores (config : Config) (guest : Guest) {m : Moment} {db : PotluckDb}
    (hfree : db.guests.size < config.seats.val) :
    (signUp config guest).wpTotal (fun r db' => r = guest ∧ db'.guests.get guest.name = some guest)
      m db := by
  have hcount : db.guests.countWhere (WhereClause.true_ (t := PotluckDb.guestsCodec)).eval =
      db.guests.size := TableMap.countWhere_true _
  unfold signUp
  db_wp
  simp_all

/-- **A sign-up when every seat is taken is refused**: it aborts with `full`, and so commits
nothing. -/
theorem signUp_refused_full (config : Config) (guest : Guest) {m : Moment} {db : PotluckDb}
    (hfull : config.seats.val ≤ db.guests.size) :
    (signUp config guest).wpResult (fun _ _ => False) (· = .full config.seats) m db := by
  have hcount : db.guests.countWhere (WhereClause.true_ (t := PotluckDb.guestsCodec)).eval =
      db.guests.size := TableMap.countWhere_true _
  unfold signUp
  db_wp
  simp [hcount, Nat.not_lt.mpr hfull]

end Potluck
