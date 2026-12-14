import Lanes.Proofs
import Counter.Model

/-! The theorems of `counter`: no request through `Web.router` takes a count past the limit. -/

namespace Counter

open Lanes Lanes.Db Lanes.Db.DbM Lanes.Check

/-- A count from zero and below the limit, plus one, is from zero to the limit: the limit is an
`Int64`, so adding one does not wrap. -/
theorem add_one_within {v : Int64} {limit : Limit} (h0 : 0 ≤ v) (hlt : v < limit) :
    0 ≤ v + 1 ∧ v + 1 ≤ limit := by
  have hmax : v < Int64.maxValue :=
    Int64.lt_of_lt_of_le hlt (Int64.le_iff_toInt_le.mpr (Int64.toInt_le _))
  rw [Int64.le_iff_toInt_le, Int64.le_iff_toInt_le, Int64.toInt_add_one_of_lt hmax]
  rw [Int64.le_iff_toInt_le] at h0
  rw [Int64.lt_iff_toInt_lt] at hlt
  simp only [Int64.toInt_zero] at h0 ⊢
  omega

/-- Every command keeps every count within the limit. -/
theorem cmd_preserves (config : Config) :
    CmdPreserves (cmdHandler config).run (Within config.limit) := by
  intro _ cmd m db hinv
  cases cmd <;> unfold cmdHandler
  -- A command that reads and writes nothing keeps every count as it found it.
  all_goals try (db_wp; exact hinv)
  unfold increment readCount
  db_wp
  intro hlt
  -- The count read is from zero: `0` when none is stored, else by `hinv`.
  have h0 : 0 ≤ ((db.counts.get mainKey).map (·.value)).getD 0 := by
    cases hg : db.counts.get mainKey with
    | none => decide
    | some row => exact (hinv _ ((TableMap.get_some_iff_mem _ _ _).mp hg)).1
  exact TableMap.every_upsert hinv (add_one_within h0 hlt)

/-- The empty database, which the application starts from, has every count within the limit. -/
theorem first_keeps (limit : Limit) : Within limit CounterDb.empty := TableMap.every_empty _

/-- **The count never passes the limit.** Every raw database the store reaches, running as SQL
any transaction the application writes (`writes`) with retries, aborts, commits not answered and
crashes, stores a `CounterDb` with every count within the limit. -/
theorem within_always (config : Config) : (writes config).Always (Within config.limit) :=
  App.Writes.always CounterDb.stores_empty (first_keeps config.limit)
    (.of_commands rfl rfl (cmd_preserves config))

/-- **No request through the router takes the count past the limit.** In every state
`Check.Service.model` reaches of any setup from the empty database whose every task is a request
through `Web.router` (`route`) and that runs no task on a timer (`taskAt = none`): under every
interleaving of their steps, with crashes and store
calls failed or not answered that commit late or never. -/
theorem within_served {X R D OE : Type} [BEq X] (config : Config) (origin : String)
    (app : Service.Setup X CounterDb CounterError Unit Unit R D OE) (hdb : app.db = CounterDb.empty)
    (htask : ∀ x, ∃ observe request, app.task x = route config origin observe request)
    (htaskAt : app.taskAt = none := by rfl) :
    (Service.model app).toSpec.Invariant fun s => Within config.limit s.db :=
  Service.invariant app (hdb ▸ first_keeps config.limit) (fun x => by
    obtain ⟨observe, request, h⟩ := htask x
    rw [h]
    exact (routes config).task_preserves _ (cmd_preserves config) _)
    (htaskAt := htaskAt)

/-- **An increment below the limit adds one.** It commits, answers the count of `mainKey` plus
one, stores that answer under `mainKey`, and leaves every other row as it was. -/
theorem increment_adds_one (limit : Limit) {m : Moment} {db : CounterDb}
    (hlt : ((db.counts.get mainKey).map (·.value)).getD 0 < limit) :
    (increment limit).wpTotal (fun r db' =>
      r = { name := mainKey, value := ((db.counts.get mainKey).map (·.value)).getD 0 + 1 } ∧
      db'.counts.get mainKey = some r ∧
      ∀ k, k ≠ mainKey → db'.counts.get k = db.counts.get k) m db := by
  unfold increment readCount
  db_wp
  simp_all

/-- **An increment at the limit is refused**: it aborts with `atLimit`, the count it read and the
limit, and so commits nothing. -/
theorem increment_refused_at_limit (limit : Limit) {m : Moment} {db : CounterDb}
    (hge : limit ≤ ((db.counts.get mainKey).map (·.value)).getD 0) :
    (increment limit).wpResult (fun _ _ => False)
      (· = .atLimit (((db.counts.get mainKey).map (·.value)).getD 0) limit) m db := by
  unfold increment readCount
  db_wp
  simp [Int64.not_lt.mpr hge]

end Counter
