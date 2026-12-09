import LanesReach.Fixture.App

/-! Theorems about `LanesReach.Fixture.App`: about what runs, about what does not, and about nothing. -/

namespace LanesReach.Fixture

/-- A model beside the program: no production code. -/
def modelStep (count n : Nat) : Nat := count + n

/-- A model that calls the production code. -/
def viaModel (s : State) : Nat := (stepTyped s 0).count

theorem stepTyped_count (s : State) (n : Fin 10) : (stepTyped s n).count = s.count + n.val := rfl

theorem step_count (s : State) (n : Nat) : (step s n).count = s.count + n := rfl

theorem viaModel_eq (s : State) : viaModel s = s.count := rfl

theorem small_zero : Small ⟨0⟩ := Nat.zero_lt_succ 99

theorem modelStep_comm (a b : Nat) : modelStep a b = modelStep b a := Nat.add_comm a b

theorem run_eq (s : State) : run s = s.count := rfl

theorem runSql_eq_run (s : State) : runSql s = run s := rfl

theorem client_sent (n : Nat) : client n = sent n := rfl

theorem behindPartial_eq (n : Nat) : behindPartial n = n := rfl

end LanesReach.Fixture
