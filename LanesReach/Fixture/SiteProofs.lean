import LanesReach.Fixture.Site

/-! Theorems of the application: about what `start` runs, about what it does not, and about the library. -/

namespace LanesReach.Fixture

/-- What `page` serves.

Its second paragraph is not in a receipt. -/
theorem page_serve (n : Nat) : page n = serve n + client n := rfl

theorem orphan_eq (n : Nat) : orphan n = n + 2 := rfl

theorem keep_n (n : Nat) : (keep n).n = n := rfl

theorem step_zero (s : State) : (step s 0).count = s.count := rfl

end LanesReach.Fixture
