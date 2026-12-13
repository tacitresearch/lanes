import Lean
import LanesReach.Fixture.Site

/-! Theorems of the application: about what `start` runs, about what it does not, and about the library. -/

namespace LanesReach.Fixture

/-- What `page` serves.

Its second paragraph is not in a receipt. -/
theorem page_serve (n : Nat) : page n = serve n + client n := rfl

/-- The application's own notation, which its receipt names. -/
infixl:65 " ⊞ " => Nat.add

open Lean PrettyPrinter Delaborator in
/-- A delaborator of a kind of term no statement has: a receipt does not list it. -/
@[delab mdata.fixtureUnused] def delabUnused : Delab := failure

/-- Adding zero, printed with the application's notation. -/
theorem add_zero_right (n : Nat) : Nat.add n 0 = n := rfl

theorem orphan_eq (n : Nat) : orphan n = n + 2 := rfl

/-- -/
theorem keep_n (n : Nat) : (keep n).n = n := rfl

theorem step_zero (s : State) : (step s 0).count = s.count := rfl

end LanesReach.Fixture
