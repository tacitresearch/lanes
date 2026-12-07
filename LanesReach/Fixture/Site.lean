import LanesReach.Fixture.App

/-! An application of `LanesReach.Fixture.App` with a function its `main`, `start`, does not reach. -/

namespace LanesReach.Fixture

def page (n : Nat) : Nat := serve n + client n

def orphan (n : Nat) : Nat := n + 2

def start : Nat := page 0

end LanesReach.Fixture
