import LanesReach.Fixture.App

/-! An application of `LanesReach.Fixture.App` with a function its `main`, `start`, does not reach. -/

namespace LanesReach.Fixture

def page (n : Nat) : Nat := serve n + client n

def orphan (n : Nat) : Nat := n + 2

/-- What `start` keeps, and the names the application gives its type. -/
structure Entry where
  n : Nat

abbrev Kept := Entry

abbrev Kept2 := Kept

abbrev Kept3 := Kept2

abbrev Kept4 := Kept3

/-- One more name than `Lanes.Reach.unfoldFuel` looks through. -/
abbrev Kept5 := Kept4

/-- A name that takes the type it names. -/
abbrev Named (α : Type) := α

/-- A `def` names a type as an `abbrev` does. -/
def Plain := Entry

/-- A type of its own: a structure is not unfolded. -/
structure Sealed where
  entry : Entry

def keep (n : Nat) : Kept := ⟨n⟩

def keepNamed (n : Nat) : Named Kept := ⟨n⟩

def keepPlain (n : Nat) : Plain := Entry.mk n

def keepFour (n : Nat) : Kept4 := ⟨n⟩

def keepFive (n : Nat) : Kept5 := ⟨n⟩

def keepSealed (n : Nat) : Sealed := ⟨⟨n⟩⟩

def start : Nat :=
  page 0 + (keep 0).n + (keepNamed 0).n + Entry.n (keepPlain 0) + (keepFour 0).n + (keepFive 0).n
    + (keepSealed 0).entry.n

end LanesReach.Fixture
