import Lanes.Web.Http.Router.Endpoint
import Lanes.Model.Mem

/-! Routers that keep process memory, for the receipt's memory lines: one whose operations two
gated theorems state a `Mem.Preserves` of, one that names those operations by another name, one no
gated theorem keeps, one under another name for no memory, one that keeps none, and one whose type
does not reduce. -/

namespace LanesReach.Fixture.Memory

open Lanes

/-- The operations of a count. -/
inductive CountOp : Type → Type where
  | incr : CountOp Nat
  | get : CountOp Nat

/-- A count that goes up by `by_` at each step. -/
def counter (by_ : Nat) : Mem CountOp Nat :=
  { init := 0, step := fun n op => match op with | .incr => (n + by_, n + by_) | .get => (n, n) }

/-- **The count is a multiple of what it goes up by.** -/
theorem counter_preserves (by_ : Nat) : (counter by_).Preserves (fun n => by_ ∣ n) :=
  ⟨Nat.dvd_zero by_, fun n op h => by
    cases op
    · exact Nat.dvd_add h (Nat.dvd_refl by_)
    · exact h⟩

/-- **Every memory of a count's operations keeps what says nothing.** -/
theorem count_true_preserves {M : Type} (m : Mem CountOp M) : m.Preserves (fun _ => True) :=
  Mem.preserves_true m

/-- Another name for a count's operations. -/
abbrev Counting := CountOp

/-- The operations of a clock no theorem keeps. -/
inductive TickOp : Type → Type where
  | tick : TickOp Nat

/-- Another name for no memory. -/
abbrev NoMemory := Mem.None

/-- A router whose memory's operations two gated theorems keep. -/
def counted : Http.Router Unit Empty Db.NoCmd Empty Empty CountOp := Http.Router.of []

/-- A router whose memory's operations are named by another name, whose stores are theirs. -/
def renamed : Http.Router Unit Empty Db.NoCmd Empty Empty Counting := Http.Router.of []

/-- A router whose memory no gated theorem keeps. -/
def ticked : Http.Router Unit Empty Db.NoCmd Empty Empty TickOp := Http.Router.of []

/-- A router that keeps no memory, under another name for none. -/
def quiet : Http.Router Unit Empty Db.NoCmd Empty Empty NoMemory := Http.Router.of []

/-- A router that keeps no memory. -/
def plain : Http.Router Unit Empty Db.NoCmd Empty Empty := Http.Router.of []

/-- A name for a router's type that the receipt does not see through when it reads its memory. -/
def Hidden : Type 1 := Http.Router Unit Empty Db.NoCmd Empty Empty CountOp

/-- A router whose type is `Hidden`. -/
def hidden : Hidden := (Http.Router.of [] : Http.Router Unit Empty Db.NoCmd Empty Empty CountOp)

attribute [irreducible] Hidden

/-- The application's `main`: it reaches each router, and the count it serves with its proof. -/
def start : List Unit :=
  [(fun _ => ()) counted, (fun _ => ()) renamed, (fun _ => ()) ticked, (fun _ => ()) quiet,
    (fun _ => ()) plain, (fun _ => ()) hidden,
    (fun _ => ()) (Mem.keep (counter 1) (counter_preserves 1))]

end LanesReach.Fixture.Memory
