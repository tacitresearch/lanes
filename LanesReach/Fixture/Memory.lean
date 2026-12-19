import Lanes.Web.Http.Router.Endpoint
import Lanes.Model.Mem

/-! Routers that keep process memory, for the receipt's memory lines: one kept within by a theorem
of every configuration, one by a theorem of one memory only, one by none, one whose type does not
reduce, and one that keeps none. -/

namespace LanesReach.Fixture.Memory

open Lanes

/-- The operations of a count. -/
inductive CountOp : Type → Type where
  | incr : CountOp Nat

/-- A count that goes up by `by_` at each step. -/
def counter (by_ : Nat) : Mem CountOp Nat :=
  { init := 0, step := fun n op => match op with | .incr => (n + by_, n + by_) }

/-- **The count is kept within**, whatever it goes up by. -/
theorem counter_preserves (by_ : Nat) : (counter by_).Preserves (fun _ => True) :=
  ⟨trivial, fun _ _ _ => trivial⟩

/-- The operations of a flag. -/
inductive FlagOp : Type → Type where
  | set : FlagOp Unit
  | read : FlagOp Bool

/-- A flag, once set, stays set. -/
def flag : Mem FlagOp Bool :=
  { init := false, step := fun b op => match op with | .set => ((), true) | .read => (b, b) }

/-- **The flag is kept within**, of the one flag. -/
theorem flag_preserves : flag.Preserves (fun _ => True) := ⟨trivial, fun _ _ _ => trivial⟩

/-- The operations of a clock no theorem keeps. -/
inductive TickOp : Type → Type where
  | tick : TickOp Nat

/-- A router whose memory a theorem of every configuration keeps. -/
def counted : Http.Router Unit Empty Db.NoCmd Empty Empty CountOp := Http.Router.of []

/-- A router whose memory a theorem of one memory only keeps. -/
def flagged : Http.Router Unit Empty Db.NoCmd Empty Empty FlagOp := Http.Router.of []

/-- A router whose memory no theorem keeps. -/
def ticked : Http.Router Unit Empty Db.NoCmd Empty Empty TickOp := Http.Router.of []

/-- A router that keeps no memory. -/
def plain : Http.Router Unit Empty Db.NoCmd Empty Empty := Http.Router.of []

/-- A name for a router's type that the receipt does not see through when it reads its memory. -/
def Hidden : Type 1 := Http.Router Unit Empty Db.NoCmd Empty Empty CountOp

/-- A router whose type is `Hidden`. -/
def hidden : Hidden := (Http.Router.of [] : Http.Router Unit Empty Db.NoCmd Empty Empty CountOp)

attribute [irreducible] Hidden

/-- The application's `main`: it reaches each router. -/
def start : List Unit :=
  [(fun _ => ()) counted, (fun _ => ()) flagged, (fun _ => ()) ticked, (fun _ => ()) plain,
    (fun _ => ()) hidden]

end LanesReach.Fixture.Memory
