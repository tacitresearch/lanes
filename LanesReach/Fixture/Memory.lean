import Lanes.Web.Http.Router.Endpoint
import Lanes.Model.Mem

/-! Routers that keep process memory, for the receipt's memory lines: one kept within by a theorem
of every configuration, by ones that take a hypothesis (one no configuration meets), by ones whose
memory takes its configuration through a subtype's value, a function or a beta-redex that drops it,
by one that takes a value of an empty type, and by one of a memory `main` does not start; one by a
theorem of one memory only, of two memories `main` starts; one of a memory `main` starts at two
configurations, and one two helpers start at a variable each; one kept by a theorem of the
memories a binder makes, by one of memories holding a state `main` starts none of, one under another name for the state it
starts, and one of a state its binder picks; one started through a helper of any
state; one started twice, once under another name for its operations, and one whose type names
them by that name; one started once through a function; one no theorem keeps that `main` starts at
two configurations; one under another name for no memory; one by a theorem whose memory `main` starts is not read; one by none; one whose type
does not reduce; and one that keeps none. -/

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

/-- **The count is kept within** when it goes up by one. -/
theorem counter_one_preserves (by_ : Nat) (_h : by_ = 1) : (counter by_).Preserves (fun _ => True) :=
  ⟨trivial, fun _ _ _ => trivial⟩

/-- A count that goes up by one, under a name for the subtype that says so. -/
abbrev OneStep := {n : Nat // n = 1}

/-- **The count is kept within** when it goes up by one, said by its configuration's type. -/
theorem counter_alias_preserves (by_ : OneStep) : (counter by_.val).Preserves (fun _ => True) :=
  ⟨trivial, fun _ _ _ => trivial⟩

/-- **The count is kept within** under a hypothesis no configuration meets: it says nothing. -/
theorem counter_vacuous_preserves (by_ : Nat) (h : False) :
    (counter by_).Preserves (fun _ => True) :=
  h.elim

/-- **The count is kept within**, of a configuration it names and drops. -/
theorem counter_dropped_preserves (by_ : Nat) :
    (counter ((fun _ => 1) by_)).Preserves (fun _ => True) :=
  ⟨trivial, fun _ _ _ => trivial⟩

/-- A step of one, whatever is asked. -/
def stepOf (_ : Nat) : Nat := 1

/-- **The count is kept within**, of a configuration it passes through a function. -/
theorem counter_through_preserves (by_ : Nat) :
    (counter (stepOf by_)).Preserves (fun _ => True) :=
  ⟨trivial, fun _ _ _ => trivial⟩

/-- **The count is kept within** given a value of a type that has none: it says nothing. -/
theorem counter_empty_preserves (by_ : Nat) (e : Empty) :
    (counter by_).Preserves (fun _ => True) :=
  e.elim

/-- **The count is kept within** given an instance no type has and a value it would make: it
says nothing. -/
theorem counter_instance_preserves (by_ : Nat) [Inhabited Empty] (e : Empty) :
    (counter by_).Preserves (fun _ => True) :=
  e.elim

/-- **A count a binder makes is kept within**, for a configuration of a type that has none: of
the memories that binder can be, not of every count. -/
theorem made_preserves (f : Empty → Mem CountOp Nat) (x : Empty) :
    (f x).Preserves (fun _ => True) :=
  x.elim

/-- **Every memory of a count's operations holding nothing is kept within**: of none `main`
starts, since the count it starts holds a number. -/
theorem unit_preserves (m : Mem CountOp Unit) : m.Preserves (fun _ => True) :=
  ⟨trivial, fun _ _ _ => trivial⟩

/-- A name for the number a count holds. -/
abbrev Count := Nat

/-- **Every memory of a count's operations holding a `Count` is kept within**: `main` starts one,
since a `Count` is a number. -/
theorem alias_state_preserves (m : Mem CountOp Count) : m.Preserves (fun _ => True) :=
  ⟨trivial, fun _ _ _ => trivial⟩

/-- **Every memory of a count's operations holding a number below `n` is kept within**: of a state
its binder picks. -/
theorem fin_preserves (n : Nat) (m : Mem CountOp (Fin n)) : m.Preserves (fun _ => True) :=
  ⟨trivial, fun _ _ _ => trivial⟩

/-- A count that goes up by two, which `main` names but does not start. -/
def doubled : Mem CountOp Nat :=
  { init := 0, step := fun n op => match op with | .incr => (n + 2, n + 2) }

/-- **The doubled count is kept within.** -/
theorem doubled_preserves : doubled.Preserves (fun _ => True) := ⟨trivial, fun _ _ _ => trivial⟩

/-- The operations of a flag. -/
inductive FlagOp : Type → Type where
  | set : FlagOp Unit
  | read : FlagOp Bool

/-- A flag, once set, stays set. -/
def flag : Mem FlagOp Bool :=
  { init := false, step := fun b op => match op with | .set => ((), true) | .read => (b, b) }

/-- **The flag is kept within**, of the one flag. -/
theorem flag_preserves : flag.Preserves (fun _ => True) := ⟨trivial, fun _ _ _ => trivial⟩

/-- A flag that is never set, which `main` starts beside `flag`. -/
def unset : Mem FlagOp Bool :=
  { init := false, step := fun b op => match op with | .set => ((), b) | .read => (b, b) }

/-- The operations of a gauge. -/
inductive GaugeOp : Type → Type where
  | read : GaugeOp Nat

/-- A gauge that reads `at_`. -/
def gauge (at_ : Nat) : Mem GaugeOp Nat :=
  { init := at_, step := fun n op => match op with | .read => (n, n) }

/-- **The gauge is kept within**, whatever it reads. -/
theorem gauge_preserves (at_ : Nat) : (gauge at_).Preserves (fun _ => True) :=
  ⟨trivial, fun _ _ _ => trivial⟩

/-- The operations of a level. -/
inductive LevelOp : Type → Type where
  | read : LevelOp Nat

/-- A level that reads `at_`. -/
def level (at_ : Nat) : Mem LevelOp Nat :=
  { init := at_, step := fun n op => match op with | .read => (n, n) }

/-- **The level is kept within**, whatever it reads. -/
theorem level_preserves (at_ : Nat) : (level at_).Preserves (fun _ => True) :=
  ⟨trivial, fun _ _ _ => trivial⟩

/-- One helper that starts a level at the configuration it is given. -/
def startLevel (at_ : Nat) : Mem.Held LevelOp := Mem.held (level at_)

/-- Another, written as the first is, which `main` gives another configuration. -/
def startLevelAgain (at_ : Nat) : Mem.Held LevelOp := Mem.held (level at_)

/-- The operations of a shade. -/
inductive ShadeOp : Type → Type where
  | read : ShadeOp Nat

/-- A shade. -/
def shade : Mem ShadeOp Nat :=
  { init := 0, step := fun n op => match op with | .read => (n, n) }

/-- **Every memory of a shade's operations holding nothing is kept within.** -/
theorem shade_unit_preserves (m : Mem ShadeOp Unit) : m.Preserves (fun _ => True) :=
  ⟨trivial, fun _ _ _ => trivial⟩

/-- A helper that starts a memory of a shade's operations holding any state. -/
def startShade {M : Type} (m : Mem ShadeOp M) : Mem.Held ShadeOp := Mem.held m

/-- The operations of a tally. -/
inductive TallyOp : Type → Type where
  | read : TallyOp Nat

/-- Another name for them. -/
abbrev TallyAlias := TallyOp

/-- A tally. -/
def tally : Mem TallyOp Nat :=
  { init := 0, step := fun n op => match op with | .read => (n, n) }

/-- A tally of the operations under their other name, which `main` starts beside `tally`. -/
def tallyAlias : Mem TallyAlias Nat :=
  { init := 1, step := fun n op => match op with | .read => (n, n) }

/-- **The tally is kept within.** -/
theorem tally_preserves : tally.Preserves (fun _ => True) := ⟨trivial, fun _ _ _ => trivial⟩

/-- **The tally under the other name is kept within.** -/
theorem tallyAlias_preserves : tallyAlias.Preserves (fun _ => True) := ⟨trivial, fun _ _ _ => trivial⟩

/-- The operations of a pile. -/
inductive PileOp : Type → Type where
  | read : PileOp Nat

/-- A pile, which `main` starts once in full and once through a function. -/
def pile : Mem PileOp Nat :=
  { init := 0, step := fun n op => match op with | .read => (n, n) }

/-- **The pile is kept within.** -/
theorem pile_preserves : pile.Preserves (fun _ => True) := ⟨trivial, fun _ _ _ => trivial⟩

/-- A start of a pile not applied to it, which `main` does not reach: read alone. -/
def pileStarts : List (Mem.Held PileOp) := [pile].map (@Mem.held PileOp Nat)

/-- What starts a pile through a start of any memory. -/
def bareStart (start : {Op : Type → Type} → {M : Type} → Mem Op M → Mem.Held Op) :
    List (Mem.Held PileOp) :=
  [start pile]

/-- `bareStart` given `Mem.held` itself, applied to nothing, which `main` does not reach: read
alone. -/
def bareStarts : List (Mem.Held PileOp) := bareStart @Mem.held

/-- The operations of a knot no theorem keeps, which `main` starts at two configurations. -/
inductive KnotOp : Type → Type where
  | pull : KnotOp Nat

/-- A knot. -/
def knot (n : Nat) : Mem KnotOp Nat :=
  { init := n, step := fun k op => match op with | .pull => (k, k) }

/-- Another name for no memory. -/
abbrev NoMemory := Mem.None

/-- The operations of a clock no theorem keeps. -/
inductive TickOp : Type → Type where
  | tick : TickOp Nat

/-- The operations of a clock that `main` does not start by `Mem.held`. -/
inductive TimeOp : Type → Type where
  | now : TimeOp Nat

/-- A clock. -/
def clock : Mem TimeOp Nat :=
  { init := 0, step := fun n op => match op with | .now => (n, n + 1) }

/-- **The clock is kept within.** -/
theorem clock_preserves : clock.Preserves (fun _ => True) := ⟨trivial, fun _ _ _ => trivial⟩

/-- A router whose memory a theorem of every configuration keeps. -/
def counted : Http.Router Unit Empty Db.NoCmd Empty Empty CountOp := Http.Router.of []

/-- A router whose memory `main` starts at two configurations. -/
def gauged : Http.Router Unit Empty Db.NoCmd Empty Empty GaugeOp := Http.Router.of []

/-- A router whose memory two helpers start, each at the configuration it is given. -/
def leveled : Http.Router Unit Empty Db.NoCmd Empty Empty LevelOp := Http.Router.of []

/-- A router whose memory `main` starts through a helper of any state. -/
def shaded : Http.Router Unit Empty Db.NoCmd Empty Empty ShadeOp := Http.Router.of []

/-- A router whose memory `main` starts twice, once under another name for its operations. -/
def tallied : Http.Router Unit Empty Db.NoCmd Empty Empty TallyOp := Http.Router.of []

/-- A router whose memory `main` starts once through a function. -/
def piled : Http.Router Unit Empty Db.NoCmd Empty Empty PileOp := Http.Router.of []

/-- A router whose memory a theorem of one memory only keeps. -/
def flagged : Http.Router Unit Empty Db.NoCmd Empty Empty FlagOp := Http.Router.of []

/-- A router whose memory a theorem keeps, of a memory `main` does not start by `Mem.held`. -/
def timed : Http.Router Unit Empty Db.NoCmd Empty Empty TimeOp := Http.Router.of []

/-- A router whose memory no theorem keeps. -/
def ticked : Http.Router Unit Empty Db.NoCmd Empty Empty TickOp := Http.Router.of []

/-- A router whose memory no theorem keeps, which `main` starts at two configurations. -/
def knotted : Http.Router Unit Empty Db.NoCmd Empty Empty KnotOp := Http.Router.of []

/-- A router whose operations are named by another name, whose stores are theirs. -/
def renamed : Http.Router Unit Empty Db.NoCmd Empty Empty TallyAlias := Http.Router.of []

/-- A router that keeps no memory, under another name for none. -/
def quiet : Http.Router Unit Empty Db.NoCmd Empty Empty NoMemory := Http.Router.of []

/-- A router that keeps no memory. -/
def plain : Http.Router Unit Empty Db.NoCmd Empty Empty := Http.Router.of []

/-- A name for a router's type that the receipt does not see through when it reads its memory. -/
def Hidden : Type 1 := Http.Router Unit Empty Db.NoCmd Empty Empty CountOp

/-- A router whose type is `Hidden`. -/
def hidden : Hidden := (Http.Router.of [] : Http.Router Unit Empty Db.NoCmd Empty Empty CountOp)

attribute [irreducible] Hidden

/-- The application's `main`: it reaches each router, starts the count that goes up by one and
both flags, and names the doubled count and the clock without starting them. -/
def start : List Unit :=
  [(fun _ => ()) counted, (fun _ => ()) flagged, (fun _ => ()) ticked, (fun _ => ()) plain,
    (fun _ => ()) hidden, (fun _ => ()) timed, (fun _ => ()) (Mem.held (counter 1)),
    (fun _ => ()) (Mem.held flag), (fun _ => ()) (Mem.held unset), (fun _ => ()) doubled,
    (fun _ => ()) clock, (fun _ => ()) gauged, (fun _ => ()) (Mem.held (gauge 1)),
    (fun _ => ()) (Mem.held (gauge 100)), (fun _ => ()) leveled, (fun _ => ()) (startLevel 1),
    (fun _ => ()) (startLevelAgain 2), (fun _ => ()) shaded, (fun _ => ()) (startShade shade),
    (fun _ => ()) tallied, (fun _ => ()) (Mem.held tally), (fun _ => ()) (Mem.held tallyAlias),
    (fun _ => ()) piled, (fun _ => ()) (Mem.held pile), (fun _ => ()) ([pile].map Mem.held),
    (fun _ => ()) knotted, (fun _ => ()) (Mem.held (knot 1)), (fun _ => ()) (Mem.held (knot 2)),
    (fun _ => ()) renamed, (fun _ => ()) quiet]

end LanesReach.Fixture.Memory
