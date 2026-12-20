/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Testing.Run
public import Lanes.Db.Invariant
public import Lanes.Data.Sample
public import Std.Data.HashSet

/-! An invariant as a list of `Db.Invariant`s, and what a search for a step that breaks it says: a counterexample, none within its bounds, or a bound hit. -/

@[expose] public section

namespace Lanes.Find

/-- Every invariant of the list holds. -/
def All {S : Type} (cs : List (Db.Invariant S)) (s : S) : Prop := ∀ c ∈ cs, c.holds s

instance {S : Type} (cs : List (Db.Invariant S)) : DecidablePred (All cs) :=
  fun s => inferInstanceAs (Decidable (∀ c ∈ cs, c.holds s))

/-- The names of the invariants that fail. -/
def broken {S : Type} (cs : List (Db.Invariant S)) (s : S) : List String :=
  (cs.filter fun c => decide ¬ c.holds s).map (·.name)

/-- The steps of one kind tried from a state in which the invariant held, those that happened (a
transaction that aborts is a step that did not), and those that changed the state. -/
structure Count where
  kind : String
  /-- A kind that changes nothing. -/
  reads : Bool := false
  tried : Nat := 0
  happened : Nat := 0
  changed : Nat := 0
  deriving Repr

/-- What a search has done. -/
structure Tally (C : Type u) where
  found : Option C := none
  stopped : Bool := false
  work : Nat := 0
  states : Nat := 0
  satisfied : Nat := 0
  kinds : List Count

namespace Tally

variable {C : Type u}

def over (t : Tally C) : Bool := t.found.isSome || t.stopped

/-- One more piece of work, or the bound hit. -/
def spend (t : Tally C) (work_max : Nat) : Tally C :=
  if t.work < work_max then { t with work := t.work + 1 } else { t with stopped := true }

def count (t : Tally C) (kind : String) (happened changed : Bool) : Tally C :=
  { t with
    kinds := t.kinds.map fun k =>
      if k.kind == kind then
        { k with tried := k.tried + 1, happened := k.happened + happened.toNat
                 changed := k.changed + changed.toNat }
      else k }

/-- The kinds of which no step happened, or none changed the state and some should: the search
says nothing of them. -/
def idle (t : Tally C) : List String :=
  (t.kinds.filter fun k => k.happened == 0 || (k.changed == 0 && !k.reads)).map (·.kind)

/-- A search that found nothing passes only if it ended and a step of each kind happened. -/
def status (t : Tally C) : Testing.Status :=
  if t.found.isSome || !t.idle.isEmpty then .failed
  else if t.stopped then .bounded else .passed

end Tally

/-- The first of each value, in a time linear in the list's length: a harvest names many. -/
def dedup {α : Type} [BEq α] [Hashable α] (xs : List α) : List α :=
  (xs.foldl (init := (({} : Std.HashSet α), ([] : List α))) fun (seen, kept) x =>
    if seen.contains x then (seen, kept) else (seen.insert x, x :: kept)).2.reverse

/-- A fold over a tally that ends neither found nor stopped began so, and each of its items was
taken from a tally that was neither. -/
theorem foldl_over {α : Type u} {β : Type v} {f : Tally β → α → Tally β}
    (hf : ∀ t a, (f t a).over = false → t.over = false) {as : List α} {t : Tally β}
    (h : (as.foldl f t).over = false) :
    t.over = false ∧ ∀ a ∈ as, ∃ t', (f t' a).over = false := by
  induction as generalizing t with
  | nil => exact ⟨h, by simp⟩
  | cons a as ih =>
    obtain ⟨ht, hrest⟩ := ih (t := f t a) h
    refine ⟨hf t a ht, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨t, ht⟩
    · exact hrest b hb

/-- A counterexample in text, as a report prints it. -/
structure Shown where
  before : List String
  step : String
  ops : List String
  after : List String
  broken : List String

namespace Shown

def lines (s : Shown) : List String :=
  let block (title : String) (ls : List String) :=
    if ls.isEmpty then [s!"{title}: nothing"] else s!"{title}:" :: ls.map ("  " ++ ·)
  block "before" s.before ++ [s!"step: {s.step}"]
    ++ (if s.ops.isEmpty then [] else block "it did" s.ops)
    ++ block "after" s.after ++ s.broken.map (s!"broken: {·}")

def toJson (s : Shown) : Json :=
  let strs (ls : List String) : Json := .arr (ls.map .str).toArray
  .obj #[("before", strs s.before), ("step", .str s.step), ("ops", strs s.ops),
    ("after", strs s.after), ("broken", strs s.broken)]

end Shown

/-- A report of a search: the same fields as text and as JSON. `bounds` repeats the run. -/
structure Report where
  found : Option Shown
  status : Testing.Status
  idle : List String
  stopped : Bool
  work : Nat
  states : Nat
  satisfied : Nat
  kinds : List Count
  bounds : List (String × String)

def Tally.report {C : Type u} (t : Tally C) (shown : C → Shown) (bounds : List (String × String)) :
    Report :=
  { t with found := t.found.map shown, status := t.status, idle := t.idle, bounds }

namespace Report

def verdict (r : Report) : String :=
  if r.found.isSome then "counterexample"
  else if !r.idle.isEmpty then "vacuous"
  else match r.status with
    | .passed => "none"
    | _ => "bound hit"

def render (r : Report) : String :=
  let head := match r.found with
    | some s => s.lines
    | none =>
      if !r.idle.isEmpty then
        [s!"this search shows nothing: no step happened, or none changed the state, of \
          {", ".intercalate r.idle}{if r.stopped then " before the bound on work was hit" else ""}"]
      else if r.verdict == "none" then ["no counterexample within these bounds"]
      else ["no counterexample before the bound on work was hit"]
  let counts := r.kinds.map fun k => s!"{k.kind} {k.tried}/{k.happened}/{k.changed}"
  "\n".intercalate (head ++
    [s!"states: {r.states}, {r.satisfied} satisfied the invariant; work: {r.work}",
     s!"tried/happened/changed the state: {", ".intercalate counts}"]
    ++ ["bounds: " ++ ", ".intercalate (r.bounds.map fun (n, v) => s!"{n} {v}")])

def toJson (r : Report) : Json :=
  let nat (n : Nat) : Json := .num n
  .obj #[("verdict", .str r.verdict), ("counterexample", (r.found.map (·.toJson)).getD .null),
    ("bound hit", .bool r.stopped), ("idle", .arr (r.idle.map .str).toArray), ("states", nat r.states),
    ("satisfied", nat r.satisfied), ("work", nat r.work),
    ("kinds", .arr (r.kinds.map fun k => Json.obj #[("kind", .str k.kind), ("tried", nat k.tried),
      ("happened", nat k.happened), ("changed", nat k.changed)]).toArray),
    ("bounds", .obj (r.bounds.map fun (n, v) => (n, Json.str v)).toArray)]

/-- The search as a result of `lake test`. Its report is printed unless it passed. -/
def result (r : Report) (name : String) : Testing.Result :=
  { name, kind := .check, status := r.status
    detail := if r.status = .passed then "" else r.render, data := r.toJson }

end Report

/-- The bounds of a search: the most rows in a database (`none` for a transition search, which has
no rows) and the most work. -/
structure Bounds where
  rows_max : Option Nat := none
  work_max : Nat
  deriving DecidableEq, Repr

/-- Whether either bound is below the other's. -/
def Bounds.below (b declared : Bounds) : Bool :=
  b.work_max < declared.work_max || match b.rows_max, declared.rows_max with
    | some r, some d => r < d
    | _, _ => false

/-- A search an application declares: an invariant of its handler or of a transition system, with
the bounds `lake test` runs it at. -/
structure Search where
  name : String
  bounds : Bounds
  run : Bounds → Report

/-- The search at bounds `b`, as a result with its report printed whatever it says. Below its
declared bounds it is not a pass of the search its name declares: a pass there is bounded. -/
def Search.resultAt (s : Search) (b : Bounds) : Testing.Result :=
  let report := s.run b
  let r := { report.result s.name with detail := report.render }
  if b.below s.bounds && r.status == .passed then
    { r with status := .bounded, detail := s!"below the declared bounds, so not a pass\n{r.detail}" }
  else r

/-- The search at its own bounds, as a result of `lake test`. -/
def Search.result (s : Search) : Testing.Result := (s.run s.bounds).result s.name

/-- The searches at their own bounds, as a step of `Testing.run`: each runs at its turn. -/
def _root_.Lanes.Testing.Step.searches (searches : List Search) : Testing.Step :=
  ⟨searches.mapM fun s => return s.result⟩

/-- What `find` was asked: the searches by name (all when none is named), and bounds in place of
theirs. -/
structure Asked where
  names : List String := []
  rows_max : Option Nat := none
  work_max : Option Nat := none
  deriving DecidableEq, Repr

def usage : String := "usage: find [name…] [--rows N] [--work N] [--json]; --rows is for a handler's search"

/-- The arguments after `find`. -/
def parse : List String → Except String Asked
  | [] => .ok {}
  | "--json" :: rest => parse rest
  | "--rows" :: n :: rest => do
    let some n := n.toNat? | .error s!"--rows takes a number, not {n}"
    return { ← parse rest with rows_max := some n }
  | "--work" :: n :: rest => do
    let some n := n.toNat? | .error s!"--work takes a number, not {n}"
    return { ← parse rest with work_max := some n }
  | ["--rows"] => .error "--rows takes a number"
  | ["--work"] => .error "--work takes a number"
  | name :: rest => do
    if name.startsWith "--" then .error s!"{name} is not an option of find"
    let a ← parse rest
    return { a with names := name :: a.names }

/-- The searches asked for, at the bounds asked for, or an error: no search declared, two of one
name, a name not declared, or rows asked of a transition search. -/
def Asked.select (a : Asked) (searches : List Search) : Except String (List (Search × Bounds)) := do
  if searches.isEmpty then .error "no search is declared"
  let names := searches.map (·.name)
  if names.eraseDups.length != names.length then .error "two searches have one name"
  let unknown := a.names.filter fun n => !names.contains n
  unless unknown.isEmpty do
    .error s!"no search is named {", ".intercalate unknown}; the searches are: {"; ".intercalate names}"
  let chosen := if a.names.isEmpty then searches else searches.filter fun s => a.names.contains s.name
  if a.rows_max.isSome then
    if let some s := chosen.find? (·.bounds.rows_max.isNone) then
      .error s!"--rows: {s.name} is a transition search, which has no rows"
  return chosen.map fun s =>
    (s, Bounds.mk (a.rows_max <|> s.bounds.rows_max) (a.work_max.getD s.bounds.work_max))

/-- The results of `find` with these arguments after it: each search's report whatever it
says, or a failure saying why the arguments are refused. -/
def outcome (rest : List String) (searches : List Search) : List Testing.Result :=
  match (parse rest).bind (·.select searches) with
  | .error e => [.ofBool .test "find" false s!"{e}\n{usage}"]
  | .ok chosen => chosen.map fun (s, b) => s.resultAt b

/-- A test program's arguments `find [name…] [--rows N] [--work N]`: the searches alone, through
`Testing.report`: 1 on a counterexample or arguments refused, 2 on a bound hit or bounds below
the declared ones. Any other arguments are not this command's. -/
def command (args : List String) (searches : List Search) : Option (IO UInt32) :=
  match args.filter (· != "--json") with
  | "find" :: rest => some (Testing.report args (outcome rest searches))
  | _ => none

end Lanes.Find
