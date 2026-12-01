/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.Search

/-!
# Lasso search: fair runs that wait forever

The liveness half of the checker. A leads-to says that whenever `p` holds, `q` holds then or
later, in every fair run. A counterexample is a lasso: a path from an initial state to a state
where `p` holds and `q` does not, then a cycle repeated forever on which `q` never holds. The
cycle must be fair: an obligation due at every state of the cycle, and never restarted by a
step of it, is taken by a step of it. An empty cycle stutters, which is fair only where nothing
is due.

Fairness is weak and per obligation, as `System.Run.Fair` states it. Under weak fairness a
strongly connected component of the states where `q` fails holds a fair cycle exactly when the
cycle through all of its edges is fair: a larger cycle meets every obligation a smaller one
does. So one pass of Tarjan's algorithm over those states decides it, with no nested search.

The search finds a lasso, and reports it only after `Lasso.check` accepts it. `check` is the
whole claim, and `Lanes.Check.LassoSound` proves it: a lasso it accepts, of a model whose `==` is
equality, unrolls into an infinite fair run that violates the leads-to.
-/

@[expose] public section

namespace Lanes.Check

/-- What a fair run owes: the obligations due in a state, whether taking a label meets one, and
whether taking a label from a state starts its wait again, as arming a timer does. -/
structure Fairness (S L O : Type) where
  due : S → List O
  takes : L → O → Bool
  restarts : S → L → O → Bool := fun _ _ _ => false

/-- No obligations: every cycle is fair. -/
def Fairness.none {S L : Type} : Fairness S L Unit where
  due _ := []
  takes _ _ := false

/-- `p` leads to `q`: in every fair run, a state where `p` holds is followed, there or later, by
one where `q` holds. -/
structure LeadsTo (S : Type) where
  name : String
  p : S → Bool
  q : S → Bool

/-- A run that waits forever: `stem` from an initial state, with `p` and not `q` at its position
`trigger`, then `loop`, from the last state of `stem` back to it, repeated forever. An empty
`loop` stutters. -/
structure Lasso (S L : Type) where
  stem : Trace S L
  trigger : Nat
  loop : List (L × S)

/-- The state at position `i` of the path from `s` through `steps`. -/
def pathAt {S L : Type} (s : S) (steps : List (L × S)) (i : Nat) : S :=
  ((s :: steps.map (·.2))[i]?).getD s

namespace Fairness

variable {S L O : Type} [BEq O]

/-- The obligations a cycle from `c` through `loop` leaves unmet: due at each state it takes a
step from, and neither taken nor restarted by any of its steps. -/
def unmet (f : Fairness S L O) (c : S) (loop : List (L × S)) : List O :=
  (f.due c).filter fun o =>
    (List.range loop.length).all (fun i => (f.due (pathAt c loop i)).contains o)
      && !(List.range loop.length).any fun i =>
        (loop[i]?).any fun step => f.takes step.1 o || f.restarts (pathAt c loop i) step.1 o

end Fairness

namespace Lasso

variable {S L : Type}

/-- Each step is a transition of the model from the state before it. -/
def isPath [BEq S] [BEq L] (m : Model S L) : S → List (L × S) → Bool
  | _, [] => true
  | s, (l, s') :: rest => (m.next s).any (fun x => x.1 == l && x.2 == s') && isPath m s' rest

/-- Whether `x` is a fair run of `m` that violates `prop`: a path from an initial state, with `p`
at its trigger and `q` false from there on, a loop that returns to where it starts, and no
obligation the loop leaves unmet. -/
def check {O : Type} [BEq S] [BEq L] [BEq O] (m : Model S L) (f : Fairness S L O)
    (prop : LeadsTo S) (x : Lasso S L) : Bool :=
  let stemAt := pathAt x.stem.init x.stem.steps
  m.init.any (· == x.stem.init) && isPath m x.stem.init x.stem.steps
    && isPath m x.stem.last x.loop
    && (x.loop.getLast?.all fun step => step.2 == x.stem.last)
    && prop.p (stemAt x.trigger) && decide (x.trigger ≤ x.stem.steps.length)
    && (List.range (x.stem.steps.length + 1)).all (fun k => decide (k < x.trigger) || !prop.q (stemAt k))
    && (List.range x.loop.length).all (fun j => !prop.q (pathAt x.stem.last x.loop j))
    && (f.unmet x.stem.last x.loop).isEmpty

def map {S' : Type} (g : S → S') (x : Lasso S L) : Lasso S' L where
  stem := { init := g x.stem.init, steps := x.stem.steps.map fun (l, s) => (l, g s) }
  trigger := x.trigger
  loop := x.loop.map fun (l, s) => (l, g s)

end Lasso

/-- Why a liveness check failed: a fair run that waits forever, a lasso the search built that
`Lasso.check` refused (a bug in the search, never a pass), or leads-to properties whose `p`
held in no state explored, so that the check says nothing. -/
inductive LiveFailure (S L : Type) where
  | starved (property : String) (lasso : Lasso S L)
  | unchecked (property : String)
  | unreached (properties : List String)

/-- What a liveness search found. A pass covers every fair run only when `complete` is true. -/
structure LiveReport (S L : Type) where
  failure : Option (LiveFailure S L)
  states : Nat
  transitions : Nat
  /-- Whether every reachable state within the constraint was explored. -/
  complete : Bool

namespace LiveReport

variable {S L : Type}

def verdict (r : LiveReport S L) : Verdict :=
  if r.failure.isSome then .failed else if r.complete then .complete else .bounded

def ok (r : LiveReport S L) : Bool :=
  r.verdict == .complete

def map {S' : Type} (g : S → S') (r : LiveReport S L) : LiveReport S' L :=
  { r with
    failure := r.failure.map fun
      | .starved p x => .starved p (x.map g)
      | .unchecked p => .unchecked p
      | .unreached ps => .unreached ps }

def render (showState : S → String) (showLabel : L → String) (r : LiveReport S L) : String :=
  let verdict := match r.failure with
    | none =>
      if r.complete then ["PASS (complete): no fair run of the instance waits forever"]
      else ["PASS (bounded): the search hit a bound, so only part of the state space is covered"]
    | some (.starved p x) =>
      let stem := x.stem.steps.zipIdx.map fun ((l, _), k) =>
        s!"  {k + 1}. {showLabel l}{if k + 1 == x.trigger then "   <- waits from here" else ""}"
      let loop := x.loop.zipIdx.map fun ((l, _), k) => s!"  {k + 1}. {showLabel l}"
      [s!"FAIL: \"{p}\" waits forever in a fair run: {x.stem.steps.length} steps, then a loop of \
          {x.loop.length}"]
        ++ (if x.trigger == 0 then ["  waits from the initial state"] else []) ++ stem
        ++ [if x.loop.isEmpty then "  then nothing is due, and nothing happens, forever"
            else "  then forever:"] ++ loop ++ ["  state the loop starts from:", showState x.stem.last]
    | some (.unchecked p) =>
      [s!"FAIL: the search built a lasso for \"{p}\" that `Lasso.check` refuses: a bug in the search"]
    | some (.unreached ps) =>
      [s!"FAIL: never reached: {", ".intercalate (ps.map fun p => s!"\"{p}\"")}",
       "  A leads-to whose `p` holds in no state is vacuous, or the instance is too small."]
  "\n".intercalate (verdict ++ [s!"states: {r.states}, transitions: {r.transitions}"])

end LiveReport

/-- The states of a model reached breadth-first, each stored once, with its transitions to
stored states by index and the transition that first reached it. -/
structure Graph (S L : Type) where
  states : Array S := #[]
  edges : Array (List (L × Nat)) := #[]
  parent : Array (Option (Nat × L)) := #[]
  depth : Array Nat := #[]
  complete : Bool := true
  transitions : Nat := 0

namespace Graph

variable {S L : Type}

/-- The index of `s` in the graph, storing it if it is new and there is room. -/
def store [BEq S] [Hashable S] (index : Std.HashMap (Hashed S) Nat) (maxStates : Nat)
    (s : S) (parent : Option (Nat × L)) (depth : Nat) (g : Graph S L) :
    Option Nat × Std.HashMap (Hashed S) Nat × Graph S L :=
  let h := Hashed.of s
  match index.get? h with
  | some k => (some k, index, g)
  | none =>
    if g.states.size ≥ maxStates then (none, index, { g with complete := false })
    else
      let k := g.states.size
      (some k, index.insert h k,
        { g with states := g.states.push s, edges := g.edges.push [], parent := g.parent.push parent
                 depth := g.depth.push depth })

/-- Explore `m` breadth-first within the bounds of `opts`. -/
def explore [BEq S] [Hashable S] (m : Model S L) (opts : Options S) : Graph S L := Id.run do
  let mut index : Std.HashMap (Hashed S) Nat := {}
  let mut g : Graph S L := {}
  for s in m.init do
    if opts.constraint s then
      let (_, index', g') := g.store index opts.maxStates s none 0
      index := index'
      g := g'
  for k in [0:opts.maxStates] do
    match g.states[k]?, g.depth[k]? with
    | some s, some d =>
      if opts.maxDepth.any (d ≥ ·) then
        g := { g with complete := false }
      else
        let mut out : List (L × Nat) := []
        for (l, s') in m.next s do
          if opts.constraint s' then
            g := { g with transitions := g.transitions + 1 }
            let (k', index', g') := g.store index opts.maxStates s' (some (k, l)) (d + 1)
            index := index'
            g := g'
            if let some k' := k' then out := (l, k') :: out
        g := { g with edges := g.edges.set! k out.reverse }
    | _, _ => break
  return g

/-- The transitions from the stored state `k` to stored states `keep` holds. -/
def edgesIn (g : Graph S L) (keep : Array Bool) (k : Nat) : List (L × Nat) :=
  (g.edges[k]?.getD []).filter fun (_, k') => keep[k']?.getD false

/-- The steps back from `k` to a root along `parent`, oldest first, and the root. -/
def pathTo (parent : Array (Option (Nat × L))) (k : Nat) : List (L × Nat) × Nat := Id.run do
  let mut steps : List (L × Nat) := []
  let mut cur := k
  for _ in [0:parent.size] do
    match parent[cur]? with
    | some (some (k', l)) =>
      steps := (l, cur) :: steps
      cur := k'
    | _ => break
  return (steps, cur)

/-- The states of `keep` reached from `roots` through states of `keep`, breadth-first, each with
the transition that first reached it, in the order reached. -/
def reach (g : Graph S L) (keep : Array Bool) (roots : List Nat) :
    Array Bool × Array (Option (Nat × L)) × Array Nat := Id.run do
  let n := g.states.size
  let mut seen := Array.replicate n false
  let mut parent : Array (Option (Nat × L)) := Array.replicate n none
  let mut order : Array Nat := #[]
  for r in roots do
    if keep[r]?.getD false && !(seen[r]?.getD true) then
      seen := seen.set! r true
      order := order.push r
  for k in [0:n] do
    match order[k]? with
    | none => break
    | some u =>
      for (l, v) in g.edgesIn keep u do
        if !(seen[v]?.getD true) then
          seen := seen.set! v true
          parent := parent.set! v (some (u, l))
          order := order.push v
  return (seen, parent, order)

/-- A shortest path from `src` through states of `keep` to one where `goal` holds. -/
def pathWithin (g : Graph S L) (keep : Array Bool) (src : Nat) (goal : Nat → Bool) :
    Option (List (L × Nat)) :=
  if goal src then some []
  else
    let (_, parent, order) := g.reach keep [src]
    (order.toList.find? goal).map fun k => (pathTo parent k).1

/-- The strongly connected components of the states `keep` holds, by Tarjan's algorithm with an
explicit stack. `false` if its fuel ran out, which a graph of this size never makes it do. -/
def components (g : Graph S L) (keep : Array Bool) : Array (Array Nat) × Bool := Id.run do
  let n := g.states.size
  let mut index : Array (Option Nat) := Array.replicate n none
  let mut low : Array Nat := Array.replicate n 0
  let mut onStack : Array Bool := Array.replicate n false
  let mut stack : List Nat := []
  let mut calls : List (Nat × List Nat) := []
  let mut counter := 0
  let mut found : Array (Array Nat) := #[]
  let mut fuel := 2 * n + g.transitions + 1
  for v in [0:n] do
    if keep[v]?.getD false && (index[v]?.getD none).isNone then
      index := index.set! v (some counter)
      low := low.set! v counter
      counter := counter + 1
      stack := v :: stack
      onStack := onStack.set! v true
      calls := [(v, (g.edgesIn keep v).map (·.2))]
      for _ in [0:fuel] do
        fuel := fuel - 1
        match calls with
        | [] => break
        | (u, w :: rest) :: up =>
          calls := (u, rest) :: up
          match index[w]?.getD none with
          | none =>
            index := index.set! w (some counter)
            low := low.set! w counter
            counter := counter + 1
            stack := w :: stack
            onStack := onStack.set! w true
            calls := (w, (g.edgesIn keep w).map (·.2)) :: calls
          | some iw =>
            if onStack[w]?.getD false then low := low.set! u (min (low[u]?.getD 0) iw)
        | (u, []) :: up =>
          calls := up
          let lu := low[u]?.getD 0
          if some lu == index[u]?.getD none then
            let mut comp : Array Nat := #[]
            for _ in [0:n] do
              match stack with
              | [] => break
              | x :: rest =>
                stack := rest
                onStack := onStack.set! x false
                comp := comp.push x
                if x == u then break
            found := found.push comp
          match up with
          | (p, _) :: _ => low := low.set! p (min (low[p]?.getD 0) lu)
          | [] => pure ()
      if !calls.isEmpty then return (found, false)
  return (found, true)

end Graph

namespace Lasso

variable {S L O : Type} [BEq O]

/-- Whether the component `comp` holds a fair cycle: each obligation due at all of its states is
taken or restarted by one of its transitions. -/
def fairComponent (g : Graph S L) (f : Fairness S L O) (inComp : Array Bool) (comp : Array Nat) :
    Bool :=
  let due := fun k => (g.states[k]?.map f.due).getD []
  match comp[0]? with
  | none => false
  | some c =>
    (due c).all fun o =>
      !(comp.all fun k => (due k).contains o)
        || comp.any fun k => (g.edgesIn inComp k).any fun (l, _) =>
          f.takes l o || (g.states[k]?.any fun s => f.restarts s l o)

/-- The states of a path of indices. -/
def resolve (g : Graph S L) (path : List (L × Nat)) : List (L × S) :=
  path.filterMap fun (l, k) => g.states[k]?.map (l, ·)

/-- A fair cycle from `c` within the component `inComp` marks, grown from the empty one: while an
obligation is unmet, go to a state where it is not due or to a transition that takes or
restarts it, and come back. Each round meets one more obligation due at `c`. -/
def fairLoop (g : Graph S L) (f : Fairness S L O) (inComp : Array Bool) (c : Nat) :
    List (L × Nat) := Id.run do
  let due := fun k => (g.states[k]?.map f.due).getD []
  let meets := fun o k => (g.edgesIn inComp k).find? fun (l, _) =>
    f.takes l o || (g.states[k]?.any fun s => f.restarts s l o)
  let mut loop : List (L × Nat) := []
  for _ in [0:(due c).length + 1] do
    match g.states[c]? with
    | none => break
    | some s =>
      match (f.unmet s (resolve g loop)).head? with
      | none => break
      | some o =>
        let goal := fun k => !(due k).contains o || (meets o k).isSome
        match g.pathWithin inComp c goal with
        | none => break
        | some there =>
          let u := (there.getLast?.map (·.2)).getD c
          let step := if (due u).contains o then (meets o u).toList else []
          let w := (step.head?.map (·.2)).getD u
          match g.pathWithin inComp w (· == c) with
          | none => break
          | some back => loop := loop ++ there ++ step ++ back
  return loop

end Lasso

variable {S L O : Type} [BEq S] [Hashable S] [BEq L] [BEq O]

/-- A lasso that violates `prop` in the explored graph, if one is there: the states where `q`
fails reached from one where `p` holds, their components, and the first fair one, entered at
its state reached first. -/
def findLasso (g : Graph S L) (f : Fairness S L O) (prop : LeadsTo S) :
    Option (Lasso S L) × Bool := Id.run do
  let notQ := g.states.map (!prop.q ·)
  let roots := (List.range g.states.size).filter fun k => g.states[k]?.any prop.p
  let (waiting, rparent, order) := g.reach notQ roots
  let (comps, finished) := g.components waiting
  let rank := order.zipIdx.foldl (fun r (k, i) => r.set! k i) (Array.replicate g.states.size 0)
  let mut best : Option (Nat × Array Nat) := none
  for comp in comps do
    let inComp := comp.foldl (fun a k => a.set! k true) (Array.replicate g.states.size false)
    if Lasso.fairComponent g f inComp comp then
      let entry := comp.foldl (fun e k => if rank[k]?.getD 0 < rank[e]?.getD 0 then k else e)
        (comp[0]?.getD 0)
      if best.all fun (b, _) => rank[entry]?.getD 0 < rank[b]?.getD 0 then
        best := some (entry, comp)
  match best with
  | none => return (none, finished)
  | some (c, comp) =>
    let inComp := comp.foldl (fun a k => a.set! k true) (Array.replicate g.states.size false)
    let (wait, root) := Graph.pathTo rparent c
    let (lead, init) := Graph.pathTo g.parent root
    match g.states[init]? with
    | none => return (none, finished)
    | some s₀ =>
      let stem : Trace S L := { init := s₀, steps := Lasso.resolve g (lead ++ wait) }
      let states := s₀ :: stem.steps.map (·.2)
      let waits := fun i => states[i]?.any prop.p && (states.drop i).all (!prop.q ·)
      let x : Lasso S L :=
        { stem, trigger := ((List.range states.length).find? waits).getD lead.length
          loop := Lasso.resolve g (Lasso.fairLoop g f inComp c) }
      return (some x, finished)

/--
Explore `m` and check each leads-to under the fairness `f`.

A failure is a lasso `Lasso.check` accepts, for the first property that has one. A bound cuts a
pass short: a cycle among the states explored is still a real cycle, but a
cycle beyond them is not seen.
-/
def live (m : Model S L) (f : Fairness S L O) (props : List (LeadsTo S)) (opts : Options S := {}) :
    LiveReport S L :=
  let g := Graph.explore m opts
  let found := props.map fun prop => (prop, findLasso g f prop)
  let vacuous := props.filter fun prop => !g.states.any prop.p
  let failure := match found.findSome? fun (prop, x, _) => x.map (prop, ·) with
    | some (prop, x) => some (if x.check m f prop then .starved prop.name x else .unchecked prop.name)
    | none => if vacuous.isEmpty then none else some (.unreached (vacuous.map (·.name)))
  { failure, states := g.states.size, transitions := g.transitions
    complete := g.complete && found.all (·.2.2) }

end Lanes.Check
