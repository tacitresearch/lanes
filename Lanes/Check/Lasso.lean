/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.Search

/-! The lasso search: fair runs in which a leads-to never comes true, each checked by `Lasso.check`. -/

@[expose] public section

namespace Lanes.Check

/-- What a fair run owes: the obligations due in a state, whether taking a label meets one, and
whether taking a label from a state starts its wait again, as arming a timer does. -/
structure Fairness (S L O : Type) where
  due : S → List O
  takes : L → O → Bool
  restarts : S → L → O → Bool := fun _ _ _ => false

def Fairness.none {S L : Type} : Fairness S L Unit where
  due _ := []
  takes _ _ := false

/-- `p` leads to `q`: in every fair run, a state where `p` holds is followed, there or later, by
one where `q` holds. -/
structure LivenessProp (S : Type) where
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

def isPath [BEq S] [BEq L] (m : Machine S L) : S → List (L × S) → Bool
  | _, [] => true
  | s, (l, s') :: rest => (m.next s).any (fun x => x.1 == l && x.2 == s') && isPath m s' rest

/-- Whether `x` is a fair run of `m` that violates `prop`: a path from an initial state, with `p`
at its trigger and `q` false from there on, a loop that returns to where it starts, and no
obligation the loop leaves unmet. -/
def check {O : Type} [BEq S] [BEq L] [BEq O] (m : Machine S L) (f : Fairness S L O)
    (prop : LivenessProp S) (x : Lasso S L) : Bool :=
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

inductive LiveFailure (S L : Type) where
  | starved (property : String) (lasso : Lasso S L)
  /-- The search built a lasso that `Lasso.check` refuses: a bug in the search. -/
  | unchecked (property : String)
  /-- `p` held in no state explored, so the check says nothing. -/
  | unreached (properties : List String)

structure LiveReport (S L : Type) where
  failure : Option (LiveFailure S L)
  states : Nat
  transitions : Nat
  complete : Bool
  cutoffs : Cutoffs := {}

namespace LiveReport

variable {S L : Type}

def verdict (r : LiveReport S L) : Verdict :=
  match r.failure with
  | some (.unreached _) => if r.complete then .failed else .bounded
  | some _ => .failed
  | none => if r.complete then .complete else .bounded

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
      else [r.cutoffs.render]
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
      let missing := ", ".intercalate (ps.map fun p => s!"\"{p}\"")
      if r.complete then
        [s!"FAIL: never reached: {missing}",
         "  The trigger never holds in this instance, so the leads-to check is vacuous."]
      else [r.cutoffs.render, s!"  No trigger yet for {missing}"]
  "\n".intercalate (verdict ++ [s!"states: {r.states}, transitions: {r.transitions}"])

end LiveReport

structure Graph (S L : Type) where
  states : Array S := #[]
  edges : Array (List (L × Nat)) := #[]
  parent : Array (Option (Nat × L)) := #[]
  depth : Array Nat := #[]
  complete : Bool := true
  cutoffs : Cutoffs := {}
  transitions : Nat := 0

namespace Graph

variable {S L : Type}

def store [BEq S] [Hashable S] (index : Std.HashMap (Hashed S) Nat) (states_max : Nat)
    (s : S) (parent : Option (Nat × L)) (depth : Nat) (g : Graph S L) :
    Option Nat × Std.HashMap (Hashed S) Nat × Graph S L :=
  let h := Hashed.of s
  match index.get? h with
  | some k => (some k, index, g)
  | none =>
    if g.states.size ≥ states_max then (none, index, { g with complete := false, cutoffs.states := some states_max })
    else
      let k := g.states.size
      (some k, index.insert h k,
        { g with states := g.states.push s, edges := g.edges.push [], parent := g.parent.push parent
                 depth := g.depth.push depth })

def edgesMatch [BEq S] [BEq L] (states : Array S) : List (L × S) → List (L × Nat) → Bool
  | [], [] => true
  | (l, s') :: xs, (l', k') :: ys =>
    l == l' && (match states[k']? with | some t => s' == t | none => false) &&
      edgesMatch states xs ys
  | _, _ => false

/-- O(V + E) certificate that `g` covers every constrained initial state and every constrained
transition from every stored state (using `index` only as an untrusted hint). -/
def certifyGraph [BEq S] [Hashable S] [BEq L] (m : Machine S L) (opts : Options S)
    (g : Graph S L) (index : Std.HashMap (Hashed S) Nat) : Bool :=
  m.init.all (fun s =>
    !opts.constraint s ||
      match index.get? (Hashed.of s) with
      | some k => match g.states[k]? with | some t => s == t | none => false
      | none => false) &&
  (List.range g.states.size).all fun k =>
    match g.states[k]?, g.edges[k]? with
    | some s, some es => edgesMatch g.states ((m.next s).filter fun (_, s') => opts.constraint s') es
    | _, _ => false

def exploreRaw [BEq S] [Hashable S] (m : Machine S L) (opts : Options S) :
    Graph S L × Std.HashMap (Hashed S) Nat := Id.run do
  let mut index : Std.HashMap (Hashed S) Nat := {}
  let mut g : Graph S L := {}
  for s in m.init do
    if opts.constraint s then
      let (_, index', g') := g.store index opts.states_max s none 0
      index := index'
      g := g'
  for k in [0:opts.states_max] do
    match g.states[k]?, g.depth[k]? with
    | some s, some d =>
      if opts.depth_max.any (d ≥ ·) then
        g := { g with complete := false, cutoffs.depth := opts.depth_max }
      else
        let mut out : List (L × Nat) := []
        for (l, s') in m.next s do
          if opts.constraint s' then
            g := { g with transitions := g.transitions + 1 }
            let (k', index', g') := g.store index opts.states_max s' (some (k, l)) (d + 1)
            index := index'
            g := g'
            if let some k' := k' then out := (l, k') :: out
        g := { g with edges := g.edges.set! k out.reverse }
    | _, _ => break
  return (g, index)

def explore [BEq S] [Hashable S] [BEq L] (m : Machine S L) (opts : Options S) : Graph S L :=
  let (g, index) := exploreRaw m opts
  { g with complete := g.complete && g.certifyGraph m opts index }

def edgesIn (g : Graph S L) (keep : Nat → Bool) (k : Nat) : List (L × Nat) :=
  (g.edges[k]?.getD []).filter fun (_, k') => keep k'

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

def reach (g : Graph S L) (keep : Nat → Bool) (roots : List Nat) :
    Array Bool × Array (Option (Nat × L)) × Array Nat := Id.run do
  let n := g.states.size
  let mut seen := Array.replicate n false
  let mut parent : Array (Option (Nat × L)) := Array.replicate n none
  let mut order : Array Nat := #[]
  for r in roots do
    if keep r && !(seen[r]?.getD true) then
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

def pathWithin (g : Graph S L) (keep : Nat → Bool) (src : Nat) (goal : Nat → Bool) :
    Option (List (L × Nat)) :=
  if goal src then some []
  else
    let (_, parent, order) := g.reach keep [src]
    (order.toList.find? goal).map fun k => (pathTo parent k).1

/-- Tarjan's algorithm, with `false` where its fuel, more than it can use, ran out. -/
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
      calls := [(v, (g.edgesIn (keep[·]?.getD false) v).map (·.2))]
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
            calls := (w, (g.edgesIn (keep[·]?.getD false) w).map (·.2)) :: calls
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

/-- Under weak fairness a component holds a fair cycle exactly when the cycle through all of its
edges is fair, since a larger cycle meets every obligation a smaller one does. -/
def fairComponent (g : Graph S L) (f : Fairness S L O) (due : Nat → List O) (inComp : Nat → Bool)
    (comp : Array Nat) : Bool :=
  match comp[0]? with
  | none => false
  | some c =>
    (due c).all fun o =>
      !(comp.all fun k => (due k).contains o)
        || comp.any fun k => (g.edgesIn inComp k).any fun (l, _) =>
          f.takes l o || (g.states[k]?.any fun s => f.restarts s l o)

def resolve (g : Graph S L) (path : List (L × Nat)) : List (L × S) :=
  path.filterMap fun (l, k) => g.states[k]?.map (l, ·)

/-- Each round meets one more obligation due at `c`, so the fuel suffices. -/
def fairLoop (g : Graph S L) (f : Fairness S L O) (due : Nat → List O) (inComp : Nat → Bool)
    (c : Nat) : List (L × Nat) := Id.run do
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

/-- An obligation due at every state of `comp` and neither taken nor restarted by any edge inside
`comp`: the certificate that `comp` holds no weakly fair cycle. -/
def unmetWitness (g : Graph S L) (f : Fairness S L O) (due : Nat → List O) (inComp : Nat → Bool)
    (comp : Array Nat) : Option O :=
  match comp[0]? with
  | none => none
  | some c =>
    (due c).find? fun o =>
      (comp.all fun k => (due k).contains o)
        && !(comp.any fun k => (g.edgesIn inComp k).any fun (l, _) =>
          f.takes l o || (g.states[k]?.any fun s => f.restarts s l o))

/-- O(V + E) certificate that `waiting` covers every `p ∧ ¬q` state and is closed under edges to
`¬q` states, `compOf` decreases monotonically along edges in `waiting`, and every SCC reached in
`waiting` has a witness obligation in `witness` due at every state of the SCC and neither taken nor
restarted by any internal edge. -/
def certifyPass (g : Graph S L) (f : Fairness S L O) (prop : LivenessProp S)
    (waiting : Array Bool) (compOf : Array Nat) (witness : Array (Option O)) : Bool :=
  (List.range g.states.size).all fun k =>
    match g.states[k]? with
    | none => false
    | some s =>
      let w := waiting[k]?.getD false
      (!(prop.p s && !prop.q s) || w) &&
      (!w || (
        !prop.q s &&
        match compOf[k]? with
        | none => false
        | some c =>
          match witness[c]? with
          | some (some o) =>
            (f.due s).contains o &&
            (g.edges[k]?.getD []).all fun (l, k') =>
              match g.states[k']? with
              | none => false
              | some s' =>
                prop.q s' || (
                  waiting[k']?.getD false &&
                  match compOf[k']? with
                  | none => false
                  | some c' =>
                    decide (c' ≤ c) &&
                    (c' != c || (!f.takes l o && !f.restarts s l o)))
          | _ => false))

end Lasso

variable {S L O : Type} [BEq S] [Hashable S] [BEq L] [BEq O]

def findLassoRaw (g : Graph S L) (f : Fairness S L O) (prop : LivenessProp S) :
    Option (Option (Lasso S L)) × Bool × Array Bool × Array Nat × Array (Option O) := Id.run do
  let n := g.states.size
  let notQ := g.states.map (!prop.q ·)
  let roots := (List.range n).filter fun k => g.states[k]?.any prop.p
  let (waiting, rparent, order) := g.reach (notQ[·]?.getD false) roots
  let (comps, finished) := g.components waiting
  let rank := order.zipIdx.foldl (fun r (k, i) => r.set! k i) (Array.replicate n n)
  let compOf := comps.zipIdx.foldl (fun a (comp, i) => comp.foldl (fun a k => a.set! k i) a)
    (Array.replicate n comps.size)
  let dues := g.states.map f.due
  let due := fun k => dues[k]?.getD []
  let mut best : Option (Nat × Nat) := none
  for (comp, i) in comps.zipIdx do
    if Lasso.fairComponent g f due (compOf[·]? == some i) comp then
      let entry := comp.foldl (fun e k => if rank[k]?.getD n < rank[e]?.getD n then k else e)
        (comp[0]?.getD 0)
      if best.all fun (b, _) => rank[entry]?.getD n < rank[b]?.getD n then
        best := some (entry, i)
  match best with
  | none =>
    let witness := comps.zipIdx.map fun (comp, i) =>
      Lasso.unmetWitness g f due (compOf[·]? == some i) comp
    return (none, finished, waiting, compOf, witness)
  | some (c, i) =>
    let (wait, root) := Graph.pathTo rparent c
    let (lead, init) := Graph.pathTo g.parent root
    match g.states[init]? with
    | none => return (some none, finished, waiting, compOf, #[])
    | some s₀ =>
      let stem : Trace S L := { init := s₀, steps := Lasso.resolve g (lead ++ wait) }
      let states := s₀ :: stem.steps.map (·.2)
      let waits := fun i => states[i]?.any prop.p && (states.drop i).all (!prop.q ·)
      let x : Lasso S L :=
        { stem, trigger := ((List.range states.length).find? waits).getD lead.length
          loop := Lasso.resolve g (Lasso.fairLoop g f due (compOf[·]? == some i) c) }
      return (some (some x), finished, waiting, compOf, #[])

/-- `some none` where a fair component was found but no lasso could be built from it: a bug in the
search, which `live` reports as `.unchecked`. -/
def findLasso (g : Graph S L) (f : Fairness S L O) (prop : LivenessProp S) :
    Option (Option (Lasso S L)) × Bool :=
  let (res, finished, waiting, compOf, witness) := findLassoRaw g f prop
  match res with
  | none => (none, finished && Lasso.certifyPass g f prop waiting compOf witness)
  | some x => (some x, finished)

def live (m : Machine S L) (f : Fairness S L O) (props : List (LivenessProp S)) (opts : Options S := {}) :
    LiveReport S L :=
  let g := Graph.explore m opts
  let found := props.map fun prop => (prop, findLasso g f prop)
  let vacuous := props.filter fun prop => !g.states.any prop.p
  let failure := match found.findSome? fun (prop, x, _) => x.map (prop, ·) with
    | some (prop, some x) =>
      some (if x.check m f prop then .starved prop.name x else .unchecked prop.name)
    | some (prop, none) => some (.unchecked prop.name)
    | none => if vacuous.isEmpty then none else some (.unreached (vacuous.map (·.name)))
  { failure, states := g.states.size, transitions := g.transitions
    cutoffs := g.cutoffs
    complete := g.complete && found.all (·.2.2) }

end Lanes.Check
