/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Backend
public import Std.Sync

/-! A store whose calls are work in IO, run off a loop's thread (`Store.Calls`), and the shared
bounded commit-announcement ring buffer (`HeardRing`) used by `Memory.Database` and
`Sqlite.Database`. -/

public section

namespace Lanes.Db

open Lanes.Db.Sql

/-- Bounded `O(1)` ring buffer of numbered commit announcements `(commit, changes)` for live
listeners (`Memory.Database`, `Sqlite.Database`). Commits are counted from the boot, and the
version of the `k`th is `base + k` (`HeardRing.version`): a store that restarts takes a `base`
past every version its earlier boots gave (`HeardRing.span`), so a page that shows one of them
takes its answers. -/
structure HeardRing where
  /-- Where this boot's versions begin. -/
  base : Nat := 0
  commits : Nat := 0
  heard : Array (Nat × List Change) := #[]
  heardHead : Nat := 0

namespace HeardRing

/-- More commits than a boot makes: a boot whose `base` is its id times this begins past every
version of a boot with a smaller id. -/
def span : Nat := 2 ^ 64

/-- The number of the boot's `k`th commit among every boot's: past `base`. -/
def number (r : HeardRing) (k : Nat) : Nat := r.base + k

/-- The version after the boot's `k`th commit. -/
def version (r : HeardRing) (k : Nat) : Version := Version.ofCount (r.number k)

/-- Record non-empty `changes` as commit `commits + 1` in a ring capped at `cap`. -/
def record (r : HeardRing) (cap : Nat) (changes : List Change) : Bool × HeardRing :=
  if changes.isEmpty then (false, r)
  else
    let k := r.commits + 1
    let (heard, heardHead) :=
      if cap == 0 then (#[], 0)
      else if r.heard.size < cap then (r.heard.push (k, changes), 0)
      else (r.heard.setIfInBounds r.heardHead (k, changes), (r.heardHead + 1) % cap)
    (true, { r with commits := k, heard, heardHead })

/-- Entry for commit `cursor + 1` in `r`, `.lost` if already evicted, or `none` if not yet committed. -/
def step (r : HeardRing) (cursor : Nat) : Option (Heard × Nat) :=
  match r.heard[r.heardHead]? with
  | none => none
  | some (first, _) =>
    if cursor + 1 < first then some (.lost (r.version r.commits), r.commits)
    else
      let offset := cursor + 1 - first
      if offset < r.heard.size then
        match r.heard[(r.heardHead + offset) % r.heard.size]? with
        | none => none
        | some (k, cs) => some (.commit (r.version k) cs, k)
      else none

/-- Deliver each commit kept after `cursor` to `hear`, or `.lost` when evicted. -/
def catchUp (readRing : BaseIO HeardRing) (hear : Heard → BaseIO Unit) (cursor : Nat) :
    BaseIO Nat := do
  let target := (← readRing).commits
  let mut cursor := cursor
  for _ in [cursor:target] do
    let r ← readRing
    match r.step cursor with
    | none => return max cursor r.commits
    | some (.lost v, next) =>
      hear (.lost v)
      return next
    | some (.commit v cs, next) =>
      hear (.commit v cs)
      cursor := next
  return cursor

/-- Bounded table of active live-announcement listener channels for a store. -/
structure Listeners where
  max : Nat
  storeName : String
  entries : IO.Ref (Array (Nat × Std.CloseableChannel Unit))
  nextId : IO.Ref Nat

namespace Listeners

def new (max : Nat) (storeName : String) : BaseIO Listeners := do
  return { max, storeName, entries := ← IO.mkRef #[], nextId := ← IO.mkRef 0 }

def isEmpty (ls : Listeners) : BaseIO Bool :=
  return (← ls.entries.get).isEmpty

def wake (ls : Listeners) : BaseIO Unit := do
  for (_, ch) in ← ls.entries.get do discard <| ch.trySend ()

def close (ls : Listeners) : BaseIO Unit := do
  let all ← ls.entries.modifyGet fun a => (a, #[])
  for (_, ch) in all do discard ch.close.toBaseIO

/-- Tell `hear` `.lost` with the current commit version, then each commit after it; refuses past
`ls.max`. Returns the callback that stops and unregisters the listener. -/
def listen (ls : Listeners) (readRing : BaseIO HeardRing) (hear : Heard → BaseIO Unit) :
    IO (BaseIO Unit) := do
  let woken ← Std.CloseableChannel.new (some 1)
  let n ← ls.nextId.modifyGet fun n => (n, n + 1)
  let taken ← ls.entries.modifyGet fun a =>
    if a.size < ls.max then (true, a.push (n, woken)) else (false, a)
  unless taken do throw (IO.userError s!"{ls.storeName} has {ls.max} listeners already")
  let ring ← readRing
  let start := ring.commits
  hear (.lost (ring.version start))
  let ready ← IO.Promise.new
  let run : IO Unit := do
    ready.resolve ()
    let mut cursor := start
    repeat
      let some () ← woken.sync.recv | break
      cursor ← HeardRing.catchUp readRing hear cursor
  discard <| IO.asTask run (prio := .dedicated)
  discard <| IO.wait ready.result?
  return do
    ls.entries.modify (·.filter (·.1 != n))
    discard woken.close.toBaseIO

end Listeners

end HeardRing

end Lanes.Db

namespace Lanes.Db.Store

open Std.Async Lanes.Runtime

/-- Run `call` off the core's thread and tell `onDone` what `Offloaded.classify` makes of it;
`cancels` holds the cancellation callback for `id`. -/
private def offload {E β : Type} (place : LoopPlace)
    (cancels : IO.Ref (Std.HashMap ReqId (BaseIO Unit))) (id : ReqId)
    (call : Async (Outcome E β)) (onDone : Outcome E β → BaseIO Unit) : BaseIO Unit := do
  let ran ← IO.mkRef (none : Option (Outcome E β))
  Lanes.Runtime.offloadKept place.offloadCancellable (fun cancel => cancels.modify (·.insert id cancel))
      (cancels.modify (·.erase id)) (do
    match ← IO.wait (← call.asTask) with
    | .ok outcome => ran.set (some outcome)
    | .error _ => ran.set (some (.failed .unavailable))) fun told => do
    onDone (Offloaded.classify (← ran.get) told)

/-- A store's calls as work in IO, each at the moment and counted under the kind it is given. -/
structure Calls (S E : Type) [DbState S] where
  query : {β : Type} → String → Moment → QueryM S E β → Async (Outcome E β)
  txn : {β : Type} → String → Moment → TxnM S E β → Async (Outcome E β)
  watch : {β : Type} → String → Moment → QueryM S E β → Async (Outcome E (β × Version × List Span))

/-- Where a driver runs calls off the thread, and how to cancel each. -/
abbrev Offloading := LoopPlace × IO.Ref (Std.HashMap ReqId (BaseIO Unit))

def Offloading.on (place : LoopPlace) : BaseIO Offloading := return (place, ← IO.mkRef {})

/-- The driver on `place` running each of `calls` off its thread. -/
def Calls.offloaded {S E : Type} [DbState S] (calls : Calls S E) :
    Offloading → Driver S E (fun R => String × TxnM S E R)
  | (place, cancels) => {
    query := fun id kind moment q onDone => offload place cancels id (calls.query kind moment q) onDone
    watchQuery := some fun id kind moment q onDone =>
      offload place cancels id (calls.watch kind moment q) onDone
    txn := fun id moment (kind, t) onDone => offload place cancels id (calls.txn kind moment t) onDone
    cancel := fun id => do
      if let some fn ← cancels.modifyGet fun m => (m[id]?, m.erase id) then fn
    stop := do
      let all ← cancels.modifyGet fun m => (m.toList, {})
      for (_, fn) in all do fn }

/-- The per-core backend running each of `calls` off the core's thread. -/
def Calls.backend {S E : Type} [DbState S] (calls : Calls S E) :
    Backend S E (fun R => String × TxnM S E R) where
  State := Offloading
  openCore := fun place => Offloading.on place
  driver := calls.offloaded

end Lanes.Db.Store
