/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.HotRows
public import Lanes.Runtime.IO.Mailbox
public import Lanes.Web.IO.Store

/-!
Hot rows served (issue #545): what `HotRows.State` decides, performed. It decides nothing
(rule 3.9).

- `HotRows.tasks` runs a program's calls on tasks: the state of every key in one reference,
  stepped with `modifyGet`, and each key's batches run one after another on a task of their own.
- `Http.serveHotRowsCores` serves on loops, a core each. A key belongs to the core its hash
  names (`HotRows.owner`), whose thread alone steps its state. A call for another core's key
  goes to that core through its mailbox (`Lanes.Mailbox`, the one actors on cores use), and its
  answer comes back through the mailbox of the core whose gate waits for it.
- `Http.serveHotRows` starts `HotRows.program` on the store `main` chose and serves it: on loops
  where the store allows it, else on tasks.

A call with no key runs as a batch of one, at once.
-/

public section

namespace Lanes.Db.HotRows

open Std.Async

variable {K Q A : Type} [BEq K] [Hashable K]

/-- The core that steps the key's calls. -/
def owner (cores : Nat) (key : K) : Nat :=
  (hash key).toNat % max 1 cores

instance : Nonempty (Result A) := ⟨.unknown⟩

/-- A call held on tasks, with the promise its answer resolves. -/
structure Waiter (Q A : Type) where
  request : Q
  answer : IO.Promise (Result A)

/-- Run the batches of `key` from `first`, one after another, until a batch's end starts no
other. Each end is stepped in `state`, and its answers resolve their promises. -/
def runBatches {p : Program Q A} (cfg : Config K p) (calls : Calls (program p cfg.merge cfg.bounds))
    (state : IO.Ref (State K (Waiter Q A))) (key : K) (first : List (Waiter Q A)) : Async Unit := do
  let mut next := some first
  while true do
    let some batch := next | break
    let r ← try calls.call (batch.map (·.request)) catch _ => pure .unknown
    let acts ← state.modifyGet fun s => let (s, acts) := s.finish cfg.bounds key r; (acts, s)
    next := none
    for act in acts do
      match act with
      | .answer w r => w.answer.resolve r
      | .run ws => next := some ws

/-- A program's calls on tasks, through hot rows: the calls of one key one at a time, the calls
queued behind them as one transaction, run by `calls`. -/
def tasks {p : Program Q A} (cfg : Config K p) (calls : Calls (program p cfg.merge cfg.bounds)) :
    BaseIO (Calls p) := do
  let state ← IO.mkRef ({} : State K (Waiter Q A))
  return { call := fun q => do
    match cfg.key q with
    | none => return one (← calls.call [q])
    | some key =>
      let answer ← IO.Promise.new
      let acts ← state.modifyGet fun s =>
        let (s, acts) := s.arrive (A := A) cfg.bounds key { request := q, answer }; (acts, s)
      for act in acts do
        match act with
        | .answer w r => w.answer.resolve r
        | .run ws => background (runBatches cfg calls state key ws)
      match ← await answer.result? with
      | some r => return r
      | none => return .unknown }

end Lanes.Db.HotRows

namespace Lanes.Http

open Lanes.Db

variable {K Q A : Type}

/-- A call held by a key's core: the core whose gate waits for its answer, and the call. -/
structure Held (Q : Type) where
  origin : Nat
  call : Call Q

/-- What one core posts to another: a call for a key the other owns, or an answer for a call
the other's gate waits for. -/
inductive Post (K Q A : Type) where
  | call (key : K) (held : Held Q)
  | answer (reply : Reply A)

/-- What a batch the store runs is for. -/
inductive Batch (K : Type) where
  | keyed (key : K)
  | keyless (id : Nat)

/-- Serve a program's calls on loops, a core each, through hot rows: `backend` makes each core's
store for `HotRows.program`. A post another core's mailbox refuses is a call answered
`failed unavailable`, or an answer dropped, whose request the gate answers `504` at its
deadline. Returns once every core has started and the port is listened on. -/
def serveHotRowsCores [BEq K] [Hashable K] [DecidableEq Q] [DecidableEq A]
    (bridge : Bridge (Relay.sig Q A)) {p : Program Q A} (cfg : HotRows.Config K p)
    (backend : Cores.Backend (List Q) (List A)) (config : ServerConfig := {})
    (arrive : Option (Request → IO (Except Response Request)) := none) : IO Running :=
  serveWith bridge (config := config) (arrive := arrive) fun wakes => do
    let mailboxes ← wakes.mapM fun wake =>
      Mailbox.new (α := Post K Q A) { inputs_max := config.gate.maxPending, mail_max := 0 } wake
    return fun place => do
      let seat := place.seat bridge
      let keys ← IO.mkRef ({} : HotRows.State K (Held Q))
      let batches ← IO.mkRef ({} : Std.HashMap Nat (Batch K))
      let nextBatch ← IO.mkRef 0
      let driver ← IO.mkRef (none : Option (Cores.Driver (List Q)))
      let mine := place.index
      let start (batch : Batch K) (qs : List Q) : BaseIO Unit := do
        let id ← nextBatch.modifyGet fun n => (n, n + 1)
        batches.modify (·.insert id batch)
        if let some d ← driver.get then d.call { id, request := qs }
      let deliver (held : Held Q) (result : Result A) : BaseIO Unit := do
        let reply : Reply A := { id := held.call.id, result }
        if held.origin == mine then seat.reply reply
        else if let some mb := mailboxes[held.origin]? then
          discard <| mb.send .input (.answer reply)
      let perform (key : K) (acts : List (HotRows.Act (Held Q) A)) : BaseIO Unit := do
        for act in acts do
          match act with
          | .answer held r => deliver held r
          | .run hs => start (.keyed key) (hs.map (·.call.request))
      let take (key : K) (held : Held Q) : BaseIO Unit := do
        perform key (← keys.modifyGet fun s =>
          let (s, acts) := s.arrive (A := A) cfg.bounds key held; (acts, s))
      let ended (reply : Reply (List A)) : BaseIO Unit := do
        let batch ← batches.modifyGet fun m => (m[reply.id]?, m.erase reply.id)
        match batch with
        | some (.keyed key) =>
          perform key (← keys.modifyGet fun s =>
            let (s, acts) := s.finish cfg.bounds key reply.result; (acts, s))
        | some (.keyless id) => seat.reply { id, result := HotRows.one reply.result }
        | none => pure ()
      let d ← backend { index := seat.index, cores := seat.cores, watch := seat.watch
                        close := seat.close, reply := ended, now_ms := seat.now_ms
                        wall_ms := seat.wall_ms }
      driver.set (some d)
      let route (call : Call Q) : BaseIO Unit := do
        match cfg.key call.request with
        | none => start (.keyless call.id) [call.request]
        | some key =>
          let held : Held Q := { origin := mine, call }
          let home := HotRows.owner place.cores key
          if home == mine then take key held
          else match mailboxes[home]? with
            | some mb =>
              match ← mb.send .input (.call key held) with
              | .taken _ => pure ()
              | .refused => seat.reply { id := call.id, result := .failed .unavailable }
              | .overflow => seat.reply { id := call.id, result := .failed .unavailable }
            | none => seat.reply { id := call.id, result := .failed .unavailable }
      return {
        forward := fun x => do
          match Direct.admitted bridge x with
          | .answer a => place.answer a
          | .call c => route c
          | .nothing => pure ()
          return true
        ready := d.ready
        turn := do
          if let some mb := mailboxes[mine]? then
            for post in ← mb.take do
              match post with
              | .call key held => take key held
              | .answer reply => seat.reply reply
          return false
        tick := d.tick
        wakeAt := d.wakeAt
        stop := d.stop }

/-- Start `program` with hot rows on the store `main` chose and serve it: on loops when the
store allows it, on as many cores as `Cores.count` gives and the store's `cores_max` allows;
else on tasks (`HotRows.tasks`, `serveHandler`). It says on standard error which way it serves
and, on tasks, why. The metrics page shows the store's counts, which count each batch as one
call. -/
def serveHotRows {S : Type} [WebStore S] [BEq K] [Hashable K] [DecidableEq Q] [DecidableEq A]
    (bridge : Bridge (Relay.sig Q A)) (store : S) (program : Program Q A)
    (cfg : HotRows.Config K program) (config : ServerConfig := {})
    (arrive : Option (Request → IO (Except Response Request)) := none) :
    Std.Async.Async (Except (List String) Running) := do
  let batched := HotRows.program program cfg.merge cfg.bounds
  match ← Db.Store.start store batched with
  | .error problems => return .error problems
  | .ok calls =>
    if let some notice := (Db.Store.lifetime store).notice then IO.eprintln notice
    let given := config.ops.metrics
    let config := { config with
      ops := { config.ops with metrics := return (← given) ++ (← WebStore.metrics store) } }
    match WebStore.loops store batched with
    | .ok l =>
      let count ← Cores.count config
      let cores := match l.cores_max with
        | some most => min count most
        | none => count
      let running ← serveHotRowsCores bridge cfg l.backend { config with cores } arrive
      IO.eprintln s!"lanes: serving on {cores} loops, with hot rows"
      return .ok running
    | .error why =>
      let server ← serveHandler bridge (← HotRows.tasks cfg calls).call config arrive
      IO.eprintln s!"lanes: serving on tasks, the relay on a runtime, with hot rows: {why}"
      return .ok (.ofServer server why)

end Lanes.Http
