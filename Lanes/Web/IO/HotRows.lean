/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.HotRows
public import Lanes.Runtime.IO.Mailbox
public import Lanes.Web.IO.Store

/-!
Hot rows served (issue #545): what `HotRows.State` decides, performed (rule 3.9). On loops a key
belongs to the core `HotRows.owner` names, and a call for it, and its answer back, cross through
the cores' mailboxes (`Lanes.Mailbox`); on tasks every key's state is one reference.
-/

public section

namespace Lanes.Db.HotRows

open Std.Async

variable {K Q A : Type} [BEq K] [Hashable K]

def owner (cores : Nat) (key : K) : Nat :=
  (hash key).toNat % max 1 cores

structure Waiter (Q A : Type) where
  request : Q
  answer : IO.Promise (Result A)

/-- A store call that throws is answered unknown, so that its key goes on: it may have
committed. -/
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

def tasks {p : Program Q A} (cfg : Config K p) (calls : Calls (program p cfg.merge cfg.bounds)) :
    BaseIO (Calls p) := do
  let state ← IO.mkRef ({} : State K (Waiter Q A))
  return { call := fun q => do
    match cfg.key q with
    | none => return one (← calls.call [q])
    | some key =>
      have : Nonempty (Result A) := ⟨.unknown⟩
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

/-- The core whose gate waits for the call's answer. -/
structure Held (Q : Type) where
  origin : Nat
  call : Call Q

inductive Batch (K : Type) where
  | keyed (key : K)
  | keyless (id : Nat)

/-- Serve a program's calls on loops, a core each, through hot rows: `backend` makes each core's
store for `HotRows.program`. Each core has a mailbox of calls for the keys it owns and one of
answers for its gate, each of `maxPending`. A call another core's mailbox refuses is answered
`failed unavailable`; an answer refused is dropped, and the gate answers its request `504` at its
deadline. Returns once every core has started and the port is listened on. -/
def serveHotRowsCores [BEq K] [Hashable K] [DecidableEq Q] [DecidableEq A]
    (bridge : Bridge (Relay.sig Q A)) {p : Program Q A} (cfg : HotRows.Config K p)
    (backend : Cores.Backend (List Q) (List A)) (config : ServerConfig := {})
    (arrive : Option (Request → IO (Except Response Request)) := none) : IO Running :=
  serveWith bridge (config := config) (arrive := arrive) fun wakes => do
    let bounds : Mailbox.Bounds := { inputs_max := config.gate.maxPending, mail_max := 0 }
    let callBoxes ← wakes.mapM fun wake => Mailbox.new (α := K × Held Q) bounds wake
    let answerBoxes ← wakes.mapM fun wake => Mailbox.new (α := Reply A) bounds wake
    return fun place => do
      let seat := place.seat bridge
      let mine := place.index
      let keys ← IO.mkRef ({} : HotRows.State K (Held Q))
      let batches ← IO.mkRef ({} : Std.HashMap Nat (Batch K))
      let nextBatch ← IO.mkRef 0
      let replies ← IO.mkRef (#[] : Array (Reply (List A)))
      -- A reply is taken up once the store's call, ready or tick has returned, never inside it.
      let d ← backend { index := seat.index, cores := seat.cores, watch := seat.watch
                        close := seat.close, reply := fun r => replies.modify (·.push r)
                        now_ms := seat.now_ms, wall_ms := seat.wall_ms, offload := seat.offload }
      let start (batch : Batch K) (qs : List Q) : BaseIO Unit := do
        let id ← nextBatch.modifyGet fun n => (n, n + 1)
        batches.modify (·.insert id batch)
        d.call { id, request := qs }
      let deliver (held : Held Q) (result : Result A) : BaseIO Unit := do
        let reply : Reply A := { id := held.call.id, result }
        if held.origin == mine then seat.reply reply
        else if let some mb := answerBoxes[held.origin]? then
          discard <| mb.send .input reply
      let perform (key : K) (acts : List (HotRows.Act (Held Q) A)) : BaseIO Unit := do
        for act in acts do
          match act with
          | .answer held r => deliver held r
          | .run hs => start (.keyed key) (hs.map (·.call.request))
      let take (key : K) (held : Held Q) : BaseIO Unit := do
        perform key (← keys.modifyGet fun s =>
          let (s, acts) := s.arrive (A := A) cfg.bounds key held; (acts, s))
      let ended (reply : Reply (List A)) : BaseIO Unit := do
        match ← batches.modifyGet fun m => (m[reply.id]?, m.erase reply.id) with
        | some (.keyed key) =>
          perform key (← keys.modifyGet fun s =>
            let (s, acts) := s.finish cfg.bounds key reply.result; (acts, s))
        | some (.keyless id) => seat.reply { id, result := HotRows.one reply.result }
        | none => discard <| (IO.eprintln s!"lanes: core {mine} has a store's reply for no batch, {reply.id}").toBaseIO
      let settle : BaseIO Unit := do
        repeat
          let rs ← replies.modifyGet fun rs => (rs, #[])
          if rs.isEmpty then break
          for reply in rs do ended reply
      let route (call : Call Q) : BaseIO Unit := do
        match cfg.key call.request with
        | none => start (.keyless call.id) [call.request]
        | some key =>
          let held : Held Q := { origin := mine, call }
          let home := HotRows.owner place.cores key
          if home == mine then take key held
          else
            let posted ← match callBoxes[home]? with
              | some mb => mb.send .input (key, held)
              | none => pure .refused
            match posted with
            | .taken _ => pure ()
            | .refused => seat.reply { id := call.id, result := .failed .unavailable }
            | .overflow => seat.reply { id := call.id, result := .failed .unavailable }
      return {
        forward := fun x => do
          match Direct.admitted bridge x with
          | .answer a => place.answer a
          | .call c => route c
          | .nothing => pure ()
          return true
        ready := fun socket events => do
          d.ready socket events
          settle
        turn := do
          if let some mb := answerBoxes[mine]? then
            for reply in ← mb.take do seat.reply reply
          if let some mb := callBoxes[mine]? then
            for (key, held) in ← mb.take do take key held
          settle
          return false
        tick := do
          d.tick
          settle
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
