import Chat.Web

/-! The room served on a store: its program behind the gate with its live route, and the sequencer that numbers the lines said -/

namespace Chat

open Lanes Lanes.Db Std.Async

/-- The lines numbered by a call of `number`, or none when it failed. -/
def numbered : Result Answer → Option Nat
  | .committed (.numbered k) => some k
  | .committed .taken | .committed (.lines _) | .failed _ | .unknown => none

/-- Serve the room on `store`, its tokens signed with `keys`, its sequencer woken by `wait` (the
store in memory's `written`, PostgreSQL's listener on `channel`); or the problems that stop it. -/
def serve {S : Type} [Http.WebStore S] (store : S) (keys : List Auth.Signer) (wait : Nat → Async Bool)
    (config : Http.ServerConfig) (sequencer : Sequencer.Config := {}) : Async (Except (List String) Http.Running) := do
  match ← Http.start store program with
  | .error problems => return .error problems
  | .ok started =>
    let stop ← Sequencer.start sequencer (fun n => numbered <$> started.calls.call (.number n)) wait
    try
      let running ← Http.serve (.store started Web.bridge { live := { keys } }) config
      return .ok (running.alsoStop stop)
    catch e =>
      stop
      throw e

end Chat
