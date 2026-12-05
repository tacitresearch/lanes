import Chat.Web

/-! The room served on any store: router with live route, and decoupled sequencer. -/

namespace Chat

open Lanes Lanes.Db Std.Async

def channel : String := "lines_staged"

/-- Serve the room on `store`, its tokens signed with `keys`, its sequencer woken by `wait` (the
store in memory's `written`, PostgreSQL's listener on `channel`); or the problems that stop it. -/
def serve {S : Type} [Http.WebStore S] (store : S) (keys : List Auth.Signer) (wait : Nat → Async Bool)
    (config : Http.ServerConfig) (sequencer : Sequencer.Config := {}) : Async (Except (List String) Http.Running) := do
  match ← Http.start store program with
  | .error problems => return .error problems
  | .ok started =>
    match ← Sequencer.startOnStore store messages sequencer wait with
    | .error problems => return .error problems
    | .ok stop =>
      try
        let running ← Http.serve (.router started Web.router [] { live := { keys } }) config
        return .ok (running.alsoStop stop)
      catch e =>
        stop
        throw e

end Chat
