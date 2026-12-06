import Chat.Web

/-! The room served on any `EffectBackend` (Memory or PostgreSQL) via on-loop `App.serveEffect`. -/

namespace Chat

open Lanes Lanes.Http

/-- Serve the chat room directly on per-core event loops over any `EffectBackend`, with live
updates signed by `keys` and driven by `announcements`. -/
def serve (backend : Http.Cores.EffectBackend ChatQuery ChatTxn ChatError)
    (keys : List Auth.Signer) (announcements : Db.Announcements)
    (config : Http.ServerConfig) : IO Http.Running :=
  let opts : Http.EffectOptions :=
    { live := { keys }, announcements := some announcements }
  Http.serve (Http.App.serveEffect Web.router backend opts) config

end Chat
