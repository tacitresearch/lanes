import Chat.Web

/-! The room served on a store (memory or PostgreSQL) via on-loop `App.serveEffect`. -/

namespace Chat

open Lanes Lanes.Http

/-- Serve the chat room directly on per-core event loops over `store`, with live
updates signed by `keys` and driven by `announcements`. -/
def serve (store : Db.Store ChatDb ChatError)
    (keys : List Auth.Signer) (announcements : Db.Announcements)
    (config : Http.ServerConfig) : IO Http.Running :=
  let opts : Http.EffectOptions :=
    { live := { keys }, announcements := some announcements }
  Http.serve (Http.App.serveEffect Web.router (store.backend id) opts) config

end Chat
