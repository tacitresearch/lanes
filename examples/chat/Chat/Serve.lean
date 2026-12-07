import Chat.Web

/-! Serving the room: its router on the per-core loops, with live updates. This file only performs. -/

namespace Chat

open Lanes Lanes.Http

def serve (backend : Http.Cores.EffectBackend ChatQuery ChatCmd ChatError)
    (keys : List Auth.Signer) (announcements : Db.Announcements)
    (config : Http.ServerConfig) : IO Http.Running :=
  let opts : Http.EffectOptions :=
    { live := { keys }, announcements := some announcements }
  Http.serve (Http.App.serveEffect Web.router backend opts) config

end Chat
