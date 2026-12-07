import Rookery.Web

/-! # Serving rookery: `Web.router` on per-core loops, its password work off them -/

namespace Rookery.Serve

open Lanes Lanes.Http Lanes.Db

structure Deployment where
  config : Config := {}
  settings : Web.Settings
  server : ServerConfig

def runPasswordExtIO (s : Web.Settings) {β : Type} (op : Web.PasswordExt β) : IO β := do
  let salt ← Random.randomBytes 16
  if h : salt.size = 16 then
    return Web.runPasswordExt s salt h op
  else
    return op.refused

def effectOptions (s : Web.Settings) (announcements : Option Db.Announcements := none)
    (metrics : BaseIO (List Metrics.Family) := pure []) : Http.EffectOptions Web.PasswordExt :=
  let keys := s.keys.current :: s.keys.previous
  { runExt := runPasswordExtIO s
    password := s.password
    live :=
      { keys
        sessionOf := fun req =>
          (((Web.browserAuth s).authenticate req).map (·.sessionKey)).getD "" }
    announcements
    metrics }

def start (store : Db.Store RookeryDb RookeryError)
    (d : Deployment) (announcements : Option Db.Announcements := none)
    (metrics : BaseIO (List Metrics.Family) := pure []) : IO Running :=
  Http.serve
    (Http.App.serveEffect (Web.router d.config d.settings)
      (store.backend (cmdHandler d.config).run Cmd.kind)
      (effectOptions d.settings announcements metrics))
    d.server

end Rookery.Serve
