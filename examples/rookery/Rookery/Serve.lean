import Rookery.Web

/-!
# Serving rookery on per-core event loops (`Http.App.serveEffect`)

Serves `Web.router` directly over any on-loop `EffectBackend` (PostgreSQL, SQLite, or Memory)
with zero fake second `Program` and zero `EdgeRoute` wrappers. Only `PasswordExt` Argon2id hashing
and verification run off-loop via `EffectOptions.runExt`.
-/

namespace Rookery.Serve

open Lanes Lanes.Http Lanes.Db

structure Deployment where
  config : Config := {}
  settings : Web.Settings
  server : ServerConfig

/-- IO interpreter for `Web.PasswordExt`, run off-core by `App.serveEffect`. -/
def runPasswordExtIO (s : Web.Settings) : ∀ {β : Type}, Web.PasswordExt β → IO β
  | _, .hash password => do
    let salt ← Random.randomBytes 16
    if h : salt.size = 16 then
      return (s.password.hash salt h password).map Auth.Phc.encode
    else
      return none
  | _, .check password stored => do
    let salt ← Random.randomBytes 16
    if h : salt.size = 16 then
      return Web.check s salt h password stored
    else
      return .wrong stored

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

/-- Serve `Web.router` directly on per-core loops over PostgreSQL, SQLite, or Memory. -/
def start (backend : Http.Cores.EffectBackend RookeryQuery RookeryTxn RookeryError)
    (d : Deployment) (announcements : Option Db.Announcements := none)
    (metrics : BaseIO (List Metrics.Family) := pure []) : IO Running :=
  Http.serve
    (Http.App.serveEffect (Web.router d.config d.settings) backend
      (effectOptions d.settings announcements metrics))
    d.server

end Rookery.Serve
