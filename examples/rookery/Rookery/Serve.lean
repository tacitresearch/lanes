import Rookery.Migrations
import Rookery.Web

/-! # Serving rookery: the secrets it starts with for the store chosen (`prepare`), and the
`App.Config` that `Main` runs (`app`), built from `Setup` by pure functions the tests call too.
`Main.lean` adds the database drivers and runs it. -/

namespace Rookery.Serve

open Lanes Lanes.Http Lanes.Db

/-- The secrets rookery serves with: the key its sessions, tokens and forms are signed with, and
the pepper its password hashes are made under. -/
structure Secrets where
  key : Hmac.Key
  pepper : Secret.Bytes

/-- What the store chosen needs of the secrets `s` gives. A store that keeps what it holds needs
both given (`kept`): with either made at start, a restart would end every session or every
password. The store in memory ends with the process, as a secret made at its start does (`lost`),
so each one not given may be made. -/
inductive Needs where
  | kept (secrets : Secrets)
  | lost (key : Option Hmac.Key) (pepper : Option Secret.Bytes)

/-- What the store chosen needs of `s`'s secrets, or each one it lacks. -/
def needs (s : Setup) (choice : Db.Choice) : Except (List Environment.Problem) Needs :=
  match choice, s.key, s.pepper with
  | .memory, key, pepper | .none, key, pepper => .ok (.lost key pepper)
  | .sqlite _, some key, some pepper | .postgres, some key, some pepper => .ok (.kept ⟨key, pepper⟩)
  | .sqlite _, key, pepper | .postgres, key, pepper =>
    let lacks {α : Type} (name : String) : Option α → List Environment.Problem
      | some _ => []
      | none => [{ name, why := .refused "not set, and a store that keeps what it holds needs it" }]
    .error (lacks "ROOKERY_KEY" key ++ lacks "ROOKERY_PEPPER" pepper)

/-- The handlers' settings at `origin`, under `secrets`. -/
def settings (s : Setup) (secrets : Secrets) (origin : String) : Web.Settings :=
  { config := s.config, keys := .of secrets.key
    password := { cost := s.cost, pepper := secrets.pepper.val }, origin }

/-- The router's options beyond `App.run`'s: live tokens signed with the session key when no
`LANES_LIVE_KEY` is given. The server binds each to the session its page was fetched under, which
the router's browser scheme reads (`Http.Router.liveOptions`). -/
def routerOptions (ws : Web.Settings) (base : Http.RouterOptions := {}) : Http.RouterOptions :=
  { base with
    live :=
      { base.live with
        keys := if base.live.keys.isEmpty then ws.keys.current :: ws.keys.previous else base.live.keys } }

/-- Use the choice that will actually be opened. Persistent stores require both
secrets before any migration. Only a served origin needs fresh signing material. -/
def prepare (s : Setup) (ctx : App.OptionsContext) : App.Preparation RookeryDb RookeryError Cmd :=
  match needs s ctx.choice, ctx.origin with
  | .error problems, _ => .refuse (problems.map (·.render))
  | .ok _, none => .ready {}
  | .ok required, some origin =>
    { Resource := Secrets
      acquire := match required with
        | .kept secrets => pure (.ok secrets)
        | .lost key pepper => do
          let key ← App.keyOrFresh "rookery" "ROOKERY_KEY" key
          let pepper ← pepper.getDM Secret.Bytes.fresh
          return .ok ⟨key, pepper⟩
      handlers := fun secrets =>
        let ws := settings s secrets origin
        { router := Web.router ws, options := fun base => routerOptions ws base } }

/-- The runner selects the store once, before it asks for secrets. -/
def app (s : Setup) : App.Config RookeryDb RookeryError Cmd :=
  { name := "rookery", migrations, writes := writes s.config
    env := some s.env, prepare := some (prepare s) }

end Rookery.Serve
