import Rookery.Migrations
import Rookery.Web

/-! # Serving rookery: the secrets it starts with for the store chosen (`secrets`), and the
`App.Config` that `Main` runs (`appConfig`), built from `Setup` by pure functions the tests call
too -/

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
    let lacks (name : String) (given : Bool) : List Environment.Problem :=
      if given then [] else [{ name, why := .refused "not set, and a store that keeps what it holds needs it" }]
    .error (lacks "ROOKERY_KEY" key.isSome ++ lacks "ROOKERY_PEPPER" pepper.isSome)

/-- The handlers' settings at `origin`, under `secrets`. -/
def settings (s : Setup) (secrets : Secrets) (origin : String) : Web.Settings :=
  { config := s.config, keys := .of secrets.key
    password := { cost := s.cost, pepper := secrets.pepper.val }, origin }

/-- The router's options beyond `App.run`'s: live tokens signed with the session key when no
`LANES_LIVE_KEY` is given, and each live stream bound to the session that opened it. -/
def routerOptions (ws : Web.Settings) (base : Http.RouterOptions := {}) : Http.RouterOptions :=
  { base with
    live :=
      { base.live with
        keys := if base.live.keys.isEmpty then ws.keys.current :: ws.keys.previous else base.live.keys
        sessionOf := fun req => ((Web.browserAuth ws).extract req).bind (·.sessionKey?) } }

/-- Rookery as `App.run` serves it on `stores`, under `secrets`. -/
def appConfig (s : Setup) (secrets : Secrets) (stores : List (App.LinkedStore RookeryDb RookeryError)) :
    App.Config RookeryDb RookeryError Cmd :=
  { name := "rookery", schema := RookeryDb.schema, migrations, writes := writes s.config, stores
    env := some s.env
    router := fun origin => Web.router (settings s secrets origin)
    -- Its options are the live updates' alone, which a worker-only replica (no origin) has not.
    options := fun ctx base => match ctx.origin with
      | some origin => routerOptions (settings s secrets origin) base
      | none => base }

/-- The secrets for the store `args` choose among `stores`: those given, and for the store in
memory one made at this start for each not given, said on stderr. -/
def secrets (s : Setup) (stores : List (App.LinkedStore RookeryDb RookeryError))
    (args : List String) : IO (Except (List String) Secrets) := do
  let base : App.Config RookeryDb RookeryError Cmd :=
    { name := "rookery", schema := RookeryDb.schema, migrations, writes := writes s.config, stores }
  match ← base.choice s.env args with
  | .error why => return .error [why]
  | .ok choice =>
    match needs s choice with
    | .error problems => return .error (problems.map (·.render))
    | .ok (.kept secrets) => return .ok secrets
    | .ok (.lost key pepper) =>
      let key ← App.keyOrFresh "rookery" "ROOKERY_KEY" key
      let pepper ← match pepper with
        | some pepper => pure pepper
        -- A fresh key's bytes are random and at least as long as a pepper must be.
        | none => let made ← Hmac.Key.fresh; pure ⟨made.bytes, made.long⟩
      return .ok ⟨key, pepper⟩

end Rookery.Serve
