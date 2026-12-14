import Rookery.Migrations
import Rookery.Web

/-! # Serving rookery: the secrets it starts with for the store chosen (`secrets`), and the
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
`LANES_LIVE_KEY` is given, and each live stream bound to the session that opened it. -/
def routerOptions (ws : Web.Settings) (base : Http.RouterOptions := {}) : Http.RouterOptions :=
  { base with
    live :=
      { base.live with
        keys := if base.live.keys.isEmpty then ws.keys.current :: ws.keys.previous else base.live.keys
        sessionOf := fun req => ((Web.browserAuth ws).extract req).bind (·.sessionKey?) } }

/-- Rookery with no router and no database driver: what `secrets` asks which store is chosen. -/
def base (s : Setup) : App.Config RookeryDb RookeryError Cmd :=
  { name := "rookery", schema := RookeryDb.schema, migrations, writes := writes s.config
    env := some s.env }

/-- Rookery as `App.run` serves it under `s` and `secrets`, with no database driver: `Main` adds
them. -/
def app (s : Setup) (secrets : Secrets) : App.Config RookeryDb RookeryError Cmd :=
  { base s with
    router := fun origin => Web.router (settings s secrets origin)
    -- Its options are the live updates' alone, which a worker-only replica (no origin) has not.
    options := fun ctx base => match ctx.origin with
      | some origin => routerOptions (settings s secrets origin) base
      | none => base }

/-- The secrets for the store `args` choose among `stores`: those given, and for the store in
memory one made at this start for each not given, said on stderr. With none, why is said on
stderr, and `rookery` does not start. -/
def secrets (s : Setup) (stores : List (App.LinkedStore RookeryDb RookeryError))
    (args : List String) : IO (Option Secrets) := do
  let refuse (problems : List String) : IO (Option Secrets) := do
    for p in problems do IO.eprintln s!"rookery: not started: {p}"
    return none
  match ← { base s with stores }.choice s.env args with
  | .error why => refuse [why]
  | .ok choice =>
    match needs s choice with
    | .error problems => refuse (problems.map (·.render))
    | .ok (.kept secrets) => return some secrets
    | .ok (.lost key pepper) =>
      let key ← App.keyOrFresh "rookery" "ROOKERY_KEY" key
      let pepper ← match pepper with
        | some pepper => pure pepper
        -- A fresh key's bytes are random and at least as long as a pepper must be.
        | none => let made ← Hmac.Key.fresh; pure ⟨made.bytes, made.long⟩
      return some ⟨key, pepper⟩

end Rookery.Serve
