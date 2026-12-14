import Shelf.Migrations
import Shelf.Web
import Lanes.Services.Oidc

/-!
The shelf served: what `main` builds from its `Setup` at one public origin (`Setup.settings`,
`Setup.signIn`, `appConfig`), and the calls its routes make, performed (`performCall`): the
store's `HEAD` and the sign-in's token exchange.
-/

namespace Shelf

open Lanes Lanes.Http

/-- The routes' settings at `origin`. -/
def Setup.settings (s : Setup) (origin : String) : Settings :=
  { keys := .of s.sessionKey, origin, bucket := s.bucket, creds := s.creds
    providers := s.providers.map (·.name) }

/-- The sign-in at `origin`: each provider redirects to its callback there, and the cookie that
binds a sign-in to its browser is `Secure` when the origin is HTTPS. -/
def Setup.signIn (s : Setup) (origin : String) : OAuth.SignIn.Config :=
  { providers := s.providers.map fun p =>
      (p.provider, { id := p.clientId, secret := p.secret
                     redirect := origin ++ Routes.callback.link p.name })
    key := s.oauthKey
    secure := (s.settings origin).secure }

/-- What the store answers when asked whether it holds `file`: its size, that it does not, or
`unknown` when it gave no answer within `deadline_ms` (a thrown error is no answer) or one that
says neither, such as a size no column holds. -/
def head (s : Settings) (file : FileId) (deadline_ms : Nat) : IO (Rpc.Reply ShelfReply) := do
  let answer ← try (S3.exchange s.bucket s.creds (.head (objectKey file)) { timeout_ms := deadline_ms }).block
    catch _ => pure none
  match answer with
  | some (.found info) =>
    if h : info.size < 2 ^ 63 then return .answer (.head (.stored ⟨info.size, h⟩))
    else return .unknown
  | some .missing => return .answer (.head .missing)
  | _ => return .unknown

/-- Each call of the shelf's routes, performed once within `deadline_ms`. -/
def performCall (s : Settings) (signIn : OAuth.SignIn)
    (req : ShelfCall) (deadline_ms : Nat) : IO (Rpc.Reply ShelfReply) := do
  match req with
  | .head file => head s file deadline_ms
  | .oauth c =>
    match ← signIn.performCall c deadline_ms with
    | .answer r => return .answer (.oauth r)
    | .unknown => return .unknown

/-- The shelf as `App.run` serves it at `origin`, its sign-in started (`signIn`), on one of
`stores`: one `Config`, the setup's, for its writes and its router. `origin` is the one
`App.publicOrigin` gives for this config's `server`, the default, as `main` computes it before
the sign-in starts: the routes, the redirects and the calls are all at it. -/
def appConfig (s : Setup) (origin : String) (signIn : OAuth.SignIn)
    (stores : List (App.LinkedStore ShelfDb ShelfError) := []) :
    App.Config ShelfDb ShelfError ShelfCmd ShelfCall ShelfReply :=
  { name := "shelf"
    migrations
    writes := writes s.config
    router := fun _ => router s.config (s.settings origin) signIn.config
    call := performCall (s.settings origin) signIn
    stores
    env := some s.env }

end Shelf
