import Shelf.Migrations
import Shelf.Web
import Lanes.Services.Oidc

/-!
The shelf served: what `main` builds from its `Setup` at a public origin (`Setup.settings`,
`Setup.signIn`), what it runs (`Serve.app`, with the sign-in `Serve.signIn` starts), and the calls its routes
make, performed (`performCall`): the store's `HEAD` and the sign-in's token exchange.
-/

namespace Shelf

open Lanes Lanes.Http Std.Async Web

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
    secure := Http.Origin.isSecure origin }

/-- What the store answers when asked whether it holds `file` (`headOf?`), or `unknown` when it
gave no answer within `deadline_ms` (a thrown error is no answer) or one that says neither. -/
def head (s : Setup) (file : FileId) (deadline_ms : Nat) : IO (Rpc.Reply ShelfReply) := do
  let answer ← try
      (S3.exchange s.bucket s.creds (.head (objectKey file)) { timeout_ms := deadline_ms }).block
    catch _ => pure none
  match answer.bind headOf? with
  | some h => return .answer (.head h)
  | none => return .unknown

/-- Each call of the shelf's routes, performed once within `deadline_ms`. -/
def performCall (s : Setup) (signIn : OAuth.SignIn)
    (req : ShelfCall) (deadline_ms : Nat) : IO (Rpc.Reply ShelfReply) := do
  match req with
  | .head file => head s file deadline_ms
  | .oauth c =>
    match ← signIn.performCall c deadline_ms with
    | .answer r => return .answer (.oauth r)
    | .unknown => return .unknown

/-- The server the shelf listens as: `App.serverConfig`. `Serve.app` runs on it, and `Serve.signIn`
works out the public origin of it, so the two cannot differ. -/
def Serve.server : ServerConfig := App.serverConfig

/-- Perform one S3 `DELETE` attempt for `call.work.file` within `deadline_ms`. -/
def deletePerform (s : Setup) :
    Db.Lease.Call DeleteJob → Nat → Async (Rpc.Reply S3.Answer) :=
  fun call deadline_ms => do
    match ← S3.exchange s.bucket s.creds (.delete (objectKey call.work.file))
        { timeout_ms := deadline_ms } with
    | some a => return .answer a
    | none => return .unknown

/-- The workers of `Shelf.writes`, each with how it calls out: `deleteWorker` sends S3 `DELETE`
for `files/<id>`. `App.Config` and `App.start` check by `rfl` that these are `writes`'s
workers. -/
def Serve.workers (s : Setup) : List (App.BoundWorker ShelfDb ShelfError) :=
  [{ worker := deleteWorker s.config, call := deletePerform s }]

/-- A worker-only replica has no HTTP calls, provider, or served origin. It runs
the same proved writes and deletion worker as the application. -/
def Serve.workerApp (s : Setup) : App.Config ShelfDb ShelfError ShelfCmd :=
  { name := "shelf", migrations, writes := writes s.config, workers := Serve.workers s
    server := Serve.server, env := some s.env }

/-- The shelf as `App.run` serves it on `Serve.server`, its sign-in started (`signIn`), with no
database driver (`Main` adds them): one `Config`, the setup's, for its writes, its delete worker
and its router. -/
def Serve.app (s : Setup) (signIn : OAuth.SignIn) :
    App.Config ShelfDb ShelfError ShelfCmd ShelfCall ShelfReply :=
  { name := "shelf"
    migrations
    writes := writes s.config
    workers := Serve.workers s
    router := fun origin => router s.config (s.settings origin) signIn.config
    call := performCall s signIn
    server := Serve.server
    env := some s.env }

/-- The sign-in `Serve.app` takes, started at the public origin `App.run` serves at with `args`
(`App.publicOrigin` of `Serve.server`), so that each provider redirects to the callback the router
serves. Says on stderr when no one can sign in (`Config.members` is empty), and why the shelf does
not start, which is then `none`. -/
def Serve.signIn (s : Setup) (args : List String) : IO (Option OAuth.SignIn) := do
  match App.publicOrigin Serve.server s.env args with
  | .error why =>
    IO.eprintln s!"shelf: not started: {why}"
    return none
  | .ok origin =>
    if s.config.members.isEmpty then
      IO.eprintln "shelf: SHELF_MEMBERS is not set: no one can sign in until it lists \
        addresses or @domains"
    return some (← OAuth.SignIn.start (s.signIn origin))

end Shelf
