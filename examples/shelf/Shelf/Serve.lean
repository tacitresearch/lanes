import Shelf.Web
import Lanes.Services.Oidc

/-!
What `shelf` reads from its environment and builds from it at one public origin (`Setup`,
`Setup.boot`), and the thin IO adapter for `Shelf`: performs S3 `HEAD` and OAuth token-exchange
calls for `ShelfCall`.
-/

namespace Shelf

open Lanes Lanes.Http

/-- An OAuth client's id and secret. -/
abbrev ClientKeys := String × Secret

/-- What `shelf` reads from its environment at start. -/
structure Setup where
  env : App.EnvConfig
  sessionKey : Hmac.Key
  oauthKey : Hmac.Key
  bucket : S3.Bucket
  creds : SigV4.Credentials
  google : Option ClientKeys
  github : Option ClientKeys

open Environment in
/-- The client of `provider` (`GOOGLE`, `GITHUB`), when both its variables are set. -/
def client? (provider : String) : Environment.Reader (Option ClientKeys) := do
  let id ← opt s!"{provider}_CLIENT_ID" (doc := s!"Optional {provider} OAuth client ID.")
  let secret ← secret? s!"{provider}_CLIENT_SECRET" (doc := s!"Optional {provider} OAuth client secret.")
  return match id, secret with
    | some id, some secret => some (id, secret)
    | _, _ => none

open Environment in
/-- The reader of `Setup`: `describe setup` lists the variables. -/
def setup : Environment.Reader Setup := do
  return {
    env := (← App.envReader)
    sessionKey := (← key "SHELF_SESSION_KEY"
      (doc := "Signing key for session cookies and CSRF tokens: at least 32 bytes of text."))
    oauthKey := (← key "SHELF_OAUTH_KEY"
      (doc := "Signing key for OAuth callback state cookies: at least 32 bytes of text."))
    bucket := {
      name := (← get "S3_BUCKET" "shelf" (doc := "S3 bucket name for uploaded files."))
      region := (← get "S3_REGION" "us-east-1" (doc := "S3 region for SigV4 signing."))
      endpoint := { host := (← get "S3_HOST" "s3.us-east-1.amazonaws.com" (doc := "S3 endpoint host.")) } }
    creds := {
      accessKeyId := (← get "AWS_ACCESS_KEY_ID" "dev" (doc := "S3 access key ID."))
      secretAccessKey := (← secret "AWS_SECRET_ACCESS_KEY" (doc := "S3 secret access key.")) }
    google := (← client? "GOOGLE")
    github := (← client? "GITHUB") }

/-- The providers the environment configures, each redirecting to its callback at `origin`. -/
def configuredProviders (origin : String) (s : Setup) : List (OAuth.Provider × OAuth.Client) :=
  [(Oidc.Google.provider, s.google), (Oidc.GitHub.provider, s.github)].filterMap fun
    | (p, some (id, secret)) => (Http.Slug.ofString? p.name).map fun name =>
      (p, { id, secret, redirect := origin ++ (OAuth.callbackRoute).link name })
    | (_, none) => none

/-- What `main` starts from: the sign-in and the settings of one public origin. -/
structure Boot where
  settings : Settings
  signIn : OAuth.SignIn.Config

/-- The settings and the sign-in of a `shelf` started with `args` as `server`: every part that
names the origin (the providers' redirect URLs, the cookies' `Secure`, `Settings.origin`) has the
one `App.publicOrigin` gives. `main` hands `App.run` this `server`, this `Setup.env` and these
`args`, so `App.run` serves at that origin: a port set in `server` moves both. -/
def Setup.boot (s : Setup) (server : Http.ServerConfig) (args : List String) : Except String Boot :=
  match App.publicOrigin server s.env args with
  | .error why => .error why
  | .ok origin =>
    let providers := configuredProviders origin s
    .ok { settings :=
            { keys := .of s.sessionKey
              origin
              bucket := s.bucket
              creds := s.creds
              providers := providers.filterMap (Http.Slug.ofString? ·.1.name) }
          signIn := { providers, key := s.oauthKey, secure := origin.startsWith "https:" } }

/-- Whether the store holds `file`, and its size: `unknown` when the store gave no answer, or one
that says neither. -/
def head (s : Settings) (file : Int64) (deadline_ms : Nat) : IO (Rpc.Reply ShelfReply) := do
  let some key := S3.Key.of? (s.objectKey file)
    | return .answer (.headObject none)
  let answer ← try (S3.exchange s.bucket s.creds (.head key) { timeout_ms := deadline_ms }).block
    catch _ => pure none
  match answer with
  | some (.found info) => return .answer (.headObject (some info.size))
  | some .missing => return .answer (.headObject none)
  | _ => return .unknown

def performCall (s : Settings) (signIn : OAuth.SignIn)
    (req : ShelfCall) (deadline_ms : Nat) : IO (Rpc.Reply ShelfReply) := do
  match req with
  | .headObject file => head s file deadline_ms
  | .oauth c =>
    match ← signIn.performCall c deadline_ms with
    | .answer r => return .answer (.oauth r)
    | .unknown => return .unknown

end Shelf
