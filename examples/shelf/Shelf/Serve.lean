import Shelf.Web
import Lanes.Services.Oidc

/-!
What `shelf` reads from its environment and builds from it at one public origin (`Setup`,
`Setup.boot`), and the thin IO adapter for `Shelf`: performs S3 `HEAD` and OAuth token-exchange
calls for `ShelfCall`.
-/

namespace Shelf

open Lanes Lanes.Http

/-- A provider the environment configures: its name as a path segment, and its client's id and
secret. -/
structure Configured where
  provider : OAuth.Provider
  name : Http.Slug
  id : String
  secret : Secret

/-- What `shelf` reads from its environment at start. -/
structure Setup where
  env : App.EnvConfig
  sessionKey : Hmac.Key
  oauthKey : Hmac.Key
  bucket : S3.Bucket
  creds : SigV4.Credentials
  providers : List Configured

open Environment in
/-- The provider `p` when `<var>_CLIENT_ID` and `<var>_CLIENT_SECRET` are set, `none` when neither
is. One without the other is a problem, and so is a provider whose name is no path segment, which
no sign-in route could serve. -/
def client? (p : OAuth.Provider) (var : String) : Environment.Reader (Option Configured) := do
  let id ← opt s!"{var}_CLIENT_ID" (doc := s!"Optional {p.name} OAuth client ID.")
  let secret ← secret? s!"{var}_CLIENT_SECRET" (doc := s!"Optional {p.name} OAuth client secret.")
  check (id.isSome == secret.isSome) s!"{var}_CLIENT_SECRET"
    s!"set with {var}_CLIENT_ID, or neither"
  match id, secret, Http.Slug.ofString? p.name with
  | some id, some secret, some name => return some { provider := p, name, id, secret }
  | some _, some _, none =>
    check false s!"{var}_CLIENT_ID" s!"the provider's name {p.name} is no path segment"
    return none
  | _, _, _ => return none

open Environment in
/-- The reader of `Setup`: `describe setup` lists the variables. -/
def setup : Environment.Reader Setup := do
  let env ← App.envReader
  let sessionKey ← key "SHELF_SESSION_KEY"
    (doc := "Signing key for session cookies and CSRF tokens: at least 32 bytes of text.")
  let oauthKey ← key "SHELF_OAUTH_KEY"
    (doc := "Signing key for OAuth callback state cookies: at least 32 bytes of text, not \
      SHELF_SESSION_KEY.")
  -- A key that could not be read is all zero bytes, which no variable's text holds: that one is
  -- already reported, and is not the same key as the other.
  check (sessionKey.bytes.data != oauthKey.bytes.data || oauthKey.bytes.data.all (· == 0))
    "SHELF_OAUTH_KEY" "the same as SHELF_SESSION_KEY: each needs its own secret"
  return {
    env, sessionKey, oauthKey
    bucket := {
      name := (← get "S3_BUCKET" "shelf" (doc := "S3 bucket name for uploaded files."))
      region := (← get "S3_REGION" "us-east-1" (doc := "S3 region for SigV4 signing."))
      endpoint := { host := (← get "S3_HOST" "s3.us-east-1.amazonaws.com" (doc := "S3 endpoint host.")) } }
    creds := {
      accessKeyId := (← get "AWS_ACCESS_KEY_ID" "dev" (doc := "S3 access key ID."))
      secretAccessKey := (← secret "AWS_SECRET_ACCESS_KEY" (doc := "S3 secret access key.")) }
    providers := [← client? Oidc.Google.provider "GOOGLE", ← client? Oidc.GitHub.provider "GITHUB"].filterMap id }

/-- The providers the environment configures, each redirecting to its callback at `origin`. -/
def configuredProviders (origin : String) (s : Setup) : List (OAuth.Provider × OAuth.Client) :=
  s.providers.map fun c =>
    (c.provider, { id := c.id, secret := c.secret
                   redirect := origin ++ (OAuth.callbackRoute Routes.signInAt).link c.name })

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
              providers := s.providers.map (·.name) }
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
