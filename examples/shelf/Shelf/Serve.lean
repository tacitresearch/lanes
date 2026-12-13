import Shelf.Web
import Lanes.Services.Oidc

/-!
What `shelf` reads from its environment and builds from it at one public origin (`Setup`,
`Setup.boot`), and the thin IO adapter for `Shelf`: performs S3 `HEAD` and OAuth token-exchange
calls for `ShelfCall`.
-/

namespace Shelf

open Lanes Lanes.Http

/-- What `shelf` reads from its environment at start. -/
structure Setup where
  env : App.EnvConfig
  sessionKey : Hmac.Key
  oauthKey : Hmac.Key
  s3Bucket : String
  s3Region : String
  s3Host : String
  s3AccessKey : String
  s3SecretKey : Secret
  googleClientId : Option String
  googleClientSecret : Option Secret
  githubClientId : Option String
  githubClientSecret : Option Secret

open Environment in
/-- The reader of `Setup`: `describe setup` lists the variables. -/
def setup : Environment.Reader Setup := do
  let env ← App.envReader
  let sessionKey ← key "SHELF_SESSION_KEY"
    (doc := "Signing key for session cookies and CSRF tokens: at least 32 bytes of text.")
  let oauthKey ← key "SHELF_OAUTH_KEY"
    (doc := "Signing key for OAuth callback state cookies: at least 32 bytes of text.")
  let s3Bucket ← get "S3_BUCKET" "shelf" (doc := "S3 bucket name for uploaded files.")
  let s3Region ← get "S3_REGION" "us-east-1" (doc := "S3 region for SigV4 signing.")
  let s3Host ← get "S3_HOST" "s3.us-east-1.amazonaws.com" (doc := "S3 endpoint host.")
  let s3AccessKey ← get "AWS_ACCESS_KEY_ID" "dev" (doc := "S3 access key ID.")
  let s3SecretKey ← secret "AWS_SECRET_ACCESS_KEY" (doc := "S3 secret access key.")
  let googleClientId ← opt "GOOGLE_CLIENT_ID" (doc := "Optional Google OIDC client ID.")
  let googleClientSecret ← secret? "GOOGLE_CLIENT_SECRET" (doc := "Optional Google OIDC client secret.")
  let githubClientId ← opt "GITHUB_CLIENT_ID" (doc := "Optional GitHub OAuth client ID.")
  let githubClientSecret ← secret? "GITHUB_CLIENT_SECRET" (doc := "Optional GitHub OAuth client secret.")
  return { env, sessionKey, oauthKey, s3Bucket, s3Region, s3Host, s3AccessKey, s3SecretKey,
           googleClientId, googleClientSecret, githubClientId, githubClientSecret }

/-- The providers the environment configures, each redirecting to its callback at `origin`. -/
def configuredProviders (origin : String) (s : Setup) : List (OAuth.Provider × OAuth.Client) :=
  let google :=
    match s.googleClientId, s.googleClientSecret with
    | some id, some secret =>
      let p := Oidc.Google.provider
      [(p, { id, secret, redirect := s!"{origin}/sign-in/{p.name}/callback" })]
    | _, _ => []
  let github :=
    match s.githubClientId, s.githubClientSecret with
    | some id, some secret =>
      let p := Oidc.GitHub.provider
      [(p, { id, secret, redirect := s!"{origin}/sign-in/{p.name}/callback" })]
    | _, _ => []
  google ++ github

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
              bucket := { name := s.s3Bucket, region := s.s3Region, endpoint := { host := s.s3Host } }
              creds := { accessKeyId := s.s3AccessKey, secretAccessKey := s.s3SecretKey }
              providers := providers.map (·.1.name) }
          signIn := { providers, key := s.oauthKey, secure := origin.startsWith "https:" } }

def head (s : Settings) (file : Nat) (deadline_ms : Nat) : IO (Rpc.Reply ShelfReply) := do
  let some key := S3.Key.of? (s.objectKey (Int64.ofNat file))
    | return .answer (.headObject none)
  let outcome ← try (S3.attempt s.bucket s.creds (.head key) { timeout_ms := deadline_ms }).block
    catch _ => return .unknown
  match outcome with
  | .answered (.found info) => return .answer (.headObject (some info.size))
  | .answered .missing => return .answer (.headObject none)
  | .answered (.refused _ _) | .answered .unreadable
  | .answered (.stored _) | .answered (.object _ _) | .answered .deleted
  | .answered (.listed _) | .answered (.started _) | .answered (.completed _)
  | .answered (.parts _) => return .unknown
  | .unsigned | .sourceFailed | .clientFailed | .unanswered _ => return .unknown

def performCall (s : Settings) (signIn : OAuth.SignIn)
    (req : ShelfCall) (deadline_ms : Nat) : IO (Rpc.Reply ShelfReply) := do
  match req with
  | .headObject file => head s file deadline_ms
  | .oauth c =>
    match ← signIn.performCall c deadline_ms with
    | .answer r => return .answer (.oauth r)
    | .unknown => return .unknown

end Shelf
