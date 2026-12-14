import Lanes
import Lanes.Services.S3
import Lanes.Services.Oidc

/-!
What `shelf` reads from its environment, once at start: the shelf's limits (`Config`), its keys,
its bucket and the providers it signs in with (`Setup`), and the reader of all of it (`setup`).
-/

namespace Shelf

open Lanes

/-- The shelf's limits: `main` reads one, and the writes and the router take the same one. -/
structure Config where
  /-- Uploads on the shelf at once, begun or stored. `begin` reads them in one scan, so at most
  `Sql.Scan.limit_max`. -/
  maxFiles : Nat := 100
  /-- The sizes of a file the store takes, in bytes. -/
  length : S3.Post.Length := ⟨1, 10 * 1024 * 1024, by decide, by decide⟩
  /-- How long an upload's form is good for. -/
  upload_s : SigV4.Expiry := ⟨900, by decide⟩
  /-- How long a link to a file is good for. -/
  link_s : SigV4.Expiry := ⟨3600, by decide⟩
  /-- How long the store has to say whether it holds a file. -/
  head_ms : Nat := 5000
  /-- How long a session's cookie lets its member in, in seconds. -/
  session_s : Nat := 7 * 24 * 3600

/-- A provider the environment configures: its name as a path segment, and its client's id and
secret. -/
structure Provider where
  provider : OAuth.Provider
  /-- The provider's name in the sign-in's routes, `/sign-in/<name>`. -/
  name : Http.Slug
  /-- The id the provider gave the shelf's OAuth client. -/
  clientId : String
  /-- The secret the provider gave the shelf's OAuth client. -/
  secret : Secret

/-- What `shelf` reads from its environment at start. -/
structure Setup where
  /-- The library's own settings: the origin, the port, the database. -/
  env : App.EnvConfig
  config : Config
  /-- The key session cookies and form tokens are sealed with. -/
  sessionKey : Hmac.Key
  /-- The key the sign-in's browser-binding cookies are signed with. -/
  oauthKey : Hmac.Key
  bucket : S3.Bucket
  /-- The credentials the shelf signs its forms, its links and its `HEAD` requests with. -/
  creds : SigV4.Credentials
  providers : List Provider

open Environment in
/-- The provider `p`, under `name`, when `<var>_CLIENT_ID` and `<var>_CLIENT_SECRET` are set,
`none` when neither is; one without the other is a problem (`pairOrNeither`). -/
def provider? (p : OAuth.Provider) (name : Http.Slug) (var : String) :
    Environment.Reader (Option Provider) := do
  let clientId ← opt s!"{var}_CLIENT_ID" (doc := s!"Optional {p.name} OAuth client ID.")
  let secret ← secret? s!"{var}_CLIENT_SECRET" (doc := s!"Optional {p.name} OAuth client secret.")
  return (← pairOrNeither (s!"{var}_CLIENT_ID", clientId) (s!"{var}_CLIENT_SECRET", secret)).map
    fun (clientId, secret) => { provider := p, name, clientId, secret }

open Environment in
/-- The reader of `Setup`: `describe setup` lists the variables. -/
def setup : Environment.Reader Setup := do
  let env ← App.envReader
  let maxFiles ← get "SHELF_MAX_FILES" ({} : Config).maxFiles
    (doc := "Uploads on the shelf at once, begun or stored.")
    (rules := [.atLeast 1, .atMost Db.Sql.Scan.limit_max])
  let sessionKey ← key "SHELF_SESSION_KEY"
    (doc := "Key session cookies and form tokens are sealed with: at least 32 bytes of text.")
  let oauthKey ← key "SHELF_OAUTH_KEY"
    (doc := "Signing key for OAuth callback state cookies: at least 32 bytes of text.")
  distinct [("SHELF_SESSION_KEY", some sessionKey.bytes), ("SHELF_OAUTH_KEY", some oauthKey.bytes)]
  return {
    env, sessionKey, oauthKey
    config := { maxFiles }
    bucket := {
      name := (← get "S3_BUCKET" "shelf" (doc := "S3 bucket name for uploaded files."))
      region := (← get "S3_REGION" "us-east-1" (doc := "S3 region for SigV4 signing."))
      endpoint := { host := (← get "S3_HOST" "s3.us-east-1.amazonaws.com" (doc := "S3 endpoint host.")) } }
    creds := {
      accessKeyId := (← get "AWS_ACCESS_KEY_ID" "dev" (doc := "S3 access key ID."))
      secretAccessKey := (← secret "AWS_SECRET_ACCESS_KEY" (doc := "S3 secret access key.")) }
    providers := [← provider? Oidc.Google.provider ⟨Oidc.Google.provider.name, by decide⟩ "GOOGLE",
      ← provider? Oidc.GitHub.provider ⟨Oidc.GitHub.provider.name, by decide⟩ "GITHUB"].filterMap id }

end Shelf
