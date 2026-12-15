import Lanes
import Lanes.Services.S3
import Lanes.Services.Oidc

/-!
What `shelf` reads from its environment, once at start: the shelf's limits and its members
(`Config`, `Admit`), its keys, its bucket and the providers it signs in with (`Setup`), and the
reader of all of it (`setup`).
-/

namespace Shelf

open Lanes

/-- How many uploads the shelf holds at most: at least one, and at most what one scan reads
(`Sql.Scan.limit_max`), so the page, which lists one scan, shows every upload. -/
abbrev MaxFiles := { n : Nat // 0 < n ∧ n ≤ Db.Sql.Scan.limit_max }

/-- A bound is read as a whole number from 1 to `Sql.Scan.limit_max`; any other text is refused
at start. -/
instance : Environment.Value MaxFiles :=
  .refine (fun s => s.toNat?.bind fun n =>
      if h : 0 < n ∧ n ≤ Db.Sql.Scan.limit_max then some ⟨n, h⟩ else none)
    (toString ·.val) s!"a whole number from 1 to {Db.Sql.Scan.limit_max}"

/-- Who is a member of the shelf, by the email address their provider verified, its letters in
any case: one address, or every address at a domain (`@example.com`, not its subdomains) of an
account the provider says the domain administers (`Admit.admits`). -/
inductive Admit where
  /-- The address, in lower case. -/
  | address (email : String)
  /-- The domain after the `@`, in lower case. -/
  | domain (name : String)
  deriving DecidableEq, Repr

/-- An entry as it is written: `name@domain`, one address, or `@domain`, every address at it. Any
other text, an empty side or a second `@` included, is none. -/
def Admit.parse? (s : String) : Option Admit :=
  match (s.toLower.splitOn "@") with
  | ["", d] => if d.isEmpty then none else some (.domain d)
  | [l, d] => if l.isEmpty || d.isEmpty then none else some (.address s.toLower)
  | _ => none

/-- An entry as `Admit.parse?` reads it. -/
def Admit.text : Admit → String
  | .address email => email
  | .domain name => "@" ++ name

/-- Entries are read by `Admit.parse?`; a list of them is separated by commas. -/
instance : Environment.Value Admit :=
  .refine Admit.parse? Admit.text "an email address, or @ and a domain"

/-- How long past its form's expiry a pending upload is kept: at most a day. -/
abbrev Grace := { s : Nat // s ≤ 24 * 3600 }

/-- How long the store has to answer a `HEAD`, in milliseconds: from one to a minute's worth. -/
abbrev HeadDeadline := { ms : Nat // 0 < ms ∧ ms ≤ 60_000 }

/-- How long a session lasts, in seconds: from one to thirty days' worth. -/
abbrev SessionLife := { s : Nat // 0 < s ∧ s ≤ 30 * 24 * 3600 }

/-- The shelf's limits and who its members are: the writes, the router and the sign-in take the
same one. `setup` reads `maxFiles`, `pendingMax` and `members` from the environment; the other
fields are these defaults, which no variable changes. -/
structure Config where
  /-- Uploads on the shelf at once, begun or stored. -/
  maxFiles : MaxFiles := ⟨100, by decide⟩
  /-- Pending uploads one member may hold at once. -/
  pendingMax : MaxFiles := ⟨10, by decide⟩
  /-- Who may sign in: no one when it is empty. -/
  members : List Admit := []
  /-- The sizes of a file the store takes, in bytes. -/
  length : S3.Post.Length := ⟨1, 10 * 1024 * 1024, by decide, by decide⟩
  /-- How long an upload's form is good for. -/
  upload_s : SigV4.Expiry := ⟨900, by decide⟩
  /-- How long past its form's expiry a pending upload is kept before it is pruned: an upload
  begun just before the form expired may still be on its way to the store, and its `uploaded`
  after it, its `HEAD` included. -/
  prune_grace_s : Grace := ⟨3600, by decide⟩
  /-- How long a link to a file is good for. -/
  link_s : SigV4.Expiry := ⟨3600, by decide⟩
  /-- How long the store has to say whether it holds a file. -/
  head_ms : HeadDeadline := ⟨5000, by decide⟩
  /-- How long a session lasts before expiring. -/
  session_s : SessionLife := ⟨7 * 24 * 3600, by decide⟩
  /-- How the outbox of S3 object deletes is worked: attempts, lease and backoff. -/
  jobs : Db.Jobs.Config := { attempts_max := 5, lease_ms := 30000, backoff_ms := 1000 }
  /-- How long a delete attempt waits for S3: under the lease, so that it has ended before another
  worker may claim its job. -/
  attempt_ms : Nat := 10000
  attempt_lt_lease : attempt_ms < jobs.lease_ms := by decide
  /-- How long the delete worker waits between rounds that find nothing due. -/
  poll_ms : Nat := 1000

/-- The sessions table's lifetime configuration: both idle and absolute lifetime are
`Config.session_s`, matching the sealed cookie's expiry. -/
def Config.sessions (config : Config) : Auth.Rows.Sessions.Config :=
  { idle_s := config.session_s.val, absolute_s := config.session_s.val }

/-- A provider the environment configures: its name as a path segment, and its client's id and
secret. -/
structure Provider where
  /-- The provider's endpoints and how it says who signed in. -/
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
  /-- The shelf's limits and members. -/
  config : Config
  /-- The key session cookies and form tokens are sealed with. -/
  sessionKey : Hmac.Key
  /-- The key the sign-in's browser-binding cookies are signed with. -/
  oauthKey : Hmac.Key
  /-- The bucket uploads go to. -/
  bucket : S3.Bucket
  /-- The credentials the shelf signs its forms, its links and its `HEAD` requests with. -/
  creds : SigV4.Credentials
  /-- The providers a member signs in with. -/
  providers : List Provider

open Environment in
/-- The provider `p`, called `display` in the variables' docs, under `name`, when
`<var>_CLIENT_ID` and `<var>_CLIENT_SECRET` are set, `none` when neither is; one without the other
is a problem (`pairOrNeither`). -/
def provider? (p : OAuth.Provider) (display : String) (name : Http.Slug) (var : String) :
    Environment.Reader (Option Provider) := do
  let clientId ← opt s!"{var}_CLIENT_ID" (doc := s!"Optional {display} OAuth client ID.")
  let secret ← secret? s!"{var}_CLIENT_SECRET" (doc := s!"Optional {display} OAuth client secret.")
  return (← pairOrNeither (s!"{var}_CLIENT_ID", clientId) (s!"{var}_CLIENT_SECRET", secret)).map
    fun (clientId, secret) => { provider := p, name, clientId, secret }

open Environment in
/-- The reader of `Setup`: `describe setup` lists the variables. -/
def setup : Environment.Reader Setup := do
  let env ← App.envReader .store
  let maxFiles ← get "SHELF_MAX_FILES" ({} : Config).maxFiles
    (doc := s!"Uploads on the shelf at once, begun or stored: from 1 to {Db.Sql.Scan.limit_max}.")
  let pendingMax ← get "SHELF_MAX_PENDING" ({} : Config).pendingMax
    (doc := s!"Pending uploads one member may hold at once: from 1 to {Db.Sql.Scan.limit_max}.")
  let members ← get "SHELF_MEMBERS" ([] : List Admit)
    (doc := "Who may sign in, by the email address their provider verified, separated by commas: \
      an address, or @ and a domain for every address at it of an account the provider says \
      the domain administers (Google Workspace). Unset, no one can.")
  let sessionKey ← key "SHELF_SESSION_KEY"
    (doc := "Key session cookies and form tokens are sealed with: at least 32 bytes of text.")
  let oauthKey ← key "SHELF_OAUTH_KEY"
    (doc := "Signing key for OAuth callback state cookies: at least 32 bytes of text.")
  distinct [("SHELF_SESSION_KEY", some sessionKey.bytes), ("SHELF_OAUTH_KEY", some oauthKey.bytes)]
  return {
    env, sessionKey, oauthKey
    config := { maxFiles, pendingMax, members }
    bucket := {
      name := (← need "S3_BUCKET" (doc := "S3 bucket name for uploaded files."))
      region := (← get "S3_REGION" "us-east-1" (doc := "S3 region for SigV4 signing."))
      endpoint := { host := (← get "S3_HOST" "s3.us-east-1.amazonaws.com" (doc := "S3 endpoint host.")) } }
    creds := {
      accessKeyId := (← need "AWS_ACCESS_KEY_ID" (doc := "S3 access key ID."))
      secretAccessKey := (← secret "AWS_SECRET_ACCESS_KEY" (doc := "S3 secret access key.")) }
    providers := [
      ← provider? Oidc.Google.provider "Google" ⟨Oidc.Google.provider.name, by decide⟩ "GOOGLE",
      ← provider? Oidc.GitHub.provider "GitHub" ⟨Oidc.GitHub.provider.name, by decide⟩ "GITHUB"
    ].filterMap id }

end Shelf
