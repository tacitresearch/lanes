import Rookery.Domain

/-! # Rookery's routes, its two ways in (a browser's session cookie and a bot's bearer token),
and the password check -/

namespace Rookery.Web

open Lanes Lanes.Db Lanes.Http

/-- What every handler reads (`r.env`): the limits, the keys sessions, tokens and forms are
signed with, how passwords are hashed, and the public origin. `Serve.settings` builds it once at
start. -/
structure Settings where
  config : Config
  keys : Auth.Keys
  password : Auth.Password
  origin : String

/-- Whether pages are served over `https:`, read from the origin, so the two cannot disagree. -/
def Settings.secure (s : Settings) : Bool := Http.Origin.isSecure s.origin

/-- The flash notices' cookie, `Secure` when the origin is. -/
def Settings.flash (s : Settings) : Flash.Config := { secure := s.secure }

/-- The session cookie's name: `__Host-` when served over `https:`, so that a sibling subdomain
cannot set it (`hostCookie`). -/
def Settings.sessionCookie (s : Settings) : String := hostCookie "rookery_session" s.secure

namespace Routes

/-- Where a page of a feed starts, in the query string: `?before_s=…&before_id=…`, the
`TimelineCursor` the API answers with as `next_cursor`. -/
def cursorQuery : Query (Option TimelineCursor) :=
  (Query.both (Query.optInt64 "before_s") (Query.optInt64 "before_id")).map
    (fun | (some before_s, some before_id) => some { before_s, before_id } | _ => none)
    (fun | some c => (some c.before_s, some c.before_id) | none => (none, none))

/-- The home page: the log-in page to no one, the timeline to a member. -/
def home : Route Unit (Option TimelineCursor) := (Route.get .root).params cursorQuery
/-- The log-in and sign-up page. -/
def login : Route Unit := .get (.seg "login")
/-- Log in. -/
def logIn : Route Unit := .post (.seg "login")
/-- Sign up. -/
def signUp : Route Unit := .post (.seg "signup")
/-- Log out of this session. -/
def logOut : Route Unit := .post (.seg "logout")
/-- Make a new API token, which ends every earlier one. -/
def token : Route Unit := .post (.seg "token")
/-- Post. -/
def post : Route Unit := .post (.seg "post")
/-- Delete one's own post. -/
def delete : Route Unit := .post (.seg "delete")
/-- Follow a member. -/
def follow : Route Unit := .post (.seg "follow")
/-- Stop following a member. -/
def unfollow : Route Unit := .post (.seg "unfollow")
/-- A member's profile and posts, a page at a time: `/u/<name>`. A segment that is no name
matches no route, so it is answered `404` before a handler runs. -/
def profile : Route Name (Option TimelineCursor) :=
  (Route.get ("u" /> Path.slug.refine Name.ofSlug? Name.slug Name.ofSlug?_slug
    Name.slug_of_ofSlug?)).params cursorQuery
/-- A bot's timeline, a page at a time: the API's alone. -/
def timeline : Route Unit (Option TimelineCursor) :=
  (Route.get (.seg "timeline")).params cursorQuery

/-- A route of the API as a client sends it, under `/api`. The API's sub-router serves the
routes above under that prefix (`apiSubRouter`), so each is written once. -/
def api {α β : Type} (r : Route α β) : Route α β := r.under ["api"]

end Routes

/-! ## Who a request is: a browser's member and session, or a bot's member and token -/

/-- A member signed in by a session cookie, the session, and whether the account is a person's
or a bot's, which no command changes once it is made. -/
structure BrowserUser where
  name : Name
  session : Int64
  kind : Kind
  deriving DecidableEq, Repr

/-- A member signed in by an API token, and the token's generation. -/
structure BotUser where
  name : Name
  generation : Int64
  deriving DecidableEq, Repr

/-- What a session cookie carries, sealed: the session, the member it was opened for, and their
account's kind. -/
lanes_data structure SessionClaim where
  session : Int64
  name : Name
  kind : Kind
  deriving ToJson, FromJson

/-- What an API token carries, sealed: the member, and the generation of their token. -/
lanes_data structure BotClaim where
  generation : Int64
  name : Name
  deriving ToJson, FromJson

/-- The key a session's forms and live streams are bound to (`Auth.formToken`,
`Router.liveCheckSession`): its claim as JSON text, read back by `SessionClaim.ofKey?`. -/
def SessionClaim.key (c : SessionClaim) : String := Json.text c

/-- The claim a session key holds. -/
def SessionClaim.ofKey? (key : String) : Option SessionClaim := Json.ofText? key

/-- Session cookies. A box opens only under its own purpose, so a session cookie is no API token
and an API token no session cookie. -/
def sessionBox : Auth.Box SessionClaim := ⟨{ name := "rookery-session" }⟩

/-- API tokens. -/
def apiBox : Auth.Box BotClaim := ⟨{ name := "rookery-api" }⟩

/-- The session cookie of `claim`, made at `at_s` and lasting as long as the session may
(`Config.session_s`); `none` past `Auth.box_max`, which a claim of a number and a name of at most
twenty letters never reaches. -/
def sessionCookie (s : Settings) (claim : SessionClaim) (at_s : Nat) : Option Cookie :=
  (sessionBox.box s.keys (at_s + s.config.session_s) claim).map fun value =>
    { name := s.sessionCookie, value, secure := s.secure, sameSite := .lax }

/-- The API token of `claim`, made at `at_s` (`Config.apiToken_s`). -/
def apiToken (s : Settings) (claim : BotClaim) (at_s : Nat) : Option String :=
  apiBox.box s.keys (at_s + s.config.apiToken_s) claim

/-- The cookie that clears the session cookie. -/
def clearSession (s : Settings) : Cookie :=
  { name := s.sessionCookie, value := "", secure := s.secure, sameSite := .lax }

/-- The answer to a request whose session ended after its cookie was sealed: to the log-in page,
with the cookie cleared. -/
def sessionGone (r : Request) (s : Settings) : Http.Response :=
  (Response.redirectFor r Routes.login ()).clearCookie (clearSession s)

/-- What a session cookie carries once it opens: the member and the session it names, and when
the request arrived, which the session's row is read at. -/
structure SessionCred where
  user : BrowserUser
  at_s : Int64

/-- The member a session cookie lets in: the session it names, while its row is open and live at
`at_s` and holds the member (`Auth.Rows.Sessions.holder`). A session logged out, closed or expired
lets no one in. -/
def sessionUserQuery (config : Config) (c : SessionCred) :
    QueryM RookeryDb Empty (Option BrowserUser) :=
  (fun holder => if holder == some c.user.name.val then some c.user else none) <$>
    Auth.Rows.Sessions.holder config.sessions RookeryDb.sessionsRef c.user.session c.at_s

/-- Whether the session a live stream was opened under (its key, `SessionClaim.key`) is still
open and live now. The router asks it of each stream's session (`Router.liveCheckSession`), so a
session logged out, closed or expired has its streams ended and a new subscription refused. No
request is in hand there, so the time is the store's (`DbM.nowMs`). -/
def liveSessionQuery (config : Config) (key : String) : QueryM RookeryDb RookeryError Bool :=
  match SessionClaim.ofKey? key with
  | none => return false
  | some c => do
    let now_s := (← DbM.nowMs) / 1000
    return (← (Auth.Rows.Sessions.holder config.sessions RookeryDb.sessionsRef c.session
      now_s).mapError Empty.elim) == some c.name.val

/-- The browser's sessions: a cookie that opens names a session, and the session's row decides
whether it lets anyone in (`sessionUserQuery`), on every route, so that a session logged out is
logged out everywhere. -/
def browserAuth (s : Settings) :
    AuthScheme RookeryDb BrowserUser RookeryError SessionCred where
  verify now_s req :=
    (req.cookie? s.sessionCookie >>= sessionBox.unbox? s.keys now_s).map fun c =>
      let user : BrowserUser := { name := c.name, session := c.session, kind := c.kind }
      { cred := { user, at_s := Int64.ofNat now_s }, source := .cookie c.key }
  resolve := .db fun c _ => (sessionUserQuery s.config c).mapError Empty.elim
  keys := some s.keys
  origin := some s.origin
  flash := some s.flash
  onUnauthenticated req := sessionGone req s
  onForbidden _ := Http.Response.text "forbidden\n" 403

/-- The member a token lets in: while it is the member's current token. A new token ends every
earlier one, on every route of the API. -/
def botUserQuery (c : BotClaim) : QueryM RookeryDb Empty (Option BotUser) :=
  (·.map fun _ => { name := c.name, generation := c.generation }) <$>
    bearerQuery c.name c.generation

/-- The bots' tokens: a bearer token that opens names a member and a generation, and the member's
row decides whether it is still their token (`botUserQuery`). -/
def apiAuth (s : Settings) : AuthScheme RookeryDb BotUser RookeryError BotClaim where
  verify now_s req :=
    (req.bearer? >>= apiBox.unbox? s.keys now_s).map fun c => { cred := c, source := .header }
  resolve := .db fun c _ => (botUserQuery c).mapError Empty.elim
  keys := some s.keys
  origin := some s.origin
  onUnauthenticated _ := Http.Response.jsonError "a token is missing, does not verify, or was replaced" 401
  onForbidden _ := Http.Response.jsonError "forbidden" 403

/-- The password against the stored hash; right at another cost, it is hashed again at this one.
A name with no account is refused without Argon2id work, so a log-in of it is quicker than one of
a wrong password. That says nothing a stranger cannot learn already: every account has a public
profile, and `GET /u/<name>` answers `404` for a name no one has. An application whose names are
private would check a fixed hash here, so that both take as long. -/
def check (s : Settings) (salt : ByteArray) (h : salt.size = 16) (password : String)
    (stored : Option PasswordHash) : Checked :=
  match stored with
  | none => .wrong none
  | some hash =>
    match s.password.verify password ((Auth.Stored.read? hash.val).get hash.property) with
    | .wrong => .wrong stored
    | .ok => .right hash none
    | .rehash => .right hash ((s.password.hash salt h password).map PasswordHash.ofPhc)

end Rookery.Web
