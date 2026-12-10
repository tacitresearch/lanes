import Rookery.Domain

/-! # Rookery's settings, routes, the browser's and the bots' authentication, and password work -/

namespace Rookery.Web

open Lanes Lanes.Http

structure Settings where
  keys : Auth.Keys
  session_s : Nat := 30 * 24 * 3600
  apiToken_s : Nat := 365 * 24 * 3600
  password : Auth.Password
  origin : String
  secure : Bool
  minPassword : Nat := 8
  maxBody_bytes : Nat := 4096

def Settings.flash (s : Settings) : Flash.Config :=
  { secure := s.secure }

namespace Routes

def cursorQuery : Query (Option TimelineCursor) :=
  (Query.both (Query.optInt64 "before_s") (Query.optInt64 "before_id")).map
    (fun | (some s, some i) => some { posted_s := s, id := i } | _ => none)
    (fun | some c => (some c.posted_s, some c.id) | none => (none, none))

def home : Route Unit (Option TimelineCursor) := (Route.get .root).params cursorQuery
def style : Route Unit Unit := .get (.seg "style.css")
def login : Route Unit Unit := .get (.seg "login")
def logIn : Route Unit Unit := .post (.seg "login")
def signUp : Route Unit Unit := .post (.seg "signup")
def logOut : Route Unit Unit := .post (.seg "logout")
def token : Route Unit Unit := .post (.seg "token")
def timeline : Route Unit (Option TimelineCursor) :=
  (Route.get (.seg "timeline")).params cursorQuery
def timelineLive : Route Unit (Option TimelineCursor) :=
  (Route.get ("timeline" /> .seg "live")).params cursorQuery
def post : Route Unit Unit := .post (.seg "post")
def delete : Route Unit Unit := .post (.seg "delete")
def follow : Route Unit Unit := .post (.seg "follow")
def unfollow : Route Unit Unit := .post (.seg "unfollow")
def profile : Route Slug (Option TimelineCursor) :=
  (Route.get ("u" /> .slug)).params cursorQuery
def profilePosts : Route Slug (Option TimelineCursor) :=
  (Route.get ("u" /> .slug </ "posts")).params cursorQuery

-- Relative to `apiSubRouter` (`prefixSegs := ["api"]`).
def apiTimeline : Route Unit (Option TimelineCursor) :=
  (Route.get (.seg "timeline")).params cursorQuery
def apiPost : Route Unit Unit := .post (.seg "post")
def apiDelete : Route Unit Unit := .post (.seg "delete")
def apiFollow : Route Unit Unit := .post (.seg "follow")
def apiUnfollow : Route Unit Unit := .post (.seg "unfollow")
def apiProfile : Route Slug (Option TimelineCursor) :=
  (Route.get ("u" /> .slug)).params cursorQuery

end Routes

def sessionCookie : String := "rookery_session"

/-! ## Distinct browser and bot identities -/

structure BrowserUser where
  name : Name
  session : Int64
  deriving DecidableEq, Repr

structure BotUser where
  name : Name
  generation : Int64
  deriving DecidableEq, Repr

/-- Session cookie payload and CSRF binding scope. -/
def sessionOf (name : Name) (session : Int64) : String :=
  s!"{session.toInt}.{name.val}"

def sessionToken (s : Settings) (name : Name) (session : Int64) (at_s : Nat) : String :=
  Auth.sign s.keys { name := "session" } (at_s + s.session_s) (sessionOf name session)

def apiToken (s : Settings) (name : Name) (generation : Int64) (at_s : Nat) : String :=
  Auth.sign s.keys { name := "api" } (at_s + s.apiToken_s) s!"{generation.toInt}.{name.val}"

def numbered? (payload : String) : Option (Int64 × Name) :=
  match payload.splitOn "." with
  | [k, name] => do return (Int64.ofInt (← k.toInt?), ← Name.ofString? name)
  | _ => none

def bearer? (r : Http.Request) : Option String := do
  let value ← r.header? "authorization"
  match value.splitOn " " with
  | ["Bearer", tok] => some tok
  | _ => none

def cookie (s : Settings) (value : String) : Cookie :=
  { name := sessionCookie, value, secure := s.secure, sameSite := .lax }

def notLoggedIn : Http.Response :=
  (Http.Response.redirect (Routes.login.link ())).hxRedirect Routes.login ()

def forbidden : Http.Response :=
  Http.Response.text "forbidden\n" 403

def jsonError (text : String) (status : Nat) : Http.Response :=
  Http.Response.json (Json.mkObj [("error", toJson text)]).compress status

def browserAuth (s : Settings) : AuthScheme RookeryDb BrowserUser RookeryError where
  verify now_s req :=
    (req.cookie? sessionCookie >>= Auth.verify s.keys { name := "session" } now_s >>= numbered?).map
      fun (sid, name) =>
        { cred := { name, session := sid }, sessionKey := sessionOf name sid, source := .cookie }
  keys := some s.keys
  origin := some s.origin
  flash := some s.flash
  onUnauthenticated _ := notLoggedIn
  onForbidden _ := forbidden

def apiAuthScheme (s : Settings) : AuthScheme RookeryDb BotUser RookeryError where
  verify now_s req :=
    (bearer? req >>= Auth.verify s.keys { name := "api" } now_s >>= numbered?).map
      fun (gen, name) =>
        { cred := { name, generation := gen }, sessionKey := "", source := .header }
  keys := some s.keys
  origin := some s.origin
  onUnauthenticated _ := jsonError "a token is missing or does not verify" 401
  onForbidden _ := jsonError "forbidden" 403

/-- The password against the stored hash; right at another cost, it is hashed again at this one. -/
def check (s : Settings) (salt : ByteArray) (h : salt.size = 16) (password : String)
    (stored : Option String) : Checked :=
  match stored, stored >>= Auth.Stored.read? with
  | some hash, some st =>
    match s.password.verify password st with
    | .wrong => .wrong stored
    | .ok => .right hash none
    | .rehash => .right hash ((s.password.hash salt h password).map Auth.Phc.encode)
  | _, _ => .wrong stored

end Rookery.Web
