import Rookery.Domain

/-! # Rookery's settings, routes, the browser's and the bots' authentication, and password work -/

namespace Rookery.Web

open Lanes Lanes.Http Lanes.Http.Effect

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

def cursorQuery : QuerySpec (Option TimelineCursor) :=
  (QuerySpec.both (QuerySpec.optInt64 "before_s") (QuerySpec.optInt64 "before_id")).map
    (fun | (some s, some i) => some { posted_s := s, id := i } | _ => none)
    (fun | some c => (some c.posted_s, some c.id) | none => (none, none))

def home : TypedRoute Unit (Option TimelineCursor) := (TypedRoute.get .root).withQuery cursorQuery
def style : TypedRoute Unit Unit := .get (.seg "style.css")
def login : TypedRoute Unit Unit := .get (.seg "login")
def logIn : TypedRoute Unit Unit := .post (.seg "login")
def signUp : TypedRoute Unit Unit := .post (.seg "signup")
def logOut : TypedRoute Unit Unit := .post (.seg "logout")
def token : TypedRoute Unit Unit := .post (.seg "token")
def timeline : TypedRoute Unit (Option TimelineCursor) :=
  (TypedRoute.get (.seg "timeline")).withQuery cursorQuery
def timelineLive : TypedRoute Unit (Option TimelineCursor) :=
  (TypedRoute.get ("timeline" /> .seg "live")).withQuery cursorQuery
def post : TypedRoute Unit Unit := .post (.seg "post")
def delete : TypedRoute Unit Unit := .post (.seg "delete")
def follow : TypedRoute Unit Unit := .post (.seg "follow")
def unfollow : TypedRoute Unit Unit := .post (.seg "unfollow")
def profile : TypedRoute Slug (Option TimelineCursor) :=
  (TypedRoute.get ("u" /> .slug)).withQuery cursorQuery
def profilePosts : TypedRoute Slug (Option TimelineCursor) :=
  (TypedRoute.get ("u" /> .slug </ "posts")).withQuery cursorQuery

-- Relative to `apiSubRouter` (`prefixSegs := ["api"]`).
def apiTimeline : TypedRoute Unit (Option TimelineCursor) :=
  (TypedRoute.get (.seg "timeline")).withQuery cursorQuery
def apiPost : TypedRoute Unit Unit := .post (.seg "post")
def apiDelete : TypedRoute Unit Unit := .post (.seg "delete")
def apiFollow : TypedRoute Unit Unit := .post (.seg "follow")
def apiUnfollow : TypedRoute Unit Unit := .post (.seg "unfollow")
def apiProfile : TypedRoute Slug (Option TimelineCursor) :=
  (TypedRoute.get ("u" /> .slug)).withQuery cursorQuery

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

/-- Password work, run off the loop: Argon2id is slow by design. -/
inductive PasswordExt : Type → Type where
  | hash (password : String) : PasswordExt (Option String)
  | check (password : String) (stored : Option String) : PasswordExt Checked

/-- The answer when no salt could be drawn. -/
def PasswordExt.refused : {β : Type} → PasswordExt β → β
  | _, .hash _ => none
  | _, .check _ stored => .wrong stored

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

def browserAuth (s : Settings) : AuthScheme (Db.QueryM RookeryDb RookeryError) BrowserUser where
  verify now_s req :=
    (req.cookie? sessionCookie >>= Auth.verify s.keys { name := "session" } now_s >>= numbered?).map
      fun (sid, name) => ({ name, session := sid }, sessionOf name sid, true)
  keys := some s.keys
  origin := some s.origin
  flash := some s.flash
  onUnauthenticated _ := notLoggedIn
  onForbidden _ := forbidden

def apiAuthScheme (s : Settings) : AuthScheme (Db.QueryM RookeryDb RookeryError) BotUser where
  verify now_s req :=
    (bearer? req >>= Auth.verify s.keys { name := "api" } now_s >>= numbered?).map
      fun (gen, name) => ({ name, generation := gen }, "", false)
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

def runPasswordExt (s : Settings) (salt : ByteArray) (h : salt.size = 16) :
    {β : Type} → PasswordExt β → β
  | _, .hash password => (s.password.hash salt h password).map Auth.Phc.encode
  | _, .check password stored => check s salt h password stored

end Rookery.Web
