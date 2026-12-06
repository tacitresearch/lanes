import Rookery.Domain

/-!
# Authentication, typed routes, and password extension effect for rookery

Defines two separate `Effect.AuthScheme`s — `browserAuth` (cookie sessions + CSRF + `Flash`) for
`browserSubRouter`, and `apiAuthScheme` (Bearer tokens + JSON errors) for `apiSubRouter` under
`prefixSegs := ["api"]` — eliminating any `req.path.head? == some "api"` dispatch hack.
-/

namespace Rookery.Web

open Lanes Lanes.Http Lanes.Http.Effect

/-- Deployment settings for the web layer. -/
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

def home : TypedRoute Unit Unit := .get .root
def style : TypedRoute Unit Unit := .get (.seg "style.css")
def login : TypedRoute Unit Unit := .get (.seg "login")
def logIn : TypedRoute Unit Unit := .post (.seg "login")
def signUp : TypedRoute Unit Unit := .post (.seg "signup")
def logOut : TypedRoute Unit Unit := .post (.seg "logout")
def token : TypedRoute Unit Unit := .post (.seg "token")
def timeline : TypedRoute Unit Unit := .get (.seg "timeline")
def timelineLive : TypedRoute Unit Unit := .get ("timeline" /> .seg "live")
def post : TypedRoute Unit Unit := .post (.seg "post")
def delete : TypedRoute Unit Unit := .post (.seg "delete")
def follow : TypedRoute Unit Unit := .post (.seg "follow")
def unfollow : TypedRoute Unit Unit := .post (.seg "unfollow")
def profile : TypedRoute Slug Unit := .get ("u" /> .slug)
def profilePosts : TypedRoute Slug Unit := .get ("u" /> .slug </ "posts")

-- Relative to `apiSubRouter` (`prefixSegs := ["api"]`).
def apiTimeline : TypedRoute Unit Unit := .get (.seg "timeline")
def apiPost : TypedRoute Unit Unit := .post (.seg "post")
def apiDelete : TypedRoute Unit Unit := .post (.seg "delete")
def apiFollow : TypedRoute Unit Unit := .post (.seg "follow")
def apiUnfollow : TypedRoute Unit Unit := .post (.seg "unfollow")
def apiProfile : TypedRoute Slug Unit := .get ("u" /> .slug)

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

/-- Extension effect for off-loop Argon2id password hashing and verification (with rehash). -/
inductive PasswordExt : Type → Type where
  | hash (password : String) : PasswordExt (Option String)
  | check (password : String) (stored : Option String) : PasswordExt Checked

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

/-- Browser sub-router authentication: signed session cookies, CSRF form tokens, and flash notices. -/
def browserAuth (s : Settings) : AuthScheme RookeryQuery BrowserUser where
  verify now_s req :=
    (req.cookie? sessionCookie >>= Auth.verify s.keys { name := "session" } now_s >>= numbered?).map
      fun (sid, name) => ({ name, session := sid }, sessionOf name sid, true)
  keys := some s.keys
  origin := some s.origin
  flash := some s.flash
  onUnauthenticated _ := notLoggedIn
  onForbidden _ := forbidden

/-- Bot API sub-router authentication: signed Bearer tokens, JSON errors, no cookies. -/
def apiAuthScheme (s : Settings) : AuthScheme RookeryQuery BotUser where
  verify now_s req :=
    (bearer? req >>= Auth.verify s.keys { name := "api" } now_s >>= numbered?).map
      fun (gen, name) => ({ name, generation := gen }, "", false)
  keys := some s.keys
  origin := some s.origin
  onUnauthenticated _ := jsonError "a token is missing or does not verify" 401
  onForbidden _ := jsonError "forbidden" 403

/-- Pure Argon2id check returning `.right hash (some newHash)` when the stored cost differs. -/
def check (s : Settings) (salt : ByteArray) (h : salt.size = 16) (password : String)
    (stored : Option String) : Checked :=
  match stored, stored >>= Auth.Stored.read? with
  | some hash, some st =>
    match s.password.verify password st with
    | .wrong => .wrong stored
    | .ok => .right hash none
    | .rehash => .right hash ((s.password.hash salt h password).map Auth.Phc.encode)
  | _, _ => .wrong stored

/-- Deterministic interpreter for `PasswordExt` used by `EffectRouter.Loopback` and proofs. -/
def runPasswordExtPure (s : Settings) (salt : ByteArray) (h : salt.size = 16) :
    ∀ {β : Type}, PasswordExt β → β
  | _, .hash password => (s.password.hash salt h password).map Auth.Phc.encode
  | _, .check password stored => check s salt h password stored

end Rookery.Web
