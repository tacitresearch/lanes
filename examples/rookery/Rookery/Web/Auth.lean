import Rookery.Domain

/-!
# The web front and the API

Typed `Http.Router` with server-rendered HTML views (and full-SSR live hydration) for people, and
a JSON API for bots. Authentication (`authScheme`), CSRF protection, body size limits, and default
HTML security headers are enforced directly by the router (`Lanes/Web/Http/RouterSound.lean`),
eliminating header smuggling and domain `json : Bool` flags.

Password hashing and verification (Argon2id) run only on `POST /signup` and `POST /login` via
`EdgeRoute`s (`Rookery/Serve.lean`), calling the pure helpers `hashSignUp` and `checkLogIn` here.
All other routes run directly on the multi-core event loops without offload.
-/

namespace Rookery.Web

open Lanes Lanes.Http
open scoped Lanes.Html

/-- What the router and password edge handlers are built with. The key and pepper are deployment
secrets. -/
structure Settings where
  keys : Auth.Keys
  /-- How long a session's cookie is good for, in seconds; the system may end it sooner. -/
  session_s : Nat := 30 * 24 * 3600
  /-- How long an API token is good for, in seconds; a newer one ends it sooner. -/
  apiToken_s : Nat := 365 * 24 * 3600
  password : Auth.Password
  /-- The origin pages are served from, which a cross-site form does not have. -/
  origin : String
  /-- Whether the session cookie is sent only over HTTPS: true behind TLS. -/
  secure : Bool
  minPassword : Nat := 8
  maxBody_bytes : Nat := 4096

namespace Routes

def home : Route Unit := .get .root
def style : Route Unit := .get (.seg "style.css")
def login : Route Unit := .get (.seg "login")
def logIn : Route Unit := .post (.seg "login")
def signUp : Route Unit := .post (.seg "signup")
def logOut : Route Unit := .post (.seg "logout")
def token : Route Unit := .post (.seg "token")
def timeline : Route Unit := .get (.seg "timeline")
/-- The timeline as its live route reads it (`docs/LIVE.md`). -/
def timelineLive : Route Unit := .get ("timeline" /> .seg "live")
def post : Route Unit := .post (.seg "post")
def delete : Route Unit := .post (.seg "delete")
def follow : Route Unit := .post (.seg "follow")
def unfollow : Route Unit := .post (.seg "unfollow")
def profile : Route Slug := .get ("u" /> .slug)
def profilePosts : Route Slug := .get ("u" /> .slug </ "posts")
def apiTimeline : Route Unit := .get ("api" /> .seg "timeline")
def apiPost : Route Unit := .post ("api" /> .seg "post")
def apiDelete : Route Unit := .post ("api" /> .seg "delete")
def apiFollow : Route Unit := .post ("api" /> .seg "follow")
def apiUnfollow : Route Unit := .post ("api" /> .seg "unfollow")
def apiProfile : Route Slug := .get ("api" /> "u" /> .slug)

end Routes

def sessionCookie : String := "rookery_session"

/-! ## Sessions, tokens, and router authentication -/

/-- Verified caller identity minted by `authScheme`. -/
inductive Identity where
  | browser (name : Name) (session : Int64)
  | bot (name : Name) (generation : Int64)
  deriving DecidableEq, Repr

/-- A session as its token's payload, and what its form tokens are bound to. -/
def sessionOf (name : Name) (session : Int64) : String := s!"{session.toInt}.{name.val}"

/-- The token of a session's cookie, signed at `at_s`. -/
def sessionToken (s : Settings) (name : Name) (session : Int64) (at_s : Nat) : String :=
  Auth.sign s.keys { name := "session" } (at_s + s.session_s) (sessionOf name session)

def apiToken (s : Settings) (name : Name) (generation : Int64) (at_s : Nat) : String :=
  Auth.sign s.keys { name := "api" } (at_s + s.apiToken_s) s!"{generation.toInt}.{name.val}"

/-- A number and a name, as a session's and a token's payloads hold them. -/
def numbered? (payload : String) : Option (Int64 × Name) :=
  match payload.splitOn "." with
  | [k, name] => do return (Int64.ofInt (← k.toInt?), ← Name.ofString? name)
  | _ => none

def bearer? (r : Http.Request) : Option String := do
  let value ← r.header? "authorization"
  match value.splitOn " " with
  | ["Bearer", token] => some token
  | _ => none

def cookie (s : Settings) (value : String) : Cookie :=
  { name := sessionCookie, value, secure := s.secure, sameSite := .lax }

def notLoggedIn : Http.Response :=
  (Http.Response.redirect (Routes.login.link ())).hxRedirect Routes.login ()

def forbidden : Http.Response :=
  Http.Response.text "forbidden\n" 403

def jsonError (text : String) (status : Nat) : Http.Response :=
  Http.Response.json (Json.mkObj [("error", toJson text)]).compress status

def authScheme (s : Settings) : AuthScheme Identity where
  verify now_s req :=
    if req.path.head? == some "api" then
      (bearer? req >>= Auth.verify s.keys { name := "api" } now_s >>= numbered?).map fun (gen, name) =>
        (.bot name gen, "", false)
    else
      (req.cookie? sessionCookie >>= Auth.verify s.keys { name := "session" } now_s >>= numbered?).map
        fun (sid, name) => (.browser name sid, sessionOf name sid, true)
  keys := some s.keys
  origin := some s.origin
  onUnauthenticated req :=
    if req.path.head? == some "api" then jsonError "a token is missing or does not verify" 401
    else notLoggedIn
  onForbidden _ := forbidden


end Rookery.Web
