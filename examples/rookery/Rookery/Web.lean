import Rookery.App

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

/-! ## Views -/

def style : String :=
  "body{font-family:system-ui,sans-serif;max-width:40rem;margin:2rem auto;padding:0 1rem;" ++
  "line-height:1.4;color:#222}nav{display:flex;gap:1rem;align-items:center;" ++
  "border-bottom:1px solid #ddd;padding-bottom:.5rem}article{border-bottom:1px solid #eee;" ++
  "padding:.5rem 0}.meta{color:#777;font-size:.85rem}.error{color:#b00}" ++
  "textarea{width:100%;box-sizing:border-box}form{margin:.5rem 0}"

def assets : List Static.Asset :=
  [Static.Asset.ofText ["style.css"] style]

def Layout (title : String) (children : List Html) : Html :=
  <html lang="en">
    <head>
      <meta charset="utf-8"/>
      <meta name="viewport" content="width=device-width, initial-scale=1"/>
      <title>{title ++ " · rookery"}</title>
      <link rel="stylesheet" href={Routes.style.link ()}/>
      <script src="/_lanes/live.js"></script>
    </head>
    <body>{children}</body>
  </html>

def Error (text : String) : Html :=
  <span class="error">{text}</span>

def csrfInput (token : String) : Html :=
  <input type="hidden" name="csrf" value={token}/>

def LoginPage (notice : Option Html := none) (csrf : Option String := none) : Html :=
  Layout "Log in" [
    <main>
      <h1>"rookery"</h1>
      <p>"Short posts, by people and their bots."</p>
      <p id="notice">{notice}</p>
      <form method="post" action={Routes.logIn.link ()}>
        {csrf.map csrfInput}
        <h2>"Log in"</h2>
        <label>"Name " <input name="name" autocomplete="username" required/></label>
        <label>" Password " <input name="password" type="password" autocomplete="current-password" required/></label>
        <button type="submit">"Log in"</button>
      </form>
      <form method="post" action={Routes.signUp.link ()}>
        {csrf.map csrfInput}
        <h2>"Sign up"</h2>
        <label>"Name " <input name="name" autocomplete="username" required/></label>
        <label>" Password " <input name="password" type="password" autocomplete="new-password" required/></label>
        <label>" a bot " <input type="checkbox" name="bot" value="yes"/></label>
        <button type="submit">"Sign up"</button>
      </form>
    </main>]

def profileLink (n : String) : String :=
  ((Slug.ofString? n).map Routes.profile.link).getD (Routes.home.link ())

def Nav (csrf : String) (name : Name) : Html :=
  <nav>
    <a href={Routes.home.link ()}>"rookery"</a>
    <a href={profileLink name.val}>{name.val}</a>
    <form method="post" action={Routes.logOut.link ()}>
      {csrfInput csrf}
      <button type="submit">"Log out"</button>
    </form>
  </nav>

def Feed (posts : List Post) : Html :=
  if posts.isEmpty then <p>"No posts yet."</p>
  else
    <div>
      {posts.map fun q =>
        <article id={s!"post-{q.id.toInt}"}>
          <div class="meta"><a href={profileLink q.author}>{q.author}</a>{s!" · #{q.id.toInt}"}</div>
          <p>{q.body}</p>
        </article>}
    </div>

def HomePage (csrf : String) (name : Name) (posts : List Post)
    (live : Option (String × String) := none) : Html :=
  Layout "Home" [
    <Nav csrf={csrf} name={name}/>,
    <main>
      <form method="post" action={Routes.post.link ()}>
        {csrfInput csrf}
        <textarea name="body" rows="3" maxlength="280" required placeholder="What is happening?"></textarea>
        <button type="submit">"Post"</button>
        <span id="posted" role="status"></span>
      </form>
      <h2>"Timeline"</h2>
      <div {Hx.liveRegion Routes.timelineLive () (live.map (·.1)) (live.map (·.2))}>
        {Feed posts}
      </div>
      <h2>"Accounts"</h2>
      <form method="post" action={Routes.follow.link ()}>
        {csrfInput csrf}
        <input name="name" required placeholder="name"/>
        <button type="submit">"Follow"</button>
        <span id="followed" role="status"></span>
      </form>
      <form method="post" action={Routes.unfollow.link ()}>
        {csrfInput csrf}
        <input name="name" required placeholder="name"/>
        <button type="submit">"Unfollow"</button>
      </form>
      <form method="post" action={Routes.delete.link ()}>
        {csrfInput csrf}
        <input name="id" type="number" min="0" required placeholder="post number"/>
        <button type="submit">"Delete my post"</button>
        <span id="deleted" role="status"></span>
      </form>
      <h2>"API token"</h2>
      <p>"A bot posts with a token. A new one ends every earlier one."</p>
      <form method="post" action={Routes.token.link ()}>
        {csrfInput csrf}
        <button type="submit">"New token"</button>
      </form>
      <pre id="token"></pre>
    </main>]

def ProfilePage (whom : Slug) (posts : List Post) : Html :=
  Layout whom.text [
    <nav><a href={Routes.home.link ()}>"rookery"</a></nav>,
    <main>
      <h1>{whom.text}</h1>
      {Feed posts}
    </main>]

def page (html : Html) (status : Nat := 200) : Http.Response :=
  (Http.Response.html html.document status).noStore.noFraming

def fragment (html : Html) : Http.Response :=
  (Http.Response.html html.render).noStore.noFraming

/-! ## Pure Argon2id helpers for the sign-up and log-in edge routes -/

/-- What a log-in's password checked against the stored hash gives; with a hash not as the
deployment makes one now, its new hash under `salt`. -/
def check (s : Settings) (salt : ByteArray) (h : salt.size = 16) (name password : String)
    (stored : Option String) : Checked :=
  match stored, stored >>= Auth.Stored.read? with
  | some hash, some st => match s.password.verify name password st with
    | .wrong => .wrong stored
    | .ok => .right hash none
    | .rehash => .right hash (some (s.password.hash salt h password).encode)
  | _, _ => .wrong stored

/-- Parse and validate a sign-up or log-in form's name and password. -/
def parseCredentials (s : Settings) (r : Http.Request) (csrf : Option String := none) :
    Except Http.Response (Name × String) :=
  match r.field? "name" >>= Name.ofString?, r.field? "password" with
  | some name, some password =>
    if password.length < s.minPassword then
      .error (page (LoginPage (some (Error
        s!"A password has at least {s.minPassword} characters.")) csrf) 400)
    else .ok (name, password)
  | _, _ =>
    .error (page (LoginPage (some (Error
      "A name is one to twenty lowercase letters, digits and underscores.")) csrf) 400)

/-- Pure sign-up password hashing: produces `.signUp name hash bot` without ever putting passwords
in `Request` or headers. -/
def hashSignUp (s : Settings) (salt : ByteArray) (h : salt.size = 16) (r : Http.Request)
    (csrf : Option String := none) : Except Http.Response Request := do
  let (name, password) ← parseCredentials s r csrf
  let hash := (s.password.hash salt h password).encode
  return .signUp name hash (r.field? "bot" == some "yes")

/-- Pure log-in password check using already-parsed credentials and the stored hash read by the edge route. -/
def checkLogInCredentials (s : Settings) (salt : ByteArray) (h : salt.size = 16)
    (name : Name) (password : String) (read : Db.Result (Option String)) :
    Except Http.Response Request :=
  match read with
  | .committed stored => .ok (.logIn name (check s salt h name.val password stored))
  | .failed _ | .unknown =>
    .error (Http.Response.text "rookery is not available; try again.\n" 503)

/-- Pure log-in password check against the stored hash read by the edge route. -/
def checkLogIn (s : Settings) (salt : ByteArray) (h : salt.size = 16)
    (read : Db.Result (Option String)) (r : Http.Request) (csrf : Option String := none) :
    Except Http.Response Request := do
  let (name, password) ← parseCredentials s r csrf
  checkLogInCredentials s salt h name password read

/-! ## Request parsing & response rendering -/

def bodyOp (r : Http.Request) : Except Http.Response Action :=
  match r.field? "body" >>= Body.ofString? with
  | some body => .ok (.post body)
  | none => .error (fragment (Error "A post is one to 280 characters."))

def deleteOp (r : Http.Request) : Except Http.Response Action :=
  match r.field? "id" >>= String.toNat? with
  | some id =>
    if id < 2 ^ 63 then .ok (.delete (Int64.ofNat id))
    else .error (fragment (Error "A post's number is out of range."))
  | none => .error (fragment (Error "A post's number is a whole number."))

def nameOp (make : Name → Action) (r : Http.Request) : Except Http.Response Action :=
  match r.field? "name" >>= Name.ofString? with
  | some whom => .ok (make whom)
  | none => .error (fragment (Error "No such account."))

/-- What an API change carries: its `seq`, and what the call is about. -/
lanes_data structure Change where
  seq : Nat
  text : Option Body := none
  id : Option Nat := none
  name : Option Name := none
  deriving ToJson, FromJson

def jsonBody? {α : Type} [FromJson α] (r : Http.Request) : Option α := do
  (fromJson? (← (Json.parse (← String.fromUTF8? r.body)).toOption)).toOption

/-- A `seq` past what 63 bits hold is refused, so that every `seq` taken is one the store keeps. -/
def apiChange (name : Name) (generation : Int64) (r : Http.Request)
    (op : Change → Option Action) : Except Http.Response Request :=
  match jsonBody? r >>= fun (c : Change) => (op c).map (c.seq, ·) with
  | some (seq, op) =>
    if seq < 2 ^ 63 then .ok (.api name generation (Int64.ofNat seq) op)
    else .error (jsonError "seq is too large" 400)
  | none => .error (jsonError "the body is not what this call takes" 400)

def postJson (q : Post) : Json :=
  Json.mkObj [("id", toJson q.id.toInt), ("author", toJson q.author), ("body", toJson q.body)]

def jsonOk (fields : List (String × Json)) (status : Nat := 200) : Http.Response :=
  Http.Response.json (Json.mkObj fields).compress status

/-- An answer to a bot. -/
def encodeJson : Reply → Http.Response
  | .posted id => jsonOk [("id", toJson id.toInt)] 201
  | .deleted => jsonOk [("deleted", toJson true)]
  | .followed => jsonOk [("following", toJson true)]
  | .unfollowed => jsonOk [("following", toJson false)]
  | .feed posts => jsonOk [("posts", .arr (posts.map postJson).toArray)]
  | .rateLimited => jsonError "too many posts in this window; wait and try again" 429
  | .tooManyPosts => jsonError "the account keeps as many posts as it may; delete one" 409
  | .tooManyFollows => jsonError "the account follows as many as it may" 409
  | .noSuchAccount => jsonError "no such account" 404
  | .notYours => jsonError "the account has no post with that id" 404
  | .badToken => jsonError "a token is missing or does not verify" 401
  | .stale => jsonError "a request with a later seq was already acted on" 409
  | .reused => jsonError "this seq was already used for another request" 422
  | _ => jsonError "not an answer the API gives" 500

/-- An answer to a browser, for the account `name` the request was made as. -/
def encodeHtml (s : Settings) (name : Name) : Reply → Http.Response
  | .signedUp => page (LoginPage (some <span>"Signed up. Log in."</span>))
  | .nameTaken => page (LoginPage (some (Error "That name is taken."))) 409
  | .full => page (LoginPage (some (Error "No more accounts can be made."))) 503
  | .loggedIn session at_s =>
    (Http.Response.redirect (Routes.home.link ())).setCookie
      (cookie s (sessionToken s name session at_s.toInt.toNat))
  | .refused => page (LoginPage (some (Error "Wrong name or password."))) 401
  | .locked => page (LoginPage (some (Error "Too many failed log-ins. Try again later."))) 429
  | .loggedOut =>
    (Http.Response.redirect (Routes.login.link ())).clearCookie (cookie s "")
  | .noSession => notLoggedIn.clearCookie (cookie s "")
  | .token generation at_s =>
    fragment <span>{s!"Authorization: Bearer {apiToken s name generation at_s.toInt.toNat}"}</span>
  | .posted id => fragment <span>{s!"Posted #{id.toInt}."}</span>
  | .rateLimited => fragment (Error "Too many posts for now. Wait a minute.")
  | .tooManyPosts => fragment (Error "You keep as many posts as you may. Delete one first.")
  | .deleted => fragment <span>"Deleted."</span>
  | .notYours => fragment (Error "You have no post with that number.")
  | .followed => fragment <span>"Following."</span>
  | .unfollowed => fragment <span>"Not following."</span>
  | .noSuchAccount => fragment (Error "No such account.")
  | .tooManyFollows => fragment (Error "You follow as many as you may.")
  | .feed posts => fragment (Feed posts)
  | .badToken | .stale | .reused => forbidden

def onStore (render : Response → Http.Response) : Db.Result Response → Http.Response
  | .committed r => render r
  | .failed _ => Http.Response.text "Nothing was changed. Try again.\n" 503
  | .unknown =>
    Http.Response.text "The request may or may not have taken effect. Look before trying again.\n" 504

def askAt (ctx : Http.Ctx Identity) (req : Request) : Ask :=
  { at_s := Int64.ofNat ctx.arrived_s, request := req }

def browserRead (s : Settings) : RoutePolicy :=
  { auth := .required, csrf := false, maxBodyBytes := some s.maxBody_bytes }

def browserWrite (s : Settings) : RoutePolicy :=
  { auth := .required, csrf := true, maxBodyBytes := some s.maxBody_bytes }

def publicPolicy (s : Settings) : RoutePolicy :=
  { auth := .any, csrf := false, maxBodyBytes := some s.maxBody_bytes }

def apiAuth (s : Settings) : RoutePolicy :=
  RoutePolicy.api (auth := .required) (maxBodyBytes := some s.maxBody_bytes)

def apiPublic (s : Settings) : RoutePolicy :=
  RoutePolicy.api (auth := .any) (maxBodyBytes := some s.maxBody_bytes)

def browserTxn (s : Settings) {α : Type} (route : Route α)
    (build : α → Http.Request → Name → Int64 → Except Http.Response Request)
    (policy : RoutePolicy := browserWrite s) : Endpoint Identity Ask Response :=
  Endpoint.txnAuthRaw route (fun a ctx me =>
    match me.user with
    | .browser name sid => do
      let req ← build a ctx.request name sid
      .ok (askAt ctx req, onStore fun r => encodeHtml s r.name r.reply)
    | .bot .. => .error notLoggedIn) policy

def botTxn (s : Settings) {α : Type} (route : Route α)
    (op : Change → Option Action) : Endpoint Identity Ask Response :=
  Endpoint.txnAuthRaw route (fun _ ctx me =>
    match me.user with
    | .bot name gen => do
      let req ← apiChange name gen ctx.request op
      .ok (askAt ctx req, onStore fun r => encodeJson r.reply)
    | .browser .. => .error (jsonError "a token is missing or does not verify" 401)) (apiAuth s)

def router (s : Settings) : Router Identity Ask Response where
  auth := authScheme s
  endpoints := [
    Endpoint.static assets,
    Endpoint.liveQuery Routes.home (fun () ctx =>
      match ctx.auth with
      | some me =>
        match me.user with
        | .browser name sid =>
          .ok (askAt ctx (.watch name sid), fun resp live =>
            match resp.reply with
            | .feed posts => page (HomePage me.csrfToken resp.name posts live)
            | .noSession => (page LoginPage).clearCookie (cookie s "")
            | other => encodeHtml s resp.name other)
        | .bot .. => .error (page LoginPage)
      | none => .error (page LoginPage)) (publicPolicy s) (watchRoute := some Routes.timelineLive.link),
    Endpoint.pure Routes.login (fun () ctx => page (LoginPage none (ctx.auth.map (·.csrfToken)))) (publicPolicy s),
    browserTxn s Routes.logOut (fun () _ name sid => .ok (.logOut name sid)),
    browserTxn s Routes.token (fun () _ name sid => .ok (.newToken name sid)),
    browserTxn s Routes.timeline (fun () _ name sid => .ok (.web name sid .timeline)) (browserRead s),
    Endpoint.liveQueryAuth Routes.timelineLive (fun () ctx me =>
      match me.user with
      | .browser name sid =>
        .ok (askAt ctx (.watch name sid), fun resp _ => encodeHtml s resp.name resp.reply)
      | .bot .. => .error notLoggedIn) (browserRead s),
    browserTxn s Routes.post (fun () r name sid => (bodyOp r).map (.web name sid)),
    browserTxn s Routes.delete (fun () r name sid => (deleteOp r).map (.web name sid)),
    browserTxn s Routes.follow (fun () r name sid => (nameOp .follow r).map (.web name sid)),
    browserTxn s Routes.unfollow (fun () r name sid => (nameOp .unfollow r).map (.web name sid)),
    Endpoint.queryRaw Routes.profile (fun whom ctx =>
      match Name.ofString? whom.text with
      | some name =>
        .ok (askAt ctx (.profile name), onStore fun r =>
          match r.reply with
          | .feed posts => page (ProfilePage whom posts)
          | other => encodeHtml s r.name other)
      | none => .error (page (ProfilePage whom []) 404)) (publicPolicy s),
    Endpoint.queryRaw Routes.profilePosts (fun whom ctx =>
      match Name.ofString? whom.text with
      | some name => .ok (askAt ctx (.profile name), onStore fun r => encodeHtml s r.name r.reply)
      | none => .error (fragment <p>"No such account."</p>)) (publicPolicy s),
    Endpoint.queryAuth Routes.apiTimeline (fun () ctx me =>
      match me.user with
      | .bot name gen =>
        .ok (askAt ctx (.api name gen 0 .timeline), fun r => encodeJson r.reply)
      | .browser .. => .error (jsonError "a token is missing or does not verify" 401)) (apiAuth s),
    botTxn s Routes.apiPost (fun c => c.text.map .post),
    botTxn s Routes.apiDelete (fun c => c.id.bind fun id =>
      if id < 2 ^ 63 then some (.delete (Int64.ofNat id)) else none),
    botTxn s Routes.apiFollow (fun c => c.name.map .follow),
    botTxn s Routes.apiUnfollow (fun c => c.name.map .unfollow),
    Endpoint.queryRaw Routes.apiProfile (fun whom ctx =>
      match Name.ofString? whom.text with
      | some name => .ok (askAt ctx (.profile name), onStore fun r => encodeJson r.reply)
      | none => .error (jsonError "no such account" 404)) (apiPublic s)
  ]

end Rookery.Web
