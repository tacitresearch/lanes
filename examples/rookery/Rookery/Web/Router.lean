import Rookery.Web.Views

/-! # Rookery's router: the browser's routes, and the bots' JSON API under `/api` -/

namespace Rookery.Web

open Lanes Lanes.Db Lanes.Http
open scoped Lanes.Html

abbrev Router :=
  Http.Router RookeryDb RookeryError Cmd

/-- The application's config and its deployment settings: the router puts them in `env`, and each
handler reads them from there (`r.env`). -/
structure AppEnv where
  config : Config
  settings : Settings

/-! ## Pure typed form and JSON parsers -/

def credentialsForm (minPassword : Nat) : Form.Parser (Name × String) := do
  let name ← Form.parseOption "name" Name.ofString?
    "A name is one to twenty lowercase letters, digits and underscores."
  let password ← Form.present "password"
    s!"A password has at least {minPassword} characters."
  if password.length < minPassword then
    Form.failOn "password" s!"A password has at least {minPassword} characters."
  else
    return (name, password)

def bodyForm : Form.Parser Action :=
  Action.post <$> Form.parseOption "body" Body.ofString? "A post is one to 280 characters."

def deleteForm : Form.Parser Action :=
  Action.delete <$> Form.nonNegInt64 "id"
    "A post's number is a whole number." "A post's number is out of range."

def nameForm (make : Name → Action) : Form.Parser Action :=
  make <$> Form.parseOption "name" Name.ofString? "No such account."

lanes_data structure Change where
  seq : Int64
  text : Option Body := none
  id : Option Int64 := none
  name : Option Name := none
  deriving ToJson, FromJson

def parseApiChange (r : Http.Request) (op : Change → Option Action) :
    Except Http.Response (Int64 × Action) :=
  match r.decodeJson (α := Change) with
  | .error e => .error (Http.Response.jsonError e.message e.status)
  | .ok c =>
    match if 0 ≤ c.seq then (op c).map (c.seq, ·) else none with
    | some pair => .ok pair
    | none => .error (Http.Response.jsonError "the body is not what this call takes" 400)

/-! ## Answers: PRG with a flash notice for the browser, JSON for the API -/

def prgNotice (ctx : Ctx AppEnv) (target : String) (msg : String)
    (isError : Bool := false) : Http.Response :=
  let s := ctx.env.settings
  if ctx.request.isHtmx then
    fragment (if isError then Error msg else <span>{msg}</span>)
  else
    -- A notice too long for its cookie is shown in the page answered, not carried by a redirect.
    (Flash.set s.keys s.flash ctx.arrived_s msg (Http.Response.redirect target)).getD
      (fragment (if isError then Error msg else <span>{msg}</span>))

def encodeActPrg (ctx : Ctx AppEnv) : ActReply → Http.Response
  | .posted id => prgNotice ctx (Routes.home.link ()) s!"Posted #{id.toInt}."
  | .rateLimited => prgNotice ctx (Routes.home.link ()) "Too many posts for now. Wait a minute." true
  | .deleted => prgNotice ctx (Routes.home.link ()) "Deleted."
  | .notYours => prgNotice ctx (Routes.home.link ()) "You have no post with that number." true
  | .followed => prgNotice ctx (Routes.home.link ()) "Following."
  | .followLimit => prgNotice ctx (Routes.home.link ()) s!"You can follow at most {maxFollowed} accounts." true
  | .unfollowed => prgNotice ctx (Routes.home.link ()) "Not following."
  | .noSuchAccount => prgNotice ctx (Routes.home.link ()) "No such account." true

def viewer (names : Http.CsrfNames) (me : (Access.required (U := BrowserUser)).Cap) : Viewer :=
  { csrf := .token me.csrfToken names, name := me.user.name.val }


/-- Where the next page of a feed starts: the time and number of the last post shown. -/
lanes_data structure NextCursor where
  before_s : Int64
  before_id : Int64
  deriving ToJson, FromJson

/-- A page of posts as the API answers it, and where the next page starts. -/
lanes_data structure FeedPage where
  posts : List Post
  next_cursor : Option NextCursor := none
  deriving ToJson, FromJson

/-- Where the page after a full page of `posts` starts: the time and number of its last post. -/
def olderCursor (config : Config) (posts : List Post) : Option TimelineCursor :=
  if posts.length < config.timelineMax then none
  else posts.getLast?.map fun q => { posted_s := q.posted_s, id := q.id }

/-- A page of `posts`, with where the next starts when the page is full (`olderCursor`). -/
def feedJson (config : Config) (posts : List Post) : Http.Response :=
  let next := (olderCursor config posts).map fun c => ⟨c.posted_s, c.id⟩
  Http.Response.ofJson { posts, next_cursor := next : FeedPage }

/-- The link to the home timeline's page after a full page of `posts`. -/
def olderHome (config : Config) (posts : List Post) : Option String :=
  (olderCursor config posts).map fun c => Routes.home.linkWithParams () (some c)

/-- A page of the timeline as `GET /timeline` answers it, or the log-in page when its session
ended. Its older link goes to the home page's next page (`olderHome`), a whole page, not to the
fragment. -/
def renderTimelineFragment (config : Config) (s : Settings) (viewer : Viewer) :
    Option (List Post) → Http.Response
  | some posts => fragment (TimelineFeed posts viewer (olderHome config posts))
  | none => sessionGone s

def jsonOk (fields : List (String × Json)) (status : Nat := 200) : Http.Response :=
  Http.Response.json (Json.mkObj fields).compress status

def encodeActJson : ActReply → Http.Response
  | .posted id => jsonOk [("id", toJson id)] 201
  | .deleted => jsonOk [("deleted", toJson true)]
  | .followed => jsonOk [("following", toJson true)]
  | .followLimit => Http.Response.jsonError s!"follow limit ({maxFollowed}) reached" 422
  | .unfollowed => jsonOk [("following", toJson false)]
  | .rateLimited => Http.Response.jsonError "too many posts in this window; wait and try again" 429
  | .noSuchAccount => Http.Response.jsonError "no such account" 404
  | .notYours => Http.Response.jsonError "the account has no post with that id" 404

def encodeApiError (e : RookeryError) : Http.Response :=
  Http.Response.jsonError e.message e.status

/-- An abort a browser handler does not answer itself. A transient one is answered as the
sub-router answers a store that failed (`503`, its `formatError`): it changed nothing, and a retry
may pass. Any other is answered with its own status and text, since a retry would meet it again. -/
def answerAbort {Cmd' : Type → Type} {C A : Type} (e : RookeryError) :
    HandlerM.Of RookeryDb RookeryError Cmd' C A Http.Response :=
  if e.transient then HandlerM.fail .failed
  else return Http.Response.text (e.message ++ "\n") e.status

/-- Go on with the value of a store call, or answer its abort (`answerAbort`). -/
def orAnswer {Cmd' : Type → Type} {C A α : Type}
    (k : α → HandlerM.Of RookeryDb RookeryError Cmd' C A Http.Response) :
    Except RookeryError α → HandlerM.Of RookeryDb RookeryError Cmd' C A Http.Response
  | .ok a => k a
  | .error e => answerAbort e

/-! ## Route policies -/

def browserPolicy (s : Settings) : RoutePolicy :=
  { body_max := some s.maxBody_bytes }

/-! ## Sign-up and log-in -/

def signedUp (ctx : Ctx AppEnv) (csrf : Form.Csrf) :
    Except RookeryError Unit → HandlerM RookeryDb RookeryError Cmd Http.Response
  | .ok () =>
    let s := ctx.env.settings
    let to := Http.Response.redirect (Routes.login.link ())
    return (Flash.set s.keys s.flash ctx.arrived_s "Signed up. Log in." to).getD to
  | .error .nameTaken => return page (LoginPage (some (Error "That name is taken.")) csrf) 409
  | .error .accountsFull =>
    return page (LoginPage (some (Error "No more accounts can be made.")) csrf) 503
  | .error e => answerAbort e

def signUp (ctx : Ctx AppEnv) (csrf : Form.Csrf) :
    HandlerM RookeryDb RookeryError Cmd Http.Response :=
  match Form.runFirst (credentialsForm ctx.env.settings.minPassword) ctx.request with
  | .error msg => return page (LoginPage (some (Error msg)) csrf) 400
  | .ok (name, password) => do
    let salt ← HandlerM.randomBytes 16
    let hash? ← HandlerM.compute fun () =>
      (ctx.env.settings.password.hash salt.val salt.property password).map Auth.Phc.encode
    match hash? with
    | none => HandlerM.fail .failed
    | some hash =>
      signedUp ctx csrf (← HandlerM.cmd ⟨name, .signUp hash (ctx.request.field? "bot" == some "yes")⟩)

def loggedIn (ctx : Ctx AppEnv) (name : Name) (csrf : Form.Csrf) :
    Except RookeryError LogInResult → HandlerM RookeryDb RookeryError Cmd Http.Response
  | .ok (.loggedIn sid t) =>
    let s := ctx.env.settings
    return (Http.Response.redirect (Routes.home.link ())).setCookie
      (cookie s (sessionToken s name sid t.toInt.toNat))
  | .ok .refused => return page (LoginPage (some (Error "Wrong name or password.")) csrf) 401
  | .error .locked =>
    return page (LoginPage (some (Error "Too many failed log-ins. Try again later.")) csrf) 429
  | .error e => answerAbort e

/-- The log-in once the stored hash is read: the check, then the transaction. -/
def logInAgainst (ctx : Ctx AppEnv) (csrf : Form.Csrf) (name : Name) (password : String)
    (stored : Option String) : HandlerM RookeryDb RookeryError Cmd Http.Response := do
  let salt ← HandlerM.randomBytes 16
  let checked ← HandlerM.compute fun () =>
    check ctx.env.settings salt.val salt.property password stored
  loggedIn ctx name csrf (← HandlerM.cmd ⟨name, .logIn ctx.now_s checked⟩)

def logIn (ctx : Ctx AppEnv) (csrf : Form.Csrf) :
    HandlerM RookeryDb RookeryError Cmd Http.Response :=
  match Form.runFirst (credentialsForm ctx.env.settings.minPassword) ctx.request with
  | .error msg => return page (LoginPage (some (Error msg)) csrf) 400
  | .ok (name, password) => do
    orAnswer (logInAgainst ctx csrf name password) (← HandlerM.query (storedHashQuery name.val))

/-! ## The browser's handlers -/

abbrev BrowserIn (α β : Type) (access : Access BrowserUser) := In BrowserUser AppEnv α β access

/-- The form token of a page open to anyone: its session's when one is let in; else, when the
request carries a session cookie whose session ended or could not be read, the token bound to that
cookie, which the router checks the next form against (`AuthScheme.extract`), so that a log-in
from it passes; else none, and the forms are checked by their origin. -/
def openCsrf {α β : Type} (r : BrowserIn α β .optional) : Form.Csrf :=
  let token := (r.me.map (·.csrfToken)).orElse fun _ =>
    ((browserAuth r.env.config r.env.settings).extract r.request).map (·.csrfToken)
  (token.map (.token · r.csrf)).getD .originOnly

def home (r : BrowserIn Unit (Option TimelineCursor) .optional) :
    ReadHandlerM RookeryDb RookeryError Http.Response :=
  match r.me with
  | none => return page (LoginPage (r.flash.map fun m => <span>{m}</span>) (openCsrf r))
  | some me =>
    HandlerM.live r.request
      (watchTimelineQuery r.env.config r.now_s me.user.name.val me.user.session r.params)
      fun res => res |> orAnswer fun
      | (some posts, live) =>
        return page (HomePage (.token me.csrfToken r.csrf) me.user.name posts live r.flash (olderHome r.env.config posts))
      | (none, _) =>
        return (page (LoginPage (r.flash.map fun m => <span>{m}</span>))).clearCookie
          (cookie r.env.settings "")

def logOut (r : BrowserIn Unit Unit .required) :
    HandlerM RookeryDb RookeryError Cmd Http.Response := do
  let s := r.env.settings
  (← HandlerM.cmd ⟨r.me.user.name, .logOut r.now_s r.me.user.session⟩) |> orAnswer fun
    | true =>
      let to := (Http.Response.redirect (Routes.login.link ())).clearCookie (cookie s "")
      return (Flash.set s.keys s.flash r.arrived_s "Logged out." to).getD to
    | false => return sessionGone s

def newToken (r : BrowserIn Unit Unit .required) :
    HandlerM RookeryDb RookeryError Cmd Http.Response := do
  let s := r.env.settings
  (← HandlerM.cmd ⟨r.me.user.name, .newToken r.now_s r.me.user.session⟩) |> orAnswer fun
    | some gen =>
      return prgNotice r (Routes.home.link ())
        s!"Authorization: Bearer {apiToken s r.me.user.name gen r.arrived_s}"
    | none => return sessionGone s

/-- A browser's action on its own account, from the form `form` reads. -/
def act (form : Form.Parser Action) (r : BrowserIn Unit Unit .required) :
    HandlerM RookeryDb RookeryError Cmd Http.Response := do
  match Form.runFirst form r.request with
  | .error msg => return prgNotice r (Routes.home.link ()) msg true
  | .ok op =>
    (← HandlerM.cmd ⟨r.me.user.name, .web r.now_s r.me.user.session op⟩) |> orAnswer fun
      | some reply => return encodeActPrg r reply
      | none => return sessionGone r.env.settings

def profileHandle (r : BrowserIn Slug (Option TimelineCursor) .optional) :
    ReadHandlerM RookeryDb RookeryError Http.Response := do
  let who : Option Viewer := r.me.map (viewer r.csrf)
  match Name.ofString? r.captures.text with
  | none => return page (NoAccountPage r.captures who) 404
  | some name =>
    (← HandlerM.query (DbM.both (profileQuery r.env.config name.val r.params)
        (followsQuery (r.me.map (·.user.name.val)) name.val))) |> orAnswer fun
      | ((false, _), _) => return page (NoAccountPage r.captures who) 404
      | ((true, posts), row) =>
        let change : FollowChange := if row.isSome then .unfollow else .follow
        return page (ProfilePage r.captures posts who change ((olderCursor r.env.config posts).map fun c =>
          Routes.profile.linkWithParams r.captures (some c)))

def timelineHandle (r : BrowserIn Unit (Option TimelineCursor) .required) :
    ReadHandlerM RookeryDb RookeryError Http.Response := do
  (← HandlerM.query
    (watchTimelineQuery r.env.config r.now_s r.me.user.name.val r.me.user.session r.params)) |>
    orAnswer fun res => return renderTimelineFragment r.env.config r.env.settings (viewer r.csrf r.me) res

def profilePostsHandle (r : BrowserIn Slug (Option TimelineCursor) .anon) :
    ReadHandlerM RookeryDb RookeryError Http.Response := do
  match Name.ofString? r.captures.text with
  | none => return fragment <p>"No such account."</p>
  | some name =>
    (← HandlerM.query (postsOf r.env.config name.val r.params)) |> orAnswer fun posts =>
      return fragment (Feed posts)

def browserSubRouter (config : Config) (s : Settings) :
    Http.SubRouter RookeryDb RookeryError Cmd BrowserUser AppEnv (Cred := SessionCred) :=
  { name := "browser"
    prefixSegs := []
    auth := browserAuth config s
    defaultPolicy := some (browserPolicy s)
    env := { config, settings := s }
    endpoints := [
      Endpoint.static "assets" assets,
      .read "home" Routes.home .optional home,
      .read "login-page" Routes.login .optional fun r =>
        return page (LoginPage (r.flash.map fun m => <span>{m}</span>) (openCsrf r)),
      .write "signup" Routes.signUp .optional fun r => signUp r (openCsrf r),
      .write "login" Routes.logIn .optional fun r => logIn r (openCsrf r),
      .write "logout" Routes.logOut .required logOut,
      .write "token" Routes.token .required newToken,
      .read "timeline" Routes.timeline .required timelineHandle,
      .write "post" Routes.post .required (act bodyForm),
      .write "delete" Routes.delete .required (act deleteForm),
      .write "follow" Routes.follow .required (act (nameForm .follow)),
      .write "unfollow" Routes.unfollow .required (act (nameForm .unfollow)),
      .read "profile" Routes.profile .optional profileHandle,
      .read "profile-posts" Routes.profilePosts .anon profilePostsHandle
    ] }

/-! ## The API's handlers -/

abbrev BotIn (α β : Type) (access : Access BotUser) := In BotUser AppEnv α β access

/-- A bot's change to its own account, from the JSON body `op` reads. -/
def apiChange (op : Change → Option Action) (r : BotIn Unit Unit .required) :
    HandlerM RookeryDb RookeryError Cmd Http.Response := do
  match parseApiChange r.request op with
  | .error resp => return resp
  | .ok (seq, act) =>
    match ← HandlerM.cmd ⟨r.me.user.name, .api r.now_s r.me.user.generation seq act⟩ with
    | .ok reply => return encodeActJson reply
    | .error e => return encodeApiError e

def apiTimelineHandle (r : BotIn Unit (Option TimelineCursor) .required) :
    ReadHandlerM RookeryDb RookeryError Http.Response := do
  match ← HandlerM.query
      (apiTimelineQuery r.env.config r.me.user.name.val r.me.user.generation r.params) with
  | .ok posts => return feedJson r.env.config posts
  | .error e => return encodeApiError e

def apiProfileHandle (r : BotIn Slug (Option TimelineCursor) .anon) :
    ReadHandlerM RookeryDb RookeryError Http.Response := do
  match Name.ofString? r.captures.text with
  | none => return Http.Response.jsonError "no such account" 404
  | some name =>
    match ← HandlerM.query (profileQuery r.env.config name.val r.params) with
    | .ok (false, _) => return Http.Response.jsonError "no such account" 404
    | .ok (true, posts) => return feedJson r.env.config posts
    | .error e => return encodeApiError e

def apiSubRouter (config : Config) (s : Settings) :
    Http.SubRouter RookeryDb RookeryError Cmd BotUser AppEnv where
  name := "api"
  prefixSegs := ["api"]
  auth := apiAuthScheme s
  defaultPolicy := some (RoutePolicy.api (body_max := some s.maxBody_bytes))
  formatError := fun _ st msg => Http.Response.jsonError msg st
  env := { config, settings := s }
  endpoints := [
    .read "api-timeline" Routes.apiTimeline .required apiTimelineHandle,
    .write "api-post" Routes.apiPost .required (apiChange fun c => c.text.map .post),
    .write "api-delete" Routes.apiDelete .required (apiChange fun c =>
      c.id.bind fun id => if 0 ≤ id then some (.delete id) else none),
    .write "api-follow" Routes.apiFollow .required (apiChange fun c => c.name.map .follow),
    .write "api-unfollow" Routes.apiUnfollow .required (apiChange fun c => c.name.map .unfollow),
    .read "api-profile" Routes.apiProfile .anon apiProfileHandle
  ]

def router (config : Config) (s : Settings) : Router :=
  Http.Router.of [(browserSubRouter config s).mount, (apiSubRouter config s).mount]
    (liveCheckSession := some (liveSessionQuery config))

end Rookery.Web
