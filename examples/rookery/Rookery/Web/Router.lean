import Rookery.Web.Views

/-! # Rookery's router: the browser's pages and forms, and the bots' JSON API under `/api` -/

namespace Rookery.Web

open Lanes Lanes.Db Lanes.Http
open scoped Lanes.Html

abbrev Router :=
  Http.Router RookeryDb RookeryError Cmd

/-! ## The forms and the API's bodies -/

/-- Why a name is refused, as a form says it beside the field. -/
def NameError.message : NameError → String
  | .empty => "A name is required."
  | .tooLong => s!"A name is at most {Name.max} characters."
  | .notLowercase => "A name is lowercase letters, digits and underscores."

/-- Why a post is refused, as the form says it beside the field. -/
def BodyError.message : BodyError → String
  | .empty => "A post is required."
  | .tooLong => s!"A post is at most {Body.max} characters."
  | .control => "A post has no control characters but tabs and line breaks."

/-- A form's name field, `field`. -/
def nameField (field : String) : Form.Parser Name :=
  Form.parseRaw field (fun text => (Name.parse text).mapError NameError.message)
    (NameError.message .empty)

/-- What a new password must be, as a refused sign-up says it. -/
def passwordRule (minPassword : Nat) : String :=
  s!"A password has at least {minPassword} characters."

/-- The log-in form: a name, and the password as typed. Only the stored hash decides whether it
is right, so a rule for new passwords (`signUpForm`) locks no member out when it is raised. -/
def logInForm : Form.Parser (Name × String) := do
  let name ← nameField "name"
  let password ← Form.present "password" "A password is required."
  return (name, password)

/-- The sign-up form: a name, a password of at least `minPassword` characters, and whether the
account is a bot's. -/
def signUpForm (minPassword : Nat) : Form.Parser (Name × String × Kind) := do
  let name ← nameField "name"
  let password ← Form.present "password" (passwordRule minPassword)
  Form.check "password" (minPassword ≤ password.length) (passwordRule minPassword)
  let bot ← Form.checkbox "bot"
  return (name, password, if bot then .bot else .person)

/-- The post form: its text. -/
def bodyForm : Form.Parser Action :=
  Action.post <$> Form.parseRaw "body" (fun text => (Body.parse text).mapError BodyError.message)
    (BodyError.message .empty)

/-- The delete form: the post's number. -/
def deleteForm : Form.Parser Action :=
  Action.delete <$> Form.nonNegInt64 "id"
    "A post's number is a whole number." "A post's number is out of range."

/-- The follow and unfollow forms: whom. -/
def nameForm (make : Name → Action) : Form.Parser Action :=
  make <$> nameField "name"

/-- `POST /api/post`: a new post's text, under the bot's next `seq`. -/
lanes_data structure PostBody where
  seq : Seq
  text : Body
  deriving ToJson, FromJson

/-- `POST /api/delete`: the number of the bot's post to delete. -/
lanes_data structure DeleteBody where
  seq : Seq
  id : PostId
  deriving ToJson, FromJson

/-- `POST /api/follow` and `POST /api/unfollow`: whom. -/
lanes_data structure FollowBody where
  seq : Seq
  name : Name
  deriving ToJson, FromJson

/-! ## Answers: what rookery says of an outcome -/

/-- Why something was not done, for what was asked: a bot is answered `status` with `text`, and a
browser sees `text` beside the form's `field`. -/
structure Refusal where
  status : Nat
  /-- The form's field it is about, shown beside it; with none, it is the page's notice. -/
  field : Option String
  text : String
  deriving DecidableEq, Repr

/-- What rookery says of an action, to a browser and to a bot alike: the one table of its
messages. -/
inductive Said where
  /-- Done: a browser goes on to the next page with `text` as its notice (`303`), and a bot is
  answered `status`. -/
  | done (status : Nat) (text : String)
  | refused (why : Refusal)
  deriving DecidableEq, Repr

/-- What rookery says of an action's reply. -/
def ActReply.said : ActReply → Said
  | .posted id => .done 201 s!"Posted #{id.toInt}."
  | .deleted => .done 200 "Deleted."
  | .followed => .done 200 "Following."
  | .unfollowed => .done 200 "Not following."
  | .rateLimited => .refused ⟨429, some "body", "Too many posts for now. Wait a minute."⟩
  | .notYours => .refused ⟨404, some "id", "You have no post with that number."⟩
  | .followLimit => .refused ⟨422, some "name", s!"You can follow at most {maxFollowed} accounts."⟩
  | .ownAccount => .refused ⟨422, some "name", "Your timeline has your own posts already."⟩
  | .noSuchAccount => .refused ⟨404, some "name", "No such account."⟩

/-- What rookery says of a sign-up's reply. -/
def SignUpReply.said : SignUpReply → Said
  | .signedUp => .done 303 "Signed up. Log in."
  | .nameTaken => .refused ⟨409, some "name", "That name is taken."⟩
  | .full => .refused ⟨503, some "name", "No more accounts can be made."⟩

/-- What rookery says of a log-in that opened no session. -/
def LogInResult.refusal : LogInResult → Option Refusal
  | .loggedIn .. => none
  | .wrong => some ⟨422, some "password", "Wrong name or password."⟩
  | .locked => some ⟨429, some "name", "Too many failed log-ins. Try again later."⟩

/-- What rookery says of an API change's reply. -/
def ApiReply.said : ApiReply → Said
  | .replied reply => ActReply.said reply
  | .badToken => .refused ⟨401, some "token", "The token was replaced by a newer one."⟩
  | .staleSeq => .refused ⟨409, some "seq", "A change with a later seq was already made."⟩

/-- Why an abort was not done. A transient one (`RookeryError.transient`) is never answered this
way: it is a store fault (`503`), since a retry may pass. -/
def RookeryError.refusal : RookeryError → Refusal
  | .reusedSeq => ⟨422, some "seq", "This seq was already used for another change."⟩
  | .staleHash | .idCollision => ⟨503, none, "Another request got there first. Try again."⟩

/-- The status a browser sees of a refusal: a throttle (`429`) or a full store (`5xx`) is said as
such, and any other refusal is of what the form asked (`422`, `docs/FORMS.md`). -/
def Refusal.browserStatus (why : Refusal) : Nat :=
  if why.status == 429 || 500 ≤ why.status then why.status else 422

/-- A refusal on the form `d`: beside its field, or, with none, as the page's notice. -/
def Refusal.on (why : Refusal) (d : Form.Data) : Form.Data × Option String :=
  match why.field with
  | some field => (d.addError field why.text, none)
  | none => (d, some why.text)

/-- A refusal as a bot sees it. -/
def Refusal.json (why : Refusal) : Http.Response :=
  Http.Response.jsonError why.text why.status

/-- An API change's reply as a bot sees it: its action's own JSON (`ActReply`), or why it was not
done. -/
def ApiReply.json (reply : ApiReply) : Http.Response :=
  match reply, ApiReply.said reply with
  | .replied r, .done status _ => Http.Response.ofJson r status
  | _, .done status text => Http.Response.jsonError text status
  | _, .refused why => why.json

/-- Go on with the result of a command, or answer its abort: a transient one as a store fault the
sub-router answers (`503`), any other with `answer`. -/
def orAbort {Cmd' : Type → Type} {C A α : Type}
    (answer : Refusal → HandlerM.Of RookeryDb RookeryError Cmd' C A Http.Response)
    (k : α → HandlerM.Of RookeryDb RookeryError Cmd' C A Http.Response) :
    Except RookeryError α → HandlerM.Of RookeryDb RookeryError Cmd' C A Http.Response
  | .ok a => k a
  | .error e => if e.transient then HandlerM.fail .failed else answer (RookeryError.refusal e)

/-- `to`, with `text` as the next page's notice (`Flash`); `to` alone when the notice does not fit
its cookie. -/
def withFlash (r : Ctx Settings) (text : String) (to : Http.Response) : Http.Response :=
  (Flash.set r.env.keys r.env.flash r.arrived_s text to).getD to

/-! ## The browser's handlers -/

abbrev BrowserIn (α β : Type) (access : Access BrowserUser) := In BrowserUser Settings α β access

/-- Who is looking, by the session that let them in. -/
def viewer (names : Http.CsrfNames) (me : AuthenticatedAs BrowserUser) : Viewer :=
  { csrf := .token me.csrfToken names, name := me.user.name, kind := me.user.kind }

/-- The form token of a page open to anyone: its session's when one is let in; else, when the
request carries a session cookie whose session ended or could not be read, the token bound to that
cookie, which the router checks the next form against (`AuthScheme.extract`), so that a log-in
from it passes; else none, and the forms are checked by their origin. -/
def openCsrf {α β : Type} (r : BrowserIn α β .optional) : Form.Csrf :=
  let token := (r.me.map (·.csrfToken)).orElse fun _ =>
    ((browserAuth r.env).extract r.request).map (·.csrfToken)
  (token.map (.token · r.csrf)).getD .originOnly

/-- Where the page after a full page of `posts` starts: the time and number of its last post. -/
def olderCursor (config : Config) (posts : List Post) : Option TimelineCursor :=
  if posts.length < config.timelineMax then none
  else posts.getLast?.map fun q => { before_s := q.posted_s, before_id := q.id }

/-- The home page: the log-in page to no one, and to a member their timeline, live. -/
def home (r : BrowserIn Unit (Option TimelineCursor) .optional) :
    ReadHandlerM RookeryDb RookeryError Http.Response :=
  match r.me with
  | none => return page (LoginPage (openCsrf r) r.flash)
  | some me =>
    HandlerM.liveTotal r.request
      (watchTimelineQuery r.env.config r.now_s me.user.name me.user.session r.params) fun
      | some posts, live =>
        let older := (olderCursor r.env.config posts).map (Routes.home.linkWithParams () <| some ·)
        return page (HomePage (viewer r.csrf me) posts (some live) r.flash older)
      | none, _ => return (page (LoginPage .originOnly r.flash)).setCookie r.env.session.clear

/-- Which form of the log-in page a request submitted. -/
inductive EntryForm where
  | logIn
  | signUp

/-- A refused sign-up or log-in: the log-in page again, with why beside the form's field. -/
def refusedEntry (r : BrowserIn Unit Unit .optional) (form : EntryForm) (why : Refusal) :
    HandlerM RookeryDb RookeryError Cmd Http.Response :=
  let (data, notice) := why.on (Form.Data.ofRequest r.request)
  return page (match form with
    | .logIn => LoginPage (openCsrf r) notice (logIn := data)
    | .signUp => LoginPage (openCsrf r) notice (signUp := data)) why.browserStatus

/-- What a sign-up answers: on to the log-in page, or the form again with why. -/
def signedUp (r : BrowserIn Unit Unit .optional) :
    Except RookeryError SignUpReply → HandlerM RookeryDb RookeryError Cmd Http.Response :=
  orAbort (refusedEntry r .signUp) fun reply =>
    match SignUpReply.said reply with
    | .done _ text => return withFlash r text (Response.redirectFor r.request Routes.login ())
    | .refused why => refusedEntry r .signUp why

/-- Sign up: the password is hashed under a drawn salt before the command stores it. -/
def signUp (r : BrowserIn Unit Unit .optional) :
    HandlerM RookeryDb RookeryError Cmd Http.Response :=
  match Form.run (signUpForm r.env.config.minPassword) r.request with
  | .error data => return page (LoginPage (openCsrf r) (signUp := data)) 422
  | .ok (name, password, kind) => do
    let salt ← HandlerM.randomBytes 16
    let hash? ← HandlerM.compute fun () =>
      (r.env.password.hash salt.val salt.property password).map PasswordHash.ofPhc
    match hash? with
    | none => HandlerM.fail .failed
    | some hash => signedUp r (← HandlerM.cmd ⟨name, .signUp hash kind⟩)

/-- What a log-in answers: home with the session's cookie, or the form again with why. -/
def loggedIn (r : BrowserIn Unit Unit .optional) (name : Name) :
    Except RookeryError LogInResult → HandlerM RookeryDb RookeryError Cmd Http.Response :=
  orAbort (refusedEntry r .logIn) fun
    | .loggedIn session at_s kind =>
      match r.env.session.make r.env.keys at_s.toInt.toNat r.env.config.session_s { session, name, kind } with
      | some c => return (Response.redirectFor r.request Routes.home ()).setCookie c
      | none => HandlerM.fail .failed
    | refused => match LogInResult.refusal refused with
      | some why => refusedEntry r .logIn why
      | none => HandlerM.fail .failed

/-- The log-in once the stored hash is read: the check, then the transaction. -/
def logInAgainst (r : BrowserIn Unit Unit .optional) (name : Name) (password : String)
    (stored : Option PasswordHash) : HandlerM RookeryDb RookeryError Cmd Http.Response := do
  let salt ← HandlerM.randomBytes 16
  let checked ← HandlerM.compute fun () =>
    check r.env salt.val salt.property password stored
  loggedIn r name (← HandlerM.cmd ⟨name, .logIn r.now_s checked⟩)

/-- Log in. -/
def logIn (r : BrowserIn Unit Unit .optional) :
    HandlerM RookeryDb RookeryError Cmd Http.Response :=
  match Form.run logInForm r.request with
  | .error data => return page (LoginPage (openCsrf r) (logIn := data)) 422
  | .ok (name, password) => do
    logInAgainst r name password (← HandlerM.total (storedHashQuery name))

/-- An abort of a member's command, on a page. -/
def errorPage {Cmd' : Type → Type} {C A : Type} (names : Http.CsrfNames)
    (me : AuthenticatedAs BrowserUser) (why : Refusal) :
    HandlerM.Of RookeryDb RookeryError Cmd' C A Http.Response :=
  return page (ErrorPage (some (viewer names me)) why.text) why.browserStatus

/-- Log out of this session: its row is closed, so its cookie lets no one in on any route. -/
def logOut (r : BrowserIn Unit Unit .required) :
    HandlerM RookeryDb RookeryError Cmd Http.Response := do
  (← HandlerM.cmd ⟨r.me.user.name, .logOut r.now_s r.me.user.session⟩) |> orAbort (errorPage r.csrf r.me) fun
    | .open () =>
      return withFlash r "Logged out."
        ((Response.redirectFor r.request Routes.login ()).setCookie r.env.session.clear)
    | .noSession => return sessionGone r.request r.env

/-- Make a new API token, shown once as the next page's notice. -/
def newToken (r : BrowserIn Unit Unit .required) :
    HandlerM RookeryDb RookeryError Cmd Http.Response := do
  (← HandlerM.cmd ⟨r.me.user.name, .newToken r.now_s r.me.user.session⟩) |> orAbort (errorPage r.csrf r.me) fun
    | .open .notBot => errorPage r.csrf r.me ⟨422, none, "Only a bot's account takes an API token."⟩
    | .open .noSuchAccount => errorPage r.csrf r.me ⟨404, none, "No such account."⟩
    | .open (.made generation) =>
      match apiToken r.env { generation, name := r.me.user.name } r.arrived_s with
      | some token =>
        let notice := s!"Authorization: Bearer {token}"
        -- The token is shown once and the ones before it are ended, so a notice too long for its
        -- cookie is shown on a page of its own rather than dropped.
        match Flash.set r.env.keys r.env.flash r.arrived_s notice
            (Response.redirectFor r.request Routes.home ()) with
        | some to => return to
        | none => return page (NoticePage (some (viewer r.csrf r.me)) notice)
      | none => HandlerM.fail .failed
    | .noSession => return sessionGone r.request r.env

/-- Where a browser goes once its action is done: the profile of whom it followed or stopped
following, so that the button there shows what changed, and home after a post or a delete. -/
def Action.next : Action → String
  | .follow whom | .unfollow whom => profileLink whom
  | .post _ | .delete _ => Routes.home.link ()

/-- The home page again, not live, with the refused form `refused` and why beside its field, or
as its notice. -/
def refusedHome (r : BrowserIn Unit Unit .required) (refused : Form.Data) (status : Nat)
    (notice : Option String := none) : HandlerM RookeryDb RookeryError Cmd Http.Response := do
  let posts ← HandlerM.total (timelineQuery r.env.config r.me.user.name)
  let older := (olderCursor r.env.config posts).map (Routes.home.linkWithParams () <| some ·)
  return page (HomePage (viewer r.csrf r.me) posts none notice older refused) status

/-- A refused action, answered on the page its form is on (`Action.next`): a follow or an
unfollow on the profile, with why as its notice, and a post or a delete at home. A follow of a
name with no account can only have come from home's form, which says why beside its field. -/
def refusedAction (r : BrowserIn Unit Unit .required) (op : Action) (why : Refusal) :
    HandlerM RookeryDb RookeryError Cmd Http.Response := do
  let (data, notice) := why.on (Form.Data.ofRequest r.request)
  match op with
  | .follow whom | .unfollow whom =>
    match ← HandlerM.total (DbM.both (profileQuery r.env.config whom none)
        (followsQuery (some r.me.user.name) whom)) with
    | ((true, posts), row) =>
      let change : FollowChange := if row.isSome then .unfollow else .follow
      let older := (olderCursor r.env.config posts).map (Routes.profile.linkWithParams whom <| some ·)
      return page (ProfilePage whom posts (some (viewer r.csrf r.me)) change older (some why.text))
        why.browserStatus
    | ((false, _), _) => refusedHome r data why.browserStatus notice
  | .post _ | .delete _ => refusedHome r data why.browserStatus notice

/-- A browser's action on its own account, from the form `form` reads. -/
def act (form : Form.Parser Action) (r : BrowserIn Unit Unit .required) :
    HandlerM RookeryDb RookeryError Cmd Http.Response := do
  match Form.run form r.request with
  | .error data => refusedHome r data 422
  | .ok op =>
    (← HandlerM.cmd ⟨r.me.user.name, .web r.now_s r.me.user.session op⟩) |> orAbort (errorPage r.csrf r.me) fun
      | .open reply =>
        match ActReply.said reply with
        | .done _ text => return withFlash r text (Response.redirectPathFor r.request (Action.next op))
        | .refused why => refusedAction r op why
      | .noSession => return sessionGone r.request r.env

/-- A member's profile: their posts, a page at a time, and to a viewer the button that follows or
unfollows them. -/
def profile (r : BrowserIn Name (Option TimelineCursor) .optional) :
    ReadHandlerM RookeryDb RookeryError Http.Response := do
  let who := r.me.map (viewer r.csrf)
  match ← HandlerM.total (DbM.both (profileQuery r.env.config r.captures r.params)
      (followsQuery (r.me.map (·.user.name)) r.captures)) with
  | ((false, _), _) => return page (NoAccountPage r.captures who) 404
  | ((true, posts), row) =>
    let change : FollowChange := if row.isSome then .unfollow else .follow
    let older := (olderCursor r.env.config posts).map
      (Routes.profile.linkWithParams r.captures <| some ·)
    return page (ProfilePage r.captures posts who change older r.flash)

/-- The browser's pages and forms, each behind its session (`browserAuth`). -/
def browserSubRouter (s : Settings) :
    Http.SubRouter RookeryDb RookeryError Cmd BrowserUser Settings (Cred := SessionCred) :=
  { name := "browser"
    auth := browserAuth s
    defaultPolicy := some { body_max := some s.config.maxBody_bytes }
    env := s
    endpoints := [
      .static "assets" [stylesheet],
      .read "home" Routes.home .optional home,
      .read "login-page" Routes.login .optional fun r =>
        return page (LoginPage (openCsrf r) r.flash),
      .write "signup" Routes.signUp .optional signUp,
      .write "login" Routes.logIn .optional logIn,
      .write "logout" Routes.logOut .required logOut,
      .write "token" Routes.token .required newToken,
      .write "post" Routes.post .required (act bodyForm),
      .write "delete" Routes.delete .required (act deleteForm),
      .write "follow" Routes.follow .required (act (nameForm .follow)),
      .write "unfollow" Routes.unfollow .required (act (nameForm .unfollow)),
      .read "profile" Routes.profile .optional profile
    ] }

/-! ## The API's handlers -/

abbrev BotIn (α β : Type) (access : Access BotUser) := In BotUser Settings α β access

/-- A page of posts as the API answers it, and where the next page starts. -/
lanes_data structure FeedPage where
  posts : List Post
  next_cursor : Option TimelineCursor := none
  deriving ToJson, FromJson

/-- A page of `posts`, with where the next starts when the page is full (`olderCursor`). -/
def feedJson (config : Config) (posts : List Post) : Http.Response :=
  Http.Response.ofJson { posts, next_cursor := olderCursor config posts : FeedPage }

/-- A bot's change to its own account, from its endpoint's JSON body (`what` says what the body
holds, and `change` reads it). -/
def apiChange {β : Type} [FromJson β] (what : String) (change : β → Seq × Action)
    (r : BotIn Unit Unit .required) : HandlerM RookeryDb RookeryError Cmd Http.Response := do
  match r.request.decodeJson (α := β) with
  | .error .malformed => return Http.Response.jsonError s!"the body is not JSON {what}" 400
  | .error why => return Http.Response.jsonError why.message why.status
  | .ok body =>
    let (seq, act) := change body
    (← HandlerM.cmd ⟨r.me.user.name, .api r.now_s r.me.user.generation seq.val act⟩) |>
      orAbort (fun why => return why.json) fun reply => return ApiReply.json reply

/-- A page of the bot's timeline. -/
def apiTimeline (r : BotIn Unit (Option TimelineCursor) .required) :
    ReadHandlerM RookeryDb RookeryError Http.Response := do
  return feedJson r.env.config
    (← HandlerM.total (timelineQuery r.env.config r.me.user.name r.params))

/-- A page of a member's posts, to anyone. -/
def apiProfile (r : BotIn Name (Option TimelineCursor) .anon) :
    ReadHandlerM RookeryDb RookeryError Http.Response := do
  match ← HandlerM.total (profileQuery r.env.config r.captures r.params) with
  | (false, _) => return Http.Response.jsonError "no such account" 404
  | (true, posts) => return feedJson r.env.config posts

/-- The bots' JSON API, under `/api`, each change behind its token (`apiAuth`). It serves the
browser's routes under its prefix (`Routes.api`). An endpoint's name is unique across the whole
router (`router_routesDisjoint`), hence the `api-` before each. -/
def apiSubRouter (s : Settings) :
    Http.SubRouter RookeryDb RookeryError Cmd BotUser Settings (Cred := BotClaim) where
  name := "api"
  prefixSegs := ["api"]
  auth := apiAuth s
  defaultPolicy := some (RoutePolicy.api (body_max := some s.config.maxBody_bytes))
  formatError := fun _ st msg => Http.Response.jsonError msg st
  env := s
  endpoints := [
    .read "api-timeline" Routes.timeline .required apiTimeline,
    .write "api-post" Routes.post .required
      (apiChange "{seq, text}" fun (b : PostBody) => (b.seq, .post b.text)),
    .write "api-delete" Routes.delete .required
      (apiChange "{seq, id}" fun (b : DeleteBody) => (b.seq, .delete b.id.val)),
    .write "api-follow" Routes.follow .required
      (apiChange "{seq, name}" fun (b : FollowBody) => (b.seq, .follow b.name)),
    .write "api-unfollow" Routes.unfollow .required
      (apiChange "{seq, name}" fun (b : FollowBody) => (b.seq, .unfollow b.name)),
    .read "api-profile" Routes.profile .anon apiProfile
  ]

/-- Rookery's router: the browser's routes and the API's, and the check that ends a live stream
when its session ends. -/
def router (s : Settings) : Router :=
  Http.Router.of [(browserSubRouter s).mount, (apiSubRouter s).mount]
    (liveCheckSession := some (liveSessionQuery s.config))

end Rookery.Web
