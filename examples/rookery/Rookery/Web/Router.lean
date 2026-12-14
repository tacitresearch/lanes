import Rookery.Web.Views

/-! # Rookery's router: the browser's pages and forms, and the bots' JSON API under `/api` -/

namespace Rookery.Web

open Lanes Lanes.Db Lanes.Http
open scoped Lanes.Html

/-- Rookery's router: its database, its aborts and its commands. -/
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
def nameField (field : Field) : Form.Parser Name :=
  Form.parseRaw field.key (fun text => (Name.parse text).mapError NameError.message)
    (NameError.message .empty)

/-- What a new password must be, as a refused sign-up says it. -/
def passwordRule (minPassword : Nat) : String :=
  s!"A password has at least {minPassword} characters."

/-- The log-in form: a name, and the password as typed. Only the stored hash decides whether it
is right, so a rule for new passwords (`signUpForm`) locks no member out when it is raised. -/
def logInForm : Form.Parser (Name × String) := do
  let name ← nameField .name
  let password ← Form.present Field.password.key "A password is required."
  return (name, password)

/-- The sign-up form: a name, a password of at least `minPassword` characters, and whether the
account is a bot's. -/
def signUpForm (minPassword : Nat) : Form.Parser (Name × String × Kind) := do
  let name ← nameField .name
  let password ← Form.present Field.password.key (passwordRule minPassword)
  Form.check Field.password.key (minPassword ≤ password.length) (passwordRule minPassword)
  let bot ← Form.checkbox "bot"
  return (name, password, if bot then .bot else .person)

/-- The post form: its text. -/
def bodyForm : Form.Parser Action :=
  Action.post <$> Form.parseRaw Field.body.key
    (fun text => (Body.parse text).mapError BodyError.message) (BodyError.message .empty)

/-- The delete form: the post's number. -/
def deleteForm : Form.Parser Action := do
  let id ← Form.nonNegInt64 Field.id.key
    "A post's number is a whole number." "A post's number is out of range."
  -- `nonNegInt64` reads no number below zero, but does not say so in its type.
  if h : 0 ≤ id then return .delete ⟨id, h⟩
  else Form.failOn Field.id.key "A post's number is a whole number."

/-- The follow and unfollow forms: whom. -/
def nameForm (make : Name → Action) : Form.Parser Action :=
  make <$> nameField .name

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

/-- What kind of refusal: how a bot is answered it (`status`), and a browser (`browserStatus`). -/
inductive Why where
  /-- What was asked cannot be done as asked. -/
  | invalid
  /-- What was asked names no such thing. -/
  | notFound
  /-- What was asked conflicts with what is stored. -/
  | conflict
  /-- The token is not the account's current one. -/
  | unauthorized
  /-- Too many, for now. -/
  | throttled
  /-- No room is left. -/
  | full
  deriving DecidableEq, Repr

/-- The status a bot is answered. -/
def Why.status : Why → Nat
  | .invalid => 422
  | .notFound => 404
  | .conflict => 409
  | .unauthorized => 401
  | .throttled => 429
  | .full => 503

/-- The status a browser is answered: a throttle and a store with no room are said as such, and any
other refusal is of what the form asked (`422`, `docs/FORMS.md`). -/
def Why.browserStatus : Why → Nat
  | .throttled => 429
  | .full => 503
  | .invalid | .notFound | .conflict | .unauthorized => 422

/-- Where a browser is shown a refusal: beside a field of its form, or as the page's notice. -/
inductive Spot where
  | field (f : Field)
  | notice
  deriving DecidableEq, Repr

/-- Why something was not done, for what was asked. -/
structure Refusal where
  why : Why
  spot : Spot
  text : String
  deriving DecidableEq, Repr

/-- A refusal on the form `d`: beside its field, or as the page's notice. -/
def Refusal.on (r : Refusal) (d : Form.Data) : Form.Data × Option String :=
  match r.spot with
  | .field f => (d.addError f.key r.text, none)
  | .notice => (d, some r.text)

/-- A refusal as a bot sees it. -/
def Refusal.json (r : Refusal) : Http.Response :=
  Http.Response.jsonError r.text r.why.status

/-- What rookery says of an outcome, to a browser and to a bot alike: the one table of its
answers. -/
inductive Said (α : Type) where
  /-- Done, with `a`: a bot is answered `status` and `a`, and a browser goes on (`303`) with
  `text` as its next page's notice. -/
  | done (a : α) (status : Nat) (text : String)
  | refused (why : Refusal)
  /-- The session the command was made under is not open (`Under.noSession`). -/
  | loggedOut
  /-- Another request got there first (`RookeryError.retry`): a store fault the sub-router answers
  (`503`), which a retry may pass. -/
  | retry

namespace Said

/-- What rookery says of an abort. -/
def error {α : Type} : RookeryError → Said α
  | .retry _ => .retry
  | .reusedSeq => .refused ⟨.invalid, .field .seq, "This seq was already used for another change."⟩

/-- What rookery says of a command's outcome: `say` of what it answered, or of its abort. -/
def outcome {α β : Type} (say : α → Said β) : Except RookeryError α → Said β
  | .ok a => say a
  | .error e => error e

/-- What rookery says of a command made under a browser's session: `say` of what it answered, or
that the session is not open. -/
def under {α β : Type} (say : α → Said β) : Under α → Said β
  | .open a => say a
  | .noSession => .loggedOut

/-- What rookery says of an action's reply. -/
def act : ActReply → Said ActReply
  | .posted id => .done (.posted id) 201 s!"Posted #{id.toInt}."
  | .deleted => .done .deleted 200 "Deleted."
  | .followed => .done .followed 200 "Following."
  | .unfollowed => .done .unfollowed 200 "Not following."
  | .rateLimited => .refused ⟨.throttled, .field .body, "Too many posts for now. Wait a minute."⟩
  | .notYours => .refused ⟨.notFound, .field .id, "You have no post with that number."⟩
  | .followLimit => .refused ⟨.invalid, .field .name, s!"You can follow at most {maxFollowed} accounts."⟩
  | .ownAccount => .refused ⟨.invalid, .field .name, "Your timeline has your own posts already."⟩
  | .noSuchAccount => .refused ⟨.notFound, .field .name, "No such account."⟩

/-- What rookery says of a sign-up's reply. -/
def signUp : SignUpReply → Said Unit
  | .signedUp => .done () 303 "Signed up. Log in."
  | .nameTaken => .refused ⟨.conflict, .field .name, "That name is taken."⟩
  | .full => .refused ⟨.full, .field .name, "No more accounts can be made."⟩

/-- What rookery says of a log-in: the session it opened, or why it opened none. -/
def logIn : LogInResult → Said Opened
  | .loggedIn opened => .done opened 303 "Logged in."
  | .refused .wrong => .refused ⟨.invalid, .field .password, "Wrong name or password."⟩
  | .refused .locked => .refused ⟨.throttled, .field .name, "Too many failed log-ins. Try again later."⟩

/-- What rookery says of a log-out. -/
def logOut : Unit → Said Unit
  | () => .done () 200 "Logged out."

/-- What rookery says of a new API token's reply: its generation, or why there is none. -/
def token : TokenReply → Said Generation
  | .made generation => .done generation 201 "Made a new token."
  | .notBot => .refused ⟨.invalid, .notice, "Only a bot's account takes an API token."⟩
  | .noSuchAccount => .refused ⟨.notFound, .notice, "No such account."⟩

/-- What rookery says of an API change's reply. -/
def api : ApiReply → Said ActReply
  | .replied reply => act reply
  | .badToken => .refused ⟨.unauthorized, .field .token, "The token was replaced by a newer one."⟩
  | .staleSeq => .refused ⟨.conflict, .field .seq, "A change with a later seq was already made."⟩

/-- A browser's answer to what is said: `done` of what was done and the next page's notice,
`refused` of why, the log-in page with the cookie cleared when the session is gone, and a store
fault the sub-router answers (`503`) when a retry may pass. -/
def browse {Cmd' : Type → Type} {C A α : Type} (r : Ctx Settings)
    (refused : Refusal → HandlerM.Of RookeryDb RookeryError Cmd' C A Http.Response)
    (done : α → String → HandlerM.Of RookeryDb RookeryError Cmd' C A Http.Response) :
    Said α → HandlerM.Of RookeryDb RookeryError Cmd' C A Http.Response
  | .done a _ text => done a text
  | .refused why => refused why
  | .loggedOut => return sessionGone r.request r.env
  | .retry => HandlerM.fail .failed

/-- A bot's answer to what is said: `status` and what was done as JSON, or why not. -/
def json {Cmd' : Type → Type} {C A α : Type} [ToJson α] :
    Said α → HandlerM.Of RookeryDb RookeryError Cmd' C A Http.Response
  | .done a status _ => return Http.Response.ofJson a status
  | .refused why => return why.json
  | .loggedOut => return Http.Response.jsonError "no session is open" 401
  | .retry => HandlerM.fail .failed

end Said

/-- `to`, with `text` as the next page's notice (`Flash`); `to` alone when the notice does not fit
its cookie. -/
def withFlash (r : Ctx Settings) (text : String) (to : Http.Response) : Http.Response :=
  (Flash.set r.env.keys r.env.flash r.arrived_s text to).getD to

/-! ## The browser's handlers -/

/-- What a handler of the browser's is given. -/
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
  | none => return ownPage (LoginPage (openCsrf r) r.flash)
  | some me =>
    HandlerM.liveTotal r.request
      (watchTimelineQuery r.env.config r.now_s me.user.name me.user.session r.params) fun
      | .open posts, live =>
        let older := (olderCursor r.env.config posts).map (Routes.home.linkWithParams () <| some ·)
        return ownPage (HomePage (viewer r.csrf me) posts (some live) r.flash older)
      | .noSession, _ => return (ownPage (LoginPage .originOnly r.flash)).clearCookie (clearSession r.env)

/-- Which form of the log-in page a request submitted. -/
inductive EntryForm where
  | logIn
  | signUp

/-- A refused sign-up or log-in: the log-in page again, with why beside the form's field. -/
def refusedEntry (r : BrowserIn Unit Unit .optional) (form : EntryForm) (why : Refusal) :
    HandlerM RookeryDb RookeryError Cmd Http.Response :=
  let (data, notice) := why.on (Form.Data.ofRequest r.request)
  return ownPage (match form with
    | .logIn => LoginPage (openCsrf r) notice (logIn := data)
    | .signUp => LoginPage (openCsrf r) notice (signUp := data)) why.why.browserStatus

/-- Sign up: the password is hashed under a drawn salt before the command stores it; done, on to
the log-in page, else the form again with why. -/
def signUp (r : BrowserIn Unit Unit .optional) :
    HandlerM RookeryDb RookeryError Cmd Http.Response :=
  match Form.run (signUpForm r.env.config.minPassword) r.request with
  | .error data => return ownPage (LoginPage (openCsrf r) (signUp := data)) 422
  | .ok (name, password, kind) => do
    let salt ← HandlerM.randomBytes 16
    let hash? ← HandlerM.compute fun () =>
      (r.env.password.hash salt.val salt.property password).map PasswordHash.ofPhc
    match hash? with
    | none => HandlerM.fail .failed
    | some hash =>
      (Said.outcome Said.signUp (← HandlerM.cmd ⟨name, .signUp hash kind⟩)).browse r
        (refusedEntry r .signUp) fun () text =>
          return withFlash r text (Response.redirectFor r.request Routes.login ())

/-- What a log-in answers: home with the session's cookie, or the form again with why. -/
def loggedIn (r : BrowserIn Unit Unit .optional) (name : Name)
    (outcome : Except RookeryError LogInResult) : HandlerM RookeryDb RookeryError Cmd Http.Response :=
  (Said.outcome Said.logIn outcome).browse r (refusedEntry r .logIn) fun opened _ =>
    match sessionCookie r.env { session := opened.session, name, kind := opened.kind }
        opened.at_s.toInt.toNat with
    | some c => return (Response.redirectFor r.request Routes.home ()).setCookie c
    | none => HandlerM.fail .failed

/-- Who a request logs in from, as the lockout counts them: its client's address as the router
resolved it behind its trusted proxies. -/
def visitor {α β : Type} {access : Access BrowserUser} (r : BrowserIn α β access) : Visitor :=
  match r.client.clientIp with
  | some ip => .addr ip
  | none => .unknown

/-- The log-in once the stored hash is read: the check, then the transaction. -/
def logInAgainst (r : BrowserIn Unit Unit .optional) (name : Name) (password : String)
    (stored : Option PasswordHash) : HandlerM RookeryDb RookeryError Cmd Http.Response := do
  let salt ← HandlerM.randomBytes 16
  let checked ← HandlerM.compute fun () =>
    check r.env salt.val salt.property password stored
  loggedIn r name (← HandlerM.cmd ⟨name, .logIn r.now_s (visitor r) checked⟩)

/-- Log in. -/
def logIn (r : BrowserIn Unit Unit .optional) :
    HandlerM RookeryDb RookeryError Cmd Http.Response :=
  match Form.run logInForm r.request with
  | .error data => return ownPage (LoginPage (openCsrf r) (logIn := data)) 422
  | .ok (name, password) => do
    logInAgainst r name password (← HandlerM.total (storedHashQuery name))

/-- The home page again, not live, with the refused form `refused` and why beside its field, or
as its notice. -/
def refusedHome (r : BrowserIn Unit Unit .required) (refused : Form.Data) (status : Nat)
    (notice : Option String := none) : HandlerM RookeryDb RookeryError Cmd Http.Response := do
  let posts ← HandlerM.total (timelineQuery r.env.config r.me.user.name)
  let older := (olderCursor r.env.config posts).map (Routes.home.linkWithParams () <| some ·)
  return ownPage (HomePage (viewer r.csrf r.me) posts none notice older refused) status

/-- A refusal of a form of the home page's: the page again, with why. -/
def refusedOnHome (r : BrowserIn Unit Unit .required) (why : Refusal) :
    HandlerM RookeryDb RookeryError Cmd Http.Response :=
  let (data, notice) := why.on (Form.Data.ofRequest r.request)
  refusedHome r data why.why.browserStatus notice

/-- Log out of this session: its row is closed, so its cookie lets no one in on any route. -/
def logOut (r : BrowserIn Unit Unit .required) :
    HandlerM RookeryDb RookeryError Cmd Http.Response := do
  (Said.outcome (Said.under Said.logOut) (← HandlerM.cmd ⟨r.me.user.name, .logOut r.now_s r.me.user.session⟩)).browse
    r (refusedOnHome r) fun () text =>
      return withFlash r text
        ((Response.redirectFor r.request Routes.login ()).clearCookie (clearSession r.env))

/-- Make a new API token, shown once as the next page's notice. -/
def newToken (r : BrowserIn Unit Unit .required) :
    HandlerM RookeryDb RookeryError Cmd Http.Response := do
  (Said.outcome (Said.under Said.token) (← HandlerM.cmd ⟨r.me.user.name, .newToken r.now_s r.me.user.session⟩)).browse
    r (refusedOnHome r) fun generation _ =>
      match apiToken r.env { generation, name := r.me.user.name } r.arrived_s with
      | some token =>
        let notice := s!"Authorization: Bearer {token}"
        -- The token is shown once and the ones before it are ended, so a notice too long for its
        -- cookie is shown on a page of its own rather than dropped.
        match Flash.set r.env.keys r.env.flash r.arrived_s notice
            (Response.redirectFor r.request Routes.home ()) with
        | some to => return to
        | none => return ownPage (NoticePage (some (viewer r.csrf r.me)) notice)
      | none => HandlerM.fail .failed

/-- Where a browser goes once its action is done. -/
inductive Next where
  | home
  | profile (whom : Name)

/-- Where a browser goes once `op` is done: the profile of whom it followed or stopped following,
so that the button there shows what changed, and home after a post or a delete. -/
def _root_.Rookery.Action.next : Action → Next
  | .follow whom | .unfollow whom => .profile whom
  | .post _ | .delete _ => .home

/-- The redirect to where the browser goes next. -/
def Next.redirect (req : Request) : Next → Http.Response
  | .home => Response.redirectFor req Routes.home ()
  | .profile whom => Response.redirectFor req Routes.profile whom

/-- A refused action, answered on the page its form is on (`Action.next`): a follow or an
unfollow on the profile, with why as its notice, and a post or a delete at home. A follow of a
name with no account can only have come from home's form, which says why beside its field. -/
def refusedAction (r : BrowserIn Unit Unit .required) (op : Action) (why : Refusal) :
    HandlerM RookeryDb RookeryError Cmd Http.Response := do
  match op.next with
  | .profile whom =>
    match ← HandlerM.total (DbM.both (profileQuery r.env.config whom none)
        (followsQuery (some r.me.user.name) whom)) with
    | (.found posts, row) =>
      let change : FollowChange := if row.isSome then .unfollow else .follow
      let older := (olderCursor r.env.config posts).map (Routes.profile.linkWithParams whom <| some ·)
      return ownPage (ProfilePage whom posts (some (viewer r.csrf r.me)) change older (some why.text))
        why.why.browserStatus
    | (.noAccount, _) => refusedOnHome r why
  | .home => refusedOnHome r why

/-- A browser's action on its own account, from the form `form` reads. -/
def act (form : Form.Parser Action) (r : BrowserIn Unit Unit .required) :
    HandlerM RookeryDb RookeryError Cmd Http.Response := do
  match Form.run form r.request with
  | .error data => refusedHome r data 422
  | .ok op =>
    (Said.outcome (Said.under Said.act) (← HandlerM.cmd ⟨r.me.user.name, .web r.now_s r.me.user.session op⟩)).browse
      r (refusedAction r op) fun _ text => return withFlash r text (op.next.redirect r.request)

/-- A member's profile: their posts, a page at a time, and to a viewer the button that follows or
unfollows them. -/
def profile (r : BrowserIn Name (Option TimelineCursor) .optional) :
    ReadHandlerM RookeryDb RookeryError Http.Response := do
  let who := r.me.map (viewer r.csrf)
  -- A page of no one's, with no notice, is the same to everyone who asks.
  let answer : Html → Nat → Http.Response := match who, r.flash with
    | none, none => fun html status => page html status
    | _, _ => fun html status => ownPage html status
  match ← HandlerM.total (DbM.both (profileQuery r.env.config r.captures r.params)
      (followsQuery (r.me.map (·.user.name)) r.captures)) with
  | (.noAccount, _) => return answer (NoAccountPage r.captures who) 404
  | (.found posts, row) =>
    let change : FollowChange := if row.isSome then .unfollow else .follow
    let older := (olderCursor r.env.config posts).map
      (Routes.profile.linkWithParams r.captures <| some ·)
    return answer (ProfilePage r.captures posts who change older r.flash) 200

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
        return ownPage (LoginPage (openCsrf r) r.flash),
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

/-- What a handler of the API's is given. -/
abbrev BotIn (α β : Type) (access : Access BotUser) := In BotUser Settings α β access

/-- A page of posts as the API answers it, and where the next page starts. -/
lanes_data structure FeedPage where
  posts : List Post
  next_cursor : Option TimelineCursor := none
  deriving ToJson, FromJson

/-- A page of `posts`, with where the next starts when the page is full (`olderCursor`). -/
def feedJson (config : Config) (posts : List Post) : Http.Response :=
  Http.Response.ofJson { posts, next_cursor := olderCursor config posts : FeedPage }

/-- A bot's change to its own account, from its endpoint's JSON body, which `change` reads. -/
def apiChange {β : Type} [FromJson β] (change : β → Seq × Action)
    (r : BotIn Unit Unit .required) : HandlerM RookeryDb RookeryError Cmd Http.Response := do
  match r.request.decodeJson (α := β) with
  | .error why => return Http.Response.jsonError why.message why.status
  | .ok body =>
    let (seq, act) := change body
    (Said.outcome Said.api (← HandlerM.cmd ⟨r.me.user.name, .api r.now_s r.me.user.generation seq act⟩)).json

/-- A page of the bot's timeline. -/
def apiTimeline (r : BotIn Unit (Option TimelineCursor) .required) :
    ReadHandlerM RookeryDb RookeryError Http.Response := do
  return feedJson r.env.config
    (← HandlerM.total (timelineQuery r.env.config r.me.user.name r.params))

/-- A page of a member's posts, to anyone. -/
def apiProfile (r : BotIn Name (Option TimelineCursor) .anon) :
    ReadHandlerM RookeryDb RookeryError Http.Response := do
  match ← HandlerM.total (profileQuery r.env.config r.captures r.params) with
  | .noAccount => return Http.Response.jsonError "no such account" 404
  | .found posts => return feedJson r.env.config posts

/-- The bots' JSON API, under `/api`, each change behind its token (`apiAuth`): the post, delete,
follow, unfollow and profile routes of the browser's under its prefix (`Routes.api`), and its own
timeline. An endpoint's name is unique across the whole router (`router_routesDisjoint`), hence
the `api-` before each. -/
def apiSubRouter (s : Settings) :
    Http.SubRouter RookeryDb RookeryError Cmd BotUser Settings (Cred := BotClaim) where
  name := "api"
  prefixSegs := Routes.apiPrefix
  auth := apiAuth s
  defaultPolicy := some (RoutePolicy.api (body_max := some s.config.maxBody_bytes))
  formatError := fun _ st msg => Http.Response.jsonError msg st
  env := s
  endpoints := [
    .read "api-timeline" Routes.timeline .required apiTimeline,
    .write "api-post" Routes.post .required
      (apiChange fun (b : PostBody) => (b.seq, .post b.text)),
    .write "api-delete" Routes.delete .required
      (apiChange fun (b : DeleteBody) => (b.seq, .delete b.id)),
    .write "api-follow" Routes.follow .required
      (apiChange fun (b : FollowBody) => (b.seq, .follow b.name)),
    .write "api-unfollow" Routes.unfollow .required
      (apiChange fun (b : FollowBody) => (b.seq, .unfollow b.name)),
    .read "api-profile" Routes.profile .anon apiProfile
  ]

/-- Rookery's router: the browser's routes and the API's, and the check that ends a live stream
when its session ends. -/
def router (s : Settings) : Router :=
  Http.Router.of [(browserSubRouter s).mount, (apiSubRouter s).mount]
    (liveCheckSession := some (liveSessionQuery s.config))

end Rookery.Web
