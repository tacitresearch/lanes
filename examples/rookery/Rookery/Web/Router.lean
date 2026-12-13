import Rookery.Web.Views

/-! # Rookery's router: the browser's routes, and the bots' JSON API under `/api` -/

namespace Rookery.Web

open Lanes Lanes.Db Lanes.Http
open scoped Lanes.Html

abbrev Router :=
  Http.Router RookeryDb RookeryError Cmd

/-- Application config and deployment settings carried by the router and read from `ctx.env`. -/
structure AppEnv where
  config : Config
  settings : Settings

/-! ## Pure typed form and JSON parsers -/

def credentialsForm (minPassword : Nat) : Form.Parser (Name × String) := do
  let name ← Form.parseOption "name" Name.ofString?
    "A name is one to twenty lowercase letters, digits and underscores."
  let password ← Form.present "password"
    "A name is one to twenty lowercase letters, digits and underscores."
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

def jsonBody? {α : Type} [FromJson α] (r : Http.Request) : Option α := do
  (fromJson? (← (Json.parse (← String.fromUTF8? r.body)).toOption)).toOption

def parseApiChange (r : Http.Request) (op : Change → Option Action) :
    Except Http.Response (Int64 × Action) :=
  match jsonBody? r >>= fun (c : Change) =>
      if 0 ≤ c.seq then (op c).map (c.seq, ·) else none with
  | some pair => .ok pair
  | none => .error (jsonError "the body is not what this call takes" 400)

/-! ## PRG + Flash and JSON rendering (handling all 4 `Db.Outcome` cases) -/

def prgNotice (ctx : Ctx AppEnv) (target : String) (msg : String)
    (isError : Bool := false) : Http.Response :=
  let s := ctx.env.settings
  if ctx.request.isHtmx then
    fragment (if isError then Error msg else <span>{msg}</span>)
  else
    Flash.set s.keys s.flash ctx.arrived_s msg (Http.Response.redirect target)

def unavailable : Http.Response :=
  Http.Response.text "rookery is not available; try again.\n" 503

def encodeActPrg (ctx : Ctx AppEnv) : ActReply → Http.Response
  | .posted id => prgNotice ctx (Routes.home.link ()) s!"Posted #{id.toInt}."
  | .rateLimited => prgNotice ctx (Routes.home.link ()) "Too many posts for now. Wait a minute." true
  | .deleted => prgNotice ctx (Routes.home.link ()) "Deleted."
  | .notYours => prgNotice ctx (Routes.home.link ()) "You have no post with that number." true
  | .followed => prgNotice ctx (Routes.home.link ()) "Following."
  | .followLimit => prgNotice ctx (Routes.home.link ()) s!"You can follow at most {maxFollowed} accounts." true
  | .unfollowed => prgNotice ctx (Routes.home.link ()) "Not following."
  | .noSuchAccount => prgNotice ctx (Routes.home.link ()) "No such account." true

def viewer (me : (Access.required (U := BrowserUser)).Cap) : Viewer :=
  { csrf := me.csrfToken, name := me.user.name.val }

def renderTimelineFragment (s : Settings) (viewer : Viewer) :
    Except RookeryError (Option (List Post)) → Http.Response
  | .ok (some posts) =>
    fragment (Feed posts (some viewer))
  | .ok none => notLoggedIn.clearCookie (cookie s "")
  | .error _ => unavailable

def postJson (q : Post) : Json :=
  Json.mkObj [
    ("id", toJson q.id.toInt),
    ("author", toJson q.author),
    ("body", toJson q.body),
    ("posted_s", toJson q.posted_s.toInt)]

def jsonOk (fields : List (String × Json)) (status : Nat := 200) : Http.Response :=
  Http.Response.json (Json.mkObj fields).compress status

def feedJson (posts : List Post) : Http.Response :=
  let nextFields := match posts.getLast? with
    | some last =>
      [("next_cursor", Json.mkObj [
        ("before_s", toJson last.posted_s.toInt),
        ("before_id", toJson last.id.toInt)])]
    | none => []
  jsonOk (("posts", .arr (posts.map postJson).toArray) :: nextFields)

def encodeActJson : ActReply → Http.Response
  | .posted id => jsonOk [("id", toJson id.toInt)] 201
  | .deleted => jsonOk [("deleted", toJson true)]
  | .followed => jsonOk [("following", toJson true)]
  | .followLimit => jsonError s!"follow limit ({maxFollowed}) reached" 422
  | .unfollowed => jsonOk [("following", toJson false)]
  | .rateLimited => jsonError "too many posts in this window; wait and try again" 429
  | .noSuchAccount => jsonError "no such account" 404
  | .notYours => jsonError "the account has no post with that id" 404

def encodeApiError : RookeryError → Http.Response
  | .badToken => jsonError "a token is missing or does not verify" 401
  | .staleSeq => jsonError "a request with a later seq was already acted on" 409
  | .reusedSeq => jsonError "this seq was already used for another request" 422
  | .nameTaken => jsonError "that name is taken" 409
  | .accountsFull => jsonError "no more accounts can be made" 503
  | .locked => jsonError "account is locked" 429
  | .staleHash | .idCollision => jsonError "temporary conflict; try again" 503

/-! ## Route policies -/

def browserPolicy (s : Settings) : RoutePolicy :=
  { body_max := some s.maxBody_bytes }

/-! ## Sign-up and log-in -/

def signedUp (ctx : Ctx AppEnv) (csrf : Option String) :
    Except RookeryError Unit → Http.Response
  | .ok () =>
    let s := ctx.env.settings
    Flash.set s.keys s.flash ctx.arrived_s "Signed up. Log in."
      (Http.Response.redirect (Routes.login.link ()))
  | .error .nameTaken => page (LoginPage (some (Error "That name is taken.")) csrf) 409
  | .error .accountsFull =>
    page (LoginPage (some (Error "No more accounts can be made.")) csrf) 503
  | .error _ => unavailable

def signUp (ctx : Ctx AppEnv) (csrf : Option String) :
    HandlerM RookeryDb RookeryError Cmd Http.Response :=
  match Form.runFirst (credentialsForm ctx.env.settings.minPassword) ctx.request with
  | .error msg => return page (LoginPage (some (Error msg)) csrf) 400
  | .ok (name, password) => do
    let salt ← HandlerM.randomBytes 16
    let hash? ← HandlerM.compute fun () =>
      (ctx.env.settings.password.hash salt.val salt.property password).map Auth.Phc.encode
    match hash? with
    | none => return unavailable
    | some hash =>
      return signedUp ctx csrf
        (← HandlerM.cmd ⟨name, .signUp hash (ctx.request.field? "bot" == some "yes")⟩)

def loggedIn (ctx : Ctx AppEnv) (name : Name) (csrf : Option String) :
    Except RookeryError LogInResult → Http.Response
  | .ok (.loggedIn sid t) =>
    let s := ctx.env.settings
    (Http.Response.redirect (Routes.home.link ())).setCookie
      (cookie s (sessionToken s name sid t.toInt.toNat))
  | .ok .refused => page (LoginPage (some (Error "Wrong name or password.")) csrf) 401
  | .error .locked =>
    page (LoginPage (some (Error "Too many failed log-ins. Try again later.")) csrf) 429
  | .error _ => unavailable

/-- The log-in once the stored hash is read: the check, then the transaction. -/
def logInAgainst (ctx : Ctx AppEnv) (csrf : Option String) (name : Name) (password : String)
    (stored : Option String) : HandlerM RookeryDb RookeryError Cmd Http.Response := do
  let salt ← HandlerM.randomBytes 16
  let checked ← HandlerM.compute fun () =>
    check ctx.env.settings salt.val salt.property password stored
  return loggedIn ctx name csrf (← HandlerM.cmd ⟨name, .logIn ctx.now_s checked⟩)

def logIn (ctx : Ctx AppEnv) (csrf : Option String) :
    HandlerM RookeryDb RookeryError Cmd Http.Response :=
  match Form.runFirst (credentialsForm ctx.env.settings.minPassword) ctx.request with
  | .error msg => return page (LoginPage (some (Error msg)) csrf) 400
  | .ok (name, password) => do
    match ← HandlerM.query (storedHashQuery name.val) with
    | .ok stored => logInAgainst ctx csrf name password stored
    | .error _ => return unavailable

/-! ## Browser and API sub-routers -/

def browserActionEndpoint (name : String)
    (route : Route Unit Unit) (form : Form.Parser Action)
    (_hmethod : route.method ≠ .get ∧ route.method ≠ .head := by decide) :
    Endpoint RookeryDb RookeryError Cmd BrowserUser AppEnv :=
  .write name route .required (fun r => do
    match Form.runFirst form r.request with
    | .error msg => return prgNotice r (Routes.home.link ()) msg true
    | .ok op =>
      match ← HandlerM.cmd ⟨r.me.user.name, .web r.now_s r.me.user.session op⟩ with
      | .ok (some reply) => return encodeActPrg r reply
      | .ok none => return notLoggedIn.clearCookie (cookie r.env.settings "")
      | .error _ => return unavailable) (_hmethod := _hmethod)

def olderLink (config : Config) (whom : Slug) (posts : List Post) : Option String :=
  if posts.length < config.timelineMax then none
  else posts.getLast?.map fun q =>
    Routes.profile.linkWithParams whom (some { posted_s := q.posted_s, id := q.id })

def profileHandle
    (r : In BrowserUser AppEnv Slug (Option TimelineCursor) (.optional (U := BrowserUser))) :
    ReadHandlerM RookeryDb RookeryError Http.Response := do
  let who : Option Viewer := r.me.map fun me => { csrf := me.csrfToken, name := me.user.name.val }
  match Name.ofString? r.captures.text with
  | none => return page (ProfilePage r.captures [] who) 404
  | some name =>
    match ← HandlerM.query (profileQuery r.env.config name.val r.params) with
    | .ok (_, posts) =>
      return page (ProfilePage r.captures posts who (olderLink r.env.config r.captures posts))
    | .error _ => return unavailable

def timelineHandle
    (r : In BrowserUser AppEnv Unit (Option TimelineCursor) (.required (U := BrowserUser))) :
    ReadHandlerM RookeryDb RookeryError Http.Response := do
  let res ← HandlerM.query
    (watchTimelineQuery r.env.config r.now_s r.me.user.name.val r.me.user.session r.params)
  return renderTimelineFragment r.env.settings (viewer r.me) res

def profilePostsHandle
    (r : In BrowserUser AppEnv Slug (Option TimelineCursor) (.anon (U := BrowserUser))) :
    ReadHandlerM RookeryDb RookeryError Http.Response := do
  match Name.ofString? r.captures.text with
  | none => return fragment <p>"No such account."</p>
  | some name =>
    match ← HandlerM.query (postsOf r.env.config name.val r.params) with
    | .ok posts => return fragment (Feed posts)
    | .error _ => return unavailable

def browserSubRouter (config : Config) (s : Settings) :
    Http.SubRouter RookeryDb RookeryError Cmd BrowserUser AppEnv :=
  { name := "browser"
    prefixSegs := []
    auth := browserAuth s
    defaultPolicy := some (browserPolicy s)
    env := { config, settings := s }
    endpoints := [
      Endpoint.static "assets" assets,
      .read "home" Routes.home .optional fun r =>
        match r.me with
        | none => return page (LoginPage (r.flash.map fun m => <span>{m}</span>))
        | some me =>
          HandlerM.live
            (watchTimelineQuery r.env.config r.now_s me.user.name.val me.user.session r.params)
            (Routes.timelineLive.link ()) fun res tok? =>
            match res with
            | .ok (some posts) =>
              return page (HomePage me.csrfToken me.user.name posts r.flash tok?)
            | .ok none =>
              return (page (LoginPage (r.flash.map fun m => <span>{m}</span>))).clearCookie
                (cookie r.env.settings "")
            | .error _ => return unavailable,
      .read "login-page" Routes.login .optional fun r =>
        return page (LoginPage (r.flash.map fun m => <span>{m}</span>) (r.me.map (·.csrfToken))),
      .write "signup" Routes.signUp .optional fun r => signUp r (r.me.map (·.csrfToken)),
      .write "login" Routes.logIn .optional fun r => logIn r (r.me.map (·.csrfToken)),
      .write "logout" Routes.logOut .required fun r => do
        let s := r.env.settings
        match ← HandlerM.cmd ⟨r.me.user.name, .logOut r.now_s r.me.user.session⟩ with
        | .ok true =>
          return Flash.set s.keys s.flash r.arrived_s "Logged out."
            ((Http.Response.redirect (Routes.login.link ())).clearCookie (cookie s ""))
        | .ok false => return notLoggedIn.clearCookie (cookie s "")
        | .error _ => return unavailable,
      .write "token" Routes.token .required fun r => do
        let s := r.env.settings
        match ← HandlerM.cmd ⟨r.me.user.name, .newToken r.now_s r.me.user.session⟩ with
        | .ok (some gen) =>
          let tok := apiToken s r.me.user.name gen r.arrived_s
          return prgNotice r (Routes.home.link ()) s!"Authorization: Bearer {tok}"
        | .ok none => return notLoggedIn.clearCookie (cookie s "")
        | .error _ => return unavailable,
      .read "timeline" Routes.timeline .required timelineHandle,
      .read "timeline-live" Routes.timelineLive .required fun r =>
        HandlerM.live
          (watchTimelineQuery r.env.config r.now_s r.me.user.name.val r.me.user.session r.params)
          (Routes.timelineLive.link ())
          fun res _ => return renderTimelineFragment r.env.settings (viewer r.me) res,
      browserActionEndpoint "post" Routes.post bodyForm,
      browserActionEndpoint "delete" Routes.delete deleteForm,
      browserActionEndpoint "follow" Routes.follow (nameForm .follow),
      browserActionEndpoint "unfollow" Routes.unfollow (nameForm .unfollow),
      .read "profile" Routes.profile .optional profileHandle,
      .read "profile-posts" Routes.profilePosts .anon profilePostsHandle
    ] }

def apiMutationEndpoint (name : String)
    (route : Route Unit Unit) (op : Change → Option Action)
    (_hmethod : route.method ≠ .get ∧ route.method ≠ .head := by decide) :
    Endpoint RookeryDb RookeryError Cmd BotUser AppEnv :=
  .write name route .required (fun r => do
    match parseApiChange r.request op with
    | .error resp => return resp
    | .ok (seq, act) =>
      match ← HandlerM.cmd ⟨r.me.user.name, .api r.now_s r.me.user.generation seq act⟩ with
      | .ok reply => return encodeActJson reply
      | .error e => return encodeApiError e) (_hmethod := _hmethod)

def apiTimelineHandle
    (r : In BotUser AppEnv Unit (Option TimelineCursor) (.required (U := BotUser))) :
    ReadHandlerM RookeryDb RookeryError Http.Response := do
  match ← HandlerM.query
      (apiTimelineQuery r.env.config r.me.user.name.val r.me.user.generation r.params) with
  | .ok posts => return feedJson posts
  | .error e => return encodeApiError e

def apiProfileHandle
    (r : In BotUser AppEnv Slug (Option TimelineCursor) (.anon (U := BotUser))) :
    ReadHandlerM RookeryDb RookeryError Http.Response := do
  match Name.ofString? r.captures.text with
  | none => return jsonError "no such account" 404
  | some name =>
    match ← HandlerM.query (profileQuery r.env.config name.val r.params) with
    | .ok (_, posts) => return feedJson posts
    | .error e => return encodeApiError e

def apiSubRouter (config : Config) (s : Settings) :
    Http.SubRouter RookeryDb RookeryError Cmd BotUser AppEnv where
  name := "api"
  prefixSegs := ["api"]
  auth := apiAuthScheme s
  defaultPolicy := some (RoutePolicy.api (body_max := some s.maxBody_bytes))
  formatError := fun _ st msg => jsonError msg st
  env := { config, settings := s }
  endpoints := [
    .read "api-timeline" Routes.apiTimeline .required apiTimelineHandle,
    apiMutationEndpoint "api-post" Routes.apiPost (fun c => c.text.map .post),
    apiMutationEndpoint "api-delete" Routes.apiDelete (fun c =>
      c.id.bind fun id => if 0 ≤ id then some (.delete id) else none),
    apiMutationEndpoint "api-follow" Routes.apiFollow (fun c => c.name.map .follow),
    apiMutationEndpoint "api-unfollow" Routes.apiUnfollow (fun c => c.name.map .unfollow),
    .read "api-profile" Routes.apiProfile .anon apiProfileHandle
  ]

def router (config : Config) (s : Settings) : Router :=
  Http.Router.of [(browserSubRouter config s).mount, (apiSubRouter config s).mount]

end Rookery.Web
