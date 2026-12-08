import Rookery.Web.Views

/-! # Rookery's router: the browser's routes, and the bots' JSON API under `/api` -/

namespace Rookery.Web

open Lanes Lanes.Db Lanes.Http Lanes.Http.Effect
open scoped Lanes.Html

abbrev Router :=
  Http.Effect.Router RookeryQuery Cmd PasswordExt RookeryError

abbrev Eff :=
  RouteEff RookeryQuery Cmd PasswordExt RookeryError Http.Response

/-! ## Pure request parsers -/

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

def parseCursor? (r : Http.Request) : Option TimelineCursor := do
  let s ← (r.query.lookup "before_s").bind String.toInt?
  let i ← (r.query.lookup "before_id").bind String.toInt?
  return { posted_s := Int64.ofInt s, id := Int64.ofInt i }

def bodyOp (r : Http.Request) : Except String Action :=
  match r.field? "body" >>= Body.ofString? with
  | some body => .ok (.post body)
  | none => .error "A post is one to 280 characters."

def deleteOp (r : Http.Request) : Except String Action :=
  match r.field? "id" >>= String.toNat? with
  | some id =>
    if id < 2 ^ 63 then .ok (.delete (Int64.ofNat id))
    else .error "A post's number is out of range."
  | none => .error "A post's number is a whole number."

def nameOp (make : Name → Action) (r : Http.Request) : Except String Action :=
  match r.field? "name" >>= Name.ofString? with
  | some whom => .ok (make whom)
  | none => .error "No such account."

lanes_data structure Change where
  seq : Nat
  text : Option Body := none
  id : Option Nat := none
  name : Option Name := none
  deriving ToJson, FromJson

def jsonBody? {α : Type} [FromJson α] (r : Http.Request) : Option α := do
  (fromJson? (← (Json.parse (← String.fromUTF8? r.body)).toOption)).toOption

def parseApiChange (r : Http.Request) (op : Change → Option Action) :
    Except Http.Response (Int64 × Action) :=
  match jsonBody? r >>= fun (c : Change) => (op c).map (c.seq, ·) with
  | some (seq, act) =>
    if seq < 2 ^ 63 then .ok (Int64.ofNat seq, act)
    else .error (jsonError "seq is too large" 400)
  | none => .error (jsonError "the body is not what this call takes" 400)

/-! ## PRG + Flash and JSON rendering (handling all 4 `Db.Outcome` cases) -/

def prgNotice {Env : Type} (s : Settings) (ctx : Effect.Ctx BrowserUser Env) (target : String) (msg : String)
    (isError : Bool := false) : Http.Response :=
  if ctx.request.isHtmx then
    fragment (if isError then Error msg else <span>{msg}</span>)
  else
    Flash.set s.keys s.flash ctx.arrived_s msg (Http.Response.redirect target)

def unchanged : Http.Response :=
  Http.Response.text "Nothing was changed. Try again.\n" 503

def maybeChanged : Http.Response :=
  Http.Response.text "The request may or may not have taken effect. Look before trying again.\n" 504

def unavailable : Http.Response :=
  Http.Response.text "rookery is not available; try again.\n" 503

def encodeActPrg {Env : Type} (s : Settings) (ctx : Effect.Ctx BrowserUser Env) : ActReply → Http.Response
  | .posted id => prgNotice s ctx (Routes.home.link ()) s!"Posted #{id.toInt}."
  | .rateLimited => prgNotice s ctx (Routes.home.link ()) "Too many posts for now. Wait a minute." true
  | .deleted => prgNotice s ctx (Routes.home.link ()) "Deleted."
  | .notYours => prgNotice s ctx (Routes.home.link ()) "You have no post with that number." true
  | .followed => prgNotice s ctx (Routes.home.link ()) "Following."
  | .unfollowed => prgNotice s ctx (Routes.home.link ()) "Not following."
  | .noSuchAccount => prgNotice s ctx (Routes.home.link ()) "No such account." true
  | .feed posts => fragment (Feed posts)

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
  | .unfollowed => jsonOk [("following", toJson false)]
  | .feed posts => feedJson posts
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

def onApiOutcome {α : Type} (render : α → Http.Response) :
    Db.Outcome RookeryError α → Http.Response
  | .ok a => render a
  | .aborted e => encodeApiError e
  | .failed _ => jsonError "nothing was changed; try again" 503
  | .unknown _ => jsonError "request outcome unknown; check before retrying" 504

/-! ## Route policies -/

def browserRead (s : Settings) : RoutePolicy :=
  { auth := .required, csrf := false, maxBodyBytes := some s.maxBody_bytes }

def browserWrite (s : Settings) : RoutePolicy :=
  { auth := .required, csrf := true, maxBodyBytes := some s.maxBody_bytes }

def publicPolicy (s : Settings) : RoutePolicy :=
  { auth := .any, csrf := false, maxBodyBytes := some s.maxBody_bytes }

def authFormPolicy (s : Settings) : RoutePolicy :=
  { auth := .any, csrf := true, maxBodyBytes := some s.maxBody_bytes }

def apiAuth (s : Settings) : RoutePolicy :=
  RoutePolicy.api (auth := .required) (maxBodyBytes := some s.maxBody_bytes)

def apiPublic (s : Settings) : RoutePolicy :=
  RoutePolicy.api (auth := .any) (maxBodyBytes := some s.maxBody_bytes)

/-! ## Sign-up and log-in -/

def signedUp {Env : Type} (s : Settings) (ctx : Effect.Ctx BrowserUser Env) (csrf : Option String) :
    Db.Outcome RookeryError Unit → Http.Response
  | .ok () =>
    Flash.set s.keys s.flash ctx.arrived_s "Signed up. Log in."
      (Http.Response.redirect (Routes.login.link ()))
  | .aborted .nameTaken => page (LoginPage (some (Error "That name is taken.")) csrf) 409
  | .aborted .accountsFull =>
    page (LoginPage (some (Error "No more accounts can be made.")) csrf) 503
  | .aborted _ | .failed _ => unchanged
  | .unknown _ => maybeChanged

def signUp {Env : Type} (s : Settings) (ctx : Effect.Ctx BrowserUser Env) : Eff :=
  let csrf := ctx.auth.map (·.csrfToken)
  match parseCredentials s ctx.request csrf with
  | .error resp => .pure resp
  | .ok (name, password) =>
    .offload (.ext (.hash password)) fun
      | none => .pure unavailable
      | some hash =>
        .txn ⟨name, .signUp hash (ctx.request.field? "bot" == some "yes")⟩ fun out =>
          .pure (signedUp s ctx csrf out)

def loggedIn (s : Settings) (name : Name) (csrf : Option String) :
    Db.Outcome RookeryError LogInResult → Http.Response
  | .ok (.loggedIn sid t) =>
    (Http.Response.redirect (Routes.home.link ())).setCookie
      (cookie s (sessionToken s name sid t.toInt.toNat))
  | .ok .refused => page (LoginPage (some (Error "Wrong name or password.")) csrf) 401
  | .aborted .locked =>
    page (LoginPage (some (Error "Too many failed log-ins. Try again later.")) csrf) 429
  | .aborted _ | .failed _ => unchanged
  | .unknown _ => maybeChanged

/-- The log-in once the stored hash is read: the check, then the transaction. -/
def logInAgainst {Env : Type} (s : Settings) (ctx : Effect.Ctx BrowserUser Env) (name : Name) (password : String)
    (stored : Option String) : Eff :=
  .offload (.ext (.check password stored)) fun checked =>
    .txn ⟨name, .logIn (Int64.ofNat ctx.arrived_s) checked⟩ fun out =>
      .pure (loggedIn s name (ctx.auth.map (·.csrfToken)) out)

def logIn {Env : Type} (s : Settings) (ctx : Effect.Ctx BrowserUser Env) : Eff :=
  match parseCredentials s ctx.request (ctx.auth.map (·.csrfToken)) with
  | .error resp => .pure resp
  | .ok (name, password) =>
    .query (storedHashQuery name.val) fun
      | .ok stored => logInAgainst s ctx name password stored
      | .aborted _ | .failed _ | .unknown _ => .pure unavailable

/-! ## Browser and API sub-routers -/

/-- Application config and deployment settings carried by the router and read from `ctx.env`. -/
structure AppEnv where
  config : Config
  settings : Settings

def browserActionEndpoint (s : Settings) (name : String)
    (route : TypedRoute Unit Unit) (parse : Http.Request → Except String Action) :
    Endpoint RookeryQuery Cmd BrowserUser PasswordExt RookeryError AppEnv :=
  .effAuth name route (browserWrite s) fun () () ctx me => do
    let s := ctx.env.settings
    match parse ctx.request with
    | .error msg => return prgNotice s ctx (Routes.home.link ()) msg true
    | .ok op =>
      let out ← RouteEff.runTxn ⟨me.user.name, .web ctx.now_s me.user.session op⟩
      match out with
      | .ok (some r) => return encodeActPrg s ctx r
      | .ok none => return notLoggedIn.clearCookie (cookie s "")
      | .aborted _ | .failed _ => return unchanged
      | .unknown _ => return maybeChanged

def browserSubRouter (config : Config) (s : Settings) :
    SubRouter RookeryQuery Cmd BrowserUser PasswordExt RookeryError AppEnv where
  prefixSegs := []
  auth := browserAuth s
  env := { config, settings := s }
  endpoints := [
    Endpoint.static "assets" assets,
    .eff "home" Routes.home (publicPolicy s) fun () () ctx => do
      let s := ctx.env.settings
      match ctx.auth with
      | none => return page (LoginPage (ctx.flash.map fun m => <span>{m}</span>))
      | some me =>
        let cursor? := parseCursor? ctx.request
        let (out, tok?) ← RouteEff.runLiveQuery
          (watchTimelineQuery ctx.env.config ctx.now_s me.user.name.val me.user.session cursor?)
          (Routes.timelineLive.link ())
        match out with
        | .ok (some posts) =>
          return page (HomePage me.csrfToken me.user.name posts ctx.flash tok?)
        | .ok none =>
          return (page (LoginPage (ctx.flash.map fun m => <span>{m}</span>))).clearCookie (cookie s "")
        | .aborted _ | .failed _ => return unchanged
        | .unknown _ => return maybeChanged,
    .eff "login-page" Routes.login (publicPolicy s) fun () () ctx =>
      return page (LoginPage (ctx.flash.map fun m => <span>{m}</span>) (ctx.auth.map (·.csrfToken))),
    .eff "signup" Routes.signUp (authFormPolicy s) fun () () ctx => signUp ctx.env.settings ctx,
    .eff "login" Routes.logIn (authFormPolicy s) fun () () ctx => logIn ctx.env.settings ctx,
    .effAuth "logout" Routes.logOut (browserWrite s) fun () () ctx me => do
      let s := ctx.env.settings
      match ← RouteEff.runTxn ⟨me.user.name, .logOut ctx.now_s me.user.session⟩ with
      | .ok true =>
        return Flash.set s.keys s.flash ctx.arrived_s "Logged out."
          ((Http.Response.redirect (Routes.login.link ())).clearCookie (cookie s ""))
      | .ok false => return notLoggedIn.clearCookie (cookie s "")
      | .aborted _ | .failed _ => return unchanged
      | .unknown _ => return maybeChanged,
    .effAuth "token" Routes.token (browserWrite s) fun () () ctx me => do
      let s := ctx.env.settings
      match ← RouteEff.runTxn ⟨me.user.name, .newToken ctx.now_s me.user.session⟩ with
      | .ok (some gen) =>
        let tok := apiToken s me.user.name gen ctx.arrived_s
        return prgNotice s ctx (Routes.home.link ()) s!"Authorization: Bearer {tok}"
      | .ok none => return notLoggedIn.clearCookie (cookie s "")
      | .aborted _ | .failed _ => return unchanged
      | .unknown _ => return maybeChanged,
    .effAuth "timeline" Routes.timeline (browserRead s) fun () () ctx me => do
      let s := ctx.env.settings
      let cursor? := parseCursor? ctx.request
      match ← RouteEff.runTxn ⟨me.user.name, .web ctx.now_s me.user.session (.timeline cursor?)⟩ with
      | .ok (some r) => return encodeActPrg s ctx r
      | .ok none => return notLoggedIn.clearCookie (cookie s "")
      | .aborted _ | .failed _ => return unchanged
      | .unknown _ => return maybeChanged,
    .effAuth "timeline-live" Routes.timelineLive (browserRead s) fun () () ctx me => do
      let s := ctx.env.settings
      let cursor? := parseCursor? ctx.request
      let (out, _) ← RouteEff.runLiveQuery
        (watchTimelineQuery ctx.env.config ctx.now_s me.user.name.val me.user.session cursor?)
        (Routes.timelineLive.link ())
      match out with
      | .ok (some posts) => return fragment (Feed posts)
      | .ok none => return notLoggedIn.clearCookie (cookie s "")
      | .aborted _ | .failed _ => return unchanged
      | .unknown _ => return maybeChanged,
    browserActionEndpoint s "post" Routes.post bodyOp,
    browserActionEndpoint s "delete" Routes.delete deleteOp,
    browserActionEndpoint s "follow" Routes.follow (nameOp .follow),
    browserActionEndpoint s "unfollow" Routes.unfollow (nameOp .unfollow),
    .eff "profile" Routes.profile (publicPolicy s) fun whom () ctx => do
      match Name.ofString? whom.text with
      | none => return page (ProfilePage whom []) 404
      | some name =>
        let cursor? := parseCursor? ctx.request
        match ← RouteEff.runQuery (profileQuery ctx.env.config name.val cursor?) with
        | .ok (_, posts) => return page (ProfilePage whom posts)
        | .aborted _ | .failed _ => return unchanged
        | .unknown _ => return maybeChanged,
    .eff "profile-posts" Routes.profilePosts (publicPolicy s) fun whom () ctx => do
      match Name.ofString? whom.text with
      | none => return fragment <p>"No such account."</p>
      | some name =>
        let cursor? := parseCursor? ctx.request
        match ← RouteEff.runQuery (postsOf ctx.env.config name.val cursor?) with
        | .ok posts => return fragment (Feed posts)
        | .aborted _ | .failed _ => return unchanged
        | .unknown _ => return maybeChanged
  ]

def apiMutationEndpoint (s : Settings) (name : String)
    (route : TypedRoute Unit Unit) (op : Change → Option Action) :
    Endpoint RookeryQuery Cmd BotUser PasswordExt RookeryError AppEnv :=
  .effAuth name route (apiAuth s) fun () () ctx me => do
    match parseApiChange ctx.request op with
    | .error resp => return resp
    | .ok (seq, act) =>
      let out ← RouteEff.runTxn ⟨me.user.name, .api ctx.now_s me.user.generation seq act⟩
      return onApiOutcome encodeActJson out

def apiSubRouter (config : Config) (s : Settings) :
    SubRouter RookeryQuery Cmd BotUser PasswordExt RookeryError AppEnv where
  prefixSegs := ["api"]
  auth := apiAuthScheme s
  formatError := fun _ st msg => jsonError msg st
  env := { config, settings := s }
  endpoints := [
    .effAuth "api-timeline" Routes.apiTimeline (apiAuth s) fun () () ctx me => do
      let cursor? := parseCursor? ctx.request
      let out ← RouteEff.runQuery (apiTimelineQuery ctx.env.config me.user.name.val me.user.generation cursor?)
      return onApiOutcome feedJson out,
    apiMutationEndpoint s "api-post" Routes.apiPost (fun c => c.text.map .post),
    apiMutationEndpoint s "api-delete" Routes.apiDelete (fun c =>
      c.id.bind fun id => if id < 2 ^ 63 then some (.delete (Int64.ofNat id)) else none),
    apiMutationEndpoint s "api-follow" Routes.apiFollow (fun c => c.name.map .follow),
    apiMutationEndpoint s "api-unfollow" Routes.apiUnfollow (fun c => c.name.map .unfollow),
    .eff "api-profile" Routes.apiProfile (apiPublic s) fun whom () ctx => do
      match Name.ofString? whom.text with
      | none => return jsonError "no such account" 404
      | some name =>
        let cursor? := parseCursor? ctx.request
        let out ← RouteEff.runQuery (profileQuery ctx.env.config name.val cursor?)
        return onApiOutcome (fun (_, posts) => feedJson posts) out
  ]

def router (config : Config) (s : Settings) : Router :=
  (Router.empty).mount (browserSubRouter config s) |>.mount (apiSubRouter config s)

end Rookery.Web
