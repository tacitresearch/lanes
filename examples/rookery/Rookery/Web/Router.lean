import Rookery.Web.Views

/-! # Rookery's router: the browser's routes, and the bots' JSON API under `/api` -/

namespace Rookery.Web

open Lanes Lanes.Db Lanes.Http Lanes.Http.Effect
open scoped Lanes.Html

abbrev Router :=
  Http.Effect.Router (QueryM RookeryDb RookeryError) Cmd PasswordExt RookeryError

abbrev Eff :=
  RouteProgram (QueryM RookeryDb RookeryError) Cmd PasswordExt RookeryError Http.Response

/-- Application config and deployment settings carried by the router and read from `ctx.env`. -/
structure AppEnv where
  config : Config
  settings : Settings

/-! ## Pure typed form and JSON parsers -/

def credentialsForm (minPassword : Nat) : FormSpec (Name × String) := do
  let name ← FormSpec.parseWith "name" Name.ofString?
    "A name is one to twenty lowercase letters, digits and underscores."
  let password ← FormSpec.req "password"
    "A name is one to twenty lowercase letters, digits and underscores."
  if password.length < minPassword then
    FormSpec.fail s!"A password has at least {minPassword} characters."
  return (name, password)

def bodyForm : FormSpec Action :=
  Action.post <$> FormSpec.parseWith "body" Body.ofString? "A post is one to 280 characters."

def deleteForm : FormSpec Action :=
  Action.delete <$> FormSpec.nonNegInt64 "id"
    "A post's number is a whole number." "A post's number is out of range."

def nameForm (make : Name → Action) : FormSpec Action :=
  make <$> FormSpec.parseWith "name" Name.ofString? "No such account."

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

def prgNotice (ctx : Effect.Ctx BrowserUser AppEnv) (target : String) (msg : String)
    (isError : Bool := false) : Http.Response :=
  let s := ctx.env.settings
  if ctx.request.isHtmx then
    fragment (if isError then Error msg else <span>{msg}</span>)
  else
    Flash.set s.keys s.flash ctx.arrived_s msg (Http.Response.redirect target)

def unavailable : Http.Response :=
  Http.Response.text "rookery is not available; try again.\n" 503

def encodeActPrg (ctx : Effect.Ctx BrowserUser AppEnv) : ActReply → Http.Response
  | .posted id => prgNotice ctx (Routes.home.link ()) s!"Posted #{id.toInt}."
  | .rateLimited => prgNotice ctx (Routes.home.link ()) "Too many posts for now. Wait a minute." true
  | .deleted => prgNotice ctx (Routes.home.link ()) "Deleted."
  | .notYours => prgNotice ctx (Routes.home.link ()) "You have no post with that number." true
  | .followed => prgNotice ctx (Routes.home.link ()) "Following."
  | .unfollowed => prgNotice ctx (Routes.home.link ()) "Not following."
  | .noSuchAccount => prgNotice ctx (Routes.home.link ()) "No such account." true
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

def browserPolicy (s : Settings) (auth : AuthMode := .required) (csrf : Bool := false) : RoutePolicy :=
  { auth, csrf, maxBodyBytes := some s.maxBody_bytes }

/-! ## Sign-up and log-in -/

def signedUp (ctx : Effect.Ctx BrowserUser AppEnv) (csrf : Option String) :
    Except RookeryError Unit → Http.Response
  | .ok () =>
    let s := ctx.env.settings
    Flash.set s.keys s.flash ctx.arrived_s "Signed up. Log in."
      (Http.Response.redirect (Routes.login.link ()))
  | .error .nameTaken => page (LoginPage (some (Error "That name is taken.")) csrf) 409
  | .error .accountsFull =>
    page (LoginPage (some (Error "No more accounts can be made.")) csrf) 503
  | .error _ => unavailable

def signUp (ctx : Effect.Ctx BrowserUser AppEnv) : Eff :=
  let csrf := ctx.auth.map (·.csrfToken)
  match ctx.request.parseForm (credentialsForm ctx.env.settings.minPassword) with
  | .error msg => .done (page (LoginPage (some (Error msg)) csrf) 400)
  | .ok (name, password) =>
    .offload (.ext (.hash password)) fun
      | none => .done unavailable
      | some hash =>
        RouteProgram.withTxn ⟨name, .signUp hash (ctx.request.field? "bot" == some "yes")⟩ fun res =>
          .done (signedUp ctx csrf res)

def loggedIn (ctx : Effect.Ctx BrowserUser AppEnv) (name : Name) (csrf : Option String) :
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
def logInAgainst (ctx : Effect.Ctx BrowserUser AppEnv) (name : Name) (password : String)
    (stored : Option String) : Eff :=
  .offload (.ext (.check password stored)) fun checked =>
    RouteProgram.withTxn ⟨name, .logIn ctx.now_s checked⟩ fun res =>
      .done (loggedIn ctx name (ctx.auth.map (·.csrfToken)) res)

def logIn (ctx : Effect.Ctx BrowserUser AppEnv) : Eff :=
  let csrf := ctx.auth.map (·.csrfToken)
  match ctx.request.parseForm (credentialsForm ctx.env.settings.minPassword) with
  | .error msg => .done (page (LoginPage (some (Error msg)) csrf) 400)
  | .ok (name, password) =>
    RouteProgram.withQuery (storedHashQuery name.val) fun
      | .ok stored => logInAgainst ctx name password stored
      | .error _ => .done unavailable

/-! ## Browser and API sub-routers -/

def browserActionEndpoint (policy : RoutePolicy) (name : String)
    (route : TypedRoute Unit Unit) (form : FormSpec Action) :
    Endpoint (QueryM RookeryDb RookeryError) Cmd BrowserUser PasswordExt RookeryError AppEnv :=
  .onAuth name route policy fun ctx me => do
    match ctx.request.parseForm form with
    | .error msg => return prgNotice ctx (Routes.home.link ()) msg true
    | .ok op =>
      RouteProgram.withTxn ⟨me.user.name, .web ctx.now_s me.user.session op⟩ fun
        | .ok (some r) => return encodeActPrg ctx r
        | .ok none => return notLoggedIn.clearCookie (cookie ctx.env.settings "")
        | .error _ => return unavailable

def browserSubRouter (config : Config) (s : Settings) :
    SubRouter (QueryM RookeryDb RookeryError) Cmd BrowserUser PasswordExt RookeryError AppEnv :=
  let policy (auth : AuthMode := .required) (csrf : Bool := false) := browserPolicy s auth csrf
  { prefixSegs := []
    auth := browserAuth s
    env := { config, settings := s }
    endpoints := [
      Endpoint.static "assets" assets,
      .eff "home" Routes.home (policy .any) fun () cursor? ctx => do
        match ctx.auth with
        | none => return page (LoginPage (ctx.flash.map fun m => <span>{m}</span>))
        | some me =>
          RouteProgram.withLiveQuery
            (watchTimelineQuery ctx.env.config ctx.now_s me.user.name.val me.user.session cursor?)
            (Routes.timelineLive.link ()) fun res tok? =>
            match res with
            | .ok (some posts) =>
              return page (HomePage me.csrfToken me.user.name posts ctx.flash tok?)
            | .ok none =>
              return (page (LoginPage (ctx.flash.map fun m => <span>{m}</span>))).clearCookie
                (cookie ctx.env.settings "")
            | .error _ => return unavailable,
      .on "login-page" Routes.login (policy .any) fun ctx =>
        return page (LoginPage (ctx.flash.map fun m => <span>{m}</span>) (ctx.auth.map (·.csrfToken))),
      .on "signup" Routes.signUp (policy .any (csrf := true)) signUp,
      .on "login" Routes.logIn (policy .any (csrf := true)) logIn,
      .onAuth "logout" Routes.logOut (policy (csrf := true)) fun ctx me => do
        let s := ctx.env.settings
        RouteProgram.withTxn ⟨me.user.name, .logOut ctx.now_s me.user.session⟩ fun
          | .ok true =>
            return Flash.set s.keys s.flash ctx.arrived_s "Logged out."
              ((Http.Response.redirect (Routes.login.link ())).clearCookie (cookie s ""))
          | .ok false => return notLoggedIn.clearCookie (cookie s "")
          | .error _ => return unavailable,
      .onAuth "token" Routes.token (policy (csrf := true)) fun ctx me => do
        let s := ctx.env.settings
        RouteProgram.withTxn ⟨me.user.name, .newToken ctx.now_s me.user.session⟩ fun
          | .ok (some gen) =>
            let tok := apiToken s me.user.name gen ctx.arrived_s
            return prgNotice ctx (Routes.home.link ()) s!"Authorization: Bearer {tok}"
          | .ok none => return notLoggedIn.clearCookie (cookie s "")
          | .error _ => return unavailable,
      .effAuth "timeline" Routes.timeline (policy) fun () cursor? ctx me => do
        RouteProgram.withTxn ⟨me.user.name, .web ctx.now_s me.user.session (.timeline cursor?)⟩ fun
          | .ok (some r) => return encodeActPrg ctx r
          | .ok none => return notLoggedIn.clearCookie (cookie ctx.env.settings "")
          | .error _ => return unavailable,
      .effAuth "timeline-live" Routes.timelineLive (policy) fun () cursor? ctx me => do
        RouteProgram.withLiveQuery
          (watchTimelineQuery ctx.env.config ctx.now_s me.user.name.val me.user.session cursor?)
          (Routes.timelineLive.link ()) fun res _ =>
          match res with
          | .ok (some posts) => return fragment (Feed posts)
          | .ok none => return notLoggedIn.clearCookie (cookie ctx.env.settings "")
          | .error _ => return unavailable,
      browserActionEndpoint (policy (csrf := true)) "post" Routes.post bodyForm,
      browserActionEndpoint (policy (csrf := true)) "delete" Routes.delete deleteForm,
      browserActionEndpoint (policy (csrf := true)) "follow" Routes.follow (nameForm .follow),
      browserActionEndpoint (policy (csrf := true)) "unfollow" Routes.unfollow (nameForm .unfollow),
      .eff "profile" Routes.profile (policy .any) fun whom cursor? ctx => do
        match Name.ofString? whom.text with
        | none => return page (ProfilePage whom []) 404
        | some name =>
          RouteProgram.withQuery (profileQuery ctx.env.config name.val cursor?) fun
            | .ok (_, posts) => return page (ProfilePage whom posts)
            | .error _ => return unavailable,
      .eff "profile-posts" Routes.profilePosts (policy .any) fun whom cursor? ctx => do
        match Name.ofString? whom.text with
        | none => return fragment <p>"No such account."</p>
        | some name =>
          RouteProgram.withQuery (postsOf ctx.env.config name.val cursor?) fun
            | .ok posts => return fragment (Feed posts)
            | .error _ => return unavailable
    ] }

def apiMutationEndpoint (policy : RoutePolicy) (name : String)
    (route : TypedRoute Unit Unit) (op : Change → Option Action) :
    Endpoint (QueryM RookeryDb RookeryError) Cmd BotUser PasswordExt RookeryError AppEnv :=
  .onAuth name route policy fun ctx me => do
    match parseApiChange ctx.request op with
    | .error resp => return resp
    | .ok (seq, act) =>
      let out ← RouteProgram.runTxn ⟨me.user.name, .api ctx.now_s me.user.generation seq act⟩
      return onApiOutcome encodeActJson out

def apiSubRouter (config : Config) (s : Settings) :
    SubRouter (QueryM RookeryDb RookeryError) Cmd BotUser PasswordExt RookeryError AppEnv :=
  let apiPol := fun (auth : AuthMode) => RoutePolicy.api (auth := auth) (maxBodyBytes := some s.maxBody_bytes)
  { prefixSegs := ["api"]
    auth := apiAuthScheme s
    formatError := fun _ st msg => jsonError msg st
    env := { config, settings := s }
    endpoints := [
      .effAuth "api-timeline" Routes.apiTimeline (apiPol .required)
        fun () cursor? ctx me => do
          let out ← RouteProgram.runQuery (apiTimelineQuery ctx.env.config me.user.name.val me.user.generation cursor?)
          return onApiOutcome feedJson out,
      apiMutationEndpoint (apiPol .required) "api-post" Routes.apiPost (fun c => c.text.map .post),
      apiMutationEndpoint (apiPol .required) "api-delete" Routes.apiDelete (fun c =>
        c.id.bind fun id => if 0 ≤ id then some (.delete id) else none),
      apiMutationEndpoint (apiPol .required) "api-follow" Routes.apiFollow (fun c => c.name.map .follow),
      apiMutationEndpoint (apiPol .required) "api-unfollow" Routes.apiUnfollow (fun c => c.name.map .unfollow),
      .eff "api-profile" Routes.apiProfile (apiPol .any)
        fun whom cursor? ctx => do
          match Name.ofString? whom.text with
          | none => return jsonError "no such account" 404
          | some name =>
            let out ← RouteProgram.runQuery (profileQuery ctx.env.config name.val cursor?)
            return onApiOutcome (fun (_, posts) => feedJson posts) out
    ] }

def router (config : Config) (s : Settings) : Router :=
  (Router.empty).mount (browserSubRouter config s) |>.mount (apiSubRouter config s)

end Rookery.Web
