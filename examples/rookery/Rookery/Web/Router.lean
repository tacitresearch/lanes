import Rookery.Web.Views

/-!
# Unified `EffectRouter` for rookery

Mounts `browserSubRouter` (cookie sessions, CSRF, PRG + `Flash`, live timeline, static CSS, and
off-loop `PasswordExt` Argon2id for `/signup` and `/login`) alongside `apiSubRouter` under
`prefixSegs := ["api"]` (Bearer tokens, JSON errors, `Keys.onceM` idempotency, keyset pagination).
-/

namespace Rookery.Web

open Lanes Lanes.Db Lanes.Http Lanes.Http.Effect
open scoped Lanes.Html

abbrev Router :=
  EffectRouter RookeryQuery RookeryTxn PasswordExt RookeryError

abbrev BrowserEff :=
  RouteEff RookeryQuery RookeryTxn PasswordExt RookeryError Http.Response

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

/-- Pure sign-up helper: hashes the password with Argon2id and never exposes raw passwords. -/
def hashSignUp (s : Settings) (salt : ByteArray) (h : salt.size = 16) (r : Http.Request)
    (csrf : Option String := none) : Except Http.Response Request := do
  let (name, password) ← parseCredentials s r csrf
  match s.password.hash salt h password with
  | some phc => return .signUp name phc.encode (r.field? "bot" == some "yes")
  | none => .error (Http.Response.text "rookery is not available; try again.\n" 503)

/-- Pure log-in helper: verifies credentials against the stored hash outcome from `storedHashQuery`. -/
def checkLogInCredentials (s : Settings) (salt : ByteArray) (h : salt.size = 16)
    (name : Name) (password : String) (read : Db.Outcome RookeryError (Option String)) :
    Except Http.Response Request :=
  match read with
  | .ok stored => .ok (.logIn name (check s salt h password stored))
  | .aborted _ | .failed _ | .unknown _ =>
    .error (Http.Response.text "rookery is not available; try again.\n" 503)

def checkLogIn (s : Settings) (salt : ByteArray) (h : salt.size = 16)
    (read : Db.Outcome RookeryError (Option String)) (r : Http.Request)
    (csrf : Option String := none) : Except Http.Response Request := do
  let (name, password) ← parseCredentials s r csrf
  checkLogInCredentials s salt h name password read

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

def prgNotice (s : Settings) (ctx : Effect.Ctx BrowserUser) (target : String) (msg : String)
    (isError : Bool := false) : Http.Response :=
  if ctx.request.isHtmx then
    fragment (if isError then Error msg else <span>{msg}</span>)
  else
    Flash.set s.keys s.flash ctx.arrived_s msg (Http.Response.redirect target)

def storeErrorHtml : Db.Outcome RookeryError α → Option Http.Response
  | .ok _ | .aborted _ => none
  | .failed _ => some (Http.Response.text "Nothing was changed. Try again.\n" 503)
  | .unknown _ =>
    some (Http.Response.text
      "The request may or may not have taken effect. Look before trying again.\n" 504)

def encodeActPrg (s : Settings) (ctx : Effect.Ctx BrowserUser) : ActReply → Http.Response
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

/-! ## Browser and API sub-routers -/

def browserActionEndpoint (config : Config) (s : Settings) (name : String)
    (route : TypedRoute Unit Unit) (parse : Http.Request → Except String Action) :
    Endpoint RookeryQuery RookeryTxn BrowserUser PasswordExt RookeryError :=
  .effAuth name route (browserWrite s) fun () () ctx me => do
    match parse ctx.request with
    | .error msg => return prgNotice s ctx (Routes.home.link ()) msg true
    | .ok op =>
      let at_s := Int64.ofNat ctx.arrived_s
      let out ← RouteEff.runTxn (webActTxn config at_s me.user.name.val me.user.session op)
      match out with
      | .ok (some r) => return encodeActPrg s ctx r
      | .ok none => return notLoggedIn.clearCookie (cookie s "")
      | .aborted _ => return Http.Response.text "Nothing was changed. Try again.\n" 503
      | .failed _ => return Http.Response.text "Nothing was changed. Try again.\n" 503
      | .unknown _ =>
        return Http.Response.text
          "The request may or may not have taken effect. Look before trying again.\n" 504

def browserSubRouter (config : Config) (s : Settings) :
    SubRouter RookeryQuery RookeryTxn BrowserUser PasswordExt RookeryError where
  prefixSegs := []
  auth := browserAuth s
  endpoints := [
    Endpoint.static "assets" assets,
    .eff "home" Routes.home (publicPolicy s) fun () () ctx => do
      match ctx.auth with
      | none => return page (LoginPage (ctx.flash.map fun m => <span>{m}</span>))
      | some me =>
        let at_s := Int64.ofNat ctx.arrived_s
        let cursor? := parseCursor? ctx.request
        let (out, tok?) ← RouteEff.runLiveQuery
          (watchTimelineQuery config at_s me.user.name.val me.user.session cursor?)
          (Routes.timelineLive.link ())
        match out with
        | .ok (some posts) =>
          return withLiveHeaders
            (page (HomePage me.csrfToken me.user.name posts ctx.flash tok?)) tok?
        | .ok none =>
          return (page (LoginPage (ctx.flash.map fun m => <span>{m}</span>))).clearCookie (cookie s "")
        | .aborted _ | .failed _ =>
          return Http.Response.text "Nothing was changed. Try again.\n" 503
        | .unknown _ =>
          return Http.Response.text
            "The request may or may not have taken effect. Look before trying again.\n" 504,
    .eff "login-page" Routes.login (publicPolicy s) fun () () ctx =>
      return page (LoginPage (ctx.flash.map fun m => <span>{m}</span>) (ctx.auth.map (·.csrfToken))),
    .eff "signup" Routes.signUp (authFormPolicy s) fun () () ctx => do
      let csrf := ctx.auth.map (·.csrfToken)
      let (name, password) ← match parseCredentials s ctx.request csrf with
        | .ok creds => pure creds
        | .error resp => return resp
      let some hash ← RouteEff.ext (PasswordExt.hash password) .pure
        | return Http.Response.text "rookery is not available; try again.\n" 503
      let bot := ctx.request.field? "bot" == some "yes"
      match ← RouteEff.runTxn (signUpTxn config name.val hash bot) with
      | .ok () =>
        return Flash.set s.keys s.flash ctx.arrived_s "Signed up. Log in."
          (Http.Response.redirect (Routes.login.link ()))
      | .aborted .nameTaken =>
        return page (LoginPage (some (Error "That name is taken.")) csrf) 409
      | .aborted .accountsFull =>
        return page (LoginPage (some (Error "No more accounts can be made.")) csrf) 503
      | .aborted _ | .failed _ =>
        return Http.Response.text "Nothing was changed. Try again.\n" 503
      | .unknown _ =>
        return Http.Response.text
          "The request may or may not have taken effect. Look before trying again.\n" 504,
    .eff "login" Routes.logIn (authFormPolicy s) fun () () ctx => do
      let csrf := ctx.auth.map (·.csrfToken)
      let (name, password) ← match parseCredentials s ctx.request csrf with
        | .ok creds => pure creds
        | .error resp => return resp
      let stored ← match ← RouteEff.runQuery (storedHashQuery name.val) with
        | .ok h => pure h
        | .aborted _ | .failed _ | .unknown _ =>
          return Http.Response.text "rookery is not available; try again.\n" 503
      let checked ← RouteEff.ext (PasswordExt.check password stored) .pure
      let at_s := Int64.ofNat ctx.arrived_s
      match ← RouteEff.runTxn (logInTxn config at_s name.val checked) with
      | .ok (.loggedIn sid t) =>
        return (Http.Response.redirect (Routes.home.link ())).setCookie
          (cookie s (sessionToken s name sid t.toInt.toNat))
      | .ok .refused =>
        return page (LoginPage (some (Error "Wrong name or password.")) csrf) 401
      | .aborted .locked =>
        return page (LoginPage (some (Error "Too many failed log-ins. Try again later.")) csrf) 429
      | .aborted .staleHash | .aborted _ | .failed _ =>
        return Http.Response.text "Nothing was changed. Try again.\n" 503
      | .unknown _ =>
        return Http.Response.text
          "The request may or may not have taken effect. Look before trying again.\n" 504,
    .effAuth "logout" Routes.logOut (browserWrite s) fun () () ctx me => do
      let at_s := Int64.ofNat ctx.arrived_s
      match ← RouteEff.runTxn (logOutTxn config at_s me.user.name.val me.user.session) with
      | .ok true =>
        return Flash.set s.keys s.flash ctx.arrived_s "Logged out."
          ((Http.Response.redirect (Routes.login.link ())).clearCookie (cookie s ""))
      | .ok false => return notLoggedIn.clearCookie (cookie s "")
      | .aborted _ | .failed _ => return Http.Response.text "Nothing was changed. Try again.\n" 503
      | .unknown _ =>
        return Http.Response.text
          "The request may or may not have taken effect. Look before trying again.\n" 504,
    .effAuth "token" Routes.token (browserWrite s) fun () () ctx me => do
      let at_s := Int64.ofNat ctx.arrived_s
      match ← RouteEff.runTxn (newTokenTxn config at_s me.user.name.val me.user.session) with
      | .ok (some gen) =>
        let tok := apiToken s me.user.name gen ctx.arrived_s
        return prgNotice s ctx (Routes.home.link ()) s!"Authorization: Bearer {tok}"
      | .ok none => return notLoggedIn.clearCookie (cookie s "")
      | .aborted _ | .failed _ => return Http.Response.text "Nothing was changed. Try again.\n" 503
      | .unknown _ =>
        return Http.Response.text
          "The request may or may not have taken effect. Look before trying again.\n" 504,
    .effAuth "timeline" Routes.timeline (browserRead s) fun () () ctx me => do
      let at_s := Int64.ofNat ctx.arrived_s
      let cursor? := parseCursor? ctx.request
      match ← RouteEff.runTxn (webActTxn config at_s me.user.name.val me.user.session (.timeline cursor?)) with
      | .ok (some (.feed posts)) => return fragment (Feed posts)
      | .ok (some r) => return encodeActPrg s ctx r
      | .ok none => return notLoggedIn.clearCookie (cookie s "")
      | .aborted _ | .failed _ => return Http.Response.text "Nothing was changed. Try again.\n" 503
      | .unknown _ =>
        return Http.Response.text
          "The request may or may not have taken effect. Look before trying again.\n" 504,
    .effAuth "timeline-live" Routes.timelineLive (browserRead s) fun () () ctx me => do
      let at_s := Int64.ofNat ctx.arrived_s
      let cursor? := parseCursor? ctx.request
      let (out, tok?) ← RouteEff.runLiveQuery
        (watchTimelineQuery config at_s me.user.name.val me.user.session cursor?)
        (Routes.timelineLive.link ())
      match out with
      | .ok (some posts) => return withLiveHeaders (fragment (Feed posts)) tok?
      | .ok none => return notLoggedIn.clearCookie (cookie s "")
      | .aborted _ | .failed _ => return Http.Response.text "Nothing was changed. Try again.\n" 503
      | .unknown _ =>
        return Http.Response.text
          "The request may or may not have taken effect. Look before trying again.\n" 504,
    browserActionEndpoint config s "post" Routes.post bodyOp,
    browserActionEndpoint config s "delete" Routes.delete deleteOp,
    browserActionEndpoint config s "follow" Routes.follow (nameOp .follow),
    browserActionEndpoint config s "unfollow" Routes.unfollow (nameOp .unfollow),
    .eff "profile" Routes.profile (publicPolicy s) fun whom () ctx => do
      match Name.ofString? whom.text with
      | none => return page (ProfilePage whom []) 404
      | some name =>
        let cursor? := parseCursor? ctx.request
        match ← RouteEff.runQuery (profileQuery config name.val cursor?) with
        | .ok (_, posts) => return page (ProfilePage whom posts)
        | .aborted _ | .failed _ => return Http.Response.text "Nothing was changed. Try again.\n" 503
        | .unknown _ =>
          return Http.Response.text
            "The request may or may not have taken effect. Look before trying again.\n" 504,
    .eff "profile-posts" Routes.profilePosts (publicPolicy s) fun whom () ctx => do
      match Name.ofString? whom.text with
      | none => return fragment <p>"No such account."</p>
      | some name =>
        let cursor? := parseCursor? ctx.request
        match ← RouteEff.runQuery (postsOf config name.val cursor?) with
        | .ok posts => return fragment (Feed posts)
        | .aborted _ | .failed _ => return Http.Response.text "Nothing was changed. Try again.\n" 503
        | .unknown _ =>
          return Http.Response.text
            "The request may or may not have taken effect. Look before trying again.\n" 504
  ]

def apiMutationEndpoint (config : Config) (s : Settings) (name : String)
    (route : TypedRoute Unit Unit) (op : Change → Option Action) :
    Endpoint RookeryQuery RookeryTxn BotUser PasswordExt RookeryError :=
  .effAuth name route (apiAuth s) fun () () ctx me => do
    match parseApiChange ctx.request op with
    | .error resp => return resp
    | .ok (seq, act) =>
      let at_s := Int64.ofNat ctx.arrived_s
      let out ← RouteEff.runTxn (apiTxn config at_s me.user.name.val me.user.generation seq act)
      return onApiOutcome encodeActJson out

def apiSubRouter (config : Config) (s : Settings) :
    SubRouter RookeryQuery RookeryTxn BotUser PasswordExt RookeryError where
  prefixSegs := ["api"]
  auth := apiAuthScheme s
  formatError := fun _ st msg => jsonError msg st
  endpoints := [
    .effAuth "api-timeline" Routes.apiTimeline (apiAuth s) fun () () ctx me => do
      let cursor? := parseCursor? ctx.request
      let out ← RouteEff.runQuery (apiTimelineQuery config me.user.name.val me.user.generation cursor?)
      return onApiOutcome feedJson out,
    apiMutationEndpoint config s "api-post" Routes.apiPost (fun c => c.text.map .post),
    apiMutationEndpoint config s "api-delete" Routes.apiDelete (fun c =>
      c.id.bind fun id => if id < 2 ^ 63 then some (.delete (Int64.ofNat id)) else none),
    apiMutationEndpoint config s "api-follow" Routes.apiFollow (fun c => c.name.map .follow),
    apiMutationEndpoint config s "api-unfollow" Routes.apiUnfollow (fun c => c.name.map .unfollow),
    .eff "api-profile" Routes.apiProfile (apiPublic s) fun whom () ctx => do
      match Name.ofString? whom.text with
      | none => return jsonError "no such account" 404
      | some name =>
        let cursor? := parseCursor? ctx.request
        let out ← RouteEff.runQuery (profileQuery config name.val cursor?)
        return onApiOutcome (fun (_, posts) => feedJson posts) out
  ]

def router (config : Config) (s : Settings) : Router :=
  (EffectRouter.empty).mount (browserSubRouter config s) |>.mount (apiSubRouter config s)

end Rookery.Web
