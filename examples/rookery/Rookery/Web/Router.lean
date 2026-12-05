import Rookery.Web.Views

/-! # Request parsing, Argon2id helpers, JSON rendering, and Http.Router for rookery -/

namespace Rookery.Web

open Lanes Lanes.Http
open scoped Lanes.Html

/-! ## Pure Argon2id helpers for the sign-up and log-in edge routes -/

/-- What a log-in's password checked against the stored hash gives; with a hash not as the
deployment makes one now, its new hash under `salt`. -/
def check (s : Settings) (salt : ByteArray) (h : salt.size = 16) (name password : String)
    (stored : Option String) : Checked :=
  match stored, stored >>= Auth.Stored.read? with
  | some hash, some st => match s.password.verify name password st with
    | .wrong => .wrong stored
    | .ok => .right hash none
    | .rehash => .right hash ((s.password.hash salt h password).map Auth.Phc.encode)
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
  match s.password.hash salt h password with
  | some phc => return .signUp name phc.encode (r.field? "bot" == some "yes")
  | none => .error (Http.Response.text "rookery is not available; try again.\n" 503)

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
