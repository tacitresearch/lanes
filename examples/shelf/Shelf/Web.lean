import Lanes
import Lanes.Services.S3
import Shelf.Domain

/-!
The HTTP edge of the shelf. Its routes:

- `GET /`: the sign-in links, or every member's files the store holds, each with a link to its
  bytes, a Delete button on the member's own, and a button that begins an upload.
- `POST /files`: begins an upload and sends the member to its page.
- `GET /files/<id>`: the page of the member's pending upload: the form that posts its file to the
  store.
- `POST /files/<id>/uploaded`: asks the store whether it holds the file, and lists it if so.
- `POST /files/<id>/delete`: takes the member's own file off the shelf.
- `POST /sign-out`: ends the member's session.
- `GET /sign-in/<provider>` and its callback: the sign-in (`OAuth.subRouter`), which sets the
  session's cookie for a member (`admits`) and for no one else.
- `GET /style.css` and `GET /upload.js`: the stylesheet and the script that posts the upload form.

A session's cookie seals the session id and member (`sessionBox`); the router checks the cookie
and that the session row is open and live in `ShelfDb.sessions` (`sessionUserQuery`), and checks
the CSRF token of every form, on every route of the shelf's own (`shelfAuth`).
-/

namespace Shelf.Web

open Lanes Lanes.Db Lanes.Db.DbM Lanes.Http
open scoped Lanes.Html

/-- What the shelf's routes need beyond its limits: its keys, its public origin, its bucket and
the providers it signs in with. -/
structure Settings where
  /-- The key session cookies and form tokens are sealed with. -/
  keys : Auth.Keys
  /-- The site's public origin: cookies are `Secure` when it is `https:`. -/
  origin : String
  /-- The bucket uploads go to. -/
  bucket : S3.Bucket
  /-- The credentials forms, links and `HEAD` requests are signed with. -/
  creds : SigV4.Credentials
  /-- The names of the sign-in's providers, for its links. -/
  providers : List Http.Slug

/-- Whether the origin is HTTPS, so that cookies are `Secure` and `__Host-`. -/
def Settings.secure (s : Settings) : Bool := Http.Origin.isSecure s.origin

namespace Routes

/-- An upload's id in a path: its number. -/
def file : Path FileId := Path.int64.map FileId.mk FileId.val

/-- `GET /`: the shelf, or the sign-in's links. -/
def home : Route Unit := .get .root
/-- `POST /files`: begin an upload. -/
def begin : Route Unit := .post (.seg "files")
/-- `GET /files/<id>`: the page that posts a pending upload's file to the store. -/
def upload : Route FileId := .get ("files" /> file)
/-- `POST /files/<id>/uploaded`: the browser says it posted the file. -/
def uploaded : Route FileId := .post ("files" /> file </ "uploaded")
/-- `POST /files/<id>/delete`: take the member's own file off the shelf. -/
def delete : Route FileId := .post ("files" /> file </ "delete")
/-- `POST /sign-out`: end the session. -/
def signOut : Route Unit := .post (.seg "sign-out")
/-- Where the sign-in is mounted: its sub-router, its links and its callbacks take this prefix. -/
def signInAt : List String := OAuth.defaultPrefix
/-- A provider's sign-in, served by `OAuth.subRouter` at `signInAt`. -/
def signIn : Route Slug := OAuth.beginRoute signInAt
/-- A provider's callback, whose URL at the public origin is the redirect URI to register. -/
def callback : Route Slug := OAuth.callbackRoute signInAt

end Routes

/-! ## Sessions -/

/-- The member an identity the sign-in verified is: its issuer and its subject. -/
def memberOf (who : OAuth.Identity) : Member := ⟨who.issuer, who.subject⟩

/-- A member signed in by a session cookie, and the session's id in `ShelfDb.sessions`. -/
structure SessionUser where
  member : Member
  session : SessionId
  deriving DecidableEq, Repr, Hashable

/-- What a session cookie carries, sealed: the session's id and the member it was opened for. -/
lanes_data structure SessionClaim where
  session : SessionId
  member : Member
  deriving DecidableEq, Repr, ToJson, FromJson

/-- The key a session's CSRF form tokens are bound to (`Auth.formToken`): its claim as JSON text. -/
def SessionClaim.key (c : SessionClaim) : String := Json.text c

/-- A session's cookie: the session id and member, sealed (encrypted and authenticated) under
`Settings.keys`, so a cookie neither shows nor names a session it was not made for. -/
def sessionBox : Auth.Box SessionClaim := ⟨{ name := "shelf-session" }⟩

/-- The session's cookie: `__Host-` over HTTPS, so no subdomain sets it, sent on the shelf's own
navigations (`SameSite=Lax`), and kept until the browser closes, so closing it on a shared
computer signs out. -/
def Settings.session (s : Settings) : Http.SealedCookie SessionClaim :=
  { box := sessionBox, name := "shelf-session", secure := s.secure, lifetime := .browserSession }

/-! ## The store -/

/-- The key an upload's file has in the store: `files/` and the id's number, as `Int64` bits. -/
def objectKey (file : FileId) : S3.Key := S3.Key.numbered "files/" file.val.toUInt64

/-- What the store's answer to a `HEAD` says of a file: that it holds it, of its size, or that it
does not; none for any other answer, or a size no column holds (`2 ^ 63` bytes or more). -/
def headOf? : S3.Answer → Option Head
  | .found info => if h : info.size < 2 ^ 63 then some (.stored ⟨info.size, h⟩) else none
  | .missing => some .missing
  | _ => none

/-- The form a browser posts the file with: its key exact, its size in `length`, for `upload_s`
from `at_s`. -/
def uploadForm (config : Config) (s : Settings) (file : FileId) (at_s : Nat) : S3.Post.Form :=
  S3.Post.form s.bucket s.creds (Civil.DateTime.ofUnix at_s)
    { key := .exact (objectKey file), length := config.length, expiry := config.upload_s }

/-- A link that gets the file's bytes from the store, for `link_s` from `at_s`. -/
def link (config : Config) (s : Settings) (file : FileId) (at_s : Nat) : String :=
  S3.presign s.bucket s.creds (Civil.DateTime.ofUnix at_s) .get (objectKey file) config.link_s

/-! ## Pages -/

/-- The shelf's stylesheet. -/
def stylesheet : Http.Static.Asset :=
  Http.Static.Asset.ofText ["style.css"] (include_str "../assets/style.css")

/-- Posts an upload form to the store, then the form its `data-then` names. -/
def uploadScript : Http.Static.Asset :=
  Http.Static.Asset.ofText ["upload.js"] (include_str "../assets/upload.js")

/-- Every page: the stylesheet, the upload script, and `children` under the shelf's heading. -/
def Layout (children : List Html) : Html :=
  <html lang="en">
    <head>
      <meta charset="utf-8"/>
      <meta name="viewport" content="width=device-width, initial-scale=1"/>
      <title>"Shelf"</title>
      <link rel="stylesheet" href={stylesheet.url}/>
      <script src={uploadScript.url} defer="defer"></script>
    </head>
    <body>
      <h1>"Shelf"</h1>
      {children}
    </body>
  </html>

/-- The page signed out: a link to sign in with each provider. -/
def SignedOut (s : Settings) : Html :=
  Layout [
    <h2>"Files your team can reach"</h2>,
    <p>"Sign in to upload a file and to see what is on the shelf."</p>,
    <div class="providers">
      {s.providers.map fun p => <a class="button" href={Routes.signIn.link p}>{s!"Sign in with {p}"}</a>}
    </div>]

/-- The shelf as the member `me` sees it at `at_s`: every file listed, with a link to its bytes
and its size, or, the member's own pending, that it is not uploaded yet; a Delete button on the
member's own; a button that begins an upload; and one that signs out. Each form carries the
session's CSRF token. -/
def ShelfPage (config : Config) (s : Settings) (names : Http.CsrfNames)
    (me : AuthenticatedAs SessionUser) (files : List Upload) (at_s : Nat) : Html :=
  Layout [
    <ul class="files">
      {files.map fun u =>
        <li>
          {match u.state with
            | .stored bytes => <>
                <a href={link config s u.id at_s}>{s!"File {u.id.val}"}</a>
                <span class="size">{s!"{bytes} bytes"}</span>
              </>
            | .pending => <>
                <span>{s!"File {u.id.val}"}</span>
                <span class="size">"not uploaded yet"</span>
              </>}
          {if u.owner == me.user.member then
            <Form route={Routes.delete} path={u.id} csrf={.token me.csrfToken names}>
              <button type="submit">"Delete"</button>
            </Form>
          else Html.empty}
        </li>}
    </ul>,
    <Form route={Routes.begin} csrf={.token me.csrfToken names}>
      <button type="submit">"Upload a file"</button>
    </Form>,
    <Form route={Routes.signOut} csrf={.token me.csrfToken names}>
      <button type="submit">"Sign out"</button>
    </Form>]

/-- The form that sends the file to the object store. -/
def uploadId : Html.Id := .lit "upload"
/-- The line that says how the upload went: the upload form's `data-status` names it for
`upload.js`. -/
def statusId : Html.Id := .lit "status"
/-- The form that says the file arrived: the upload form's `data-then` names it for `upload.js`. -/
def uploadedId : Html.Id := .lit "uploaded"

/-- The page that uploads `file`, begun at `begun_s`: the form that posts it straight to the
store, good for `upload_s` from when the upload was begun however late the page is shown, and the
form that then asks the shelf to list it. -/
def UploadPage (config : Config) (s : Settings) (names : Http.CsrfNames)
    (me : AuthenticatedAs SessionUser) (file : FileId) (begun_s : Nat) : Html :=
  let form := uploadForm config s file begun_s
  Layout [
    <form id={uploadId} method="post" action={form.url} enctype="multipart/form-data"
        data-then={uploadedId} data-status={statusId}>
      {form.fields.map fun (name, value) => <input type="hidden" name={name} value={value}/>}
      <input type="file" name="file" required/>
      <button type="submit">"Upload"</button>
      <span id={statusId} role="status"></span>
    </form>,
    <Form route={Routes.uploaded} path={file} csrf={.token me.csrfToken names} id={uploadedId}/>]

/-- A page that says what happened, under `title`. -/
def Message (title text : String) : Html := Layout [<h2>{title}</h2>, <p>{text}</p>]

/-- A page, answered with `status`. The router adds the security headers. -/
def page (html : Html) (status : Nat := 200) : Http.Response :=
  Http.Response.html html.document status

/-- A request not done: its status, and what its page says under its title. -/
structure Refusal where
  /-- The response's status. -/
  status : Nat
  /-- The page's heading. -/
  title : String
  /-- What the page says. -/
  text : String
  deriving DecidableEq, Repr

/-- The page that says why, answered with the refusal's status. -/
def Refusal.page (r : Refusal) : Http.Response := Web.page (Message r.title r.text) r.status

/-! ## The session's check -/

/-- What a session cookie carries once it opens: the member and the session it names, and when
the request arrived, which the session's row is read at. -/
structure SessionCred where
  user : SessionUser
  at_s : Int64
  deriving DecidableEq, Repr

/-- The member a session cookie lets in: the session it names, while its row is open and live at
`at_s` and holds the member (`Auth.Rows.Sessions.holder`). A session signed out or expired lets
no one in. -/
def sessionUserQuery (config : Config) (c : SessionCred) :
    QueryM ShelfDb Empty (Option SessionUser) :=
  (fun holder => if holder == some c.user.member.key then some c.user else none) <$>
    config.sessionTable.holder c.user.session.val c.at_s

/-- The member and session of a request (`Settings.session`, resolved against `ShelfDb.sessions`
via `sessionUserQuery`). A request without an open, live session is signed out: a write is sent
home (`onUnauthenticated`), clearing any stale cookie. The router checks each write's CSRF token
against the session (`keys`) and its origin against the shelf's (`origin`). -/
def shelfAuth (config : Config) (s : Settings) :
    AuthScheme ShelfDb SessionUser ShelfError SessionCred :=
  Auth.cookieScheme s.session s.keys s.origin SessionClaim.key
    (fun now_s c => { user := { member := c.member, session := c.session }, at_s := Int64.ofNat now_s })
    (.db fun c _ => sessionUserQuery config c)
    (onUnauthenticated := fun _ => (Http.Response.redirect (Routes.home.link ())).setCookie s.session.clear)
    (onForbidden := fun _ => page (Message "Refused" "This form is stale or from another site: reload the shelf.") 403)

/-! ## What the routes answer -/

/-- A call a route makes to the outside: whether the store holds a file, and the sign-in's token
exchange. -/
inductive ShelfCall where
  /-- Ask the store whether it holds `file`'s object. -/
  | head (file : FileId)
  /-- The sign-in's token exchange. -/
  | oauth (call : OAuth.Call)

/-- The outside's answer to a `ShelfCall`. -/
inductive ShelfReply where
  /-- What the store said of the file. -/
  | head (head : Head)
  /-- What the sign-in's exchange gave. -/
  | oauth (reply : OAuth.CallReply)

/-- What the shelf says of a write's outcome: the one table of its answers. -/
inductive Said where
  /-- `303` to the page of the member's upload, whose form posts its file to the store. -/
  | toUpload (file : FileId)
  /-- `303` to the shelf. -/
  | toShelf
  /-- Not done: the refusal's page. -/
  | refused (why : Refusal)
  deriving DecidableEq, Repr

namespace Said

/-- What beginning an upload answers: its page, `409` on a full shelf, which stays so until a
file is deleted or a pending upload pruned, or `429` when the member already has as many pending
uploads as they may (`Config.pendingMax`). -/
def begun : Begun → Said
  | .form file => .toUpload file
  | .full => .refused ⟨409, "Full", "The shelf holds as many files as it may."⟩
  | .tooManyPending =>
    .refused ⟨429, "Too many pending uploads", "Finish or delete a pending upload before beginning another."⟩

/-- What saying a file arrived answers: the shelf, or `409` when the store does not hold the file
or the member began no such upload. -/
def seen : Seen → Said
  | .listed => .toShelf
  | .notSeen =>
    .refused ⟨409, "Not uploaded", "The store does not hold this file, or you began no such upload."⟩

/-- What deleting a file answers: the shelf, or `403` for an upload that is not the member's. -/
def deleted : Deleted → Said
  | .deleted => .toShelf
  | .refused => .refused ⟨403, "Not yours", "Only its uploader can delete a file."⟩

/-- A domain abort: an id drawn twice is `503`, since the next try draws another and succeeds. -/
def error : ShelfError → Refusal
  | .idTaken => ⟨503, "Not now", "No file was begun; try again."⟩
  | .jobTooLarge => ⟨503, "Not now", "Could not queue file deletion; try again."⟩

/-- A command's answer, said by `say`, or its domain abort. A store fault never reaches it: the
endpoint answers `503` or `504` with `faultPage`. -/
def outcome {α : Type} (say : α → Said) : Except ShelfError α → Said
  | .ok a => say a
  | .error e => .refused (error e)

/-- The HTTP response of what is said to `request`. -/
def response (request : Http.Request) : Said → Http.Response
  | .toUpload file => Http.Response.redirectFor request Routes.upload file
  | .toShelf => Http.Response.redirectFor request Routes.home ()
  | .refused why => why.page

end Said

/-- A store fault as a page, on both sub-routers; any other error of the router (`400`, `413`) is
`Http.formatError`'s, which answers what the client accepts. -/
def faultPage (req : Http.Request) (status : Nat) (msg : String) : Http.Response :=
  match status with
  | 503 => page (Message "Not now" msg) status
  | 504 => page (Message "Not known" msg) status
  | _ => Http.formatError req status msg

/-- These pages can query and call the store, but cannot issue a write command. -/
abbrev ReadHandler := Http.ReadHandlerM.Of ShelfDb ShelfError ShelfCall ShelfReply Mem.None

/-- The shelf's page for `me` at `at_s`: signed in, every file the store holds and the member's
own pending (`listed`), kept by no cache, since its forms carry the session's token and its links
are signed; signed out, the sign-in's links. -/
def home (config : Config) (s : Settings) (names : Http.CsrfNames)
    (me : Option (AuthenticatedAs SessionUser)) (at_s : Nat) :
    ReadHandler Http.Response :=
  match me with
  | some who =>
    return (page (ShelfPage config s names who (← Http.HandlerM.total (listed who.user.member)) at_s)).noStore
  | none => return page (SignedOut s)

/-- The page of `me`'s pending upload `file` at `at_s`, kept by no cache: its form, signed for
when the upload was begun. Once that form has expired (`Config.upload_s`) it is `410`, saying to
begin again; any other id, a stored upload's or another member's included, is `404`. -/
def uploadPage (config : Config) (s : Settings) (names : Http.CsrfNames)
    (me : AuthenticatedAs SessionUser) (file : FileId) (at_s : Nat) :
    ReadHandler Http.Response := do
  match ← Http.HandlerM.total (ShelfDb.uploadsRef.get (me.user.member, file)) with
  | some { state := .pending, begun_ms, .. } =>
    let begun_s := begun_ms.toNatClampNeg / 1000
    if begun_s + config.upload_s.val ≤ at_s then
      return page (Message "Expired" "This upload's form has expired: begin the upload again.") 410
    else return page (UploadPage config s names me file begun_s)
  | _ => return page (Message "No such upload" "You have no upload under this id waiting for its file.") 404

/-- The page that tells an identity that is not a member it is not one, with no session. -/
def notMember : Http.Response :=
  page (Message "Not a member" "This shelf is its team's: ask whoever runs it to add your email address.") 403

/-- What signing in as `who` at `arrived_s` answers: for a member (`admits`), opens a revocable
session row in `ShelfDb.sessions` (`ShelfCmd.openSession`), seals its id and member in the
session's cookie for `Config.session_s`, and sends them to the shelf; for anyone else, `notMember`
with no database write and no cookie. -/
def signedIn (config : Config) (s : Settings) (who : OAuth.Identity) (arrived_s : Nat) :
    Http.HandlerM ShelfDb ShelfError ShelfCmd Http.Response := do
  if admits config.members who then
    let member := memberOf who
    match ← Http.HandlerM.cmd (.openSession member (Int64.ofNat arrived_s)) with
    | .error e => return (Said.error e).page
    | .ok sid =>
      match s.session.make s.keys arrived_s config.session_s.val { session := sid, member } with
      | some cookie => return (Http.Response.redirect (Routes.home.link ())).setCookie cookie
      | none => return page (Message "Not signed in" "This identity is too long for a session.") 422
  else return notMember

/-- Sign out: delete the caller's session row in `ShelfDb.sessions` so any copied cookie is
immediately rejected, then clear the browser cookie and redirect home. -/
def signOut (s : Settings) (req : Http.Request) (me : AuthenticatedAs SessionUser) :
    Http.HandlerM.Of ShelfDb ShelfError ShelfCmd ShelfCall ShelfReply Mem.None
      Http.Response := do
  let _ ← Http.HandlerM.cmd (.closeSession me.user.session)
  return (Http.Response.redirectFor req Routes.home ()).setCookie s.session.clear

/-- The shelf's own routes: its page, its uploads, signing out and its assets. -/
def shelfSub (config : Config) (s : Settings) :
    Http.SubRouter ShelfDb ShelfError ShelfCmd SessionUser
      (C := ShelfCall) (A := ShelfReply) (Cred := SessionCred) := {
    name := "shelf"
    auth := shelfAuth config s
    formatError := faultPage
    endpoints := [
      .read "home" Routes.home .optional fun r => home config s r.csrf r.me r.arrived_s,
      .read "upload" Routes.upload .required (policy := some { cache := some .noStore })
        fun r => uploadPage config s r.csrf r.me r.captures r.arrived_s,
      .write "begin" Routes.begin .required fun r => do
        return (Said.outcome .begun (← Http.HandlerM.cmd (.begin r.me.user.member))).response r.request,
      .write "uploaded" Routes.uploaded .required fun r => do
        -- No `HEAD` for an id the member has no pending upload under: `seen` would refuse it anyway.
        let some { state := .pending, .. } ← Http.HandlerM.total (ShelfDb.uploadsRef.get (r.me.user.member, r.captures))
          | return (Said.seen .notSeen).response r.request
        -- The store's answer decides; with none, whether it holds the file is not known (`504`).
        let .answer (.head head) ← Http.HandlerM.call (.head r.captures) config.head_ms.val
          | Http.HandlerM.fail .unknown
        return (Said.outcome .seen (← Http.HandlerM.cmd (.seen r.me.user.member r.captures head))).response
          r.request,
      .write "delete" Routes.delete .required fun r => do
        return (Said.outcome .deleted (← Http.HandlerM.cmd (.delete r.me.user.member r.captures))).response
          r.request,
      .write "signOut" Routes.signOut .required fun r => signOut s r.request r.me,
      .static "assets" [stylesheet, uploadScript]
    ]
  }

/-- The sign-in, mounted at `Routes.signInAt`: it answers `signedIn`, and its refusals and aborts
as pages. -/
def signInSub (config : Config) (s : Settings) (signIn : OAuth.SignIn.Config) :
    Http.SubRouter ShelfDb ShelfError ShelfCmd (C := ShelfCall) (A := ShelfReply) :=
  (OAuth.subRouter signIn Routes.signInAt
    (claimState := ShelfCmd.claimOAuthState)
    (formatError := faultPage)
    (onAbort := fun e => (Said.error e).page)
    (onRefused := fun _ why _ =>
      page (Message "Not signed in" s!"The sign-in was refused: {why.describe}.") 403)
    (onSignedIn := fun _ who ctx => signedIn config s who ctx.arrived_s)).mapCall
    (A' := ShelfReply) ShelfCall.oauth
    fun
      | .answer (.oauth r) => .answer r
      | .answer (.head _) | .unknown => .unknown

/-- The shelf's router: its own routes and the sign-in's. -/
def router (config : Config) (s : Settings) (signIn : OAuth.SignIn.Config) :
    Http.Router ShelfDb ShelfError ShelfCmd ShelfCall ShelfReply :=
  Http.Router.of [(shelfSub config s).mount, (signInSub config s signIn).mount]

end Shelf.Web
