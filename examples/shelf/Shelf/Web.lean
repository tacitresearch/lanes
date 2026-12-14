import Lanes
import Lanes.Services.S3
import Shelf.Domain

/-!
The HTTP edge of the shelf. Its routes:

- `GET /`: the sign-in links, or every member's files the store holds, each with a link to its
  bytes, a Delete button on the member's own, and a button that begins an upload.
- `POST /files`: begins an upload and answers the form that posts its file to the store.
- `POST /files/<id>/uploaded`: asks the store whether it holds the file, and lists it if so.
- `POST /files/<id>/delete`: takes the member's own file off the shelf.
- `POST /sign-out`: ends the member's session.
- `GET /sign-in/<provider>` and its callback: the sign-in (`OAuth.subRouter`), which sets the
  session's cookie.
- `GET /style.css` and `GET /upload.js`: the stylesheet and the script that posts the upload form.

A session's cookie seals the member (`sessionBox`); the router checks it, and the CSRF token of
every form, on every route of the shelf's own (`shelfAuth`). Last, the routes' settings and the
sign-in at a public origin, from the `Setup` (`Setup.settings`, `Setup.signIn`).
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
def Settings.secure (s : Settings) : Bool := s.origin.startsWith "https:"

namespace Routes

/-- An upload's id in a path: its number. -/
def file : Path FileId := Path.int64.map FileId.mk FileId.val

def home : Route Unit := .get .root
def begin : Route Unit := .post (.seg "files")
def uploaded : Route FileId := .post ("files" /> file </ "uploaded")
def delete : Route FileId := .post ("files" /> file </ "delete")
def signOut : Route Unit := .post (.seg "sign-out")
/-- Where the sign-in is mounted: its sub-router, its links and its callbacks take this prefix. -/
def signInAt : List String := OAuth.defaultPrefix
/-- A provider's sign-in, served by `OAuth.subRouter` at `signInAt`. -/
def signIn : Route Slug := OAuth.beginRoute signInAt
/-- A provider's callback, whose URL at the public origin is the redirect URI to register. -/
def callback : Route Slug := OAuth.callbackRoute signInAt

end Routes

/-! ## Sessions -/

/-- The member an identity the sign-in verified is. -/
def memberOf (who : OAuth.Identity) : Member := Member.of who.issuer who.subject

/-- A session's cookie: the member, sealed (encrypted and authenticated) under `Settings.keys`,
so a cookie neither shows nor names a member it was not made for. -/
def sessionBox : Auth.Box Member := ⟨{ name := "shelf-session" }⟩

/-- The session cookie's name: `__Host-` before it over HTTPS, so no subdomain sets it. -/
def Settings.cookieName (s : Settings) : String := hostCookie "shelf-session" s.secure

/-- The session's cookie carrying `value`, sent on the shelf's own navigations (`SameSite=Lax`). -/
def cookie (s : Settings) (value : String) : Cookie :=
  { name := s.cookieName, value, secure := s.secure, sameSite := .lax }

/-- The member a request's session cookie seals, if it is good at `now_s`. -/
def Settings.session? (s : Settings) (now_s : Nat) (req : Http.Request) : Option Member :=
  (req.cookie? s.cookieName).bind (sessionBox.unbox? s.keys now_s)

/-- The member of a request's session (`Settings.session?`). A request without one is signed out:
a write is sent home (`onUnauthenticated`). The router checks each write's CSRF token against the
member's session (`keys`) and its origin against the shelf's (`origin`). -/
def shelfAuth (s : Settings) : AuthScheme ShelfDb Member ShelfError where
  verify now_s req := (s.session? now_s req).map fun who => { cred := who, source := .cookie who.key }
  keys := some s.keys
  origin := some s.origin
  onUnauthenticated _ := .redirect (Routes.home.link ())
  onForbidden _ := .text "forbidden\n" 403

/-! ## The store -/

/-- A string's bytes are at most four for each of its characters. The library's lemma is in a
proof module, which the binary does not import. -/
private theorem utf8ByteSize_le (l : List Char) : (String.ofList l).utf8ByteSize ≤ 4 * l.length := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    rw [show c :: cs = [c] ++ cs from rfl, String.ofList_append, String.utf8ByteSize_append,
      ← String.singleton_eq_ofList, String.utf8ByteSize_singleton]
    have := Char.utf8Size_le_four c
    simp only [List.length_cons, List.nil_append, List.cons_append] at ih ⊢
    omega

/-- The key an upload's file has in the store: `files/` and the id's number, as `Int64` bits,
never more than 26 bytes. -/
def objectKey (file : FileId) : S3.Key :=
  ⟨"files/" ++ file.val.toUInt64.toNat.repr, by
    have hlen : file.val.toUInt64.toNat.repr.length ≤ 20 :=
      (Nat.length_repr_le_iff (by decide)).mpr (Nat.lt_trans (UInt64.toNat_lt _) (by decide))
    have hsize := utf8ByteSize_le file.val.toUInt64.toNat.repr.toList
    rw [String.ofList_toList, String.length_toList] at hsize
    simp only [String.utf8ByteSize_append]
    constructor <;> simp only [show "files/".utf8ByteSize = 6 by decide] <;> omega⟩

/-- The form a browser posts the file with: its key exact, its size in `length`, for `upload_s`
from `at_s`. -/
def uploadForm (config : Config) (s : Settings) (file : FileId) (at_s : Nat) : S3.Post.Form :=
  S3.Post.form s.bucket s.creds (Civil.DateTime.ofUnix at_s)
    { key := .exact (objectKey file), length := config.length, expiry := config.upload_s }

/-- A link that gets the file's bytes from the store, for `link_s` from `at_s`. -/
def link (config : Config) (s : Settings) (file : FileId) (at_s : Nat) : String :=
  S3.presign s.bucket s.creds (Civil.DateTime.ofUnix at_s) .get (objectKey file) config.link_s

/-! ## Pages -/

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
member's own; a button that begins an upload; and one
that signs out. Each form carries the session's CSRF token. -/
def ShelfPage (config : Config) (s : Settings) (me : AuthenticatedAs Member) (files : List Upload)
    (at_s : Nat) : Html :=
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
          {if u.owner == me.user then
            <Form route={Routes.delete} path={u.id} csrf={.token me.csrfToken}>
              <button type="submit">"Delete"</button>
            </Form>
          else Html.empty}
        </li>}
    </ul>,
    <Form route={Routes.begin} csrf={.token me.csrfToken}>
      <button type="submit">"Upload a file"</button>
    </Form>,
    <Form route={Routes.signOut} csrf={.token me.csrfToken}>
      <button type="submit">"Sign out"</button>
    </Form>]

/-- The `id` of the form that posts an upload's file to the store. -/
def uploadFormId : String := "upload"

/-- The `id` of the form that asks the shelf to list an upload, which the upload form's
`data-then` names for `upload.js` to submit. -/
def uploadedFormId : String := "uploaded"

/-- The `id` of the element `upload.js` writes a failed upload's reason into. -/
def statusId : String := "status"

/-- The page that uploads `file`: the form that posts it straight to the store, and the form
that then asks the shelf to list it. -/
def UploadPage (config : Config) (s : Settings) (me : AuthenticatedAs Member) (file : FileId)
    (at_s : Nat) : Html :=
  let form := uploadForm config s file at_s
  Layout [
    <form id={uploadFormId} method="post" action={form.url} enctype="multipart/form-data"
        data-then={uploadedFormId} data-status={statusId}>
      {form.fields.map fun (name, value) => <input type="hidden" name={name} value={value}/>}
      <input type="file" name="file" required/>
      <button type="submit">"Upload"</button>
      <span id={statusId} role="status"></span>
    </form>,
    <Form route={Routes.uploaded} path={file} csrf={.token me.csrfToken} id={uploadedFormId}/>]

/-- A page that says what happened, under `title`. -/
def Message (title text : String) : Html := Layout [<h2>{title}</h2>, <p>{text}</p>]

/-! ## What the routes answer -/

/-- A call a route makes to the outside: whether the store holds a file, and the sign-in's token
exchange. -/
inductive ShelfCall where
  | head (file : FileId)
  | oauth (call : OAuth.Call)

/-- The outside's answer to a `ShelfCall`. -/
inductive ShelfReply where
  | head (head : Head)
  | oauth (reply : OAuth.CallReply)

/-- A page of the member's: no cache keeps it. The router adds the security headers. -/
def page (html : Html) (status : Nat := 200) : Http.Response :=
  (Http.Response.html html.document status).noStore

/-- What a write of the shelf's own said, which `Said.response` answers. -/
inductive Said where
  | begun (b : Begun)
  | seen (s : Seen)
  | deleted (d : Deleted)
  | refused (e : ShelfError)

/-- A command's outcome as what it said. -/
def Said.of {α : Type} (say : α → Said) : Except ShelfError α → Said
  | .ok a => say a
  | .error e => .refused e

/-- Each outcome of a write, answered: a form to post the file to, a full shelf (`409`, which
stays so until a file is deleted), a file the store does not hold (`409`), one that is not the
member's (`403`), an id drawn twice (`503`: the next try draws another), and otherwise the shelf
again (`303`). A store fault is `faultPage`'s. -/
def Said.response (config : Config) (s : Settings) (me : AuthenticatedAs Member)
    (request : Http.Request) (at_s : Nat) : Said → Http.Response
  | .begun (.form file) => page (UploadPage config s me file at_s)
  | .begun .full => page (Message "Full" "The shelf holds as many files as it may.") 409
  | .seen .listed | .deleted .deleted => Http.Response.redirectFor request Routes.home ()
  | .seen .notSeen =>
    page (Message "Not uploaded" "The store does not hold this file, or you began no such upload.") 409
  | .deleted .refused => page (Message "Not yours" "Only its uploader can delete a file.") 403
  | .refused e => page (Message "Not now" e.message) 503

/-- A store fault as a page, on both sub-routers; any other error of the router (`400`, `413`) is
`Http.formatError`'s, which answers what the client accepts. -/
def faultPage (req : Http.Request) (status : Nat) (msg : String) : Http.Response :=
  match status with
  | 503 => page (Message "Not now" msg) status
  | 504 => page (Message "Not known" msg) status
  | _ => Http.formatError req status msg

/-- The shelf's page for `me` at `at_s`: signed in, every file the store holds and the member's
own pending (`listed`); signed out, the sign-in's links. -/
def home (config : Config) (s : Settings) (me : Option (AuthenticatedAs Member)) (at_s : Nat) :
    Http.ReadHandlerM.Of ShelfDb ShelfError ShelfCall ShelfReply Http.Response :=
  match me with
  | some who =>
    return page (ShelfPage config s who (← Http.HandlerM.total (listed who.user)) at_s)
  | none => return page (SignedOut s)

/-- The shelf's own routes: its page, its uploads, signing out and its assets. -/
def shelfSub (config : Config) (s : Settings) :
    Http.SubRouter ShelfDb ShelfError ShelfCmd Member Unit ShelfCall ShelfReply := {
    name := "shelf"
    auth := shelfAuth s
    formatError := faultPage
    endpoints := [
      .read "home" Routes.home .optional fun r => home config s r.me r.arrived_s,
      .write "begin" Routes.begin .required fun r => do
        let said := Said.of .begun (← Http.HandlerM.cmd (.begin r.me.user))
        return said.response config s r.me r.request r.arrived_s,
      -- The store's answer decides; with none, whether it holds the file is not known (`504`).
      .write "uploaded" Routes.uploaded .required fun r => do
        let .answer (.head head) ← Http.HandlerM.call (.head r.captures) config.head_ms
          | Http.HandlerM.fail .unknown
        let said := Said.of .seen (← Http.HandlerM.cmd (.seen r.me.user r.captures head))
        return said.response config s r.me r.request r.arrived_s,
      .write "delete" Routes.delete .required fun r => do
        let said := Said.of .deleted (← Http.HandlerM.cmd (.delete r.me.user r.captures))
        return said.response config s r.me r.request r.arrived_s,
      .write "signOut" Routes.signOut .required fun r =>
        return (Http.Response.redirectFor r.request Routes.home ()).clearCookie (cookie s ""),
      .static "assets" [stylesheet, uploadScript]
    ]
  }

/-- The sign-in, mounted at `Routes.signInAt`: its session cookie seals the member it verified,
for `Config.session_s`. -/
def signInSub (config : Config) (s : Settings) (signIn : OAuth.SignIn.Config) :
    Http.SubRouter ShelfDb ShelfError ShelfCmd Unit Unit ShelfCall ShelfReply :=
  (OAuth.subRouter signIn Routes.signInAt
    (claimState := ShelfCmd.claimOAuthState)
    (formatError := faultPage)
    (onSignedIn := fun _ who ctx => do
      match sessionBox.box s.keys (ctx.arrived_s + config.session_s) (memberOf who) with
      | some token => return (Http.Response.redirect (Routes.home.link ())).setCookie (cookie s token)
      | none => return page (Message "Not signed in" "This identity is too long for a session.") 422)).mapCall
    (A' := ShelfReply) ShelfCall.oauth
    fun
      | .answer (.oauth r) => .answer r
      | .answer (.head _) | .unknown => .unknown

/-- The shelf's router: its own routes and the sign-in's. -/
def router (config : Config) (s : Settings) (signIn : OAuth.SignIn.Config) :
    Http.Router ShelfDb ShelfError ShelfCmd ShelfCall ShelfReply :=
  Http.Router.of [(shelfSub config s).mount, (signInSub config s signIn).mount]

end Shelf.Web

namespace Shelf

open Lanes Web

/-- The routes' settings at `origin`. -/
def Setup.settings (s : Setup) (origin : String) : Settings :=
  { keys := .of s.sessionKey, origin, bucket := s.bucket, creds := s.creds
    providers := s.providers.map (·.name) }

/-- The sign-in at `origin`: each provider redirects to its callback there, and the cookie that
binds a sign-in to its browser is `Secure` when the origin is HTTPS. -/
def Setup.signIn (s : Setup) (origin : String) : OAuth.SignIn.Config :=
  { providers := s.providers.map fun p =>
      (p.provider, { id := p.clientId, secret := p.secret
                     redirect := origin ++ Routes.callback.link p.name })
    key := s.oauthKey
    secure := (s.settings origin).secure }

end Shelf
