import Lanes
import Lanes.Services.S3
import Shelf.Domain

/-!
The edge of the shelf: idiomatic `AuthScheme` + `Access.required` / `Access.optional` with
router-enforced CSRF and security headers, `OAuth.subRouter` for OIDC sign-in, direct-to-S3
presigned POST uploads + presigned GET downloads, and in-route `HandlerM.call` for S3 `HEAD`.
-/

namespace Shelf

open Lanes Lanes.Db Lanes.Db.DbM Lanes.Http
open scoped Lanes.Html

structure Settings where
  /-- The key session cookies and form tokens are signed with. -/
  keys : Auth.Keys
  /-- How long a session's cookie lets its member in, in seconds. -/
  session_s : Nat := 7 * 24 * 3600
  /-- The site's public origin: cookies are `Secure` when it is `https:`. -/
  origin : String
  bucket : S3.Bucket
  creds : SigV4.Credentials
  /-- The names of the sign-in's providers, for its links. -/
  providers : List Http.Slug
  /-- The sizes of a file the store takes, in bytes. -/
  length : S3.Post.Length := ⟨1, 10 * 1024 * 1024, by decide, by decide⟩
  /-- How long an upload's form is good for. -/
  upload_s : SigV4.Expiry := ⟨900, by decide⟩
  /-- How long a link to a file is good for. -/
  link_s : SigV4.Expiry := ⟨3600, by decide⟩

def Settings.secure (s : Settings) : Bool := Http.Origin.isSecure s.origin

def Settings.objectKey (_ : Settings) (file : Int64) : String := s!"files/{file.toInt}"

namespace Routes

def home : Route Unit := .get .root
def begin : Route Unit := .post (.seg "files")
def uploaded : Route Int64 := .post ("files" /> .int64 </ "uploaded")
def delete : Route Int64 := .post ("files" /> .int64 </ "delete")
/-- Where the sign-in is mounted: its sub-router, its links and its callbacks take this prefix. -/
def signInAt : List String := OAuth.defaultPrefix
/-- A provider's sign-in, served by `OAuth.subRouter` at `signInAt`. -/
def signIn : Route Slug := OAuth.beginRoute signInAt

end Routes

/-! ## Sessions & `AuthScheme` -/

/-- A member is the identity's issuer and subject, which do not change, in characters a cookie
and a header may hold. -/
def memberOf (who : OAuth.Identity) : Member := OAuth.b64 (who.issuer ++ " " ++ who.subject).toUTF8

def Settings.cookieName (s : Settings) : String := hostCookie "shelf-session" s.secure

def cookie (s : Settings) (value : String) : Cookie :=
  { name := s.cookieName, value, secure := s.secure, sameSite := .lax }

def homeResp : Http.Response := .redirect (Routes.home.link ())

/-- Router-enforced cookie authentication, CSRF binding, and origin checking. -/
def shelfAuth (s : Settings) : AuthScheme ShelfDb Member ShelfError where
  verify now_s req :=
    ((req.cookie? s.cookieName).bind (Auth.verify s.keys { name := "session" } now_s)).map fun who =>
      { cred := who, source := .cookie who }
  keys := some s.keys
  origin := some s.origin
  onUnauthenticated _ := homeResp
  onForbidden _ := .text "forbidden\n" 403

/-! ## The store -/

/-- The form a browser posts the file with: its key exact, its size in `length`, for `upload_s`
from `at_s`. -/
def uploadForm (s : Settings) (file : Int64) (at_s : Nat) : Option S3.Post.Form :=
  (S3.Key.of? (s.objectKey file)).map fun key =>
    S3.Post.form s.bucket s.creds (Civil.DateTime.ofUnix at_s)
      { key := .exact key, length := s.length, expiry := s.upload_s }

def link (s : Settings) (file : Int64) (at_s : Nat) : String :=
  match S3.Key.of? (s.objectKey file) with
  | some key => S3.presign s.bucket s.creds (Civil.DateTime.ofUnix at_s) .get key s.link_s
  | none => Html.blockedUrl

/-! ## Pages -/

def stylesheet : Http.Static.Asset :=
  Http.Static.Asset.ofText ["style.css"] (include_str "../assets/style.css")

/-- Posts the upload form to the store, then the form that asks the site to list the file. -/
def uploadScript : Http.Static.Asset :=
  Http.Static.Asset.ofText ["upload.js"] (include_str "../assets/upload.js")

/-- The token of `who`'s session, which every form of a member's page carries, under the names the
sub-router serving the page reads it by (`Http.Ctx.csrf`). -/
def csrf (s : Settings) (names : Http.CsrfNames) (who : Member) : Form.Csrf :=
  .token (Auth.formToken s.keys who) names

def Layout (children : List Html) : Html :=
  <html lang="en">
    <head>
      <meta charset="utf-8"/>
      <meta name="viewport" content="width=device-width, initial-scale=1"/>
      <title>"Shelf"</title>
      <link rel="stylesheet" href={stylesheet.url}/>
      <script src={uploadScript.url}></script>
    </head>
    <body>
      <h1>"Shelf"</h1>
      {children}
    </body>
  </html>

def SignedOut (s : Settings) : Html :=
  Layout [
    <h2>"Files your team can reach"</h2>,
    <p>"Sign in to upload a file and to see what is on the shelf."</p>,
    <div class="providers">
      {s.providers.map fun p => <a class="button" href={Routes.signIn.link p}>{s!"Sign in with {p}"}</a>}
    </div>]

def ShelfPage (s : Settings) (names : Http.CsrfNames) (who : Member) (files : List Upload) (at_s : Nat) : Html :=
  Layout [
    <ul class="files">
      {files.map fun u =>
        <li>
          <a href={link s u.id at_s}>{s!"File {u.id.toInt}"}</a>
          <span class="size">{s!"{(u.size.getD 0).toInt} bytes"}</span>
          {if u.owner == who then
            <Form route={Routes.delete} path={u.id} csrf={csrf s names who}>
              <button type="submit">"Delete"</button>
            </Form>
          else Html.empty}
        </li>}
    </ul>,
    <Form route={Routes.begin} csrf={csrf s names who}>
      <button type="submit">"Upload a file"</button>
    </Form>]

/-- The form that sends the file to the object store, the line that says how it went, and the
form that says it arrived: `upload.js` finds them by these ids. -/
def uploadId : Html.Id := .lit "upload"
def statusId : Html.Id := .lit "status"
def uploadedId : Html.Id := .lit "uploaded"

def UploadPage (s : Settings) (names : Http.CsrfNames) (who : Member) (file : Int64) (at_s : Nat) : Html :=
  Layout [
    match uploadForm s file at_s with
    | some form =>
      <form id={uploadId} method="post" action={form.url} enctype="multipart/form-data">
        {form.fields.map fun (name, value) => <input type="hidden" name={name} value={value}/>}
        <input type="file" name="file" required/>
        <button type="submit">"Upload"</button>
        <span id={statusId} role="status"></span>
      </form>
    | none => <p>"This file cannot be uploaded."</p>,
    <Form route={Routes.uploaded} path={file} csrf={csrf s names who} id={uploadedId}/>]

def Message (title text : String) : Html := Layout [<h2>{title}</h2>, <p>{text}</p>]

/-! ## `Router` & modelled external calls -/

inductive ShelfCall where
  | headObject (file : Int64)
  | oauth (call : OAuth.Call)

inductive ShelfReply where
  | headObject (size : Option Nat)
  | oauth (reply : OAuth.CallReply)

def page (html : Html) (status : Nat := 200) : Http.Response :=
  (Http.Response.html html.document status).noStore.noFraming

/-- A command's abort as a page: the command changed nothing. A store fault is `faultPage`'s. -/
def refused : ShelfError → Http.Response
  -- Another id is drawn on the next try.
  | .idTaken => page (Message "Not now" "No file was begun; try again.") 503

/-- A store fault as a page, on both sub-routers; any other error of the router (`400`, `413`) is
`Http.formatError`'s, which answers what the client accepts. -/
def faultPage (req : Http.Request) (status : Nat) (msg : String) : Http.Response :=
  match status with
  | 503 => page (Message "Not now" msg) status
  | 504 => page (Message "Not known" msg) status
  | _ => Http.formatError req status msg

/-- The shelf's own routes: its pages, its uploads and its assets. -/
def shelfSub (s : Settings) (config : Config) :
    Http.SubRouter ShelfDb ShelfError ShelfCmd Member Unit ShelfCall ShelfReply := {
    name := "shelf"
    auth := shelfAuth s
    formatError := faultPage
    endpoints := [
      .read "home" Routes.home .optional fun r => do
        match r.me with
        | some who => return page (ShelfPage s r.csrf who.user (← Http.HandlerM.total (listed config)) r.arrived_s)
        | none => return page (SignedOut s),
      .write "begin" Routes.begin .required fun r => do
        return match ← Http.HandlerM.cmd (.begin r.me.user) with
          | .ok (.form file) => page (UploadPage s r.csrf r.me.user file r.arrived_s)
          | .ok .full => page (Message "Full" "The shelf holds as many files as it may.") 503
          | .error e => refused e,
      .write "uploaded" Routes.uploaded .required fun r => do
        let size ← match ← Http.HandlerM.call (.headObject r.captures) 5000 with
          | .answer (.headObject sz) => pure sz
          | .answer (.oauth _) | .unknown => pure none
        return match ← Http.HandlerM.cmd (.seen r.me.user r.captures size) with
          | .ok .listed => homeResp
          | .ok .notSeen => page (Message "Not uploaded" "The store does not hold this file yet.") 409
          | .error e => refused e,
      .write "delete" Routes.delete .required fun r => do
        return match ← Http.HandlerM.cmd (.delete r.me.user r.captures) with
          | .ok .deleted => homeResp
          | .ok .refused => page (Message "Not yours" "Only its uploader can delete a file.") 403
          | .error e => refused e,
      .static "assets" [stylesheet, uploadScript]
    ]
  }

/-- The sign-in, mounted at `Routes.signInAt`: its session cookie names the member it verified. -/
def signInSub (s : Settings) (signIn : OAuth.SignIn.Config) :
    Http.SubRouter ShelfDb ShelfError ShelfCmd Unit Unit ShelfCall ShelfReply :=
  (OAuth.subRouter signIn Routes.signInAt
    (claimState := ShelfCmd.claimOAuthState)
    (formatError := faultPage)
    (onSignedIn := fun _ who ctx => do
      let tok := Auth.sign s.keys { name := "session" } (ctx.arrived_s + s.session_s) (memberOf who)
      return homeResp.setCookie (cookie s tok))).mapCall (A' := ShelfReply)
    ShelfCall.oauth
    fun
      | .answer (.oauth r) => .answer r
      | .answer (.headObject _) | .unknown => .unknown

def router (s : Settings) (signIn : OAuth.SignIn.Config) (config : Config := {}) :
    Http.Router ShelfDb ShelfError ShelfCmd ShelfCall ShelfReply :=
  Http.Router.of [(shelfSub s config).mount, (signInSub s signIn).mount]

end Shelf
