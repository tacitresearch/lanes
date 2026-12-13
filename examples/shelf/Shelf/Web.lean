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
  providers : List String
  /-- The sizes of a file the store takes, in bytes. -/
  length : S3.Post.Length := ⟨1, 10 * 1024 * 1024, by decide, by decide⟩
  /-- How long an upload's form is good for. -/
  upload_s : SigV4.Expiry := ⟨900, by decide⟩
  /-- How long a link to a file is good for. -/
  link_s : SigV4.Expiry := ⟨3600, by decide⟩

def Settings.secure (s : Settings) : Bool := s.origin.startsWith "https:"

def Settings.objectKey (_ : Settings) (file : Int64) : String := s!"files/{file.toInt}"

namespace Routes

def home : Route Unit Unit := .get .root
def script : Route Unit Unit := .get (.seg "upload.js")
def begin : Route Unit Unit := .post (.seg "files")
def uploaded : Route (Nat × Unit) Unit := .post ("files" /> .append .nat (.seg "uploaded"))
def delete : Route (Nat × Unit) Unit := .post ("files" /> .append .nat (.seg "delete"))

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
def shelfAuth (s : Settings) : AuthScheme ShelfDb Member String where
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

/-- Posts the upload form to the store, then the form that asks the site to list the file. -/
def script : String :=
  "document.addEventListener('DOMContentLoaded',function(){" ++
  "var f=document.getElementById('upload');if(!f)return;" ++
  "f.addEventListener('submit',function(e){e.preventDefault();" ++
  "fetch(f.action,{method:'POST',body:new FormData(f)}).then(function(r){" ++
  "if(!r.ok)throw new Error('the store answered '+r.status);" ++
  "document.getElementById('uploaded').submit();})" ++
  ".catch(function(err){document.getElementById('status').textContent=err.message;});});});"

/-! ## Pages -/

def stylesheet : Http.Static.Asset :=
  Http.Static.Asset.ofText ["style.css"] (include_str "../assets/style.css")

/-- The token of `who`'s session, which every form of a member's page carries. -/
def csrf (s : Settings) (who : Member) : Form.Csrf :=
  .token (Auth.formToken s.keys who)

def Layout (children : List Html) : Html :=
  <html lang="en">
    <head>
      <meta charset="utf-8"/>
      <meta name="viewport" content="width=device-width, initial-scale=1"/>
      <title>"Shelf"</title>
      <link rel="stylesheet" href={stylesheet.url}/>
      <script src={Routes.script.link ()}></script>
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
      {s.providers.map fun p => <a class="button" href={s!"/sign-in/{p}"}>{s!"Sign in with {p}"}</a>}
    </div>]

def ShelfPage (s : Settings) (who : Member) (files : List Upload) (at_s : Nat) : Html :=
  Layout [
    <ul class="files">
      {files.map fun u =>
        <li>
          <a href={link s u.id at_s}>{s!"File {u.id.toInt}"}</a>
          <span class="size">{s!"{(u.size.getD 0).toInt} bytes"}</span>
          {if u.owner == who then
            <Form route={Routes.delete} path={(u.id.toInt.toNat, ())} csrf={csrf s who}>
              <button type="submit">"Delete"</button>
            </Form>
          else Html.empty}
        </li>}
    </ul>,
    <Form route={Routes.begin} csrf={csrf s who}>
      <button type="submit">"Upload a file"</button>
    </Form>]

def UploadPage (s : Settings) (who : Member) (file : Int64) (at_s : Nat) : Html :=
  Layout [
    match uploadForm s file at_s with
    | some form =>
      <form id="upload" method="post" action={form.url} enctype="multipart/form-data">
        {form.fields.map fun (name, value) => <input type="hidden" name={name} value={value}/>}
        <input type="file" name="file" required/>
        <button type="submit">"Upload"</button>
        <span id="status" role="status"></span>
      </form>
    | none => <p>"This file cannot be uploaded."</p>,
    <Form route={Routes.uploaded} path={(file.toInt.toNat, ())} csrf={csrf s who} id="uploaded"/>]

def Message (title text : String) : Html := Layout [<h2>{title}</h2>, <p>{text}</p>]

/-! ## `Router` & modelled external calls -/

inductive ShelfCall where
  | headObject (file : Nat)
  | oauth (call : OAuth.Call)

inductive ShelfReply where
  | headObject (size : Option Nat)
  | oauth (reply : OAuth.CallReply)

def page (html : Html) (status : Nat := 200) : Http.Response :=
  (Http.Response.html html.document status).noStore.noFraming

def encode (s : Settings) : Answer → Http.Response
  | .shelf who files at_s => page (ShelfPage s who files at_s)
  | .form who file at_s => page (UploadPage s who file at_s)
  | .listed _ | .deleted _ => homeResp
  | .notSeen _ => page (Message "Not uploaded" "The store does not hold this file yet.") 409
  | .refused _ => page (Message "Not yours" "Only its uploader can delete a file.") 403
  | .full => page (Message "Full" "The shelf holds as many files as it may.") 503

def onOutcome (s : Settings) : Except String Answer → Http.Response
  | .ok a => encode s a
  -- An abort is the shelf's answer, the same on every retry; a store fault is `faultPage`'s.
  | .error _ => page (Message "Not done" "The shelf refused this, and changed nothing.") 500

/-- A store fault as a page, on both sub-routers; any other error of the router (`400`, `413`) is
`Http.formatError`'s, which answers what the client accepts. -/
def faultPage (req : Http.Request) (status : Nat) (msg : String) : Http.Response :=
  match status with
  | 503 => page (Message "Not now" msg) status
  | 504 => page (Message "Not known" msg) status
  | _ => Http.formatError req status msg

def router (s : Settings) (signIn : OAuth.SignIn.Config) (config : Config := {}) :
    Http.Router ShelfDb String ShelfCmd ShelfCall ShelfReply :=
  let sub : Http.SubRouter ShelfDb String ShelfCmd Member Unit ShelfCall ShelfReply := {
    name := "shelf"
    auth := shelfAuth s
    formatError := faultPage
    endpoints := [
      .read "home" Routes.home .optional fun r => do
        match r.me with
        | some who => return onOutcome s (← Http.HandlerM.query (list config who.user r.arrived_s))
        | none => return page (SignedOut s),
      .read "script" Routes.script .anon fun _ =>
        pure (Http.Response.ofText "text/javascript" script),
      .write "begin" Routes.begin .required fun r => do
        return onOutcome s (← Http.HandlerM.cmd (.act (.begin r.me.user r.arrived_s))),
      .write "uploaded" Routes.uploaded .required fun r => do
        let file := r.captures.1
        let size ← match ← Http.HandlerM.call (.headObject file) 5000 with
          | .answer (.headObject sz) => pure sz
          | .answer (.oauth _) | .unknown => pure none
        return onOutcome s (← Http.HandlerM.cmd (.act (.seen r.me.user (Int64.ofNat file) size))),
      .write "delete" Routes.delete .required fun r => do
        return onOutcome s (← Http.HandlerM.cmd (.act (.delete r.me.user (Int64.ofNat r.captures.1)))),
      .static "assets" [stylesheet]
    ]
  }
  let authSub := (OAuth.subRouter signIn
    (claimState := ShelfCmd.claimOAuthState)
    (formatError := faultPage)
    (onSignedIn := fun _ who ctx => do
      let tok := Auth.sign s.keys { name := "session" } (ctx.arrived_s + s.session_s) (memberOf who)
      return homeResp.setCookie (cookie s tok))).mapCall (A' := ShelfReply)
    ShelfCall.oauth
    fun
      | .answer (.oauth r) => .answer r
      | .answer (.headObject _) | .unknown => .unknown
  Http.Router.of [sub.mount, authSub.mount]

end Shelf
