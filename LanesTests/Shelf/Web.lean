/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import LanesTests.Shelf.Files
import Lanes.Services.S3

/-!
The edge of the shelf: typed `Router` with `ShelfExt` for S3 `HEAD` and OAuth sign-in,
served on per-core event loops via `Http.Site.serve`.
-/

namespace Shelf

open Lanes Lanes.Db Lanes.Db.DbM Lanes.Http Std.Async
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

def home : TypedRoute Unit Unit := .get .root
def script : TypedRoute Unit Unit := .get (.seg "upload.js")
def begin : TypedRoute Unit Unit := .post (.seg "files")
def uploaded : TypedRoute (Nat × Unit) Unit := .post ("files" /> .append .nat (.seg "uploaded"))
def delete : TypedRoute (Nat × Unit) Unit := .post ("files" /> .append .nat (.seg "delete"))

end Routes

/-! ## Sessions -/

/-- A member is the identity's issuer and subject, which do not change, in characters a cookie
and a header may hold. -/
def memberOf (who : OAuth.Identity) : Member := OAuth.b64 (who.issuer ++ " " ++ who.subject).toUTF8

def Settings.cookieName (s : Settings) : String := hostCookie "shelf-session" s.secure

def cookie (s : Settings) (value : String) : Cookie :=
  { name := s.cookieName, value, secure := s.secure, sameSite := .lax }

/-- Legacy header name tested by `EndToEnd.lean` to confirm client-sent headers are ignored. -/
def storedHeader : String := "shelf-stored"

def member? (s : Settings) (r : Http.Request) : Option Member :=
  (r.cookie? s.cookieName).bind (Auth.verify s.keys { name := "session" } (r.arrived_ms / 1000))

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

def csrf (s : Settings) (who : Member) : Html :=
  <input type="hidden" name="csrf" value={Auth.formToken s.keys who}/>

def Layout (children : List Html) : Html :=
  <html lang="en">
    <head>
      <meta charset="utf-8"/>
      <title>"Shelf"</title>
      <script src={Routes.script.link ()}></script>
    </head>
    <body>
      <h1>"Shelf"</h1>
      {children}
    </body>
  </html>

def SignedOut (s : Settings) : Html :=
  Layout [<p>{s.providers.map fun p => <a href={s!"/sign-in/{p}"}>{s!"Sign in with {p}"}</a>}</p>]

def ShelfPage (s : Settings) (who : Member) (files : List Upload) (at_s : Nat) : Html :=
  Layout [
    <ul>
      {files.map fun u =>
        <li>
          <a href={link s u.id at_s}>{s!"File {u.id.toInt}"}</a>
          {s!", {(u.size.getD 0).toInt} bytes "}
          {if u.owner == who then
            <form method="post" action={Routes.delete.link (u.id.toInt.toNat, ())}>
              {csrf s who}
              <button type="submit">"Delete"</button>
            </form>
          else Html.empty}
        </li>}
    </ul>,
    <form method="post" action={Routes.begin.link ()}>
      {csrf s who}
      <button type="submit">"Upload a file"</button>
    </form>]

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
    <form id="uploaded" method="post" action={Routes.uploaded.link (file.toInt.toNat, ())}>
      {csrf s who}
    </form>]

def Message (title text : String) : Html := Layout [<h2>{title}</h2>, <p>{text}</p>]

/-! ## `Router` & external calls -/

inductive ShelfCall where
  | headObject (file : Nat)
  | oauth (call : OAuth.Call)

inductive ShelfReply where
  | headObject (size : Option Nat)
  | oauth (reply : OAuth.CallReply)

def page (html : Html) (status : Nat := 200) : Http.Response :=
  (Http.Response.html html.document status).noStore.noFraming

def homeResp : Http.Response := .redirect (Routes.home.link ())

def encode (s : Settings) : Answer → Http.Response
  | .shelf who files at_s => page (ShelfPage s who files at_s)
  | .form who file at_s => page (UploadPage s who file at_s)
  | .listed _ | .deleted _ => homeResp
  | .notSeen _ => page (Message "Not uploaded" "The store does not hold this file yet.") 409
  | .refused _ => page (Message "Not yours" "Only its uploader can delete a file.") 403
  | .full => page (Message "Full" "The shelf holds as many files as it may.") 503

def onOutcome (s : Settings) : Db.Outcome String Answer → Http.Response
  | .ok a => encode s a
  | .aborted _ | .failed _ => page (Message "Not now" "Nothing was changed. Try again.") 503
  | .unknown _ =>
    page (Message "Not known" "The shelf may or may not have changed. Look at it before trying again.") 504

def checkSigned (s : Settings) (r : Http.Request) : Except Http.Response Member :=
  match member? s r with
  | none => .error homeResp
  | some who =>
    if r.sameOrigin s.origin && (r.field? "csrf").any (Auth.checkForm s.keys who) then .ok who
    else .error (.text "forbidden\n" 403)

def router (s : Settings) (signIn : OAuth.SignIn.Config) (config : Config := {}) :
    Http.Router ShelfDb ShelfCmd String ShelfCall ShelfReply :=
  let openPolicy : Http.RoutePolicy := { csrf := false, securityHeaders := false }
  let sub : Http.SubRouter ShelfDb ShelfCmd Unit String Unit ShelfCall ShelfReply := {
    endpoints := [
      .read "home" Routes.home .anon openPolicy fun () () ctx () => do
        match member? s ctx.request with
        | some who =>
          let res ← Http.RouteProgram.runQuery (list config who ctx.arrived_s)
          return onOutcome s res
        | none => return page (SignedOut s),
      .read "script" Routes.script .anon openPolicy fun () () _ () =>
        pure (Http.Response.ofText "text/javascript" script),
      .write "begin" Routes.begin .anon openPolicy fun () () ctx () => do
        match checkSigned s ctx.request with
        | .error resp => return resp
        | .ok who =>
          return onOutcome s (← Http.RouteProgram.runTxn (.act (.begin who ctx.arrived_s))),
      .write "uploaded" Routes.uploaded .anon openPolicy fun (file, ()) () ctx () => do
        match checkSigned s ctx.request with
        | .error resp => return resp
        | .ok who =>
          let size ← match ← Http.RouteProgram.runCall (.headObject file) 5000 with
            | .answer (.headObject sz) => pure sz
            | .answer (.oauth _) | .unknown => pure none
          return onOutcome s (← Http.RouteProgram.runTxn (.act (.seen who (Int64.ofNat file) size))),
      .write "delete" Routes.delete .anon openPolicy fun (file, ()) () ctx () => do
        match checkSigned s ctx.request with
        | .error resp => return resp
        | .ok who =>
          return onOutcome s (← Http.RouteProgram.runTxn (.act (.delete who (Int64.ofNat file))))
    ]
  }
  let authSub := (OAuth.subRouter signIn
    (claimState := ShelfCmd.claimOAuthState)
    (onSignedIn := fun _ who ctx => do
      let tok := Auth.sign s.keys { name := "session" } (ctx.arrived_s + s.session_s) (memberOf who)
      return homeResp.setCookie (cookie s tok))).mapCall (A' := ShelfReply)
    ShelfCall.oauth
    fun
      | .answer (.oauth r) => .answer r
      | .answer (.headObject _) | .unknown => .unknown
  (Http.Router.empty.mount sub).mount authSub

/-! ## External call runner -/

def head (s : Settings) (file : Nat) : IO (Option Nat) := do
  let some key := S3.Key.of? (s.objectKey (Int64.ofNat file)) | return none
  let answer ← try (S3.exchange s.bucket s.creds (.head key) { timeout_ms := 5000 }).block
    catch _ => pure none
  match answer with
  | some (.found info) => return some info.size
  | _ => return none

def performCall (s : Settings) (signIn : OAuth.SignIn) (callId : Nat)
    (req : ShelfCall) (deadline_ms : Nat) : IO (Rpc.Reply ShelfReply) := do
  match req with
  | .headObject file => return .answer (.headObject (← head s file))
  | .oauth c =>
    match ← signIn.performCall callId c deadline_ms with
    | .answer r => return .answer (.oauth r)
    | .unknown => return .unknown

structure Deployment where
  settings : Settings
  config : Config := {}
  server : Http.ServerConfig
  signIn : OAuth.SignIn.Config

/-- Serve the shelf on any store (memory, SQLite, or PostgreSQL). -/
def start (store : Db.Store ShelfDb String) (d : Deployment) :
    Async (Except (List String) Http.Running) := do
  let signIn ← OAuth.SignIn.start d.signIn
  let opts : Http.ServeOptions ShelfCall ShelfReply := { call := performCall d.settings signIn }
  return .ok (← App.start (spec d.config) (router d.settings d.signIn d.config) store d.server
    (opts := opts))

end Shelf
