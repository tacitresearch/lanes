/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Reminders.App

/-!
# The reminders over HTTP

A member signs in with a provider (Lanes' sign-in, done where a request arrives), and gets a
session: a cookie signed with the site's key, which `prepare` verifies and turns into the member
before the system sees the request. Only the members `Settings.members` names, by a verified
address, are let in. Three routes for a member: the list, a form that asks for a reminder, and a
cancel; each form carries the member's form token (`Auth.formToken`) and comes from the site's
origin, or is refused. The time a request arrived is written into it by the server's `arrive`
(`Reminders.Web.stamp`): a reminder is due that long after it.
-/

namespace Reminders.Web

open Lanes Lanes.Http Lanes.Db.Jobs
open scoped Lanes.Html

structure Settings where
  /-- The keys session cookies and form tokens are signed with. -/
  keys : Auth.Keys
  /-- How long a session's cookie lets its member in, in seconds. -/
  session_s : Nat := 7 * 24 * 3600
  /-- The site's public origin: cookies are `Secure` when it is `https:`. -/
  origin : String
  /-- The addresses of the members, which their provider must have verified. -/
  members : List String
  /-- The names of the sign-in's providers, for its links. -/
  providers : List String

def Settings.secure (s : Settings) : Bool := s.origin.startsWith "https:"

namespace Routes

def home : Route Unit := .get .root
def remind : Route Unit := .post (.seg "remind")
def cancel : Route Nat := .post (.pre "cancel" .nat)
def callback : Route (Slug × Unit) := .get ("sign-in" /> .append .slug (.seg "callback"))

end Routes

/-- The headers the server writes. One a client sends is dropped. -/
def arrivedHeader : String := "x-reminders-arrived-ms"
def memberHeader : String := "x-reminders-member"

/-- The time a request arrived, in milliseconds since the epoch. -/
def stamp (now_ms : Nat) (r : Request) : Request :=
  { r with headers := r.headers.filter (·.1 != arrivedHeader) ++ [(arrivedHeader, toString now_ms)] }

def arrived_ms (r : Request) : Option Nat := (r.header? arrivedHeader).bind String.toNat?

def arrived_s (r : Request) : Nat := (arrived_ms r).getD 0 / 1000

/-! ## Sessions -/

/-- A member is the address, in characters a cookie and a header may hold. -/
def memberOf (address : String) : String := OAuth.b64 address.toUTF8

/-- The member an identity is, if its verified address is a member's. -/
def admitted (s : Settings) (who : OAuth.Identity) : Option String := do
  let address ← who.email
  guard (who.emailVerified && s.members.contains address)
  return memberOf address

def Settings.cookieName (s : Settings) : String := hostCookie "reminders-session" s.secure

def cookie (s : Settings) (value : String) : Cookie :=
  { name := s.cookieName, value, secure := s.secure, sameSite := .lax }

/-- What the server makes of a request before the system sees it: the member its cookie names,
if the cookie is signed with a key of the site's and has not expired when the request arrived,
and no cookie, so none enters the system. -/
def prepare (s : Settings) (r : Request) : Request :=
  let kept := r.headers.filter fun (name, _) => name != "cookie" && name != memberHeader
  let member := (r.cookie? s.cookieName).bind (Auth.verify s.keys { name := "session" } (arrived_s r))
  { r with headers := kept ++ (member.map (memberHeader, ·)).toList }

def member? (r : Request) : Option String := r.header? memberHeader

/-! ## Pages -/

def statusText : Status → String
  | .pending => "waiting"
  | .done => "sent"
  | .failed => "failed"
  | .cancelled => "cancelled"

def Layout (children : List Html) : Html :=
  <html lang="en">
    <head>
      <meta charset="utf-8"/>
      <title>"Reminders"</title>
    </head>
    <body>
      <h1>"Reminders"</h1>
      {children}
    </body>
  </html>

def csrf (s : Settings) (member : String) : Html :=
  <input type="hidden" name="csrf" value={Auth.formToken s.keys member}/>

def Row (s : Settings) (member : String) (j : Job String) : Html :=
  <li>
    {s!"#{j.id} at {j.due_ms} ms: {j.work} ({statusText j.status})"}
    {if j.status = .pending then
      <form method="post" action={Routes.cancel.link j.id.toInt.toNat} style="display:inline">
        {csrf s member}
        <button type="submit">"Cancel"</button>
      </form>
      else Html.empty}
  </li>

def Page (s : Settings) (a : Answer) : Html :=
  Layout [
    <p id="notice">{a.notice}</p>,
    <form method="post" action={Routes.remind.link ()}>
      {csrf s a.member}
      <label>"Remind me of " <input name="text" required/></label>
      <label>" in " <input name="in" type="number" min="0" value="60" required/>" s"</label>
      <button type="submit">"Remind"</button>
    </form>,
    <ul id="reminders">{Html.fragment (a.reminders.map (Row s a.member))}</ul>]

def SignedOut (s : Settings) : Html :=
  Layout [<p>{s.providers.map fun p => <a href={s!"/sign-in/{p}"}>{s!"Sign in with {p}"}</a>}</p>]

def Message (title text : String) : Html := Layout [<h2>{title}</h2>, <p>{text}</p>]

/-! ## The bridge -/

def page (html : Html) (status : Nat := 200) : Response :=
  (Response.html html.document status).noStore.noFraming

def home : Response := .redirect (Routes.home.link ())

/-- A form that changes something: from a member, with the member's form token, from this
origin. -/
def signed (s : Settings) (id : ReqId) (r : Request) (f : Request → Except Response Action) :
    Except Response (Db.Relay.In Asked Answer) :=
  match member? r with
  | none => .error home
  | some member =>
    if r.sameOrigin s.origin && (r.field? "csrf").any (Auth.checkForm s.keys member) then
      (f r).map fun a => .request id ⟨member, a⟩
    else .error (page (Message "Forbidden" "This form is not from your session.") 403)

def remindIn (r : Request) : Except Response Action := do
  let some now_ms := arrived_ms r | .error (.text "no arrival time\n" 500)
  let some text := r.field? "text" | .error (.text "a reminder needs a text\n" 400)
  let some in_s := (r.field? "in").bind String.toNat? | .error (.text "in how many seconds?\n" 400)
  return .remind text (Int64.ofNat (now_ms + in_s * 1000))

def signIn (s : Settings) (r : Request) : Response :=
  match OAuth.identity? r with
  | none => page (Message "Not found" "There is no such page.") 404
  | some who => match admitted s who with
    | some member =>
      home.setCookie (cookie s (Auth.sign s.keys { name := "session" } (arrived_s r + s.session_s) member))
    | none => page (Message "Not a member" "This site is for its members only.") 403

def decode (s : Settings) (id : ReqId) (r : Request) : Except Response (Db.Relay.In Asked Answer) :=
  (dispatch [
    Routes.home.handle fun () r => match member? r with
      | some member => .ok (.request id ⟨member, .list⟩)
      | none => .error (page (SignedOut s)),
    Routes.callback.handle fun _ r => .error (signIn s r),
    Routes.remind.handle fun () r => signed s id r remindIn,
    Routes.cancel.handle fun n r => signed s id r fun _ => .ok (.cancel (Int64.ofNat n))
  ] r).getD (.error (page (Message "Not found" "There is no such page.") 404))

def bridge (s : Settings) : Bridge (Db.Relay.sig Asked Answer) where
  decode := decode s
  encode
    | .answered n a => some (n, page (Page s a))
    | .failed n => some (n, page (Message "Not now" "Nothing was changed. Try again.") 503)
    | .unknown n =>
      some (n, page (Message "Not known" "The reminders may or may not have changed. Look at them before trying again.") 504)
    | .call _ => none
  prepare := prepare s

end Reminders.Web
