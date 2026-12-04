import Chat.Domain

/-! The room's front: typed routes, HTML templates with full-SSR live hydration, and the form a line is said with -/

namespace Chat.Web

open Lanes Lanes.Db Lanes.Http
open scoped Lanes.Html

namespace Routes

def home : Route Unit := .get .root
def lines : Route Unit := .get (.seg "lines")
def say : Route Unit := .post (.seg "say")

end Routes

def LinesView (ns : List (Numbered ChatLine)) : Html :=
  Html.fragment (ns.map fun n => <li id={s!"line-{n.seq}"}>{n.row.body}</li>)

def Page (ns : List (Numbered ChatLine)) (live : Option (String × String)) : Html :=
  <html lang="en">
    <head>
      <meta charset="utf-8"/>
      <title>"Chat"</title>
    </head>
    <body>
      <h1>"Chat"</h1>
      <ul id="lines" {Hx.liveRegion Routes.lines () (live.map (·.1)) (live.map (·.2))}>
        {LinesView ns}
      </ul>
      <form id="say" method="post" action={Routes.say.link ()}>
        <input id="line" name="line" autocomplete="off" autofocus/>
        <button type="submit">"Say"</button>
      </form>
      <script src="/_lanes/live.js"></script>
    </body>
  </html>

/-- Whether `request` was submitted as a URL-encoded HTML form. -/
def isForm (request : Http.Request) : Bool :=
  (request.header? "content-type").any (·.toLower.startsWith "application/x-www-form-urlencoded")

/-- A line from a form field (`line`) or raw UTF-8 body: at most `line_max` bytes, on one line. -/
def line? (request : Http.Request) : Except Http.Response Line := do
  let text ←
    if isForm request then
      match request.field? "line" with
      | some s => .ok s
      | none => .error (.text "a line is not empty\n" 400)
    else
      match String.fromUTF8? request.body with
      | some s => .ok s
      | none => .error (.text "a line is text\n" 400)
  if hlen : text.utf8ByteSize ≤ line_max then
    if hnl : '\n' ∉ text.toList then
      if text.isEmpty then .error (.text "a line is not empty\n" 400)
      else .ok ⟨text, ⟨hlen, hnl⟩⟩
    else .error (.text "a line must be on one line\n" 400)
  else .error (.text s!"a line is at most {line_max} bytes\n" 413)

def router : Router Unit Request Answer where
  endpoints := [
    Endpoint.liveQuery Routes.home (watchRoute := some Routes.lines.link) fun () _ =>
      .ok (.recent, fun ans live =>
        match ans with
        | .lines ns => .html (Page ns live).document
        | .taken => .text "unexpected answer\n" 500),
    Endpoint.liveQuery Routes.lines fun () _ =>
      .ok (.recent, fun ans _ =>
        match ans with
        | .lines ns => .html (LinesView ns).render
        | .taken => .text "unexpected answer\n" 500),
    Endpoint.txnRaw Routes.say (policy := { csrf := false }) fun () ctx => do
      let line ← line? ctx.request
      .ok (.say line, fun
        | .committed _ =>
          if isForm ctx.request then Response.redirectFor ctx.request Routes.home ()
          else .taken
        | .failed _ => .text "Nothing was said. Try again.\n" 503
        | .unknown => .text "The line may or may not have been said.\n" 504)
  ]

end Chat.Web
