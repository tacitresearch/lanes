import Chat.Domain

/-! The room over HTTP: its page, `GET /lines` (after a cursor with `?after=<id>`) and `POST /say`, in pure functions. -/

namespace Chat.Web

open Lanes Lanes.Db Lanes.Http
open scoped Lanes.Html

namespace Routes

def home : Route Unit Unit := .get .root
def lines : Route Unit (Option Int64) :=
  (Route.get (.seg "lines")).params (Query.optInt64 "after")
def say : Route Unit Unit := .post (.seg "say")

end Routes

def stylesheet : Http.Static.Asset :=
  Http.Static.Asset.ofText ["style.css"] (include_str "../assets/style.css")

def LinesView (ns : List ChatLine) : Html :=
  Html.fragment (ns.map fun n => <li id={s!"line-{n.id.toInt}"}>{n.body}</li>)

def Page (ns : List ChatLine) (live : Option LiveToken := none) : Html :=
  <html lang="en">
    <head>
      <meta charset="utf-8"/>
      <meta name="viewport" content="width=device-width, initial-scale=1"/>
      <title>"Chat"</title>
      <link rel="stylesheet" href={stylesheet.url}/>
    </head>
    <body>
      <h1>"Chat"</h1>
      <ul id="lines" live={(Routes.lines, live)}>
        {LinesView ns}
      </ul>
      <Form route={Routes.say} csrf={.originOnly} id="say">
        <input id="line" name="line" autocomplete="off" placeholder="Say something" aria-label="Line" autofocus/>
        <button type="submit">"Say"</button>
      </Form>
      <script src="/_lanes/live.js"></script>
    </body>
  </html>

def isForm (request : Http.Request) : Bool :=
  (request.header? "content-type").any (·.toLower.startsWith "application/x-www-form-urlencoded")

def lineForm : Form.Parser String :=
  Form.present "line" "a line is not empty\n"

def line? (request : Http.Request) : Except Http.Response Line := do
  let text ←
    if isForm request then
      (Form.runFirst lineForm request).mapError fun msg => .text msg 400
    else
      (String.fromUTF8? request.body).elim (.error (.text "a line is text\n" 400)) .ok
  (Line.parse text).mapError fun (status, msg) => .text msg status

def onLinesResult (render : List ChatLine → Http.Response) :
    Except ChatError (List ChatLine) → Http.Response
  | .ok ns => render ns
  -- An abort is the application's answer, the same on every retry: a store fault, which a retry
  -- may get past, is answered `503` by the endpoint.
  | .error _ => .text "The lines cannot be read.\n" 500

def onSayResult (req : Http.Request) : Except ChatError ChatLine → Http.Response
  | .ok _ =>
    if isForm req then Response.redirectFor req Routes.home ()
    else Response.empty
  | .error _ => .text "The line cannot be said.\n" 500

abbrev Router :=
  Http.Router ChatDb ChatError Cmd

def subRouter (origin : String) :
    Http.SubRouter ChatDb ChatError Cmd where
  name := "chat"
  auth := { origin := some origin }
  endpoints := [
    .read "home" Routes.home .anon fun _ =>
      Http.HandlerM.live recentLines (Routes.lines.link ()) fun res tok? =>
        return onLinesResult (fun ns => .html (Page ns tok?).document) res,
    .read "lines" Routes.lines .anon fun r =>
      match r.params with
      | some cursor => do
        return onLinesResult (fun ns => .html (LinesView ns).render)
          (← Http.HandlerM.query (linesAfter cursor))
      | none =>
        Http.HandlerM.live recentLines (Routes.lines.link ()) fun res _ =>
          return onLinesResult (fun ns => .html (LinesView ns).render) res,
    .write "say" Routes.say .anon fun r => do
      match line? r.request with
      | .error resp => return resp
      | .ok line => return onSayResult r.request (← Http.HandlerM.cmd (Cmd.say line)),
    .static "assets" [stylesheet]
  ]

def router (origin : String) : Router :=
  Http.Router.of [(subRouter origin).mount]

end Chat.Web
