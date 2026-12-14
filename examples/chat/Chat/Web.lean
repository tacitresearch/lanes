import Chat.Domain

/-! The room over HTTP: its page, `GET /lines` (after a cursor with `?after=<id>`) and `POST /say`, in pure functions. -/

namespace Chat.Web

open Lanes Lanes.Db Lanes.Http
open scoped Lanes.Html

namespace Routes

def home : Route Unit := .get .root
def lines : Route Unit (Option Int64) :=
  (Route.get (.seg "lines")).params (Query.optInt64 "after")
def say : Route Unit := .post (.seg "say")

end Routes

def stylesheet : Http.Static.Asset :=
  Http.Static.Asset.ofText ["style.css"] (include_str "../assets/style.css")

/-- Why a line is refused, as the form shows it beside its field. -/
def LineError.message : LineError → String
  | .empty => "a line must not be empty"
  | .tooLong => s!"a line is at most {line_max} bytes"
  | .twoLines => "a line must be on one line"
  | .nul => "a line must not contain NUL bytes"

/-- The form's one field, a line. -/
def lineForm : Form.Parser Line :=
  Form.parseRaw "line" (fun text => (Line.parse text).mapError LineError.message)
    (LineError.message .empty)

/-- The list of lines: the page's live region, and the page a refused submit is answered on. -/
def linesId : Html.Id := .lit "lines"

/-- The form to say a line, which htmx swaps a refused submit's form into. -/
def sayId : Html.Id := .lit "say"

/-- The form's field. -/
def fieldId : Html.Id := .lit "line"

/-- The line with the key `id`: `line-<id>`. -/
def lineId (id : Int64) : Html.Id := (Html.Id.lit "line").index id.toInt

def LinesView (ns : List ChatLine) : Html :=
  Html.fragment (ns.map fun n => <li id={lineId n.id}>{n.body}</li>)

/-- The text a refused submit is given back in its field. An `<input>` drops the line breaks of
its value, so a text with one is not given back: sent again, it would say what was not written. -/
def refusedText (data : Form.Data) : String :=
  let text := data.value "line"
  if text.any (fun c => c == '\n' || c == '\r') then "" else text

/-- The form to say a line, with the text and the error of a refused submit (`Form.Data`) when
there is one. htmx submits it and swaps a refused submit's form in. -/
def SayForm (data : Form.Data := .ofFields []) : Html :=
  <Form route={Routes.say} csrf={.originOnly} id={sayId} htmx {Hx.target (.id sayId)} {Hx.swap .outerHTML}>
    <input id={fieldId} name="line" value={refusedText data} autocomplete="off" placeholder="Say something" aria-label="Line" autofocus/>
    {Form.fieldError data "line"}
    <button type="submit">"Say"</button>
  </Form>

/-- The page around `lines`, the element that shows the lines, and `form`. -/
def Page (lines : Html) (form : Html) : Html :=
  <html lang="en">
    <head>
      <meta charset="utf-8"/>
      <meta name="viewport" content="width=device-width, initial-scale=1"/>
      <title>"Chat"</title>
      <link rel="stylesheet" href={stylesheet.url}/>
      <Hx.Head csrf={.originOnly}/>
    </head>
    <body>
      <h1>"Chat"</h1>
      {lines}
      {form}
    </body>
  </html>

/-- The room's page, its lines read live: when a line is said, `live.js` fetches this page again
and shows the lines it reads. -/
def home (request : Request) : ReadHandlerM ChatDb ChatError Response :=
  HandlerM.liveTotal request recentLines fun ns live =>
    return .html (Page <Live of={live} id={linesId} tag="ul">{LinesView ns}</Live> SayForm).document

/-- The lines after `cursor`, or the last lines with none: a piece of a page, not live. -/
def showLines : Option Int64 → ReadHandlerM ChatDb ChatError Response
  | some cursor => do return .html (LinesView (← HandlerM.total (linesAfter cursor))).render
  | none => do return .html (LinesView (← HandlerM.total recentLines)).render

/-- Say the form's line and go to the page, or answer the form with why the line is refused
(`422`, which htmx swaps in): alone to htmx, and on the page to a browser without htmx (no script,
or htmx not loaded yet), a page that is not live. A line said goes to the live page (`303`). -/
def say (request : Request) : HandlerM ChatDb ChatError Cmd Response := do
  match Form.run lineForm request with
  | .error data =>
    if request.isHtmx then return Response.view request id (SayForm data) 422
    else
      let ns ← HandlerM.total recentLines
      return Response.view request (Page <ul id={linesId}>{LinesView ns}</ul>) (SayForm data) 422
  | .ok line =>
    match ← HandlerM.cmd (Cmd.say line) with
    | .ok _ => return Response.redirectFor request Routes.home ()
    -- An abort is the application's answer, the same on every retry: a store fault, which a
    -- retry may get past, is answered `503` by the endpoint.
    | .error (.idTaken _) => return .text "The line cannot be said.\n" 500

abbrev Router :=
  Http.Router ChatDb ChatError Cmd

def subRouter (origin : String) :
    Http.SubRouter ChatDb ChatError Cmd where
  name := "chat"
  auth := { origin := some origin }
  endpoints := [
    .read "home" Routes.home .anon fun r => home r.request,
    .read "lines" Routes.lines .anon fun r => showLines r.params,
    .write "say" Routes.say .anon fun r => say r.request,
    .static "assets" [stylesheet, Hx.script]
  ]

def router (origin : String) : Router :=
  Http.Router.of [(subRouter origin).mount]

end Chat.Web
