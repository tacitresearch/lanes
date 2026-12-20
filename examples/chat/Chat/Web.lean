import Chat.Domain

/-! The room over HTTP, in pure functions: its page (`GET /`), whose lines are live, and the form
that says a line (`POST /say`), which htmx submits. -/

namespace Chat.Web

open Lanes Lanes.Db Lanes.Http
open scoped Lanes.Html

namespace Routes

/-- `GET /`: the room's page. -/
def home : Route Unit := .get .root

/-- `POST /say`: the form that says a line. -/
def say : Route Unit := .post (.seg "say")

end Routes

/-- The room's stylesheet, `/style.css`. -/
def stylesheet : Http.Static.Asset :=
  Http.Static.Asset.ofText ["style.css"] (include_str "../assets/style.css")

/-- Why a line is refused, as the form shows it beside its field. -/
def _root_.Chat.LineError.message : LineError → String
  | .empty => "a line must not be empty"
  | .tooLong => s!"a line is at most {line_max} bytes"
  | .twoLines => "a line must be on one line"
  | .nul => "a line must not contain NUL bytes"

/-- The form's one field, a line. -/
def lineForm : Form.Parser Line :=
  Form.parseRaw "line" (fun text => (Line.parse text).mapError (·.message)) LineError.empty.message

/-- The list of lines: the page's live region, and the page a refused submit is answered on. -/
def linesId : Html.Id := .lit "lines"

/-- The form to say a line, which htmx swaps a refused submit's form into. -/
def sayId : Html.Id := .lit "say"

/-- The form's field. -/
def fieldId : Html.Id := .lit "line"

/-- The line with the id `id`, an item of the list `linesId`: `lines-<id>`. -/
def lineId (id : LineId) : Html.Id := linesId.index id.val.toInt

/-- The lines, oldest first, each an item keyed by its id. -/
def LinesView (ns : List ChatLine) : Html :=
  Html.fragment (ns.map fun n => <li id={lineId n.id}>{n.body}</li>)

/-- The text a refused submit is given back in its field. An `<input>` drops the line breaks of
its value, so a text with one is not given back: sent again, it would say what was not written. -/
def refusedText (data : Form.Data) : String :=
  let text := data.value "line"
  if text.any (fun c => c == '\n' || c == '\r') then "" else text

/-- Why the room did not say a line, as the form shows it beside its field. -/
def _root_.Chat.ChatError.message : ChatError → String
  | .full => "the room has no id left for a line"

/-- The form to say a line, with the text of a refused submit and why it was refused beside its
field (`Form.Data`), whether the form or the room refused it. htmx submits it and swaps a refused
submit's form in. -/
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

/-- No layout: the fragment alone, as htmx is answered it. -/
def alone (fragment : Html) : Html := fragment

abbrev ReadHandler := ReadHandlerM ChatDb ChatError
abbrev Handler := HandlerM ChatDb ChatError Cmd

/-- The room's page, its lines read live: when a line is said, `live.js` fetches this page again
and shows the lines it reads. -/
def home (request : Request) : ReadHandler Response :=
  HandlerM.liveTotal request recentLines fun ns live =>
    return .html (Page <Live of={live} id={linesId} tag="ul">{LinesView ns}</Live> SayForm).document

/-- The form `form`, answered at `status` with why its line is not said: alone to htmx, which
swaps it in, and on the page to a browser without htmx (no script, or htmx not loaded yet), a page
that is not live. -/
def refuse (request : Request) (form : Html) (status : Nat) :
    Handler Response := do
  -- `Response.view` gives htmx the form alone; asking first skips reading lines it would not show.
  if request.isHtmx then return Response.view request alone form status
  let ns ← HandlerM.total recentLines
  return Response.view request (Page <ul id={linesId}>{LinesView ns}</ul>) form status

/-- What a say answers, by its outcome. A line said goes, without htmx, to the live page (`303`),
so reloading it does not say the line again; to htmx it is an empty form, and `<Live>` shows the
line. A room with no id left answers the form with why (`422`, which htmx swaps in): a retry is
refused alike. It is a handler, not a function to a response, because the page a browser without
htmx is answered on reads the lines. -/
def answer (request : Request) : Except ChatError ChatLine → Handler Response
  | .ok _ =>
    return if request.isHtmx then Response.view request alone SayForm
      else Response.redirectFor request Routes.home ()
  | .error e => refuse request (SayForm ((Form.Data.ofRequest request).addError "line" e.message)) 422

/-- Say the form's line, or answer the form with why it is refused (`422`). -/
def say (request : Request) : Handler Response := do
  match Form.run lineForm request with
  | .error data => refuse request (SayForm data) 422
  | .ok line => answer request (← HandlerM.cmd (Cmd.say line))

/-- A router of the room's store, errors and commands. -/
abbrev Router :=
  Http.Router ChatDb ChatError Cmd

/-- The room's one group of routes, which needs requests that change it to come from `origin`. -/
def subRouter (origin : String) :
    Http.SubRouter ChatDb ChatError Cmd where
  name := "chat"
  auth := { origin := some origin }
  endpoints := [
    .read "home" Routes.home .anon fun r => home r.request,
    .write "say" Routes.say .anon fun r => say r.request,
    .static "assets" [stylesheet, Hx.script]
  ]

/-- The room's router. -/
def router (origin : String) : Router :=
  Http.Router.of [(subRouter origin).mount]

/-- The same pure writes and router run in the server and in the model. -/
def application (config : Config) : App.Definition ChatDb ChatError Cmd :=
  { writes := writes config, router }

end Chat.Web
