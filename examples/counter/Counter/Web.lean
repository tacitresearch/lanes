import Lanes
import Counter.Domain

/-!
# Counter on the web

The routes (`Routes`), the views, the handlers and the router (`router`) of `counter`: a page
whose count is a live region (`<Live>`) that refreshes when the count changes, and a `<Form>` that
htmx posts to add one. Serving them is `App.run`'s (`Main.lean`).
-/

namespace Counter.Web

open Lanes
open scoped Lanes.Html

namespace Routes

/-- `GET /`: the page. -/
def home : Http.Route Unit := .get .root
/-- `POST /increment`: add one. -/
def increment : Http.Route Unit := .post (.seg "increment")

end Routes

/-- The page's stylesheet, `assets/style.css`, served from the router. -/
def stylesheet : Http.Static.Asset :=
  Http.Static.Asset.ofText ["style.css"] (include_str "../assets/style.css")

/-- The element that shows the count: the live region of the page, and where htmx swaps an
increment's answer. -/
def countId : Html.Id := .lit "counter"

/-- What a refusal says to the person who clicked. In the error's own namespace, so that
`e.message` finds it. -/
def _root_.Counter.CounterError.message : CounterError → String
  | .atLimit _ limit => s!"The counter is at its limit ({limit})."

/-- The count `value`, the form that adds one, and beside it why the last increment was refused,
if it was. -/
def CounterView (value : Int64) (refused : Option CounterError := none) : Html :=
  <>
    <p class="count">{s!"Count: {value}"}</p>
    {refused.map fun e => <p class="error">{e.message}</p>}
    <Form route={Routes.increment} csrf={.originOnly} htmx {Hx.target (.id countId)} {Hx.swap .innerHTML}>
      <button type="submit">"Add one"</button>
    </Form>
  </>

/-- The page around `region`, the element that shows the count. -/
def Page (region : Html) : Html :=
  <html lang="en">
    <head>
      <meta charset="utf-8"/>
      <meta name="viewport" content="width=device-width, initial-scale=1"/>
      <title>"counter"</title>
      <link rel="stylesheet" href={stylesheet.url}/>
      <Hx.Head csrf={.originOnly}/>
    </head>
    <body>
      <h1>"counter"</h1>
      {region}
    </body>
  </html>

/-- The page, its count read live: when the count changes, `live.js` fetches this page again and
shows the count it reads. -/
def home (request : Http.Request) : Http.ReadHandlerM CounterDb CounterError Http.Response :=
  Http.HandlerM.liveTotal request readCount fun c live =>
    return .html (Page <Live of={live} id={countId}>{CounterView c.value}</Live>).document

/-- What an increment answers. Done: to htmx, the count it reached (`200`), and to a form posted
without htmx, a `303` back to the live page, so reloading it does not post again. Refused at the
limit: `422` with the count and why, to htmx as the fragment and to a browser without htmx as the
page (not live, so the reason stays on screen). -/
def answer (request : Http.Request) : Except CounterError Count → Http.Response
  | .ok c =>
    if request.isHtmx then Http.Response.view request regionPage (CounterView c.value)
    else Http.Response.redirectFor request Routes.home ()
  | .error e@(.atLimit count _) =>
    Http.Response.view request regionPage (CounterView count (some e)) 422
where
  regionPage (view : Html) : Html := Page <div id={countId}>{view}</div>

/-- Add one, and answer what happened (`answer`). -/
def increment (request : Http.Request) : Http.HandlerM CounterDb CounterError Cmd Http.Response := do
  return answer request (← Http.HandlerM.cmd Cmd.increment)

/-- The router's type: what its handlers read and write, and how they abort. -/
abbrev Router :=
  Http.Router CounterDb CounterError Cmd

/-- The one group of routes, each checked against `origin` before it writes. Its name is its
identity in the router, which its rate limit's bucket, when it has one, is kept under. -/
def subRouter (origin : String) : Http.SubRouter CounterDb CounterError Cmd where
  name := "counter"
  auth := { origin := some origin }
  endpoints := [
    .read "home" Routes.home .anon fun r => home r.request,
    .write "increment" Routes.increment .anon fun r => increment r.request,
    .static "assets" [stylesheet, Hx.script]
  ]

/-- The application's router for the public origin `origin`. -/
def router (origin : String) : Router :=
  Http.Router.of [(subRouter origin).mount]

/-- The same pure writes and router run in the server and in the model. -/
def application (config : Config) : App.Definition CounterDb CounterError Cmd :=
  { writes := writes config, router }

end Counter.Web
