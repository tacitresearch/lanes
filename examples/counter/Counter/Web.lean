import Lanes
import Counter.Domain

/-!
The HTTP edge of `counter`: typed `Router`, HTML views with a `<Form>` that htmx submits
(`Hx.Head`, `Hx.script`), a live region (`<Live>`) that refreshes from the page it is on, and an
embedded stylesheet, served directly on per-core loops via `Http.Site.serve`.
-/

namespace Counter.Web

open Lanes
open scoped Lanes.Html

namespace Routes

def home : Http.Route Unit := .get .root
def increment : Http.Route Unit := .post (.seg "increment")

end Routes

def stylesheet : Http.Static.Asset :=
  Http.Static.Asset.ofText ["style.css"] (include_str "../assets/style.css")

/-- The element that shows the count: the live region of the page, and where htmx swaps an
increment's answer. -/
def countId : Html.Id := .lit "counter"

def CounterView (value : Int64) (error : Option String := none) : Html :=
  <>
    <p class="count">{s!"Count: {value}"}</p>
    {error.map fun msg => <p class="error">{msg}</p>}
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

/-- What an increment answers: the count it reached, or the count at the limit with why. -/
def incrementView : Except CounterError Count → Html × Nat
  | .ok c => (CounterView c.value, 200)
  | .error (.outOfBounds cur lim) =>
    (CounterView cur (some s!"The counter is at its limit ({lim})."), 422)

/-- The page, its count read live: when the count changes, `live.js` fetches this page again and
shows the count it reads. -/
def home (request : Http.Request) : Http.ReadHandlerM CounterDb CounterError Http.Response :=
  Http.HandlerM.liveTotal request readCount fun c live =>
    let view := CounterView c.value
    return .html (Page <Live of={live} id={countId}>{view}</Live>).document

/-- Add one: to htmx, the count it reached; a form posted without htmx goes back to the live page
(`303`), so reloading it does not post again. At the limit both are answered `422` with why: to a
browser without htmx, on a page that is not live, as chat answers a refused line. -/
def increment (request : Http.Request) : Http.HandlerM CounterDb CounterError Cmd Http.Response := do
  match ← Http.HandlerM.cmd Cmd.increment, request.isHtmx with
  | .ok _, false => return Http.Response.redirectFor request Routes.home ()
  | result, _ =>
    let (view, status) := incrementView result
    return Http.Response.view request (fun v => Page <div id={countId}>{v}</div>) view status

abbrev Router :=
  Http.Router CounterDb CounterError Cmd

/-- The one group of routes: its name is its identity in the router, which its rate limit's
bucket, when it has one, is kept under. -/
def subRouter (origin : String) : Http.SubRouter CounterDb CounterError Cmd where
  name := "counter"
  auth := { origin := some origin }
  endpoints := [
    .read "home" Routes.home .anon fun r => home r.request,
    .write "increment" Routes.increment .anon fun r => increment r.request,
    .static "assets" [stylesheet, Hx.script]
  ]

def router (origin : String) : Router :=
  Http.Router.of [(subRouter origin).mount]

end Counter.Web
