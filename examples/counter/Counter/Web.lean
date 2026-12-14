import Lanes
import Counter.Domain

/-!
The HTTP edge of `counter`: typed `Router`, HTML views with a `<Form>` that htmx submits
(`Hx.Head`, `Hx.script`), a live region (`live={...}`), and an embedded stylesheet, served directly on per-core loops via `Http.Site.serve`.
-/

namespace Counter.Web

open Lanes
open scoped Lanes.Html

namespace Routes

def home : Http.Route Unit := .get .root
def count : Http.Route Unit := .get (.seg "count")
def increment : Http.Route Unit := .post (.seg "increment")

end Routes

def stylesheet : Http.Static.Asset :=
  Http.Static.Asset.ofText ["style.css"] (include_str "../assets/style.css")

def CounterView (value : Int64) (error : Option String := none) : Html :=
  <>
    <p class="count">{s!"Count: {value}"}</p>
    {error.map fun msg => <p class="error">{msg}</p>}
    <Form route={Routes.increment} csrf={.originOnly} htmx {Hx.target "#counter"} {Hx.swap .innerHTML}>
      <button type="submit">"Add one"</button>
    </Form>
  </>

def Page (body : Html) (live : Option Http.LiveToken := none) : Html :=
  <html lang="en">
    <head>
      <meta charset="utf-8"/>
      <meta name="viewport" content="width=device-width, initial-scale=1"/>
      <title>"counter"</title>
      <link rel="stylesheet" href={stylesheet.url}/>
      <script src="/_lanes/live.js" defer="defer"></script>
      <Hx.Head csrf={.originOnly}/>
    </head>
    <body>
      <h1>"counter"</h1>
      <div id="counter" live={(Routes.count, live)}>
        {body}
      </div>
    </body>
  </html>

/-- What an increment answers: the count it reached, or the count at the limit with why. -/
def incrementView : Except CounterError Count → Html × Nat
  | .ok c => (CounterView c.value, 200)
  | .error (.outOfBounds cur lim) =>
    (CounterView cur (some s!"The counter is at its limit ({lim})."), 422)

/-- The count, read live, rendered by `render` with the token to watch it by. -/
def serveCount (render : Html → Option Http.LiveToken → Http.Response) :
    Http.ReadHandlerM CounterDb CounterError Http.Response :=
  Http.HandlerM.liveTotal readCount (Routes.count.link ()) fun c tok? =>
    return render (CounterView c.value) tok?

def home : Http.ReadHandlerM CounterDb CounterError Http.Response :=
  serveCount fun view tok? => .html (Page view tok?).document

def count : Http.ReadHandlerM CounterDb CounterError Http.Response :=
  serveCount fun view _ => .html view.render

/-- Add one: to htmx, the count it reached; a form posted without htmx is sent back to the page
(`303`), so reloading it does not post again. At the limit both are answered why (`422`). -/
def increment (request : Http.Request) : Http.HandlerM CounterDb CounterError Cmd Http.Response := do
  match ← Http.HandlerM.cmd Cmd.increment, request.isHtmx with
  | .ok _, false => return Http.Response.redirect (Routes.home.link ())
  | result, _ =>
    let (view, status) := incrementView result
    return Http.Response.view request (Page ·) view status

abbrev Router :=
  Http.Router CounterDb CounterError Cmd

/-- The one group of routes: its name is its identity in the router, which its rate limit's
bucket, when it has one, is kept under. -/
def subRouter (origin : String) : Http.SubRouter CounterDb CounterError Cmd where
  name := "counter"
  auth := { origin := some origin }
  endpoints := [
    .read "home" Routes.home .anon fun _ => home,
    .read "count" Routes.count .anon fun _ => count,
    .write "increment" Routes.increment .anon fun r => increment r.request,
    .static "assets" [stylesheet, Hx.script]
  ]

def router (origin : String) : Router :=
  Http.Router.of [(subRouter origin).mount]

end Counter.Web
