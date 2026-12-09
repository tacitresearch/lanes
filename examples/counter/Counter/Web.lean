import Lanes
import Counter.Domain

/-!
The HTTP edge of `counter`: typed `Router`, HTML views with `<form route={...}>`, `Hx.*`, and a
live region (`live={...}`), served directly on per-core loops via `Http.Site.serve`.
-/

namespace Counter.Web

open Lanes
open scoped Lanes.Html

namespace Routes

def home : Http.TypedRoute Unit Unit := .get .root
def count : Http.TypedRoute Unit Unit := .get (.seg "count")
def increment : Http.TypedRoute Unit Unit := .post (.seg "increment")

end Routes

def CounterView (value : Int64) (error : Option String := none) : Html :=
  <>
    <p>{s!"Count: {value}"}</p>
    {error.map fun msg => <p class="error">{msg}</p>}
    <form route={Routes.increment} {Hx.target "#counter"} {Hx.swap .innerHTML}>
      <button type="submit">"Add one"</button>
    </form>
  </>

def Page (body : Html) (live : Option Http.LiveToken := none) : Html :=
  <html lang="en">
    <head>
      <meta charset="utf-8"/>
      <title>"counter"</title>
      <script src="/_lanes/live.js" defer="defer"></script>
    </head>
    <body>
      <h1>"counter"</h1>
      <div id="counter" live={(Routes.count, live)}>
        {body}
      </div>
    </body>
  </html>

def renderResult : Except CounterError Count → Html × Nat
  | .ok c => (CounterView c.value, 200)
  | .error (.outOfBounds cur lim) =>
    (CounterView cur (some s!"The counter is at its limit ({lim})."), 422)

def serveCount (render : Html → Nat → Option Http.LiveToken → Http.Response) :
    Http.ReadProgram CounterDb CounterError Http.Response :=
  Http.RouteProgram.withLiveQuery readCount (Routes.count.link ()) fun res tok? =>
    let (view, status) := renderResult res
    return render view status tok?

abbrev Router :=
  Http.Router CounterDb Cmd CounterError

def subRouter (origin : String) :
    Http.SubRouter CounterDb Cmd Unit CounterError where
  auth := { origin := some origin }
  endpoints := [
    .read "home" Routes.home .anon {} fun () () _ () =>
      serveCount fun view status tok? => .html (Page view tok?).document status,
    .read "count" Routes.count .anon {} fun () () _ () =>
      serveCount fun view status _ => .html view.render status,
    .write "increment" Routes.increment .anon {} fun () () ctx () =>
      Http.RouteProgram.withTxn Cmd.increment fun res =>
        let (view, status) := renderResult res
        return Http.Response.view ctx.request (Page ·) view status
  ]

def router (origin : String) : Router :=
  Http.Router.of (subRouter origin).mount

end Counter.Web
