import Lanes
import Counter.Domain

/-!
The HTTP edge of `counter`: typed `Router`, HTML views with `<form route={...}>`, `Hx.*`, and a
live region (`live={...}`), served directly on per-core loops via `Http.App.serve`.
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
  Html.fragment [
    <p>{s!"Count: {value}"}</p>,
    match error with
    | none => Html.empty
    | some msg => <p class="error">{msg}</p>,
    <form route={Routes.increment} {Hx.target "#counter"} {Hx.swap .innerHTML}>
      <button type="submit">"Add one"</button>
    </form>
  ]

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

def serveCount (fullPage : Bool) :
    Http.RouteEff (Db.QueryM CounterDb CounterError) Cmd Http.NoExt CounterError Http.Response :=
  Http.RouteEff.withLiveQuery readCount (Routes.count.link ()) fun res tok? =>
    let (view, status) := renderResult res
    return if fullPage then .html (Page view tok?).document status else .html view.render status

abbrev Router :=
  Http.DbRouter CounterDb Cmd Http.NoExt CounterError

def subRouter (origin : String) :
    Http.DbSubRouter CounterDb Cmd Unit Http.NoExt CounterError where
  auth := { origin := some origin }
  endpoints := [
    .eff "home" Routes.home {} fun () () _ => serveCount true,
    .eff "count" Routes.count {} fun () () _ => serveCount false,
    .eff "increment" Routes.increment {} fun () () ctx =>
      Http.RouteEff.withTxn Cmd.increment fun res =>
        let (view, status) := renderResult res
        return Http.Response.view ctx.request (Page ·) view status
  ]

def router (origin : String) : Router :=
  Http.Router.of (subRouter origin).mount

end Counter.Web
