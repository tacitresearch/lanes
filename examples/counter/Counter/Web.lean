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

def CounterView (value : Int64) (error : Option String := none)
    (live : Option Http.LiveToken := none) : Html :=
  <div id="counter" live={(Routes.count, live)}>
    <p>{s!"Count: {value}"}</p>
    {match error with
      | none => Html.empty
      | some msg => <p class="error">{msg}</p>}
    <form route={Routes.increment} {Hx.target "#counter"} {Hx.swap .outerHTML}>
      <button type="submit">"Add one"</button>
    </form>
  </div>

def Page (body : Html) : Html :=
  <html lang="en">
    <head>
      <meta charset="utf-8"/>
      <title>"counter"</title>
      <script src="/_lanes/live.js" defer="defer"></script>
    </head>
    <body>
      <h1>"counter"</h1>
      {body}
    </body>
  </html>

def onResult (render : Count → Http.Response) (onLimit : Int64 → Int64 → Http.Response) :
    Except CounterError Count → Http.Response
  | .ok c => render c
  | .error (.outOfBounds cur limit) => onLimit cur limit

abbrev Router :=
  Http.DbRouter CounterDb Cmd Http.NoExt CounterError

def subRouter (origin : String := "http://127.0.0.1:8080") :
    Http.DbSubRouter CounterDb Cmd Unit Http.NoExt CounterError where
  auth := { origin := some origin }
  endpoints := [
    .eff "home" Routes.home { csrf := false } fun () () _ =>
      Http.RouteEff.withLiveQuery readCount (Routes.count.link ()) fun res tok? =>
        return onResult
          (fun c => .html (Page (CounterView c.value none tok?)).document)
          (fun cur lim =>
            .html (Page (CounterView cur (some s!"The counter is at its limit ({lim}).") tok?)).document 422)
          res,
    .eff "count" Routes.count { csrf := false } fun () () _ =>
      Http.RouteEff.withLiveQuery readCount (Routes.count.link ()) fun res tok? =>
        return onResult
          (fun c => .html (CounterView c.value none tok?).render)
          (fun cur lim =>
            .html (CounterView cur (some s!"The counter is at its limit ({lim}).") tok?).render 422)
          res,
    .eff "increment" Routes.increment {} fun () () ctx =>
      Http.RouteEff.withTxn Cmd.increment fun res =>
        return onResult
          (fun c => Http.Response.view ctx.request Page (CounterView c.value))
          (fun cur lim => Http.Response.view ctx.request Page
            (CounterView cur (some s!"The counter is at its limit ({lim}).")) 422)
          res
  ]

def router (origin : String := "http://127.0.0.1:8080") : Router :=
  Http.Router.of (subRouter origin).mount

/-- Serve `router` on per-core event loops over any store (memory, SQLite, or PostgreSQL), its
commands run by `cmdHandler config`. -/
def start (store : Db.Store CounterDb CounterError) (config : Config)
    (server : Http.ServerConfig) (origin : Option String := none)
    (opts : Http.EffectOptions := {}) : IO (Except (List String) Http.Running) := do
  let origin ← match Http.App.defaultOrigin server origin with
    | .ok o => pure o
    | .error why => return .error [why]
  return .ok (← Http.serve (Http.App.serve (router origin) store (cmdHandler config).run Cmd.kind opts) server)

end Counter.Web
