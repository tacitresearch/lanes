import Lanes
import Counter.Domain

/-!
The edge of the application: HTTP in, HTML out, and the store `main` chose. Everything here is
an action or a view; the logic it calls is in `Counter.Domain`.
-/

namespace Counter.Web

open Lanes Std.Async
open scoped Lanes.Html

namespace Routes

def home : Http.Route Unit := .get .root
def count : Http.Route Unit := .get (.seg "count")
def increment : Http.Route Unit := .post (.seg "increment")

end Routes

def CounterView (response : Response) : Html :=
  <div id="counter">
    <p>{s!"Count: {response.value}"}</p>
    {if response.applied then Html.empty else <p class="error">"The counter is at its limit."</p>}
    <form method="post" action={Routes.increment.link ()}>
      <button type="submit">"Add one"</button>
    </form>
  </div>

def Page (body : Html) : Html :=
  <html lang="en">
    <head>
      <meta charset="utf-8"/>
      <title>"counter"</title>
    </head>
    <body>
      <h1>"counter"</h1>
      {body}
    </body>
  </html>

/-- A call that failed did nothing. One whose result is unknown may have committed, and an
increment sent again would then count twice. -/
def onResult (render : Response → Http.Response) : Db.Result Response → Http.Response
  | .committed r => render r
  | .failed _ => .text "Nothing was changed. Try again.\n" 503
  | .unknown =>
    .text "The count may or may not have changed. Look at it before trying again.\n" 504

def router (origin : String := "http://127.0.0.1:8080") : Http.Router Unit Request Response where
  auth := { origin := some origin }
  endpoints := [
    Http.Endpoint.queryRaw Routes.home fun () _ =>
      .ok (.read, onResult fun r => .html (Page (CounterView r)).document),
    Http.Endpoint.queryRaw Routes.count fun () _ =>
      .ok (.read, onResult fun r => .html (CounterView r).render),
    Http.Endpoint.txnRaw Routes.increment fun () ctx =>
      .ok (.increment, onResult fun r => Http.Response.view ctx.request Page (CounterView r))
  ]

/-- Resolve the public origin for same-origin CSRF checks. When `server.port` is `0` (ephemeral),
the bound port is unknown before listening, so callers must pass an explicit `origin` instead of
building an unusable `http://<host>:0` origin. -/
def defaultOrigin (server : Http.ServerConfig) (origin : Option String) : Except String String :=
  match origin with
  | some o => .ok o
  | none =>
    if server.port == 0 then
      .error "origin is required when server.port is 0 (set LANES_ORIGIN or pass origin)"
    else
      let host := if server.host == "0.0.0.0" || server.host == "::" then "localhost" else server.host
      .ok s!"http://{host}:{server.port}"

/-- Serve on `store`, or the problems that stop it: tables other than the ones `schema` declares,
or what else the store gives. -/
def start {S : Type} [Http.WebStore S] (store : S) (server : Http.ServerConfig)
    (config : Config := {}) (origin : Option String := none) :
    Async (Except (List String) Http.Running) := do
  let origin ← match defaultOrigin server origin with
    | .ok o => pure o
    | .error why => return .error [why]
  match ← Http.start store (program config) with
  | .error problems => return .error problems
  | .ok started => return .ok (← Http.serve (.router started (router origin)) server)

end Counter.Web
