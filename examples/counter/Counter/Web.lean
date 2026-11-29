import Lanes
import Lanes.Services.Postgres
import Counter.Counter

/-!
The edge of the application: HTTP in, HTML out, and the store on PostgreSQL. Everything here is
an action or a view; the logic it calls is in `Counter.Counter`.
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
    <button {Hx.request Routes.increment ()} {Hx.target "#counter"} {Hx.swap .outerHTML}>
      "Add one"
    </button>
  </div>

def Page : Html :=
  <html lang="en">
    <head>
      <meta charset="utf-8"/>
      <title>"counter"</title>
      <script src="https://unpkg.com/htmx.org@2.0.4"></script>
    </head>
    <body>
      <h1>"counter"</h1>
      <div id="counter" {Hx.request Routes.count ()} {Hx.trigger [.load]} {Hx.swap .outerHTML}>
      </div>
    </body>
  </html>

/-- A call that failed did nothing. One whose result is unknown may have committed, and an
increment sent again would then count twice. -/
def bridge : Http.Bridge (Db.Relay.sig Request Response) where
  decode id request :=
    (Http.dispatch [
      Routes.home.handle fun () _ => .error (.html Page.document),
      Routes.count.handle fun () _ => .ok (.request id .read),
      Routes.increment.handle fun () _ => .ok (.request id .increment)
    ] request).getD (.error (.text "not found\n" 404))
  encode
    | .answered id r => some (id, .html (CounterView r).render)
    | .failed id => some (id, .text "Nothing was changed. Try again.\n" 503)
    | .unknown id =>
      some (id, .text "The count may or may not have changed. Look at it before trying again.\n" 500)
    | .call _ => none

/-- Serve, or the problems that stop it: a migration that fails, or tables other than the ones
`schema` declares. The store counts its calls for the server's metrics page. -/
def start (postgres : Postgres.Client.Config) (migrations : List (String × String))
    (server : Http.ServerConfig) (config : Config := {}) :
    Async (Except (List String)
      (Http.Server (Http.admittedFronted (Db.Relay.system Request Response) bridge))) := do
  let problems ← Postgres.Typed.prepare postgres schema migrations
  unless problems.isEmpty do return .error problems
  let calls ← Postgres.Typed.Counts.new
  let store : Postgres.Typed.Store Request Response :=
    { pool := ← Postgres.Pool.new postgres, handler := handler config, queries := queries config,
      kind := Request.kind, counts := some calls }
  return .ok (← Postgres.Typed.serve bridge store
    { server with ops := { server.ops with metrics := calls.metrics } })

end Counter.Web
