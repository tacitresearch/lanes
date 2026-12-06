import Lanes
import Counter.Domain

/-!
The HTTP edge of `counter`: typed `EffectRouter`, HTML views with `Form.form`, `Hx.*`, and a live
region (`data-lanes-live`), served directly on per-core loops via `Http.App.serveEffect`.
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
    (live : Option Http.Effect.LiveToken := none) : Html :=
  <div id="counter" {Hx.liveRegion Routes.count () (live.bind (·.token)) (live.bind (·.versionHeader))}>
    <p>{s!"Count: {value}"}</p>
    {match error with
      | none => Html.empty
      | some msg => <p class="error">{msg}</p>}
    {Form.form Routes.increment ()
      (attrs := Hx.target "#counter" ++ Hx.swap .outerHTML)
      (children := [<button type="submit">"Add one"</button>])}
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

def withLiveHeaders (resp : Http.Response) (tok? : Option Http.Effect.LiveToken) : Http.Response :=
  match tok? with
  | none => resp
  | some tok =>
    let r := match tok.token with
      | some t => resp.withHeader Http.Live.tokenHeader t
      | none => resp
    match tok.versionHeader with
    | some v => r.withHeader "lanes-version" v
    | none => r

/-- Map all 4 `Db.Outcome` cases: `.ok`, `.aborted (.outOfBounds ..)` (`422`), retryable `.failed`
(`503`, nothing changed), and `.unknown` (`504`, may have committed). -/
def onOutcome (render : Count → Http.Response) (onLimit : Int64 → Nat → Http.Response) :
    Db.Outcome CounterError Count → Http.Response
  | .ok c => render c
  | .aborted (.outOfBounds cur limit) => onLimit cur limit
  | .failed _ => .text "Nothing was changed. Try again.\n" 503
  | .unknown _ =>
    .text "The count may or may not have changed. Look at it before trying again.\n" 504

abbrev Router :=
  Http.Effect.EffectRouter CounterQuery CounterTxn Http.Effect.NoExt CounterError

def subRouter (config : Config := {}) (origin : String := "http://127.0.0.1:8080") :
    Http.Effect.SubRouter CounterQuery CounterTxn Unit Http.Effect.NoExt CounterError where
  auth := { origin := some origin }
  endpoints := [
    .eff "home" Routes.home { csrf := false } fun () () _ => do
      let (res, tok?) ← Http.Effect.RouteEff.runLiveQuery readCount (Routes.count.link ())
      return withLiveHeaders
        (onOutcome
          (fun c => .html (Page (CounterView c.value none tok?)).document)
          (fun cur lim =>
            .html (Page (CounterView cur (some s!"The counter is at its limit ({lim}).") tok?)).document 422)
          res) tok?,
    .eff "count" Routes.count { csrf := false } fun () () _ => do
      let (res, tok?) ← Http.Effect.RouteEff.runLiveQuery readCount (Routes.count.link ())
      return withLiveHeaders
        (onOutcome
          (fun c => .html (CounterView c.value none tok?).render)
          (fun cur lim =>
            .html (CounterView cur (some s!"The counter is at its limit ({lim}).") tok?).render 422)
          res) tok?,
    .eff "increment" Routes.increment {} fun () () ctx => do
      let res ← Http.Effect.RouteEff.runTxn (incrementTxn config)
      return onOutcome
        (fun c => Http.Response.view ctx.request Page (CounterView c.value))
        (fun cur lim => Http.Response.view ctx.request Page
          (CounterView cur (some s!"The counter is at its limit ({lim}).")) 422)
        res
  ]

def router (config : Config := {}) (origin : String := "http://127.0.0.1:8080") : Router :=
  (Http.Effect.EffectRouter.empty).mount (subRouter config origin)

/-- Resolve the public origin for same-origin CSRF checks. Ephemeral port `0` requires an explicit
`origin` because the bound port is unknown before listening. -/
def defaultOrigin (server : Http.ServerConfig) (origin : Option String) : Except String String :=
  match origin with
  | some o => .ok o
  | none =>
    if server.port == 0 then
      .error "origin is required when server.port is 0 (set LANES_ORIGIN or pass origin)"
    else
      let host := if server.host == "0.0.0.0" || server.host == "::" then "localhost" else server.host
      .ok s!"http://{host}:{server.port}"

/-- Serve `router` directly on per-core event loops over any `EffectBackend` (Memory, SQLite, or
PostgreSQL). -/
def start (backend : Http.Cores.EffectBackend CounterQuery CounterTxn CounterError)
    (server : Http.ServerConfig) (config : Config := {}) (origin : Option String := none)
    (opts : Http.EffectOptions := {}) : IO (Except (List String) Http.Running) := do
  let origin ← match defaultOrigin server origin with
    | .ok o => pure o
    | .error why => return .error [why]
  return .ok (← Http.serve (Http.App.serveEffect (router config origin) backend opts) server)

end Counter.Web
