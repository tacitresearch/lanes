import Chat.Domain

/-! The room over HTTP: its page, `GET /lines` (after a cursor with `?after=<id>`) and `POST /say`, in pure functions. -/

namespace Chat.Web

open Lanes Lanes.Db Lanes.Http
open scoped Lanes.Html

namespace Routes

def home : Route Unit Unit := .get .root
def lines : Route Unit (Option Int64) :=
  (Route.get (.seg "lines")).params (Query.optInt64 "after")
def say : Route Unit Unit := .post (.seg "say")
def ws : Route Unit Unit := .get (.seg "ws")

end Routes

def stylesheet : Http.Static.Asset :=
  Http.Static.Asset.ofText ["style.css"] (include_str "../assets/style.css")

def LinesView (ns : List ChatLine) : Html :=
  Html.fragment (ns.map fun n => <li id={s!"line-{n.id.toInt}"}>{n.body}</li>)

def Page (ns : List ChatLine) (live : Option LiveToken := none) : Html :=
  <html lang="en">
    <head>
      <meta charset="utf-8"/>
      <meta name="viewport" content="width=device-width, initial-scale=1"/>
      <title>"Chat"</title>
      <link rel="stylesheet" href={stylesheet.url}/>
    </head>
    <body>
      <h1>"Chat"</h1>
      <ul id="lines" live={(Routes.lines, live)}>
        {LinesView ns}
      </ul>
      <form id="say" route={Routes.say}>
        <input id="line" name="line" autocomplete="off" placeholder="Say something" aria-label="Line" autofocus/>
        <button type="submit">"Say"</button>
      </form>
      <script src="/_lanes/live.js"></script>
    </body>
  </html>

def isForm (request : Http.Request) : Bool :=
  (request.header? "content-type").any (·.toLower.startsWith "application/x-www-form-urlencoded")

def lineForm : Form.Parser String :=
  Form.present "line" "a line is not empty\n"

def line? (request : Http.Request) : Except Http.Response Line := do
  let text ←
    if isForm request then
      (Form.runFirst lineForm request).mapError fun msg => .text msg 400
    else
      (String.fromUTF8? request.body).elim (.error (.text "a line is text\n" 400)) .ok
  (Line.parse text).mapError fun (status, msg) => .text msg status

def onLinesResult (render : List ChatLine → Http.Response) :
    Except ChatError (List ChatLine) → Http.Response
  | .ok ns => render ns
  | .error _ => .text "Nothing was read. Try again.\n" 503

def onSayResult (req : Http.Request) : Except ChatError ChatLine → Http.Response
  | .ok _ =>
    if isForm req then Response.redirectFor req Routes.home ()
    else Response.empty
  | .error _ => .text "Nothing was said. Try again.\n" 503

abbrev Router :=
  Http.Router ChatDb ChatError Cmd

def subRouter (origin : String) :
    Http.SubRouter ChatDb ChatError Cmd where
  auth := { origin := some origin }
  endpoints := [
    .read "home" Routes.home .anon none fun () () _ () =>
      Http.RouteM.withLiveQuery recentLines (Routes.lines.link ()) fun res tok? =>
        return onLinesResult (fun ns => .html (Page ns tok?).document) res,
    .read "lines" Routes.lines .anon none fun () cursor? _ () =>
      match cursor? with
      | some cursor =>
        Http.RouteM.withQuery (linesAfter cursor) fun res =>
          return onLinesResult (fun ns => .html (LinesView ns).render) res
      | none =>
        Http.RouteM.withLiveQuery recentLines (Routes.lines.link ()) fun res _ =>
          return onLinesResult (fun ns => .html (LinesView ns).render) res,
    .write "say" Routes.say .anon none fun () () ctx () =>
      match line? ctx.request with
      | .error resp => return resp
      | .ok line =>
        Http.RouteM.withCmd (Cmd.say line) fun res =>
          return onSayResult ctx.request res,
    .static "assets" [stylesheet],
    .ws "ws" Routes.ws .anon none {}
      (onConnect := fun () () _ () => do
        match ← Http.RouteM.runQuery recentLines with
        | .ok ns =>
          let cursor := (ns.getLast?.map (·.id)).getD 0
          return .accept cursor (ns.map fun l => .text (ToJson.toJson l).compress)
        | .aborted _ | .failed _ | .unknown _ =>
          return .reject (.text "Nothing was read. Try again.\n" 503))
      (onMessage := fun () () _ () cursor msg => do
        match msg with
        | .text raw =>
          match Line.parse raw with
          | .error (_, err) => return .reply cursor [.text err]
          | .ok line =>
            match ← Http.RouteM.runCmd (Cmd.say line) with
            | .ok row =>
              match ← Http.RouteM.runQuery (linesAfter cursor) with
              | .ok ns =>
                let cursor' := (ns.getLast?.map (·.id)).getD cursor
                return .reply cursor' (ns.map fun l => .text (ToJson.toJson l).compress)
              | .aborted _ | .failed _ | .unknown _ =>
                return .reply cursor [.text (ToJson.toJson row).compress]
            | .aborted _ | .failed _ | .unknown _ => return .reply cursor [.text "Nothing was said. Try again.\n"]
        | .binary _ => return .close 1003 "text frames only")
      (watch := some fun () () _ () cursor => do
        let ns ← linesAfter cursor
        let cursor' := (ns.getLast?.map (·.id)).getD cursor
        return (cursor', ns.map fun l => .text (ToJson.toJson l).compress))
  ]

def router (origin : String) : Router :=
  Http.Router.of (subRouter origin).mount

end Chat.Web
