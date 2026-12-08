import Chat.Domain

/-! The room over HTTP: its page, `GET /lines` (after a cursor with `?after=<id>`) and `POST /say`, in pure functions. -/

namespace Chat.Web

open Lanes Lanes.Db Lanes.Http
open scoped Lanes.Html

namespace Routes

def home : TypedRoute Unit Unit := .get .root
def lines : TypedRoute Unit Unit := .get (.seg "lines")
def say : TypedRoute Unit Unit := .post (.seg "say")

end Routes

def LinesView (ns : List ChatLine) : Html :=
  Html.fragment (ns.map fun n => <li id={s!"line-{n.id.toInt}"}>{n.body}</li>)

def Page (ns : List ChatLine) (live : Option LiveToken := none) : Html :=
  <html lang="en">
    <head>
      <meta charset="utf-8"/>
      <title>"Chat"</title>
    </head>
    <body>
      <h1>"Chat"</h1>
      <ul id="lines" live={(Routes.lines, live)}>
        {LinesView ns}
      </ul>
      <form id="say" route={Routes.say}>
        <input id="line" name="line" autocomplete="off" autofocus/>
        <button type="submit">"Say"</button>
      </form>
      <script src="/_lanes/live.js"></script>
    </body>
  </html>

def isForm (request : Http.Request) : Bool :=
  (request.header? "content-type").any (·.toLower.startsWith "application/x-www-form-urlencoded")

def line? (request : Http.Request) : Except Http.Response Line := do
  let text ←
    if isForm request then
      match request.field? "line" with
      | some s => .ok s
      | none => .error (.text "a line is not empty\n" 400)
    else
      match String.fromUTF8? request.body with
      | some s => .ok s
      | none => .error (.text "a line is text\n" 400)
  if hlen : text.utf8ByteSize ≤ line_max then
    if hnl : '\n' ∉ text.toList then
      if hnul : '\x00' ∉ text.toList then
        if text.isEmpty then .error (.text "a line is not empty\n" 400)
        else .ok ⟨text, ⟨hlen, hnl, hnul⟩⟩
      else .error (.text "a line must not contain NUL bytes\n" 400)
    else .error (.text "a line must be on one line\n" 400)
  else .error (.text s!"a line is at most {line_max} bytes\n" 413)

def afterCursor? (request : Http.Request) : Option Int64 :=
  (request.query.lookup "after").bind (·.toInt?.map Int64.ofInt)

def onLinesResult (render : List ChatLine → Http.Response) :
    Except ChatError (List ChatLine) → Http.Response
  | .ok ns => render ns
  | .error _ => .text "Nothing was read. Try again.\n" 503

def onSayResult (req : Http.Request) : Except ChatError ChatLine → Http.Response
  | .ok _ =>
    if isForm req then Response.redirectFor req Routes.home ()
    else .taken
  | .error _ => .text "Nothing was said. Try again.\n" 503

abbrev Router :=
  Http.DbRouter ChatDb ChatCmd Http.NoExt ChatError

def subRouter : Http.DbSubRouter ChatDb ChatCmd Unit Http.NoExt ChatError where
  endpoints := [
    .eff "home" Routes.home { csrf := false } fun () () _ =>
      Http.RouteEff.withLiveQuery recentLines (Routes.lines.link ()) fun res tok? =>
        return onLinesResult (fun ns => .html (Page ns tok?).document) res,
    .eff "lines" Routes.lines { csrf := false } fun () () ctx =>
      match afterCursor? ctx.request with
      | some cursor =>
        Http.RouteEff.withQuery (linesAfter cursor) fun res =>
          return onLinesResult (fun ns => .html (LinesView ns).render) res
      | none =>
        Http.RouteEff.withLiveQuery recentLines (Routes.lines.link ()) fun res _ =>
          return onLinesResult (fun ns => .html (LinesView ns).render) res,
    .eff "say" Routes.say { csrf := false } fun () () ctx =>
      match line? ctx.request with
      | .error resp => return resp
      | .ok line =>
        Http.RouteEff.withTxn (ChatCmd.say line) fun res =>
          return onSayResult ctx.request res
  ]

def router : Router :=
  Http.Router.of subRouter.mount

end Chat.Web
