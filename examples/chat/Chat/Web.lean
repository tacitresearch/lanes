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

def Page (ns : List ChatLine) (live : Option Http.Effect.LiveToken := none) : Html :=
  <html lang="en">
    <head>
      <meta charset="utf-8"/>
      <title>"Chat"</title>
    </head>
    <body>
      <h1>"Chat"</h1>
      <ul id="lines" {Hx.liveRegion Routes.lines () (live.bind (·.token)) (live.bind (·.versionHeader))}>
        {LinesView ns}
      </ul>
      <form id="say" method="post" action={Routes.say.link ()}>
        <input id="line" name="line" autocomplete="off" autofocus/>
        <button type="submit">"Say"</button>
      </form>
      <script src="/_lanes/live.js"></script>
    </body>
  </html>

def withLiveHeaders (req : Http.Request) (resp : Http.Response)
    (tok? : Option Http.Effect.LiveToken) : Http.Response :=
  match tok? with
  | none => resp
  | some tok =>
    let r := match tok.token with
      | some t =>
        -- `recentLines` reads the same span of `lines` every time, so a token sent still covers it.
        let rewatch := if (req.header? Http.Live.watchingHeader).isSome then "0" else "1"
        (resp.withHeader Http.Live.tokenHeader t).withHeader Http.Live.rewatchHeader rewatch
      | none => resp
    match tok.versionHeader with
    | some v => r.withHeader "lanes-version" v
    | none => r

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

def onLinesOutcome (render : List ChatLine → Http.Response) :
    Db.Outcome ChatError (List ChatLine) → Http.Response
  | .ok ns => render ns
  | .aborted _ | .failed _ => .text "Nothing was read. Try again.\n" 503
  | .unknown _ => .text "The room may be unavailable. Try again.\n" 504

def onSayOutcome (req : Http.Request) : Db.Outcome ChatError ChatLine → Http.Response
  | .ok _ =>
    if isForm req then Response.redirectFor req Routes.home ()
    else .taken
  | .aborted _ | .failed _ => .text "Nothing was said. Try again.\n" 503
  | .unknown _ => .text "The line may or may not have been said.\n" 504

abbrev Router :=
  Http.Effect.EffectRouter ChatQuery ChatCmd Http.Effect.NoExt ChatError

def subRouter : Http.Effect.SubRouter ChatQuery ChatCmd Unit Http.Effect.NoExt ChatError where
  endpoints := [
    .eff "home" Routes.home { csrf := false } fun () () ctx => do
      let (res, tok?) ← Http.Effect.RouteEff.runLiveQuery recentLines (Routes.lines.link ())
      return withLiveHeaders ctx.request
        (onLinesOutcome (fun ns => .html (Page ns tok?).document) res) tok?,
    .eff "lines" Routes.lines { csrf := false } fun () () ctx => do
      match afterCursor? ctx.request with
      | some cursor =>
        let res ← Http.Effect.RouteEff.runQuery (linesAfter cursor)
        return onLinesOutcome (fun ns => .html (LinesView ns).render) res
      | none =>
        let (res, tok?) ← Http.Effect.RouteEff.runLiveQuery recentLines (Routes.lines.link ())
        return withLiveHeaders ctx.request
          (onLinesOutcome (fun ns => .html (LinesView ns).render) res) tok?,
    .eff "say" Routes.say { csrf := false } fun () () ctx => do
      match line? ctx.request with
      | .error resp => return resp
      | .ok line =>
        let res ← Http.Effect.RouteEff.runTxn (ChatCmd.say line)
        return onSayOutcome ctx.request res
  ]

def router : Router :=
  Http.Effect.EffectRouter.empty.mount subRouter

end Chat.Web
