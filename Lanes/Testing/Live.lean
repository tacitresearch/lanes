/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Testing.Browser
public import Lanes.Web.Http.LiveWire

/-!
A test's live subscription, as `live.js` makes one: `POST /_lanes/live` creates it from the tokens
of the routes a page watches, the server's `__lanes_live` cookie goes with it, and its stream is
`GET /_lanes/live?sub=<handle>` on the same server or another that shares the live key. Each step
returns what the server said, typed: a subscription the server did not make is `none`.
-/

@[expose] public section

namespace Lanes.Testing.Live

open Lanes.Http Std.Async

/-- The `POST /_lanes/live` of `req`, from `origin`, with `cookies`. -/
def request (origin : String) (req : Http.Live.SubRequest) (cookies : List (String × String) := []) :
    Request :=
  { method := .post, path := Http.Live.streamPath
    headers := [("origin", origin), ("content-type", "application/json")]
      ++ (if cookies.isEmpty then [] else [("cookie", cookieHeader cookies)])
    body := req.toJson.compress.toUTF8 }

/-- `request` sent to the server at `port`: what it answered, whatever that is. -/
def post (port : UInt16) (origin : String) (req : Http.Live.SubRequest)
    (cookies : List (String × String) := []) : IO Response :=
  Client.fetch port (request origin req cookies)

/-- What the server answered a `POST /_lanes/live`; `none` when the body is not one. -/
def answer? (r : Response) : Option Http.Live.SubResponse :=
  (String.fromUTF8? r.body).bind fun s => (Json.parse s >>= Http.Live.SubResponse.ofJson?).toOption

/-- A subscription the server made. -/
structure Sub where
  handle : String
  /-- The cookies its requests carry: those it was made with, and the server's last `__lanes_live`. -/
  cookies : List (String × String)
  /-- The server's last answer about it, for a test of its headers. -/
  response : Response

/-- The cookies after `r`: a `__lanes_live` cookie `r` sets replaces the one in `cookies`, one it
clears (an empty value, or `Max-Age` of `0` or less) drops it, and it is kept when `r` sets none. -/
def liveCookies (cookies : List (String × String)) (r : Response) : List (String × String) :=
  let set := ((r.headers.filter (·.1 == "set-cookie")).filterMap (readSetCookie ·.2)).find?
    (·.1 == Http.Live.subCookieName)
  match set with
  | some (name, value, attrs) =>
    let cleared := value.isEmpty || ((cookieAttr attrs "Max-Age").bind (·.toInt?)).any (· ≤ 0)
    cookies.filter (·.1 != name) ++ (if cleared then [] else [(name, value)])
  | none => cookies

/-- The subscription the server's answer `r` makes, its requests made with `cookies`: `none`
unless `r` is a `200` saying it is subscribed. Its cookies are `liveCookies cookies r`. -/
def Sub.answered (cookies : List (String × String)) (r : Response) : Option Sub :=
  match r.status, answer? r with
  | 200, some (.subscribed handle _ _ _) => some { handle, cookies := liveCookies cookies r, response := r }
  | _, _ => none

/-- The watches of `tokens`, numbered from `0` in order. -/
def watches (tokens : List String) : List Http.Live.SubWatch :=
  tokens.zipIdx.map fun (token, id) => { id, token }

/-- Subscribes, on the server at `port`, to the routes `tokens` (their `lanes-live` headers) are
of, from `origin` with `cookies`. Use it instead of posting to `/_lanes/live` and reading the handle
out of the body by hand: a subscription the server did not make is `none`, never `""`. -/
def subscribe (port : UInt16) (origin : String) (tokens : List String)
    (cookies : List (String × String) := []) : IO (Option Sub) := do
  return Sub.answered cookies (← post port origin (.create (watches tokens)) cookies)

/-- Adds watches to `sub`, or replaces those of the same `id`, on the server at `port`. -/
def Sub.upsert (sub : Sub) (port : UInt16) (origin : String) (ws : List Http.Live.SubWatch) :
    IO (Option Sub) := do
  return Sub.answered sub.cookies (← post port origin (.upsert sub.handle ws) sub.cookies)

/-- The stream of `sub` on the server at `port`, read until `enough` holds of its events or
`timeout_ms` passes; `onEvent` sees each event as it arrives. -/
def Sub.events (sub : Sub) (port : UInt16) (enough : List Sse.Event → Bool) (timeout_ms : Nat := 5000)
    (onEvent : Sse.Event → Async Unit := fun _ => pure ()) : IO (List Sse.Event) :=
  Client.events port
    { method := .get, path := Http.Live.streamPath, query := [("sub", sub.handle)]
      headers := if sub.cookies.isEmpty then [] else [("cookie", cookieHeader sub.cookies)] }
    enough timeout_ms (onEvent := onEvent)

/-- The stream of `sub` on the server at `port`, read until it says `changed`: `act` runs once,
when it first says `watching`, so what `act` changes is what the stream must tell. -/
def Sub.watch (sub : Sub) (port : UInt16) (act : Async Unit) (timeout_ms : Nat := 5000) :
    IO (List Sse.Event) := do
  let acted ← IO.mkRef false
  sub.events port (·.any (·.event == some "changed")) timeout_ms fun e => do
    let already ← acted.get
    if e.event == some "watching" && !already then
      acted.set true
      act

end Lanes.Testing.Live
