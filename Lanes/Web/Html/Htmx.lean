/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Html.Basic
public import Lanes.Web.Http.Cookie
public import Lanes.Web.Http.Route

/-!
The htmx attributes and headers as typed values. A view says what it means, `Hx.request route
value`, and the attribute name and the URL both come from the route, so a view cannot `hx-post`
to a route that only answers `GET` or link to a path no route has. Attribute spellings live
here and nowhere else.

Written against htmx 2. Splice the values among a tag's attributes: `<button {Hx.request
Routes.transfer ()} {Hx.target (.id resultId)}>`, where `resultId : Html.Id` is also the `id` of
the element the answer goes into.

Use it for every htmx attribute (`Hx.request`, `Hx.target`, `Hx.swap`, `Hx.trigger`) and answer
(`Response.view`, `Response.redirectFor`, `Response.trigger`). Instead of: `hx-*` attributes or
`HX-*` headers written as text, or a branch on `request.isHtmx` in each handler.
-/

@[expose] public section

namespace Lanes.Hx

open Lanes.Http

def methodAttr : Method → String
  | .get => "hx-get"
  | .head => "hx-head"
  | .post => "hx-post"
  | .put => "hx-put"
  | .patch => "hx-patch"
  | .delete => "hx-delete"
  | .options => "hx-options"

def request {α β : Type} (route : Route α β) (a : α) : List Html.Attr :=
  [⟨methodAttr route.method, some (route.link a)⟩]

/-- Whether `tag` is a tag name `Target.closest` takes: a letter, then letters, digits and `-`. -/
def Target.isTag (tag : String) : Bool :=
  match tag.toList with
  | c :: cs => c.isAlpha && cs.all fun c => c.isAlphanum || c == '-'
  | [] => false

/-- The element htmx swaps the answer into. -/
inductive Target where
  /-- The element with this id, which the page must have: `Testing.Html.Page.missingTargets`
  finds an `hx-target` id no element of a rendered page has. -/
  | id (i : Html.Id)
  /-- The element that makes the request. -/
  | this
  /-- The nearest element with this tag name, from the one that makes the request out: a letter,
  then letters, digits and `-`, checked when it is compiled. A selector is `.css`. -/
  | closest (tag : String) (checked : Target.isTag tag = true := by decide)
  /-- A CSS selector htmx reads as written: the last resort, where no other case says it. No
  check reads it. -/
  | css (selector : String)
  deriving Repr

def Target.render : Target → String
  | .id i => "#" ++ i.name
  | .this => "this"
  | .closest tag _ => "closest " ++ tag
  | .css selector => selector

/-- Where the answer goes: `{Hx.target (.id counterId)}`. -/
def target (t : Target) : List Html.Attr :=
  [⟨"hx-target", some t.render⟩]

inductive Swap where
  | innerHTML | outerHTML | textContent | beforebegin | afterbegin | beforeend | afterend
  | delete | none
  deriving DecidableEq, Repr

private def Swap.name : Swap → String
  | .innerHTML => "innerHTML"
  | .outerHTML => "outerHTML"
  | .textContent => "textContent"
  | .beforebegin => "beforebegin"
  | .afterbegin => "afterbegin"
  | .beforeend => "beforeend"
  | .afterend => "afterend"
  | .delete => "delete"
  | .none => "none"

@[no_expose] def swap (how : Swap) : List Html.Attr :=
  [⟨"hx-swap", some how.name⟩]

inductive Trigger where
  | load
  | click
  | change
  | submit
  | revealed
  /-- A named event, such as one a response sends with `Response.trigger`. -/
  | event (name : String)
  | every (seconds : Nat)
  /-- The same trigger, listening on the whole page instead of on the element. -/
  | fromBody (inner : Trigger)
  deriving Repr

/-- htmx reads `name[expression]` in a trigger as JavaScript to run, so an event name keeps
only what a name needs. -/
def eventName (name : String) : String :=
  String.ofList (name.toList.filter fun c =>
    c.isAlphanum || c == '-' || c == '_' || c == ':' || c == '.')

def Trigger.render : Trigger → String
  | .load => "load"
  | .click => "click"
  | .change => "change"
  | .submit => "submit"
  | .revealed => "revealed"
  | .event name => eventName name
  | .every seconds => s!"every {max 1 seconds}s"
  | .fromBody inner => inner.render ++ " from:body"

def trigger (triggers : List Trigger) : List Html.Attr :=
  [⟨"hx-trigger", some (", ".intercalate (triggers.map Trigger.render))⟩]

/-- Ask before sending. -/
def confirm (question : String) : List Html.Attr :=
  [⟨"hx-confirm", some question⟩]

/-- Links and forms inside the element load by request and swap, without a full page load. -/
def boost : List Html.Attr :=
  [⟨"hx-boost", some "true"⟩]

def pushUrl : List Html.Attr :=
  [⟨"hx-push-url", some "true"⟩]

/-- The element shown while the request is in flight. -/
def indicator (id : Html.Id) : List Html.Attr :=
  [⟨"hx-indicator", some ("#" ++ id.name)⟩]

/-- The element's content is each event of the stream at `route`, as it comes (htmx's `sse`
extension, whose script the page loads). -/
def events {α β : Type} (route : Route α β) (a : α) : List Html.Attr :=
  [⟨"hx-ext", some "sse"⟩, ⟨"sse-connect", some (route.link a)⟩, ⟨"sse-swap", some "message"⟩]

end Lanes.Hx

namespace Lanes.Http

/-- Whether htmx made the request, so the answer should be a piece of a page, not all of it. -/
def Request.isHtmx (r : Request) : Bool :=
  r.header? "hx-request" == some "true"

/-- Fire `event` on the page when the response arrives; views listen with `Hx.Trigger.event`. -/
def Response.trigger (r : Response) (event : String) : Response :=
  r.withHeader "hx-trigger" (Hx.eventName event)

/-- Make the browser go to `route`, as a redirect does for a request htmx did not make. -/
def Response.hxRedirect {α β : Type} (r : Response) (route : Route α β) (a : α) : Response :=
  r.withHeader "hx-redirect" (route.link a)

/-- Redirect to `location`: sends `HX-Redirect` (`200`) for htmx requests and a standard redirect
(`303` by default) for full browser navigations, each with `Vary: HX-Request`, since which one is
sent depends on that header, as `Response.view`'s answers do. -/
def Response.redirectPathFor (request : Request) (location : String) (status : Nat := 303) :
    Response :=
  (if request.isHtmx then (Response.empty 200).withHeader "hx-redirect" location
   else Response.redirect location status).withHeader "vary" "HX-Request"

/-- Redirect to a typed `route`: sends `HX-Redirect` for htmx requests and `303` otherwise. Use it
instead of `Response.redirect` with a path written by hand, or a branch on `request.isHtmx`. -/
def Response.redirectFor {α β : Type} (request : Request) (route : Route α β) (a : α)
    (status : Nat := 303) : Response :=
  Response.redirectPathFor request (route.link a) status

/-- Render `fragment` directly for htmx requests, or wrapped in `layout` as a full HTML document
for normal browser navigation, with default security headers attached. Use it instead of a branch on
`request.isHtmx` in each handler. -/
def Response.view (request : Request) (layout : Html → Html) (fragment : Html)
    (status : Nat := 200) : Response :=
  let body := if request.isHtmx then fragment.render else (layout fragment).document
  ((Response.html body status).withHeader "vary" "HX-Request").secureHtml

end Lanes.Http
