/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Testing.Http
public import Lanes.Web.Html.BasicSound
public import Lanes.Web.Http.Route

/-!
A rendered page as a test reads it: the elements `Html.lex` reads from its text, nested as their
tags open and close. A test asks for an element by its `Html.Id` (`Page.byId`), by its tag
(`Page.elements`), or as the form that submits to a typed route (`Page.formFor?`), and reads its
attributes (`Element.attr?`, `Element.has`) and its text (`Element.text`). So a test checks what a
page means, not how it is spelled: the order of an element's attributes and the space between
tags change no answer.

A page that does not lex, or whose tags do not nest, is no page: `page` holds nothing of it, so
a check written with it fails, a check that something is absent included. Tags nest as they are
written: a browser's implied end tags (a `<p>` that a `<div>` inside it closes) are not read.

`Page.missingTargets` is what `Hx.target (.id …)` cannot check by its type: that the page it is
rendered on has the element the id names.
-/

@[expose] public section

namespace Lanes.Testing.Html

open Lanes.Html (Token)

/-- A node of a parsed page: a run of text, or an element with its attributes as a browser reads
them and its children. -/
inductive Node where
  | text (s : String)
  | element (tag : String) (attrs : List (String × Option String)) (children : List Node)
  deriving Repr, Inhabited

/-- An element of a parsed page. -/
structure Element where
  tag : String
  attrs : List (String × Option String)
  children : List Node
  deriving Repr, Inhabited

/-- The nodes of a page, or of the piece of one that htmx is answered. -/
structure Page where
  nodes : List Node
  deriving Repr, Inhabited

/-! ## Parsing -/

/-- An element whose end tag has not come yet: its children so far, the last first. -/
structure Nest.Open where
  tag : String
  attrs : List (String × Option String)
  children : List Node

/-- Add `n` to the innermost open element, joining text to text. -/
def Nest.Open.add (o : Nest.Open) (n : Node) : Open :=
  match n, o.children with
  | .text s, .text t :: rest => { o with children := .text (t ++ s) :: rest }
  | _, children => { o with children := n :: children }

def Nest.Open.close (o : Nest.Open) : Node :=
  .element o.tag o.attrs o.children.reverse

/-- One token on the stack of open elements, the innermost first and the page itself last; `none`
once an end tag closes an element that is not the innermost. -/
def Nest.step : Option (List Nest.Open) → Token → Option (List Nest.Open)
  | none, _ => none
  | some [], _ => none
  | some (top :: rest), .char c => some (top.add (.text (String.singleton c)) :: rest)
  | some (top :: rest), .start tag attrs =>
    if Lanes.Html.voidTags.contains tag.toLower then
      some (top.add (.element tag attrs []) :: rest)
    else some (⟨tag, attrs, []⟩ :: top :: rest)
  | some [_], .finish _ => none
  | some (top :: parent :: rest), .finish tag =>
    if top.tag.toLower == tag.toLower then some (parent.add top.close :: rest) else none

/-- The nodes `tokens` nest into, or `none` when an end tag is not the innermost open element's or
an element is not closed. -/
def nest (tokens : List Token) : Option (List Node) :=
  match tokens.foldl Nest.step (some [⟨"", [], []⟩]) with
  | some [root] => some root.children.reverse
  | _ => none

/-- The page `body` is: `none` when `Html.lex` does not read it (`parse_of_lex_none`) or its tags
do not nest. A document's `<!DOCTYPE html>` is passed over. -/
def parse (body : String) : Option Page :=
  let body := if body.startsWith "<!DOCTYPE html>" then body.drop 15 |>.toString else body
  (Lanes.Html.lex body).bind fun tokens => (nest tokens).map (⟨·⟩)

/-- Whether `holds` holds of the page `r`'s body is: `false` when the body is not a page, so a
check that something is absent fails closed too. `page home fun p => …` in a test. -/
def _root_.Lanes.Testing.page {α : Type} [Body α] (r : α) (holds : Page → Bool) : Bool :=
  match parse (text r) with
  | some p => holds p
  | none => false

/-! ## Queries -/

mutual

/-- The elements among `n` and its descendants, in the order of the page. -/
def Node.elements : Node → List Element
  | .text _ => []
  | .element tag attrs children => ⟨tag, attrs, children⟩ :: Node.elementsAll children

def Node.elementsAll : List Node → List Element
  | [] => []
  | n :: ns => n.elements ++ Node.elementsAll ns

end

mutual

/-- The text of `n` and its descendants. -/
def Node.innerText : Node → String
  | .text s => s
  | .element _ _ children => Node.innerTextAll children

def Node.innerTextAll : List Node → String
  | [] => ""
  | n :: ns => n.innerText ++ Node.innerTextAll ns

end

/-- Every element of the page, in its order. -/
def Page.all (p : Page) : List Element := Node.elementsAll p.nodes

/-- The value of the attribute `name`, `""` for one written without a value. -/
def Element.attr? (e : Element) (name : String) : Option String :=
  (e.attrs.lookup name).map (·.getD "")

/-- Whether `e` has each of `attrs` as a browser reads it (`Html.Attr.token`, and the first of
two attributes of one name): a typed attribute in a test, `form.has (Hx.request Routes.say ())`,
as in the view. -/
def Element.has (e : Element) (attrs : List Lanes.Html.Attr) : Bool :=
  -- An attribute the renderer drops (a blocked name, an emptied one) is one `e` cannot have.
  attrs.all fun a => match a.token with
    | [] => false
    | tokens => tokens.all fun (name, value) => e.attrs.lookup name == some value

/-- The text of `e`, its descendants' included. -/
def Element.text (e : Element) : String := Node.innerTextAll e.children

/-- The elements of the page with the tag `tag`, in its order. -/
def Page.elements (p : Page) (tag : String) : List Element :=
  p.all.filter (·.tag.toLower == tag.toLower)

/-- The element whose id is `id`. -/
def Page.byId (p : Page) (id : Lanes.Html.Id) : Option Element :=
  p.all.find? (·.attr? "id" == some id.name)

/-- The method and the path a form submits to: `post` with a hidden `methodField` field is the
method it names (`Form.overrideMethod`). -/
def Element.submits (e : Element) (methodField : String := "_method") :
    Option (Http.Method × String) := do
  let action ← e.attr? "action"
  let method ← match (e.attr? "method").getD "get" |>.toLower with
    | "get" => some Http.Method.get
    | "post" =>
      let override := (Node.elementsAll e.children).findSome? fun i =>
        if i.tag.toLower == "input" && i.attr? "name" == some methodField then i.attr? "value"
        else none
      match override.map String.toUpper with
      | none => some .post
      | some "PUT" => some .put
      | some "PATCH" => some .patch
      | some "DELETE" => some .delete
      | some _ => none
    | _ => none
  return (method, action)

/-- The value of the field `name` of a form, as written in it. -/
def Element.field? (e : Element) (name : String) : Option String :=
  ((Node.elementsAll e.children).find? (·.attr? "name" == some name)).bind (·.attr? "value")

/-- What an `input` of type `type` sends when it is a successful control: a button sends only when
it is the one pressed, and a file input is no text. -/
def inputSends (type : String) : Bool :=
  !["submit", "button", "reset", "image", "file"].contains type

/-- The options a `select` sends: those selected, or, of one that takes a single option and has
none selected, its first. An option's value is its `value`, else its text. -/
def Element.selected (sel : Element) : List String :=
  let options := (Node.elementsAll sel.children).filter fun o =>
    o.tag.toLower == "option" && (o.attr? "disabled").isNone
  let value (o : Element) := (o.attr? "value").getD o.text
  match options.filter (·.attr? "selected" |>.isSome), (sel.attr? "multiple").isSome with
  | [], false => (options.head?.map value).toList
  | chosen, _ => chosen.map value

/-- What a form sends as it is, by name and value, in the order of the page: its successful
controls (HTML, "constructing the entry list"). That is each named control that is not disabled:
an `input`, but a button or a file, and a checkbox or radio only when checked (`on` without a
`value`); a `textarea`'s text; and a `select`'s chosen options (`Element.selected`). Its CSRF
token and its method override are hidden inputs among them. Use it instead of reading hidden fields
out of the page's text. -/
def Element.formData (e : Element) : List (String × String) :=
  (Node.elementsAll e.children).flatMap fun c =>
    match c.attr? "name", (c.attr? "disabled").isSome with
    | some name, false =>
      match c.tag.toLower with
      | "input" =>
        let type := ((c.attr? "type").getD "text").toLower
        if type == "checkbox" || type == "radio" then
          if (c.attr? "checked").isSome then [(name, (c.attr? "value").getD "on")] else []
        else if inputSends type then [(name, (c.attr? "value").getD "")]
        else []
      | "textarea" => [(name, c.text)]
      | "select" => c.selected.map (name, ·)
      | _ => []
    | _, _ => []

/-- The form that submits to `route` with `a`, by its method and its path; `methodField` is the
`Form`'s, when it is not the default. -/
def Page.formFor? {α β : Type} (p : Page) (route : Http.Route α β) (a : α)
    (methodField : String := "_method") : Option Element :=
  (p.elements "form").find? (·.submits methodField == some (route.method, route.link a))

/-- The `hx-target` and `hx-indicator` ids (and their `data-hx-` forms, which a spliced list of
attributes can still render) of the page that no element of it has: a target
`Hx.target (.id …)` names, which the page does not render. A value that is not `#` and an
`Html.Id` (`Hx.Target.css`, `this`, `closest …`) is not read. Empty on a page whose swaps all
land. -/
def Page.missingTargets (p : Page) : List String :=
  let ids := p.all.filterMap (·.attr? "id")
  (p.all.flatMap fun e =>
      ["hx-target", "hx-indicator", "data-hx-target", "data-hx-indicator"].filterMap e.attr?).filter fun v =>
    match v.toList with
    | '#' :: name => Lanes.Html.Id.isName (String.ofList name) && !ids.contains (String.ofList name)
    | _ => false

/-! ## What the queries mean -/

/-- A body `Html.lex` does not read is no page. -/
theorem parse_of_lex_none {body : String} (h : Lanes.Html.lex body = none)
    (hd : body.startsWith "<!DOCTYPE html>" = false) : parse body = none := by
  simp [parse, hd, h]

/-- What `page` holds of a body that is no page is `false`, whatever is asked. -/
theorem page_of_parse_none {α : Type} [Body α] {r : α} (h : parse (text r) = none)
    (holds : Page → Bool) : Lanes.Testing.page r holds = false := by
  simp [Lanes.Testing.page, h]

/-- The element `byId` finds has that id. -/
theorem byId_attr {p : Page} {id : Lanes.Html.Id} {e : Element} (h : p.byId id = some e) :
    e.attr? "id" = some id.name := by
  simpa using List.find?_some h

/-- The form `formFor?` finds submits to the route, with its method. -/
theorem formFor?_submits {α β : Type} {p : Page} {route : Http.Route α β} {a : α} {e : Element}
    {methodField : String} (h : p.formFor? route a methodField = some e) :
    e.submits methodField = some (route.method, route.link a) := by
  simpa using List.find?_some h

end Lanes.Testing.Html
