/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# HTML as a value

`Html` is an inductive type, so a view is a pure function into data: it can be tested, compared
and reasoned about. Text can only enter a page through `Html.text`, which is escaped when the
page is rendered. `String` and `Html` are different types, so unescaped text cannot be spliced
into markup by accident.
-/

@[expose] public section

namespace Lanes

/-- A value of `none` renders as a bare name, such as `disabled`. -/
structure Html.Attr where
  name : String
  value : Option String := none
  deriving DecidableEq, Repr, Hashable

inductive Html where
  /-- It is escaped when rendered. -/
  | text (s : String)
  | element (tag : String) (attrs : List Html.Attr) (children : List Html)
  | fragment (children : List Html)
  deriving Repr

namespace Html

def empty : Html := .fragment []

instance : Inhabited Html := ⟨empty⟩

def escapeChar : Char → List Char
  | '&' => ['&', 'a', 'm', 'p', ';']
  | '<' => ['&', 'l', 't', ';']
  | '>' => ['&', 'g', 't', ';']
  | '"' => ['&', 'q', 'u', 'o', 't', ';']
  | '\'' => ['&', '#', '3', '9', ';']
  | c => [c]

/-- Escape text for use as HTML text or inside a quoted attribute value. This is the only way
text enters rendered markup. -/
def escape (s : String) : String :=
  String.ofList (s.toList.flatMap escapeChar)

theorem escapeChar_safe {c d : Char} (h : d ∈ escapeChar c) :
    d ≠ '<' ∧ d ≠ '>' ∧ d ≠ '"' ∧ d ≠ '\'' := by
  unfold escapeChar at h
  split at h
  all_goals try (simp only [List.mem_cons, List.not_mem_nil, or_false] at h;
                 rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  all_goals try (simp only [List.mem_cons, List.not_mem_nil, or_false] at h;
                 rcases h with rfl | rfl | rfl | rfl | rfl <;> decide)
  all_goals try (simp only [List.mem_cons, List.not_mem_nil, or_false] at h;
                 rcases h with rfl | rfl | rfl | rfl <;> decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  subst h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro heq; subst heq; simp_all)

/--
Escaped text contains none of `<`, `>`, `"` and `'`. Whatever the input, it stays text: it
cannot become markup and cannot break out of an attribute value.
-/
theorem escape_safe (s : String) {d : Char} (h : d ∈ (escape s).toList) :
    d ≠ '<' ∧ d ≠ '>' ∧ d ≠ '"' ∧ d ≠ '\'' := by
  simp only [escape, String.toList_ofList, List.mem_flatMap] at h
  obtain ⟨c, _, hc⟩ := h
  exact escapeChar_safe hc

def nameChar (c : Char) : Bool :=
  c.isAlphanum || c == '-' || c == '_' || c == ':' || c == '.'

/-- Keep only the characters allowed in a tag or attribute name. Names come from templates, but
a name built at run time must not be able to inject markup either. -/
def safeName (name : String) : String :=
  String.ofList (name.toList.filter nameChar)

def voidTags : List String :=
  ["area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "source", "track",
   "wbr"]

/-- Elements whose content is raw text (HTML5 RAWTEXT): browsers do not decode character
references inside them, so they render without children. -/
def rawTextTags : List String :=
  ["script", "style", "iframe", "noscript", "xmp", "noembed", "noframes", "plaintext"]

/-- Elements whose content is escapable raw text (HTML5 RCDATA): browsers decode character
references inside them but do not parse child elements, so only text children render. -/
def rcdataTags : List String :=
  ["textarea", "title"]

def urlAttrs : List String :=
  ["href", "src", "action", "formaction", "xlink:href", "data", "poster", "ping", "cite"]

/-- Attributes whose value a browser or htmx executes as HTML or script (`srcdoc`, `on*`,
`hx-on`, `hx-on:*`, `hx-on-*`, `data-hx-on`, `data-hx-on:*`, and `data-hx-on-*` handlers). -/
def blockedAttr (name : String) : Bool :=
  let lo := name.toLower
  lo == "srcdoc" || lo.startsWith "on"
    || lo == "hx-on" || lo.startsWith "hx-on:" || lo.startsWith "hx-on-"
    || lo == "data-hx-on" || lo.startsWith "data-hx-on:" || lo.startsWith "data-hx-on-"

def allowedSchemes : List String :=
  ["http", "https", "mailto", "tel"]

def blockedUrl : String := "about:invalid#blocked"

/-- Space and the control characters, which browsers ignore in and around a URL's scheme. -/
def urlBlank (c : Char) : Bool :=
  c.val ≤ 0x20

/-- Whether the visible characters of a URL start with a protocol-relative authority prefix
(`//`, `/\`, `\/`, or `\\`). -/
def isProtocolRelative : List Char → Bool
  | a :: b :: _ => (a == '/' || a == '\\') && (b == '/' || b == '\\')
  | _ => false

/--
A URL that is safe to put in a URL attribute: `url` itself if it is relative (and not
protocol-relative `//…`) or its scheme is one of `allowedSchemes`, and `blockedUrl` otherwise.
This keeps `javascript:`, `data:` and protocol-relative URLs built from user data out of links
and forms.
-/
def safeUrl (url : String) : String :=
  let visible := url.toList.filter (!urlBlank ·)
  if isProtocolRelative visible then blockedUrl
  else
    let scheme := visible.takeWhile fun c => c != ':' && c != '/' && c != '?' && c != '#'
    if (visible.drop scheme.length).head? == some ':' then
      if allowedSchemes.contains (String.ofList (scheme.map Char.toLower)) then url
      else blockedUrl
    else url

/-- The value an attribute named `name` is given: a URL attribute's goes through `safeUrl`. -/
def Attr.shown (name value : String) : String :=
  if urlAttrs.contains name.toLower then safeUrl value else value

/-- An attribute whose name keeps no character or is blocked (`srcdoc`, `on*`, `hx-on:*`,
`hx-on-*`) is left out. -/
def Attr.render (a : Attr) : String :=
  let name := safeName a.name
  if name.isEmpty || blockedAttr name then ""
  else
    match a.value with
    | some v => " " ++ name ++ "=\"" ++ escape (Attr.shown name v) ++ "\""
    | none => " " ++ name

/-- Whether a name can start a tag: the HTML tokenizer reads `<` before anything but a letter
as text. -/
def isTagName (name : String) : Bool :=
  name.toList.head?.any Char.isAlpha

def startTag (tag attrs : String) : String :=
  "<" ++ tag ++ attrs ++ ">"

def endTag (tag : String) : String :=
  "</" ++ tag ++ ">"

mutual

def renderText : Html → String
  | .text s => escape s
  | .element .. => ""
  | .fragment children => renderTextAll children

def renderTextAll : List Html → String
  | [] => ""
  | node :: nodes => renderText node ++ renderTextAll nodes

/-- An element whose name is no tag name renders as its children. -/
def render : Html → String
  | .text s => escape s
  | .element tag attrs children =>
    let tag := safeName tag
    let start := startTag tag (String.join (attrs.map Attr.render))
    if !isTagName tag then renderAll children
    else if voidTags.contains tag.toLower then start
    else if rawTextTags.contains tag.toLower then start ++ endTag tag
    else if rcdataTags.contains tag.toLower then start ++ renderTextAll children ++ endTag tag
    else start ++ renderAll children ++ endTag tag
  | .fragment children => renderAll children

def renderAll : List Html → String
  | [] => ""
  | node :: nodes => render node ++ renderAll nodes

end

/-- The names whose condition holds: `class={classes [("btn", true), ("active", isActive)]}`. -/
def classes (names : List (String × Bool)) : List String :=
  names.filterMap fun (name, on) => if on then some name else none

def document (page : Html) : String :=
  "<!DOCTYPE html>" ++ page.render

end Html

/-- What may be written as `{value}` in a template's children. -/
class ToHtml (α : Type) where
  toHtml : α → Html

instance : ToHtml Html := ⟨id⟩
instance : ToHtml String := ⟨.text⟩
instance : ToHtml Nat := ⟨fun n => .text (toString n)⟩
instance : ToHtml Int := ⟨fun n => .text (toString n)⟩
instance : ToHtml Int64 := ⟨fun n => .text (toString n.toInt)⟩
instance {α : Type} [ToHtml α] : ToHtml (List α) := ⟨fun l => .fragment (l.map ToHtml.toHtml)⟩
instance {α : Type} [ToHtml α] : ToHtml (Array α) := ⟨fun l => .fragment (l.toList.map ToHtml.toHtml)⟩
instance {α : Type} [ToHtml α] : ToHtml (Option α) where
  toHtml
    | some a => ToHtml.toHtml a
    | none => .empty

/-- What may be written as `name={value}` in a template's attributes. -/
class ToAttr (α : Type) where
  /-- The attributes for a name and a value: usually one, none for a `false` flag. -/
  toAttr : String → α → List Html.Attr

instance : ToAttr String := ⟨fun name v => [⟨name, some v⟩]⟩
/-- Joined with spaces, as a class list is. -/
instance : ToAttr (List String) := ⟨fun name v => [⟨name, some (" ".intercalate v)⟩]⟩
instance : ToAttr Nat := ⟨fun name v => [⟨name, some (toString v)⟩]⟩
instance : ToAttr Int := ⟨fun name v => [⟨name, some (toString v)⟩]⟩
instance : ToAttr Int64 := ⟨fun name v => [⟨name, some (toString v.toInt)⟩]⟩
instance : ToAttr Bool := ⟨fun name v => if v then [⟨name, none⟩] else []⟩
instance {α : Type} [ToAttr α] : ToAttr (Option α) where
  toAttr name
    | some v => ToAttr.toAttr name v
    | none => []

end Lanes
