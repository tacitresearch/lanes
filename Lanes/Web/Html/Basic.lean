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

Use it for views (written with `Lanes.Web.Html.Syntax`), element ids (`Html.Id`, declared once and
used by name), and `Html.render`/`Html.document` where a page becomes text; `Response.view` does
that for a handler. Instead of: markup in a `String`, or an id written as text in two places.
-/

@[expose] public section

namespace Lanes

/-- A value of `none` renders as a bare name, such as `disabled`. -/
structure Html.Attr where
  name : String
  value : Option String := none
  deriving DecidableEq, Repr, Hashable

/-- Elements that may carry escaped raw text through `Html.raw`. -/
inductive Html.RawTag where
  | script
  | style
  | noscript
  deriving DecidableEq, Repr, Hashable

def Html.RawTag.name : Html.RawTag → String
  | .script => "script"
  | .style => "style"
  | .noscript => "noscript"

inductive Html where
  /-- It is escaped when rendered. -/
  | text (s : String)
  | element (tag : String) (attrs : List Html.Attr) (children : List Html)
  /-- Raw-text element (`<script>`, `<style>`, `<noscript>`) whose body is escaped against
  closing-tag breakout (`</tag` → `<\/tag`) when rendered. -/
  | raw (tag : Html.RawTag) (attrs : List Html.Attr) (body : String)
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

private def needsEscape (c : Char) : Bool :=
  c == '&' || c == '<' || c == '>' || c == '"' || c == '\''

private def pushEscapedChar (acc : String) (c : Char) : String :=
  match c with
  | '&' => acc ++ "&amp;"
  | '<' => acc ++ "&lt;"
  | '>' => acc ++ "&gt;"
  | '"' => acc ++ "&quot;"
  | '\'' => acc ++ "&#39;"
  | c => acc.push c

/-- Append escaped `s` directly onto `acc` without intermediate `List Char` allocation. -/
private def escapeTo (acc : String) (s : String) : String :=
  if s.contains needsEscape then s.foldl pushEscapedChar acc else acc ++ s

/-- Escape text for use as HTML text or inside a quoted attribute value. This is the only way
text enters rendered markup. -/
@[no_expose] def escape (s : String) : String :=
  escapeTo "" s

private theorem pushEscapedChar_toList (acc : String) (c : Char) :
    (pushEscapedChar acc c).toList = acc.toList ++ escapeChar c := by
  unfold pushEscapedChar escapeChar
  split <;> simp [String.toList_push]

private theorem foldl_pushEscapedChar (cs : List Char) (acc : String) :
    (cs.foldl pushEscapedChar acc).toList = acc.toList ++ cs.flatMap escapeChar := by
  induction cs generalizing acc with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, List.flatMap_cons, ih, pushEscapedChar_toList, List.append_assoc]

private theorem flatMap_escapeChar_of_not_needs {cs : List Char}
    (h : ∀ c ∈ cs, needsEscape c = false) : cs.flatMap escapeChar = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := h c (by simp)
    have hcs := ih fun d hd => h d (by simp [hd])
    have hesc : escapeChar c = [c] := by
      simp only [needsEscape, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hc
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
      unfold escapeChar
      split <;> simp_all
    simp [List.flatMap_cons, hesc, hcs]

private theorem escapeTo_eq (acc s : String) :
    escapeTo acc s = acc ++ String.ofList (s.toList.flatMap escapeChar) := by
  apply String.ext
  unfold escapeTo
  split
  · rw [String.foldl_eq_foldl_toList, foldl_pushEscapedChar, String.toList_append,
      String.toList_ofList]
  · rename_i h
    rw [String.contains_bool_eq] at h
    simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at h
    rw [flatMap_escapeChar_of_not_needs h, String.ofList_toList]

theorem escape_eq (s : String) : escape s = String.ofList (s.toList.flatMap escapeChar) := by
  simpa [escape] using escapeTo_eq "" s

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
  rw [escape_eq, String.toList_ofList, List.mem_flatMap] at h
  obtain ⟨c, _, hc⟩ := h
  exact escapeChar_safe hc

def nameChar (c : Char) : Bool :=
  c.isAlphanum || c == '-' || c == '_' || c == ':' || c == '.'

/-- Keep only the characters allowed in a tag or attribute name. Names come from templates, but
a name built at run time must not be able to inject markup either. -/
def safeName (name : String) : String :=
  if name.contains (!nameChar ·) then
    name.foldl (fun acc c => if nameChar c then acc.push c else acc) ""
  else name

private theorem foldl_safeName (cs : List Char) (acc : String) :
    (cs.foldl (fun acc c => if nameChar c then acc.push c else acc) acc).toList
      = acc.toList ++ cs.filter nameChar := by
  induction cs generalizing acc with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, List.filter_cons]
    cases hc : nameChar c <;> simp [ih, String.toList_push]

theorem safeName_eq (name : String) : safeName name = String.ofList (name.toList.filter nameChar) := by
  apply String.ext
  unfold safeName
  split
  · rw [String.foldl_eq_foldl_toList, foldl_safeName, String.toList_ofList]
    simp
  · rename_i h
    rw [String.contains_bool_eq] at h
    simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true, Bool.not_eq_false'] at h
    rw [List.filter_eq_self.mpr h, String.toList_ofList]

def voidTags : List String :=
  ["area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "source", "track",
   "wbr"]

/-- Elements whose content is raw text (HTML5 RAWTEXT): browsers do not decode character
references inside them, so `Html.element` renders them without children. Use `Html.raw` (or
`Html.rawScript`, `Html.scriptJson`, `Html.jsonLd`, `Html.rawStyle`, `Html.noscript`) to emit
escaped raw-text content safely. -/
def rawTextTags : List String :=
  ["script", "style", "iframe", "noscript", "xmp", "noembed", "noframes", "plaintext"]

/-- Elements whose content is escapable raw text (HTML5 RCDATA): browsers decode character
references inside them but do not parse child elements, so only text children render. -/
def rcdataTags : List String :=
  ["textarea", "title"]

/-- Elements whose subtree enters HTML5 foreign content (`<svg>`, `<math>`), where `<script>` and
`<style>` parse child markup rather than HTML5 RAWTEXT; `.raw` nodes inside them are omitted. -/
def foreignTags : List String :=
  ["svg", "math"]

def urlAttrs : List String :=
  ["href", "src", "action", "formaction", "xlink:href", "data", "poster", "ping", "cite",
    "background", "longdesc", "dynsrc", "lowsrc",
    "hx-get", "hx-post", "hx-put", "hx-patch", "hx-delete",
    "data-hx-get", "data-hx-post", "data-hx-put", "data-hx-patch", "data-hx-delete"]

/-- Attributes whose value a browser or htmx executes as HTML or script (`srcdoc`, `on*`,
`hx-on`, `hx-on:*`, `hx-on-*`, `data-hx-on`, `data-hx-on:*`, `data-hx-on-*`, `hx-vals`,
`data-hx-vals`, `hx-headers`, and `data-hx-headers`). -/
def blockedAttr (name : String) : Bool :=
  let lo := name.toLower
  lo == "srcdoc" || lo.startsWith "on"
    || lo == "hx-on" || lo.startsWith "hx-on:" || lo.startsWith "hx-on-"
    || lo == "data-hx-on" || lo.startsWith "data-hx-on:" || lo.startsWith "data-hx-on-"
    || lo == "hx-vals" || lo == "data-hx-vals"
    || lo == "hx-headers" || lo == "data-hx-headers"

/-- Whether an attribute's value carries executable JS (htmx `[expr]` trigger filters in
`hx-trigger` / `data-hx-trigger`). Typed `Hx.trigger` strips `[` and `]` so it always passes. -/
def blockedAttrVal (name : String) (value : Option String) : Bool :=
  let lo := name.toLower
  (lo == "hx-trigger" || lo == "data-hx-trigger")
    && value.any (·.contains fun c => c == '[' || c == ']')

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

private def isAsciiWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0c'

private def skipSrcsetDescriptor (parens : Nat) : List Char → List Char
  | [] => []
  | ',' :: rest => if parens == 0 then rest else skipSrcsetDescriptor parens rest
  | '(' :: rest => skipSrcsetDescriptor (parens + 1) rest
  | ')' :: rest => skipSrcsetDescriptor (parens - 1) rest
  | _ :: rest => skipSrcsetDescriptor parens rest

private def srcsetUrls : Nat → List Char → List String → List String
  | 0, _, acc => acc.reverse
  | _, [], acc => acc.reverse
  | fuel + 1, cs, acc =>
    match cs.dropWhile fun c => isAsciiWs c || c == ',' with
    | [] => acc.reverse
    | c :: rest =>
      let urlChars := c :: rest.takeWhile (!isAsciiWs ·)
      let afterUrl := rest.dropWhile (!isAsciiWs ·)
      let rev := urlChars.reverse
      if rev.head? == some ',' then
        let trimmed := (rev.dropWhile (· == ',')).reverse
        srcsetUrls fuel afterUrl (String.ofList trimmed :: acc)
      else
        let afterDesc := skipSrcsetDescriptor 0 (afterUrl.dropWhile isAsciiWs)
        srcsetUrls fuel afterDesc (String.ofList urlChars :: acc)

/-- Check every image candidate URL in a `srcset` / `imagesrcset` attribute against `safeUrl`. -/
@[no_expose] def safeSrcset (value : String) : String :=
  let cs := value.toList
  if (srcsetUrls cs.length cs []).all (fun u => safeUrl u == u) then value else blockedUrl

private def splitWsAux : Nat → List Char → List String → List String
  | 0, _, acc => acc.reverse
  | _, [], acc => acc.reverse
  | fuel + 1, cs, acc =>
    match cs.dropWhile isAsciiWs with
    | [] => acc.reverse
    | c :: rest =>
      let tok := c :: rest.takeWhile (!isAsciiWs ·)
      let after := rest.dropWhile (!isAsciiWs ·)
      splitWsAux fuel after (String.ofList tok :: acc)

/-- Check every whitespace-separated URL (such as `ping`) against `safeUrl`. -/
@[no_expose] def safeUrlList (value : String) : String :=
  let cs := value.toList
  if (splitWsAux cs.length cs []).all (fun u => safeUrl u == u) then value else blockedUrl

/-- The value an attribute named `name` is given: URL, `srcset`, and `ping` attributes go through
`safeUrl`, `safeSrcset`, and `safeUrlList`. -/
def Attr.shown (name value : String) : String :=
  let lo := name.toLower
  if lo == "srcset" || lo == "imagesrcset" then safeSrcset value
  else if lo == "ping" then safeUrlList value
  else if urlAttrs.contains lo then safeUrl value
  else value

/-- Append `a` rendered onto `acc`. Attributes whose name keeps no character or is blocked
(`srcdoc`, `on*`, `hx-on*`, `hx-vals`, `hx-headers`, or `hx-trigger` carrying `[expr]`) are
omitted. -/
private def Attr.renderTo (acc : String) (a : Attr) : String :=
  let name := safeName a.name
  if name.isEmpty || blockedAttr name || blockedAttrVal name a.value then acc
  else
    let acc := acc.push ' ' ++ name
    match a.value with
    | some v => (escapeTo (acc ++ "=\"") (Attr.shown name v)).push '"'
    | none => acc

/-- An attribute whose name keeps no character or is blocked (`srcdoc`, `on*`, `hx-on:*`,
`hx-on-*`) is left out. -/
@[no_expose] def Attr.render (a : Attr) : String :=
  a.renderTo ""

private theorem Attr.renderTo_eq (acc : String) (a : Attr) : a.renderTo acc = acc ++ a.render := by
  unfold Attr.render Attr.renderTo
  dsimp only
  split
  · simp
  · cases a.value with
    | none =>
      apply String.ext
      simp [String.toList_push, List.append_assoc]
    | some v =>
      dsimp only
      rw [escapeTo_eq, escapeTo_eq]
      apply String.ext
      simp [String.toList_push, List.append_assoc]

/-- Whether a name can start a tag: the HTML tokenizer reads `<` before anything but a letter
as text. -/
def isTagName (name : String) : Bool :=
  name.toList.head?.any Char.isAlpha

def startTag (tag attrs : String) : String :=
  "<" ++ tag ++ attrs ++ ">"

def endTag (tag : String) : String :=
  "</" ++ tag ++ ">"

private def startTagTo (acc : String) (tag : String) (attrs : List Attr) : String :=
  (attrs.foldl Attr.renderTo (acc.push '<' ++ tag)).push '>'

private def endTagTo (acc : String) (tag : String) : String :=
  (acc ++ "</" ++ tag).push '>'

private theorem foldl_attr_renderTo (attrs : List Attr) (acc : String) :
    attrs.foldl Attr.renderTo acc = acc ++ String.join (attrs.map Attr.render) := by
  induction attrs generalizing acc with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.map_cons, String.join_cons, Attr.renderTo_eq, ih]
    apply String.ext
    simp [List.append_assoc]

private theorem startTagTo_eq (acc tag : String) (attrs : List Attr) :
    startTagTo acc tag attrs = acc ++ startTag tag (String.join (attrs.map Attr.render)) := by
  unfold startTagTo startTag
  rw [foldl_attr_renderTo]
  apply String.ext
  simp [String.toList_push, List.append_assoc]

private theorem endTagTo_eq (acc tag : String) : endTagTo acc tag = acc ++ endTag tag := by
  unfold endTagTo endTag
  apply String.ext
  simp [String.toList_push, List.append_assoc]

def matchesTagPrefix : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | t :: ts, c :: cs => c.toLower == t && matchesTagPrefix ts cs

def isCommentOpen : List Char → Bool
  | '!' :: '-' :: '-' :: _ => true
  | _ => false

def escapeRawChars (tag : List Char) : List Char → List Char
  | [] => []
  | c :: rest =>
    if c == '<' then
      match rest with
      | [] => ['<']
      | d :: r =>
        if d == '/' && matchesTagPrefix tag r then '<' :: '\\' :: '/' :: escapeRawChars tag r
        else if isCommentOpen (d :: r) then '<' :: '\\' :: '!' :: escapeRawChars tag r
        else '<' :: escapeRawChars tag (d :: r)
    else c :: escapeRawChars tag rest

private def pushEscapeRaw (tag : List Char) : List Char → String → String
  | [], acc => acc
  | c :: rest, acc =>
    if c == '<' then
      match rest with
      | [] => acc.push '<'
      | d :: r =>
        if d == '/' && matchesTagPrefix tag r then
          pushEscapeRaw tag r (((acc.push '<').push '\\').push '/')
        else if isCommentOpen (d :: r) then
          pushEscapeRaw tag r (((acc.push '<').push '\\').push '!')
        else
          pushEscapeRaw tag (d :: r) (acc.push '<')
    else pushEscapeRaw tag rest (acc.push c)

private theorem pushEscapeRaw_toList (tag : List Char) :
    ∀ (cs : List Char) (acc : String),
      (pushEscapeRaw tag cs acc).toList = acc.toList ++ escapeRawChars tag cs
  | [], acc => by simp [pushEscapeRaw.eq_def, escapeRawChars.eq_def]
  | c :: rest, acc => by
    rw [pushEscapeRaw.eq_def, escapeRawChars.eq_def]
    dsimp only
    split
    · cases rest with
      | nil => simp [String.toList_push]
      | cons d r =>
        dsimp only
        split
        · rw [pushEscapeRaw_toList]
          simp [String.toList_push, List.append_assoc]
        · split
          · rw [pushEscapeRaw_toList]
            simp [String.toList_push, List.append_assoc]
          · rw [pushEscapeRaw_toList]
            simp [String.toList_push, List.append_assoc]
    · rw [pushEscapeRaw_toList]
      simp [String.toList_push, List.append_assoc]

private theorem escapeRawChars_of_no_lt (tag : List Char) :
    ∀ {cs : List Char}, (∀ c ∈ cs, c ≠ '<') → escapeRawChars tag cs = cs
  | [], _ => by rw [escapeRawChars.eq_def]
  | c :: rest, h => by
    have hne : (c == '<') = false := beq_false_of_ne (h c (by simp))
    have hrest : escapeRawChars tag rest = rest :=
      escapeRawChars_of_no_lt tag (fun d hd => h d (List.mem_cons_of_mem c hd))
    rw [escapeRawChars.eq_def]
    simp [hne, hrest]

/-- Append raw-text content onto `acc`, escaping every case-insensitive `</tag` as `<\/tag` and
every `<!--` as `<\!--` so it cannot close its enclosing element early or enter HTML5's
script-data-escaped state. -/
private def escapeRawTo (acc : String) (tag s : String) : String :=
  if s.contains (· == '<') then pushEscapeRaw tag.toList s.toList acc else acc ++ s

@[no_expose] def escapeRaw (tag s : String) : String :=
  escapeRawTo "" tag s

private theorem escapeRawTo_eq (acc tag s : String) :
    escapeRawTo acc tag s = acc ++ String.ofList (escapeRawChars tag.toList s.toList) := by
  apply String.ext
  unfold escapeRawTo
  split
  · rw [pushEscapeRaw_toList, String.toList_append, String.toList_ofList]
  · rename_i h
    rw [String.contains_bool_eq] at h
    simp only [List.any_eq_true, not_exists, not_and, beq_iff_eq] at h
    rw [escapeRawChars_of_no_lt tag.toList h, String.ofList_toList]

theorem escapeRaw_eq (tag s : String) :
    escapeRaw tag s = String.ofList (escapeRawChars tag.toList s.toList) := by
  simpa [escapeRaw] using escapeRawTo_eq "" tag s

private def pushJsonScriptChar (acc : String) (c : Char) : String :=
  match c with
  | '<' => acc ++ "\\u003c"
  | '>' => acc ++ "\\u003e"
  | '&' => acc ++ "\\u0026"
  | c => acc.push c

/-- Escape `<`, `>`, and `&` in JSON as `\u003c`, `\u003e`, `\u0026` so JSON embedded in
`<script type="application/json">` or JSON-LD cannot contain `</script`, `<!--`, or `<script`. -/
private def escapeJsonForScript (s : String) : String :=
  if s.contains (fun c => c == '<' || c == '>' || c == '&') then s.foldl pushJsonScriptChar "" else s

mutual

@[no_expose] def renderTextTo (acc : String) : Html → String
  | .text s => escapeTo acc s
  | .element .. => acc
  | .raw .. => acc
  | .fragment children => renderTextAllTo acc children

@[no_expose] def renderTextAllTo (acc : String) : List Html → String
  | [] => acc
  | node :: nodes => renderTextAllTo (renderTextTo acc node) nodes

/-- An element whose name is no tag name renders as its children. Inside `<svg>` or `<math>`
(`inForeign = true`), `.raw` nodes are omitted because HTML5 foreign content does not apply
RAWTEXT rules to `<script>` or `<style>`. -/
@[no_expose] def renderToGo (inForeign : Bool) (acc : String) : Html → String
  | .text s => escapeTo acc s
  | .element tag attrs children =>
    let tag := safeName tag
    let lo := tag.toLower
    if !isTagName tag then renderAllToGo inForeign acc children
    else if voidTags.contains lo then startTagTo acc tag attrs
    else if rawTextTags.contains lo then endTagTo (startTagTo acc tag attrs) tag
    else if rcdataTags.contains lo then
      endTagTo (renderTextAllTo (startTagTo acc tag attrs) children) tag
    else
      let childForeign := inForeign || foreignTags.contains lo
      endTagTo (renderAllToGo childForeign (startTagTo acc tag attrs) children) tag
  | .raw kind attrs body =>
    if inForeign then acc
    else
      let tag := kind.name
      endTagTo (escapeRawTo (startTagTo acc tag attrs) tag body) tag
  | .fragment children => renderAllToGo inForeign acc children

@[no_expose] def renderAllToGo (inForeign : Bool) (acc : String) : List Html → String
  | [] => acc
  | node :: nodes => renderAllToGo inForeign (renderToGo inForeign acc node) nodes

end

def renderTo (acc : String) (h : Html) : String := renderToGo false acc h

def renderAllTo (acc : String) (hs : List Html) : String := renderAllToGo false acc hs

def renderText (h : Html) : String := renderTextTo "" h

def renderTextAll (hs : List Html) : String := renderTextAllTo "" hs

def renderGo (inForeign : Bool) (h : Html) : String := renderToGo inForeign "" h

def renderAllGo (inForeign : Bool) (hs : List Html) : String := renderAllToGo inForeign "" hs

def render (h : Html) : String := renderGo false h

def renderAll (hs : List Html) : String := renderAllGo false hs

mutual

theorem renderTextTo_eq (acc : String) : ∀ h : Html, renderTextTo acc h = acc ++ renderText h
  | .text s => by
    simp only [renderText, renderTextTo, escapeTo_eq]
    apply String.ext
    simp
  | .element .. => by simp [renderText, renderTextTo]
  | .raw .. => by simp [renderText, renderTextTo]
  | .fragment children => by
    simp only [renderText, renderTextTo]
    exact renderTextAllTo_eq acc children

theorem renderTextAllTo_eq (acc : String) :
    ∀ hs : List Html, renderTextAllTo acc hs = acc ++ renderTextAll hs
  | [] => by simp [renderTextAll, renderTextAllTo]
  | node :: nodes => by
    simp only [renderTextAll, renderTextAllTo]
    rw [renderTextAllTo_eq (renderTextTo acc node) nodes, renderTextTo_eq acc node,
      renderTextAllTo_eq (renderTextTo "" node) nodes, renderTextTo_eq "" node]
    apply String.ext
    simp [List.append_assoc]

theorem renderToGo_eq (inForeign : Bool) (acc : String) :
    ∀ h : Html, renderToGo inForeign acc h = acc ++ renderGo inForeign h
  | .text s => by
    simp only [renderGo, renderToGo, escapeTo_eq]
    apply String.ext
    simp
  | .element tag attrs children => by
    simp only [renderGo, renderToGo]
    split
    · exact renderAllToGo_eq inForeign acc children
    split
    · rw [startTagTo_eq acc, startTagTo_eq ""]
      apply String.ext
      simp
    split
    · rw [endTagTo_eq, startTagTo_eq acc, endTagTo_eq, startTagTo_eq ""]
      apply String.ext
      simp [List.append_assoc]
    split
    · rw [endTagTo_eq, renderTextAllTo_eq, startTagTo_eq acc,
        endTagTo_eq, renderTextAllTo_eq, startTagTo_eq ""]
      apply String.ext
      simp [List.append_assoc]
    · rw [endTagTo_eq, renderAllToGo_eq, startTagTo_eq acc,
        endTagTo_eq, renderAllToGo_eq, startTagTo_eq ""]
      apply String.ext
      simp [List.append_assoc]
  | .raw kind attrs body => by
    simp only [renderGo, renderToGo]
    split
    · simp
    · rw [endTagTo_eq, escapeRawTo_eq, startTagTo_eq acc,
        endTagTo_eq, escapeRawTo_eq, startTagTo_eq ""]
      apply String.ext
      simp [List.append_assoc]
  | .fragment children => by
    simp only [renderGo, renderToGo]
    exact renderAllToGo_eq inForeign acc children

theorem renderAllToGo_eq (inForeign : Bool) (acc : String) :
    ∀ hs : List Html, renderAllToGo inForeign acc hs = acc ++ renderAllGo inForeign hs
  | [] => by simp [renderAllGo, renderAllToGo]
  | node :: nodes => by
    simp only [renderAllGo, renderAllToGo]
    rw [renderAllToGo_eq inForeign (renderToGo inForeign acc node) nodes,
      renderToGo_eq inForeign acc node,
      renderAllToGo_eq inForeign (renderToGo inForeign "" node) nodes,
      renderToGo_eq inForeign "" node]
    apply String.ext
    simp [List.append_assoc]

end

theorem renderTo_eq (acc : String) (h : Html) : renderTo acc h = acc ++ render h :=
  renderToGo_eq false acc h

theorem renderAllTo_eq (acc : String) (hs : List Html) : renderAllTo acc hs = acc ++ renderAll hs :=
  renderAllToGo_eq false acc hs

theorem renderTextAll_cons (node : Html) (nodes : List Html) :
    renderTextAll (node :: nodes) = renderText node ++ renderTextAll nodes := by
  simp only [renderTextAll, renderTextAllTo, renderText]
  exact renderTextAllTo_eq (renderTextTo "" node) nodes

theorem renderAllGo_cons (inForeign : Bool) (node : Html) (nodes : List Html) :
    renderAllGo inForeign (node :: nodes) =
      renderGo inForeign node ++ renderAllGo inForeign nodes := by
  simp only [renderAllGo, renderAllToGo, renderGo]
  exact renderAllToGo_eq inForeign (renderToGo inForeign "" node) nodes

theorem renderAll_cons (node : Html) (nodes : List Html) :
    renderAll (node :: nodes) = render node ++ renderAll nodes :=
  renderAllGo_cons false node nodes

/-- Emit an inline `<script>` whose body is escaped against `</script` closing-tag breakout. -/
def rawScript (body : String) (attrs : List Attr := []) : Html :=
  .raw .script attrs body

/-- Emit a CSP-nonced inline `<script nonce="...">`. -/
def scriptNonce (nonce body : String) (attrs : List Attr := []) : Html :=
  .raw .script (⟨"nonce", some nonce⟩ :: attrs) body

/-- Emit `<script type="application/json">` with `<`, `>`, `&` JSON-escaped as `\u003c` etc. -/
@[no_expose] def scriptJson (json : String) (attrs : List Attr := []) : Html :=
  .raw .script (⟨"type", some "application/json"⟩ :: attrs) (escapeJsonForScript json)

/-- Emit `<script type="application/ld+json">` with `<`, `>`, `&` JSON-escaped as `\u003c` etc. -/
@[no_expose] def jsonLd (json : String) (attrs : List Attr := []) : Html :=
  .raw .script (⟨"type", some "application/ld+json"⟩ :: attrs) (escapeJsonForScript json)

/-- Emit an inline `<style>` whose body is escaped against `</style` closing-tag breakout. -/
def rawStyle (css : String) (attrs : List Attr := []) : Html :=
  .raw .style attrs css

/-- Emit a CSP-nonced inline `<style nonce="...">`. -/
def styleNonce (nonce css : String) (attrs : List Attr := []) : Html :=
  .raw .style (⟨"nonce", some nonce⟩ :: attrs) css

/-- Emit `<noscript>` with raw HTML body escaped against `</noscript` closing-tag breakout. -/
def rawNoscript (body : String) (attrs : List Attr := []) : Html :=
  .raw .noscript attrs body

/-- Emit `<noscript>` containing safely rendered `Html` fallback children. -/
def noscript (children : List Html) (attrs : List Attr := []) : Html :=
  .raw .noscript attrs (renderAll children)

/-- The names whose condition holds: `class={classes [("btn", true), ("active", isActive)]}`. -/
def classes (names : List (String × Bool)) : List String :=
  names.filterMap fun (name, on) => if on then some name else none

def document (page : Html) : String :=
  renderTo "<!DOCTYPE html>" page

/-- A character an id may hold: one a CSS selector `#id` reads as written. -/
def Id.char (c : Char) : Bool :=
  c.isAlphanum || c == '-' || c == '_'

/-- Whether `name` may be an `Html.Id`: a letter, then letters, digits, `-` and `_`. -/
def Id.isName (name : String) : Bool :=
  match name.toList with
  | c :: cs => c.isAlpha && cs.all Id.char
  | [] => false

/-- The id of an element: declared once, `def counterId : Html.Id := .lit "counter"`, and used by
name wherever the element is named: `id={counterId}` on a tag, `<Form id={…}>`, `<Live id={…}>`,
`Hx.target (.id counterId)`. Renaming it renames every use. It is a letter, then letters,
digits, `-` and `_`, so `#name` is a CSS selector that names it as written. -/
structure Id where
  name : String
  checked : Id.isName name = true
  deriving DecidableEq, Repr

/-- The id `name`, checked when it is compiled: `.lit "counter"`. -/
def Id.lit (name : String) (h : Id.isName name = true := by decide) : Id := ⟨name, h⟩

theorem Id.isName_append {a : String} (b : List Char) (ha : Id.isName a = true)
    (hb : b.all Id.char = true) : Id.isName (a ++ String.ofList b) = true := by
  unfold Id.isName at ha ⊢
  rw [String.toList_append, String.toList_ofList]
  split at ha
  · next c cs h =>
    rw [h]
    simp only [List.cons_append, Bool.and_eq_true, List.all_append] at ha ⊢
    exact ⟨ha.1, ha.2, hb⟩
  · simp at ha

/-- The id of one of a list of elements, by its key: `lineId.index 3` is `line-3`. -/
def Id.index (base : Id) (n : Int) : Id :=
  -- `toString n` is digits and `-`, which the filter keeps: it only shows the kernel so.
  ⟨base.name ++ String.ofList ('-' :: (toString n).toList.filter Id.char),
    Id.isName_append _ base.checked (List.all_eq_true.mpr fun c hc => by
      rcases List.mem_cons.mp hc with rfl | hc
      · decide
      · exact (List.mem_filter.mp hc).2)⟩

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
/-- An id as the value of an attribute that names an element, such as `for` or `aria-controls`. -/
instance : ToAttr Html.Id := ⟨fun name v => [⟨name, some v.name⟩]⟩

/-- What a template's `id={…}` takes: an `Html.Id`, or an `Option Html.Id`, none of which renders
no `id`. -/
class Html.IdAttr (α : Type) where
  toAttr : String → α → List Html.Attr

instance : Html.IdAttr Html.Id := ⟨ToAttr.toAttr⟩
instance : Html.IdAttr (Option Html.Id) := ⟨fun name v => (v.map fun i => ⟨name, some i.name⟩).toList⟩
instance {α : Type} [ToAttr α] : ToAttr (Option α) where
  toAttr name
    | some v => ToAttr.toAttr name v
    | none => []

end Lanes
