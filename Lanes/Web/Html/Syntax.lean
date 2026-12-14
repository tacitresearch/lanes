/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Html.Basic
meta import Lanes.Web.Html.Basic

/-!
# Template syntax

HTML written inside Lean, checked by the Lean compiler. The syntax is scoped: a view file turns
it on with `open scoped Lanes.Html`, and code elsewhere is not affected by it.

The syntax is a macro, so there is no generate step and no second language server: errors point
at the template line, and hover and go-to-definition work inside templates.

- A lowercase tag is an element. An uppercase tag is a component, that is a Lean function
  returning `Html`: attributes become named arguments and children become the `children`
  argument.
- Text is a string literal: `<p>"Hello"</p>`. It is escaped when rendered.
- `{term}` splices a Lean term as a child (any `ToHtml` type) or as an attribute value (any
  `ToAttr` type). A `Bool` attribute value adds or omits the attribute.
- `{term}` among the attributes splices a `List Html.Attr`, such as the `Hx` vocabulary gives.
- `id={term}` takes an `Html.Id`, or an `Option Html.Id` for an element that has one only
  sometimes (`id="…"` does not compile), on a tag and on a component, so an id is declared once
  and every element and selector that names it uses the declaration. `hx-target` and
  `hx-indicator` are written `{Hx.target …}` and `{Hx.indicator …}`.
- `<>…</>` is a fragment: several nodes with no element around them.
- Attribute names may contain hyphens (`hx-post`, `data-id`) and may be Lean keywords (`class`,
  `for`, `open`).
- A tag name follows its `<` with no space. With a space, `a < b` is a comparison as usual.
- `<script>` and `<style>` take no children: browsers do not decode escaped text inside them, so
  inline code would arrive broken. Load scripts and styles with `src` and `<link>`.

Use it for every view: a function into `Html` written as a template, with `<Form>`, `<Live>` and an
application's own components. Instead of: HTML built as a `String`, or a template file outside Lean.
-/

public section

namespace Lanes.Html

open Lean

declare_syntax_cat lanesNamePart
declare_syntax_cat lanesTagName
declare_syntax_cat lanesAttrName
declare_syntax_cat lanesAttr
declare_syntax_cat lanesChild
declare_syntax_cat lanesElem

scoped syntax rawIdent : lanesNamePart
scoped syntax num : lanesNamePart

scoped syntax rawIdent : lanesTagName
scoped syntax lanesTagName "-" lanesNamePart : lanesTagName

scoped syntax rawIdent : lanesAttrName
scoped syntax lanesAttrName "-" lanesNamePart : lanesAttrName
scoped syntax lanesAttrName ":" lanesNamePart : lanesAttrName
scoped syntax lanesAttrName "::" lanesNamePart : lanesAttrName
scoped syntax lanesAttrName "." lanesNamePart : lanesAttrName

scoped syntax lanesAttrName "=" str : lanesAttr
scoped syntax lanesAttrName "=" "{" term "}" : lanesAttr
scoped syntax lanesAttrName : lanesAttr
scoped syntax "{" term "}" : lanesAttr
/-- `<tag attrs/>`. No space is allowed between `<` and the tag name: that is what tells a tag
from a comparison such as `count < limit`. Hyphenated lowercase tags (`<my-widget>`, `<my-2>`) and
qualified component names (`<Ui.Card/>`) are both supported. -/
scoped syntax "<" noWs lanesTagName lanesAttr* "/>" : lanesElem
scoped syntax "<" noWs lanesTagName lanesAttr* ">" lanesChild* "</" lanesTagName ">" : lanesElem
scoped syntax "<>" lanesChild* "</>" : lanesElem
scoped syntax str : lanesChild
scoped syntax "{" term "}" : lanesChild
scoped syntax lanesElem : lanesChild
scoped syntax:max lanesElem : term

private meta def namePartText : Syntax → String
  | .node _ _ #[p] =>
    match p.isNatLit? with
    | some n => toString n
    | none => p.getId.toString
  | s =>
    match s.isNatLit? with
    | some n => toString n
    | none => s.getId.toString

private meta def attrName : Syntax → String
  | .node _ _ #[a, .atom _ sep, b] => attrName a ++ sep ++ namePartText b
  | .node _ _ #[a] => a.getId.toString
  | s => s.getId.toString

private meta def tagName : Syntax → String
  | .node _ _ #[a, .atom _ sep, b] => tagName a ++ sep ++ namePartText b
  | .node _ _ #[a] => a.getId.toString
  | s => s.getId.toString

private meta def plainTagIdent? : Syntax → Option Syntax
  | .node _ _ #[a] => some a
  | _ => none

private meta def checkAttrName (name : Syntax) : MacroM String := do
  let n := attrName name
  let s := safeName n
  if blockedAttr s then
    Macro.throwErrorAt name s!"attribute `{n}` is blocked because browsers or htmx execute it as HTML or script"
  let lo := s.toLower
  if lo == "hx-trigger" || lo == "data-hx-trigger" then
    Macro.throwErrorAt name s!"attribute `{n}` is blocked in templates because htmx evaluates `[expr]` filters as script; use `\{Hx.trigger [...]}` instead"
  let hxReqAttrs := ["hx-get", "hx-post", "hx-put", "hx-patch", "hx-delete",
    "data-hx-get", "data-hx-post", "data-hx-put", "data-hx-patch", "data-hx-delete"]
  if hxReqAttrs.contains lo then
    Macro.throwErrorAt name s!"attribute `{n}` is blocked in templates so route links stay typed; use `\{Hx.request route a}` instead"
  if lo == "hx-target" || lo == "data-hx-target" then
    Macro.throwErrorAt name s!"attribute `{n}` is blocked in templates so the element it names stays typed; use `\{Hx.target (.id someId)}` instead"
  if lo == "hx-indicator" || lo == "data-hx-indicator" then
    Macro.throwErrorAt name s!"attribute `{n}` is blocked in templates so the element it names stays typed; use `\{Hx.indicator someId}` instead"
  return n

/-- An `id` is an `Html.Id`, so a literal is refused where it is written. -/
private meta def idLiteral (at_ : Syntax) : MacroM α :=
  Macro.throwErrorAt at_ "an element id is an `Html.Id`, declared once and used by name: \
    `def counterId : Html.Id := .lit \"counter\"`, then `id={counterId}`"

private meta def isIdName (name : Syntax) : Bool :=
  (attrName name).toLower == "id"

private meta def expandAttr : Syntax → MacroM (TSyntax `term)
  | `(lanesAttr| $name:lanesAttrName = $v:str) => do
    let n ← checkAttrName name.raw
    if isIdName name.raw then idLiteral v
    `(Lanes.ToAttr.toAttr $(quote n) ($v : String))
  | `(lanesAttr| $name:lanesAttrName = { $v }) => do
    let n ← checkAttrName name.raw
    if isIdName name.raw then `(Lanes.Html.IdAttr.toAttr $(quote n) $v)
    else `(Lanes.ToAttr.toAttr $(quote n) $v)
  | `(lanesAttr| $name:lanesAttrName) => do
    let n ← checkAttrName name.raw
    if isIdName name.raw then idLiteral name
    `(Lanes.ToAttr.toAttr $(quote n) true)
  | `(lanesAttr| { $attrs }) => `(($attrs : List Lanes.Html.Attr))
  | _ => Macro.throwUnsupported

private meta def mkNamedArg (id : Ident) (v : TSyntax `term) : Syntax :=
  .node .none `Lean.Parser.Term.namedArgument
    #[.atom .none "(", id.raw, .atom .none ":=", v.raw, .atom .none ")"]

private meta def expandCompArg : Syntax → MacroM Syntax
  | `(lanesAttr| $name:lanesAttrName = $v:str) =>
    match name.raw with
    | .node _ _ #[id] => do
      if isIdName name.raw then idLiteral v
      pure (mkNamedArg ⟨id⟩ v)
    | _ => Macro.throwErrorAt name "a component argument needs a plain name, without hyphens, colons or dots"
  | `(lanesAttr| $name:lanesAttrName = { $v }) =>
    match name.raw with
    | .node _ _ #[id] => pure (mkNamedArg ⟨id⟩ v)
    | _ => Macro.throwErrorAt name "a component argument needs a plain name, without hyphens, colons or dots"
  | `(lanesAttr| $name:lanesAttrName) =>
    match name.raw with
    | .node _ _ #[id] => do
      if isIdName name.raw then idLiteral name
      pure (mkNamedArg ⟨id⟩ (← `(true)))
    | _ => Macro.throwErrorAt name "a component argument needs a plain name, without hyphens, colons or dots"
  | stx => Macro.throwErrorAt stx "a component argument needs a plain name, without hyphens, colons, dots or braces"

private meta def expandChild : Syntax → MacroM (TSyntax `term)
  | `(lanesChild| $s:str) => `(Lanes.Html.text $s)
  | `(lanesChild| { $t }) => `(Lanes.ToHtml.toHtml $t)
  | `(lanesChild| $e:lanesElem) => `($e:lanesElem)
  | _ => Macro.throwUnsupported

private meta def componentIdent? (tag : Syntax) : Option Syntax :=
  match plainTagIdent? tag with
  | some id =>
    match id.getId with
    | .str _ s => if s.toList.head?.any Char.isUpper then some id else none
    | _ => none
  | none => none

private meta def isDottedTag : Syntax → Bool
  | .node _ _ #[a, _, _] => isDottedTag a
  | .node _ _ #[a] =>
    match a.getId with
    | .str (.str ..) _ => true
    | _ => false
  | _ => false

private meta def expandTag (tag : Syntax) (attrs : Array (TSyntax `lanesAttr))
    (children : Array (TSyntax `lanesChild)) : MacroM (TSyntax `term) := do
  let openName := tagName tag
  let comp? := componentIdent? tag
  if comp?.isNone && isDottedTag tag then
    Macro.throwErrorAt tag s!"invalid HTML tag name <{openName}>: dotted names are only allowed for uppercase components"
  if comp?.isNone && voidTags.contains openName.toLower && !children.isEmpty then
    Macro.throwErrorAt tag s!"<{openName}> is a void element and cannot have children"
  if comp?.isNone && rawTextTags.contains openName.toLower && !children.isEmpty then
    Macro.throwErrorAt tag s!"<{openName}> takes no children here: text inside it is not \
      decoded by browsers, so inline code would arrive broken. Load it from a file instead."
  let children ← children.mapM (expandChild ·.raw)
  if let some id := comp? then
    let mut compArgs : Array Syntax := #[]
    let mut spreads : Array (TSyntax `term) := #[]
    for a in attrs do
      match a.raw with
      | `(lanesAttr| { $xs }) =>
        spreads := spreads.push (← `(($xs : List Lanes.Html.Attr)))
      | raw =>
        compArgs := compArgs.push (← expandCompArg raw)
    match spreads.toList with
    | [] => pure ()
    | [s] => compArgs := compArgs.push (mkNamedArg (mkIdent `attrs) s)
    | _ => compArgs := compArgs.push (mkNamedArg (mkIdent `attrs) (← `(List.flatten [$spreads,*])))
    if !children.isEmpty then
      compArgs := compArgs.push (mkNamedArg (mkIdent `children) (← `([$children,*])))
    let app : TSyntax `term :=
      if compArgs.isEmpty then ⟨id⟩
      else ⟨.node .none `Lean.Parser.Term.app #[id, .node .none `null compArgs]⟩
    `(($app : Lanes.Html))
  else
    let attrs ← attrs.mapM (expandAttr ·.raw)
    `(Lanes.Html.element $(quote openName) (List.flatten [$attrs,*]) [$children,*])

private meta def expandElem : Syntax → MacroM (TSyntax `term)
  | `(lanesElem| <> $children* </>) => do
    let children ← children.mapM (expandChild ·.raw)
    `(Lanes.Html.fragment [$children,*])
  | `(lanesElem| <$tag:lanesTagName $attrs* />) =>
    expandTag tag.raw attrs #[]
  | `(lanesElem| <$tag:lanesTagName $attrs* > $children* </ $close:lanesTagName >) => do
    let openName := tagName tag.raw
    let closeName := tagName close.raw
    if openName != closeName then
      Macro.throwErrorAt close s!"expected </{openName}> to close <{openName}>"
    expandTag tag.raw attrs children
  | _ => Macro.throwUnsupported

macro_rules
  | `($e:lanesElem) => expandElem e

end Lanes.Html
