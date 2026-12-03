/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Html.Basic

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
- `<>…</>` is a fragment: several nodes with no element around them.
- Attribute names may contain hyphens (`hx-post`, `data-id`) and may be Lean keywords (`class`,
  `for`, `open`).
- A tag name follows its `<` with no space. With a space, `a < b` is a comparison as usual.
- `<script>` and `<style>` take no children: browsers do not decode escaped text inside them, so
  inline code would arrive broken. Load scripts and styles with `src` and `<link>`.
-/

public section

namespace Lanes.Html

open Lean

declare_syntax_cat lanesAttrName
declare_syntax_cat lanesAttr
declare_syntax_cat lanesChild
declare_syntax_cat lanesElem

scoped syntax rawIdent : lanesAttrName
scoped syntax lanesAttrName "-" rawIdent : lanesAttrName
scoped syntax lanesAttrName ":" rawIdent : lanesAttrName

scoped syntax lanesAttrName "=" str : lanesAttr
scoped syntax lanesAttrName "=" "{" term "}" : lanesAttr
scoped syntax lanesAttrName : lanesAttr
scoped syntax "{" term "}" : lanesAttr
/-- `<tag attrs/>`. No space is allowed between `<` and the tag name: that is what tells a tag
from a comparison such as `count < limit`. Hyphenated lowercase tags (`<my-widget>`) and
qualified component names (`<Ui.Card/>`) are both supported. -/
scoped syntax "<" noWs sepBy1(rawIdent, "-") lanesAttr* "/>" : lanesElem
scoped syntax "<" noWs sepBy1(rawIdent, "-") lanesAttr* ">" lanesChild* "</" sepBy1(rawIdent, "-") ">" : lanesElem
scoped syntax "<>" lanesChild* "</>" : lanesElem
scoped syntax str : lanesChild
scoped syntax "{" term "}" : lanesChild
scoped syntax lanesElem : lanesChild
scoped syntax:max lanesElem : term

private meta def attrName : Syntax → String
  | .node _ _ #[a, .atom _ sep, b] => attrName a ++ sep ++ b.getId.toString
  | .node _ _ #[a] => a.getId.toString
  | s => s.getId.toString

private meta def tagName (parts : Array Syntax) : String :=
  "-".intercalate (parts.toList.map fun p => p.getId.toString)

private meta def expandAttr : Syntax → MacroM (TSyntax `term)
  | `(lanesAttr| $name:lanesAttrName = $v:str) =>
    `(Lanes.ToAttr.toAttr $(quote (attrName name)) ($v : String))
  | `(lanesAttr| $name:lanesAttrName = { $v }) =>
    `(Lanes.ToAttr.toAttr $(quote (attrName name)) $v)
  | `(lanesAttr| $name:lanesAttrName) =>
    `(Lanes.ToAttr.toAttr $(quote (attrName name)) true)
  | `(lanesAttr| { $attrs }) => `(($attrs : List Lanes.Html.Attr))
  | _ => Macro.throwUnsupported

private meta def applyArg (f : TSyntax `term) : Syntax → MacroM (TSyntax `term)
  | `(lanesAttr| $name:lanesAttrName = $v:str) =>
    match name.raw with
    | .node _ _ #[id] =>
      let idStx : Ident := ⟨id⟩
      `($f ($idStx := $v))
    | _ => Macro.throwErrorAt name "a component argument needs a plain name, without hyphens or colons"
  | `(lanesAttr| $name:lanesAttrName = { $v }) =>
    match name.raw with
    | .node _ _ #[id] =>
      let idStx : Ident := ⟨id⟩
      `($f ($idStx := $v))
    | _ => Macro.throwErrorAt name "a component argument needs a plain name, without hyphens or colons"
  | `(lanesAttr| $name:lanesAttrName) =>
    match name.raw with
    | .node _ _ #[id] =>
      let idStx : Ident := ⟨id⟩
      `($f ($idStx := true))
    | _ => Macro.throwErrorAt name "a component argument needs a plain name, without hyphens or colons"
  | stx => Macro.throwErrorAt stx "a component argument needs a plain name, without hyphens, colons or braces"

private meta def expandChild : Syntax → MacroM (TSyntax `term)
  | `(lanesChild| $s:str) => `(Lanes.Html.text $s)
  | `(lanesChild| { $t }) => `(Lanes.ToHtml.toHtml $t)
  | `(lanesChild| $e:lanesElem) => `($e:lanesElem)
  | _ => Macro.throwUnsupported

private meta def isComponent (parts : Array Syntax) : Bool :=
  if h : parts.size = 1 then
    match parts[0].getId with
    | .str _ s => s.toList.head?.any Char.isUpper
    | _ => false
  else false

private meta def expandElem : Syntax → MacroM (TSyntax `term)
  | `(lanesElem| <> $children* </>) => do
    let children ← children.mapM (expandChild ·.raw)
    `(Lanes.Html.fragment [$children,*])
  | `(lanesElem| <$[$tags]-* $attrs* />) => do
    if isComponent tags then
      attrs.foldlM (fun f a => applyArg f a.raw) (⟨tags[0]!.raw⟩ : TSyntax `term)
    else
      let attrs ← attrs.mapM (expandAttr ·.raw)
      `(Lanes.Html.element $(quote (tagName tags)) (List.flatten [$attrs,*]) [])
  | `(lanesElem| <$[$tags]-* $attrs* > $children* </ $[$closes]-* >) => do
    let openName := tagName tags
    let closeName := tagName closes
    if openName != closeName then
      Macro.throwErrorAt closes[0]! s!"expected </{openName}> to close <{openName}>"
    if !isComponent tags && (openName.toLower == "script" || openName.toLower == "style") && !children.isEmpty then
      Macro.throwErrorAt tags[0]! s!"<{openName}> takes no children here: text inside it is not \
        decoded by browsers, so inline code would arrive broken. Load it from a file instead."
    let children ← children.mapM (expandChild ·.raw)
    if isComponent tags then
      let f ← attrs.foldlM (fun f a => applyArg f a.raw) (⟨tags[0]!.raw⟩ : TSyntax `term)
      `($f (children := [$children,*]))
    else
      let attrs ← attrs.mapM (expandAttr ·.raw)
      `(Lanes.Html.element $(quote openName) (List.flatten [$attrs,*]) [$children,*])
  | _ => Macro.throwUnsupported

macro_rules
  | `($e:lanesElem) => expandElem e

end Lanes.Html
